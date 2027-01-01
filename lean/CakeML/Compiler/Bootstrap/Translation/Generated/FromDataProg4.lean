import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg3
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

/- HOL4: data_to_word_assign_mod_v =
  Closure (merge_env from_dataProg_env_113 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v5»
       (Fun «v3»
          (Fun «v2»
             (Fun «v4»
                (Fun «v6»
                   (Fun «v7»
                      (Con NONE
                         [If
                            (App Opapp
                               [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefhas_idiv»));
                                Var (Short «v1»)])
                            (App Opapp
                               [Var (Short «data_to_word_list_seq»);
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                     [Lit (IntLit 1);
                                      Con (SOME (Long «from_wordProg» (Short «Op»)))
                                        [Con (SOME (Short «Or»)) [];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                              [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                 [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)]];
                                               Con (SOME (Short «[]»)) []]]]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «If»)))
                                        [Con (SOME (Short «Test»)) []; Lit (IntLit 1);
                                         Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)];
                                         App Opapp
                                           [Var (Short «data_to_word_list_seq»);
                                            Con (SOME (Short «::»))
                                              [If
                                                 (App Opapp
                                                    [Var
                                                       (Long «from_labProg»
                                                          (Short «data_to_word_recordtypeconfigseldefhas_longdiv»));
                                                     Var (Short «v1»)])
                                                 (Con (SOME (Long «from_wordProg» (Short «If»)))
                                                    [Con (SOME (Short «Less_1»)) []; Lit (IntLit 1);
                                                     Con (SOME (Short «Imm_1»)) [Lit (IntLit 0)];
                                                     App Opapp
                                                       [App Opapp
                                                          [App Opapp
                                                             [Var (Short «data_to_word_smalldivmod»);
                                                              App (Test (Compare Leq) IntT)
                                                                [Lit (IntLit 0); Lit (IntLit 0)]]; Var (Short «v6»)];
                                                        Var (Short «v7»)];
                                                     App Opapp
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
                                                                      [Lit (IntLit 1); Lit (IntLit 3); Lit (IntLit 1);
                                                                       App Opapp
                                                                         [Var (Short «data_to_word_adjust_var»);
                                                                          Var (Short «v6»)];
                                                                       App Opapp
                                                                         [Var (Short «data_to_word_adjust_var»);
                                                                          Var (Short «v7»)]]]];
                                                              Con (SOME (Short «[]»)) []]]]])
                                                 (App Opapp
                                                    [App Opapp
                                                       [App Opapp
                                                          [Var (Short «data_to_word_smalldivmod»);
                                                           App (Test (Compare Leq) IntT)
                                                             [Lit (IntLit 0); Lit (IntLit 0)]]; Var (Short «v6»)];
                                                     Var (Short «v7»)]);
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «Move»)))
                                                    [Lit (IntLit 2);
                                                     Con (SOME (Short «::»))
                                                       [Con NONE
                                                          [App Opapp
                                                             [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                                                           Lit (IntLit 3)]; Con (SOME (Short «[]»)) []]];
                                                  Con (SOME (Short «[]»)) []]]];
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
                                                                    Var (Short «v4»)]];
                                                              Con NONE
                                                                [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                                                 Con NONE [Var (Short «v5»); Var (Short «v3»)]]]]];
                                                     Con (SOME (Short «Some»)) [Lit (IntLit 17)];
                                                     Con (SOME (Short «::»))
                                                       [App Opapp
                                                          [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)];
                                                        Con (SOME (Short «::»))
                                                          [App Opapp
                                                             [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)];
                                                           Con (SOME (Short «[]»)) []]]; Con (SOME (Short «None»)) []]];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «Move»)))
                                                    [Lit (IntLit 2);
                                                     Con (SOME (Short «::»))
                                                       [Con NONE
                                                          [App Opapp
                                                             [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                                                           Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]];
                                                  Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []]]])
                            (App Opapp
                               [Var (Short «data_to_word_list_seq»);
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                     [Lit (IntLit 1);
                                      Con (SOME (Long «from_wordProg» (Short «Op»)))
                                        [Con (SOME (Short «Or»)) [];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                              [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                 [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)]];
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
                                                                    Var (Short «v1»)]]];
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
                                                                 Var (Short «v1»)]]; Lit (IntLit 1)])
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
                                                                 App (Test (Compare Leq) IntT)
                                                                   [Lit (IntLit 0); Lit (IntLit 0)]]; Var (Short «v5»)];
                                                           App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]];
                                                        Var (Short «v2»)]; Var (Short «v4»)]; Var (Short «v6»)];
                                               Var (Short «v7»)];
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
                                                                       Var (Short «v4»)]];
                                                                 Con NONE
                                                                   [Con (SOME (Long «from_wordProg» (Short «Skip_1»)))
                                                                      []; Con NONE [Var (Short «v5»); Var (Short «v3»)]]]]];
                                                        Con (SOME (Short «Some»)) [Lit (IntLit 17)];
                                                        Con (SOME (Short «::»))
                                                          [App Opapp
                                                             [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)];
                                                           Con (SOME (Short «::»))
                                                             [App Opapp
                                                                [Var (Short «data_to_word_adjust_var»);
                                                                 Var (Short «v7»)]; Con (SOME (Short «[]»)) []]];
                                                        Con (SOME (Short «None»)) []]];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «from_wordProg» (Short «Move»)))
                                                       [Lit (IntLit 2);
                                                        Con (SOME (Short «::»))
                                                          [Con NONE
                                                             [App Opapp
                                                                [Var (Short «data_to_word_adjust_var»);
                                                                 Var (Short «v2»)]; Lit (IntLit 1)];
                                                           Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []]]]];
                                         Con (SOME (Short «[]»)) []]]]]);
                          App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 2)]]))))))) -/
def data_to_word_assign_mod_v : v :=
  Closure (merge_env from_dataProg_env_113 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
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
                              («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldefhas_idiv")))),
                          Ident («namespace».Short (implode (lit "v1")))])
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
                                                  Ident («namespace».Short (implode (lit "v6")))]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Var_1")))))
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                      Ident («namespace».Short (implode (lit "v7")))]],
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
                                        [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [If
                                                (App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "from_labProg"))
                                                        («namespace».Short
                                                          (implode
                                                            (lit "data_to_word_recordtypeconfigseldefhas_longdiv")))),
                                                    Ident («namespace».Short (implode (lit "v1")))])
                                                (Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "If")))))
                                                  [Con (some («namespace».Short (implode (lit "Less_1")))) [],
                                                    Lit (IntLit (int_of_num 1)),
                                                    Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                      [Lit (IntLit (int_of_num 0))],
                                                    App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "data_to_word_smalldivmod"))),
                                                                App (Test (Compare Leq) IntT)
                                                                  [Lit (IntLit (int_of_num 0)),
                                                                    Lit (IntLit (int_of_num 0))]],
                                                            Ident («namespace».Short (implode (lit "v6")))],
                                                        Ident («namespace».Short (implode (lit "v7")))],
                                                    App Opapp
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
                                                                      («namespace».Short (implode (lit "Const_2")))))
                                                                  [Lit (IntLit (int_of_num 0))]],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                                      («namespace».Short (implode (lit "Inst_1")))))
                                                                  [Con
                                                                      (some («namespace».Short (implode (lit "Arith"))))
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
                                                                                      (lit "data_to_word_adjust_var"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v6")))],
                                                                            App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit "data_to_word_adjust_var"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v7")))]]]],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]]])
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "data_to_word_smalldivmod"))),
                                                            App (Test (Compare Leq) IntT)
                                                              [Lit (IntLit (int_of_num 0)),
                                                                Lit (IntLit (int_of_num 0))]],
                                                        Ident («namespace».Short (implode (lit "v6")))],
                                                    Ident («namespace».Short (implode (lit "v7")))]),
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
                                                              Lit (IntLit (int_of_num 3))],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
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
                                                        [Lit (IntLit (int_of_num 17))],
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
                                                                  Ident («namespace».Short (implode (lit "v2")))],
                                                              Lit (IntLit (int_of_num 1))],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]])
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
                                                  Ident («namespace».Short (implode (lit "v6")))]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Var_1")))))
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                      Ident («namespace».Short (implode (lit "v7")))]],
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
                                                                            («namespace».Short (implode (lit "v1")))]]],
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
                                                                    Ident («namespace».Short (implode (lit "v1")))]],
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
                                                                      App (Test (Compare Leq) IntT)
                                                                        [Lit (IntLit (int_of_num 0)),
                                                                          Lit (IntLit (int_of_num 0))]],
                                                                  Ident («namespace».Short (implode (lit "v5")))],
                                                              App (Arith ast.Add IntT)
                                                                [Ident («namespace».Short (implode (lit "v3"))),
                                                                  Lit (IntLit (int_of_num 1))]],
                                                          Ident («namespace».Short (implode (lit "v2")))],
                                                      Ident («namespace».Short (implode (lit "v4")))],
                                                  Ident («namespace».Short (implode (lit "v6")))],
                                              Ident («namespace».Short (implode (lit "v7")))],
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
                                                            [Lit (IntLit (int_of_num 17))],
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
                                                                      Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (IntLit (int_of_num 1))],
                                                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                    App (Arith ast.Add IntT)
                      [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 2))]])))))))

/- HOL4: from_dataProg_env_114 = write «data_to_word_assign_mod» data_to_word_assign_mod_v from_dataProg_env_113 -/
def from_dataProg_env_114 : sem_env v :=
  write (implode (lit "data_to_word_assign_mod")) data_to_word_assign_mod_v from_dataProg_env_113

/- HOL4: from_dataProg_env_115 =
  write_cons «Carried» (1,TypeStamp «Carried» 151 1)
    (write_cons «Bitwise» (1,TypeStamp «Bitwise» 151 0) from_dataProg_env_114) -/
def from_dataProg_env_115 : sem_env v :=
  write_cons (implode (lit "Carried")) (1, TypeStamp (implode (lit "Carried")) 151 1)
    (write_cons (implode (lit "Bitwise")) (1, TypeStamp (implode (lit "Bitwise")) 151 0) from_dataProg_env_114)

/- HOL4: data_to_word_lookup_word_op_v =
  Closure (merge_env from_dataProg_env_115 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Long «explorerProg» (Short «Andw»))) [],Con (SOME (Short «Bitwise»)) [Con (SOME (Short «And»)) []]);
        (Pcon (SOME (Long «explorerProg» (Short «Orw»))) [],Con (SOME (Short «Bitwise»)) [Con (SOME (Short «Or»)) []]);
        (Pcon (SOME (Long «explorerProg» (Short «Xor_1»))) [],Con (SOME (Short «Bitwise»)) [Con (SOME (Short «Xor»)) []]);
        (Pcon (SOME (Long «explorerProg» (Short «Add_1»))) [],Con (SOME (Short «Carried»)) [Con (SOME (Short «Add»)) []]);
        (Pcon (SOME (Long «explorerProg» (Short «Sub_1»))) [],Con (SOME (Short «Carried»)) [Con (SOME (Short «Sub»)) []])]) -/
def data_to_word_lookup_word_op_v : v :=
  Closure (merge_env from_dataProg_env_115 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Andw"))))) [],
          Con (some («namespace».Short (implode (lit "Bitwise"))))
            [Con (some («namespace».Short (implode (lit "And")))) []]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Orw"))))) [],
          Con (some («namespace».Short (implode (lit "Bitwise"))))
            [Con (some («namespace».Short (implode (lit "Or")))) []]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Xor_1"))))) [],
          Con (some («namespace».Short (implode (lit "Bitwise"))))
            [Con (some («namespace».Short (implode (lit "Xor")))) []]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Add_1"))))) [],
          Con (some («namespace».Short (implode (lit "Carried"))))
            [Con (some («namespace».Short (implode (lit "Add")))) []]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Sub_1"))))) [],
          Con (some («namespace».Short (implode (lit "Carried"))))
            [Con (some («namespace».Short (implode (lit "Sub")))) []])])

/- HOL4: from_dataProg_env_116 = write «data_to_word_lookup_word_op» data_to_word_lookup_word_op_v from_dataProg_env_115 -/
def from_dataProg_env_116 : sem_env v :=
  write (implode (lit "data_to_word_lookup_word_op")) data_to_word_lookup_word_op_v from_dataProg_env_115

/- HOL4: data_to_word_assign_wordopw8_v =
  Closure (merge_env from_dataProg_env_116 (merge_env from_wordProg_env_403 init_env)) «v10»
    (Fun «v6»
       (Fun «v11»
          (Fun «v8»
             (Fun «v7»
                (Fun «v9»
                   (Fun «v4»
                      (Fun «v5»
                         (Con NONE
                            [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                               [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)];
                                Mat (App Opapp [Var (Short «data_to_word_lookup_word_op»); Var (Short «v10»)])
                                  [(Pcon (SOME (Short «Bitwise»)) [Pvar «v1»],
                                    Con (SOME (Long «from_wordProg» (Short «Op»)))
                                      [Var (Short «v1»);
                                       Con (SOME (Short «::»))
                                         [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                            [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v4»)]];
                                          Con (SOME (Short «::»))
                                            [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                               [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v5»)]];
                                             Con (SOME (Short «[]»)) []]]]);
                                   (Pcon (SOME (Short «Carried»)) [Pvar «v3»],
                                    Let (SOME «v2»)
                                      (Let (SOME «k»)
                                         (App (Arith Sub IntT)
                                            [App Opapp
                                               [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                App Opapp
                                                  [Var
                                                     (Long «from_labProg»
                                                        (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                   Var (Short «v6»)]]; Lit (IntLit 9)])
                                         (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                            (Lit (IntLit 0)) (Var (Short «k»))))
                                      (Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                         [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                          Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                            [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                             Con (SOME (Long «from_wordProg» (Short «Op»)))
                                               [Var (Short «v3»);
                                                Con (SOME (Short «::»))
                                                  [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                     [App Opapp
                                                        [Var (Short «data_to_word_adjust_var»); Var (Short «v4»)]];
                                                   Con (SOME (Short «::»))
                                                     [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                        [App Opapp
                                                           [Var (Short «data_to_word_adjust_var»); Var (Short «v5»)]];
                                                      Con (SOME (Short «[]»)) []]]];
                                             Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Var (Short «v2»)]];
                                          Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Var (Short «v2»)]]))]];
                             Var (Short «v8»)])))))))) -/
def data_to_word_assign_wordopw8_v : v :=
  Closure (merge_env from_dataProg_env_116 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v10"))
    (Fun (implode (lit "v6"))
      (Fun (implode (lit "v11"))
        (Fun (implode (lit "v8"))
          (Fun (implode (lit "v7"))
            (Fun (implode (lit "v9"))
              (Fun (implode (lit "v4"))
                (Fun (implode (lit "v5"))
                  (Con none
                    [Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Assign")))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                              Ident («namespace».Short (implode (lit "v7")))],
                          Mat
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "data_to_word_lookup_word_op"))),
                                Ident («namespace».Short (implode (lit "v10")))])
                            [(Pcon (some («namespace».Short (implode (lit "Bitwise")))) [Pvar (implode (lit "v1"))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Op")))))
                                  [Ident («namespace».Short (implode (lit "v1"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Var_1")))))
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                Ident («namespace».Short (implode (lit "v4")))]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Var_1")))))
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                    Ident («namespace».Short (implode (lit "v5")))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                              (Pcon (some («namespace».Short (implode (lit "Carried")))) [Pvar (implode (lit "v3"))],
                                Let (some (implode (lit "v2")))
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
                                        Lit (IntLit (int_of_num 9))])
                                    (If
                                      (App (Test (Compare Lt) IntT)
                                        [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                      (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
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
                                            [Ident («namespace».Short (implode (lit "v3"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Var_1")))))
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "data_to_word_adjust_var"))),
                                                          Ident («namespace».Short (implode (lit "v4")))]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Var_1")))))
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "data_to_word_adjust_var"))),
                                                              Ident («namespace».Short (implode (lit "v5")))]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Const_2")))))
                                            [Ident («namespace».Short (implode (lit "v2")))]],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Const_2")))))
                                        [Ident («namespace».Short (implode (lit "v2")))]]))]],
                      Ident («namespace».Short (implode (lit "v8")))]))))))))

/- HOL4: from_dataProg_env_117 =
  write «data_to_word_assign_wordopw8» data_to_word_assign_wordopw8_v from_dataProg_env_116 -/
def from_dataProg_env_117 : sem_env v :=
  write (implode (lit "data_to_word_assign_wordopw8")) data_to_word_assign_wordopw8_v from_dataProg_env_116

/- HOL4: data_to_word_assign_wordopw64_v =
  Closure (merge_env from_dataProg_env_117 (merge_env from_wordProg_env_403 init_env)) «v8»
    (Fun «v4»
       (Fun «v9»
          (Fun «v6»
             (Fun «v5»
                (Fun «v7»
                   (Fun «v10»
                      (Fun «v3»
                         (If
                            (App (Test Equal IntT)
                               [App Opapp
                                  [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                   App Opapp
                                     [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                      Var (Short «v4»)]]; Lit (IntLit 64)])
                            (Mat
                               (App Opapp
                                  [App Opapp
                                     [App Opapp [Var (Short «data_to_word_encode_header»); Var (Short «v4»)];
                                      Var (Short «data_to_word_word64_tag»)]; Lit (IntLit 1)])
                               [(Pcon (SOME (Short «None»)) [],
                                 Con NONE [Var (Short «data_to_word_giveup»); Var (Short «v6»)]);
                                (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                                 Con NONE
                                   [Con (SOME (Long «from_wordProg» (Short «Seq_2»)))
                                      [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                         [Lit (IntLit 3);
                                          Con (SOME (Long «from_wordProg» (Short «Op»)))
                                            [Mat (Var (Short «v8»))
                                               [(Pcon (SOME (Long «explorerProg» (Short «Andw»))) [],
                                                 Con (SOME (Short «And»)) []);
                                                (Pcon (SOME (Long «explorerProg» (Short «Orw»))) [],
                                                 Con (SOME (Short «Or»)) []);
                                                (Pcon (SOME (Long «explorerProg» (Short «Xor_1»))) [],
                                                 Con (SOME (Short «Xor»)) []);
                                                (Pcon (SOME (Long «explorerProg» (Short «Add_1»))) [],
                                                 Con (SOME (Short «Add»)) []);
                                                (Pcon (SOME (Long «explorerProg» (Short «Sub_1»))) [],
                                                 Con (SOME (Short «Sub»)) [])];
                                             Con (SOME (Short «::»))
                                               [Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                                  [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                     [Con (SOME (Short «Add»)) [];
                                                      Con (SOME (Short «::»))
                                                        [App Opapp
                                                           [App Opapp
                                                              [Var (Short «data_to_word_real_addr»); Var (Short «v4»)];
                                                            App Opapp
                                                              [Var (Short «data_to_word_adjust_var»); Var (Short «v10»)]];
                                                         Con (SOME (Short «::»))
                                                           [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                              [App Opapp
                                                                 [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                                  App Opapp
                                                                    [Var
                                                                       (Long «from_labProg»
                                                                          (Short
                                                                             «data_to_word_recordtypeconfigseldefarch_width»));
                                                                     Var (Short «v4»)]]]; Con (SOME (Short «[]»)) []]]]];
                                                Con (SOME (Short «::»))
                                                  [Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                                     [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                        [Con (SOME (Short «Add»)) [];
                                                         Con (SOME (Short «::»))
                                                           [App Opapp
                                                              [App Opapp
                                                                 [Var (Short «data_to_word_real_addr»);
                                                                  Var (Short «v4»)];
                                                               App Opapp
                                                                 [Var (Short «data_to_word_adjust_var»);
                                                                  Var (Short «v3»)]];
                                                            Con (SOME (Short «::»))
                                                              [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                 [App Opapp
                                                                    [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                                     App Opapp
                                                                       [Var
                                                                          (Long «from_labProg»
                                                                             (Short
                                                                                «data_to_word_recordtypeconfigseldefarch_width»));
                                                                        Var (Short «v4»)]]]; Con (SOME (Short «[]»)) []]]]];
                                                   Con (SOME (Short «[]»)) []]]]];
                                       App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp [Var (Short «data_to_word_writeword64»); Var (Short «v4»)];
                                                Var (Short «v1»)]; Var (Short «v5»)]; Lit (IntLit 3)]];
                                    Var (Short «v6»)])])
                            (Mat
                               (App Opapp
                                  [App Opapp
                                     [App Opapp [Var (Short «data_to_word_encode_header»); Var (Short «v4»)];
                                      Var (Short «data_to_word_word64_tag»)]; Lit (IntLit 2)])
                               [(Pcon (SOME (Short «None»)) [],
                                 Con NONE [Var (Short «data_to_word_giveup»); Var (Short «v6»)]);
                                (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                                 Con NONE
                                   [App Opapp
                                      [Var (Short «data_to_word_list_seq»);
                                       Con (SOME (Short «::»))
                                         [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                            [Lit (IntLit 15);
                                             App Opapp
                                               [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v4»)];
                                                App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v10»)]]];
                                          Con (SOME (Short «::»))
                                            [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                               [Lit (IntLit 17);
                                                App Opapp
                                                  [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v4»)];
                                                   App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)]]];
                                             Con (SOME (Short «::»))
                                               [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                  [Lit (IntLit 11);
                                                   Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                                     [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                        [Con (SOME (Short «Add»)) [];
                                                         Con (SOME (Short «::»))
                                                           [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                              [Lit (IntLit 15)];
                                                            Con (SOME (Short «::»))
                                                              [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                 [App Opapp
                                                                    [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                                     App Opapp
                                                                       [Var
                                                                          (Long «from_labProg»
                                                                             (Short
                                                                                «data_to_word_recordtypeconfigseldefarch_width»));
                                                                        Var (Short «v4»)]]]; Con (SOME (Short «[]»)) []]]]]];
                                                Con (SOME (Short «::»))
                                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                     [Lit (IntLit 13);
                                                      Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                                        [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                           [Con (SOME (Short «Add»)) [];
                                                            Con (SOME (Short «::»))
                                                              [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                 [Lit (IntLit 15)];
                                                               Con (SOME (Short «::»))
                                                                 [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                    [App (Arith Mul IntT)
                                                                       [Lit (IntLit 2);
                                                                        App Opapp
                                                                          [Var
                                                                             (Long «from_labProg»
                                                                                (Short «asm_arch_bytes»));
                                                                           App Opapp
                                                                             [Var
                                                                                (Long «from_labProg»
                                                                                   (Short
                                                                                      «data_to_word_recordtypeconfigseldefarch_width»));
                                                                              Var (Short «v4»)]]]];
                                                                  Con (SOME (Short «[]»)) []]]]]];
                                                   Con (SOME (Short «::»))
                                                     [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                        [Lit (IntLit 21);
                                                         Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                                           [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                              [Con (SOME (Short «Add»)) [];
                                                               Con (SOME (Short «::»))
                                                                 [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                    [Lit (IntLit 17)];
                                                                  Con (SOME (Short «::»))
                                                                    [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                       [App Opapp
                                                                          [Var
                                                                             (Long «from_labProg»
                                                                                (Short «asm_arch_bytes»));
                                                                           App Opapp
                                                                             [Var
                                                                                (Long «from_labProg»
                                                                                   (Short
                                                                                      «data_to_word_recordtypeconfigseldefarch_width»));
                                                                              Var (Short «v4»)]]];
                                                                     Con (SOME (Short «[]»)) []]]]]];
                                                      Con (SOME (Short «::»))
                                                        [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                           [Lit (IntLit 23);
                                                            Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                                              [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                                 [Con (SOME (Short «Add»)) [];
                                                                  Con (SOME (Short «::»))
                                                                    [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                       [Lit (IntLit 17)];
                                                                     Con (SOME (Short «::»))
                                                                       [Con
                                                                          (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                          [App (Arith Mul IntT)
                                                                             [Lit (IntLit 2);
                                                                              App Opapp
                                                                                [Var
                                                                                   (Long «from_labProg»
                                                                                      (Short «asm_arch_bytes»));
                                                                                 App Opapp
                                                                                   [Var
                                                                                      (Long «from_labProg»
                                                                                         (Short
                                                                                            «data_to_word_recordtypeconfigseldefarch_width»));
                                                                                    Var (Short «v4»)]]]];
                                                                        Con (SOME (Short «[]»)) []]]]]];
                                                         Con (SOME (Short «::»))
                                                           [App Opapp
                                                              [Var (Short «data_to_word_wordop64_on_32»);
                                                               Var (Short «v8»)];
                                                            Con (SOME (Short «::»))
                                                              [App Opapp
                                                                 [App Opapp
                                                                    [App Opapp
                                                                       [App Opapp
                                                                          [App Opapp
                                                                             [Var
                                                                                (Short «data_to_word_writeword64_on_32»);
                                                                              Var (Short «v4»)]; Var (Short «v2»)];
                                                                        Var (Short «v5»)]; Lit (IntLit 33)];
                                                                  Lit (IntLit 31)]; Con (SOME (Short «[]»)) []]]]]]]]]];
                                    Var (Short «v6»)])]))))))))) -/
def data_to_word_assign_wordopw64_v : v :=
  Closure (merge_env from_dataProg_env_117 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v8"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v9"))
        (Fun (implode (lit "v6"))
          (Fun (implode (lit "v5"))
            (Fun (implode (lit "v7"))
              (Fun (implode (lit "v10"))
                (Fun (implode (lit "v3"))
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
                                Ident («namespace».Short (implode (lit "v4")))]],
                        Lit (IntLit (int_of_num 64))])
                    (Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_encode_header"))),
                                  Ident («namespace».Short (implode (lit "v4")))],
                              Ident («namespace».Short (implode (lit "data_to_word_word64_tag")))],
                          Lit (IntLit (int_of_num 1))])
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Con none
                            [Ident («namespace».Short (implode (lit "data_to_word_giveup"))),
                              Ident («namespace».Short (implode (lit "v6")))]),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                          Con none
                            [Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Seq_2")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Assign")))))
                                    [Lit (IntLit (int_of_num 3)),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Op")))))
                                        [Mat (Ident («namespace».Short (implode (lit "v8"))))
                                            [(Pcon
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Andw")))))
                                                  [],
                                                Con (some («namespace».Short (implode (lit "And")))) []),
                                              (Pcon
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Orw")))))
                                                  [],
                                                Con (some («namespace».Short (implode (lit "Or")))) []),
                                              (Pcon
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Xor_1")))))
                                                  [],
                                                Con (some («namespace».Short (implode (lit "Xor")))) []),
                                              (Pcon
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Add_1")))))
                                                  [],
                                                Con (some («namespace».Short (implode (lit "Add")))) []),
                                              (Pcon
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Sub_1")))))
                                                  [],
                                                Con (some («namespace».Short (implode (lit "Sub")))) [])],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Load_1")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Op")))))
                                                    [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "data_to_word_real_addr"))),
                                                                  Ident («namespace».Short (implode (lit "v4")))],
                                                              App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "data_to_word_adjust_var"))),
                                                                  Ident («namespace».Short (implode (lit "v10")))]],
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
                                                                            («namespace».Long
                                                                              (implode (lit "from_labProg"))
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit
                                                                                    "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v4")))]]],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]]]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Load_1")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Op")))))
                                                        [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "data_to_word_real_addr"))),
                                                                      Ident («namespace».Short (implode (lit "v4")))],
                                                                  App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "data_to_word_adjust_var"))),
                                                                      Ident («namespace».Short (implode (lit "v3")))]],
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
                                                                                  (implode (lit "v4")))]]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_writeword64"))),
                                                  Ident («namespace».Short (implode (lit "v4")))],
                                              Ident («namespace».Short (implode (lit "v1")))],
                                          Ident («namespace».Short (implode (lit "v5")))],
                                      Lit (IntLit (int_of_num 3))]],
                              Ident («namespace».Short (implode (lit "v6")))])])
                    (Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_encode_header"))),
                                  Ident («namespace».Short (implode (lit "v4")))],
                              Ident («namespace».Short (implode (lit "data_to_word_word64_tag")))],
                          Lit (IntLit (int_of_num 2))])
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Con none
                            [Ident («namespace».Short (implode (lit "data_to_word_giveup"))),
                              Ident («namespace».Short (implode (lit "v6")))]),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                          Con none
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Assign")))))
                                        [Lit (IntLit (int_of_num 15)),
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                                  Ident («namespace».Short (implode (lit "v4")))],
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                  Ident («namespace».Short (implode (lit "v10")))]]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Assign")))))
                                            [Lit (IntLit (int_of_num 17)),
                                              App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                                      Ident («namespace».Short (implode (lit "v4")))],
                                                  App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                      Ident («namespace».Short (implode (lit "v3")))]]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Assign")))))
                                                [Lit (IntLit (int_of_num 11)),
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
                                                                [Lit (IntLit (int_of_num 15))],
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
                                                                                  (implode (lit "v4")))]]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Assign")))))
                                                    [Lit (IntLit (int_of_num 13)),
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
                                                                    [Lit (IntLit (int_of_num 15))],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "from_wordProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Const_2")))))
                                                                        [App (Arith ast.Mul IntT)
                                                                            [Lit (IntLit (int_of_num 2)),
                                                                              App Opapp
                                                                                [Ident
                                                                                    («namespace».Long
                                                                                      (implode (lit "from_labProg"))
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit "asm_arch_bytes")))),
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
                                                                                          (implode (lit "v4")))]]]],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]]]]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Assign")))))
                                                        [Lit (IntLit (int_of_num 21)),
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_wordProg"))
                                                                («namespace».Short (implode (lit "Load_1")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                                    («namespace».Short (implode (lit "Op")))))
                                                                [Con (some («namespace».Short (implode (lit "Add"))))
                                                                    [],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "from_wordProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Var_1")))))
                                                                        [Lit (IntLit (int_of_num 17))],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "from_wordProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Const_2")))))
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Long
                                                                                      (implode (lit "from_labProg"))
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit "asm_arch_bytes")))),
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
                                                                                          (implode (lit "v4")))]]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]]]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_wordProg"))
                                                                («namespace».Short (implode (lit "Assign")))))
                                                            [Lit (IntLit (int_of_num 23)),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                                    («namespace».Short (implode (lit "Load_1")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                                        («namespace».Short (implode (lit "Op")))))
                                                                    [Con
                                                                        (some («namespace».Short (implode (lit "Add"))))
                                                                        [],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "from_wordProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Var_1")))))
                                                                            [Lit (IntLit (int_of_num 17))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "from_wordProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Const_2")))))
                                                                                [App (Arith ast.Mul IntT)
                                                                                    [Lit (IntLit (int_of_num 2)),
                                                                                      App Opapp
                                                                                        [Ident
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "from_labProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "asm_arch_bytes")))),
                                                                                          App Opapp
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
                                                                                                    (lit "v4")))]]]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
                                                                                []]]]]],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "data_to_word_wordop64_on_32"))),
                                                                  Ident («namespace».Short (implode (lit "v8")))],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "data_to_word_writeword64_on_32"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v4")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v2")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v5")))],
                                                                          Lit (IntLit (int_of_num 33))],
                                                                      Lit (IntLit (int_of_num 31))],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]]]]]]],
                              Ident («namespace».Short (implode (lit "v6")))])])))))))))

/- HOL4: from_dataProg_env_118 =
  write «data_to_word_assign_wordopw64» data_to_word_assign_wordopw64_v from_dataProg_env_117 -/
def from_dataProg_env_118 : sem_env v :=
  write (implode (lit "data_to_word_assign_wordopw64")) data_to_word_assign_wordopw64_v from_dataProg_env_117

/- HOL4: data_to_word_assign_wordshiftw8_v =
  Closure (merge_env from_dataProg_env_118 (merge_env from_wordProg_env_403 init_env)) «v8»
    (Fun «v5»
       (Fun «v2»
          (Fun «v7»
             (Fun «v4»
                (Fun «v3»
                   (Fun «v6»
                      (Fun «v9»
                         (Con NONE
                            [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                               [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)];
                                Mat (Var (Short «v8»))
                                  [(Pcon (SOME (Long «Ast» (Short «Lsl»))) [],
                                    Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                      [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                       Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                         [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                          Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                            [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v9»)]];
                                          Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                            [App (Arith Add IntT)
                                               [Let (SOME «k»)
                                                  (App (Arith Sub IntT)
                                                     [App Opapp
                                                        [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                         App Opapp
                                                           [Var
                                                              (Long «from_labProg»
                                                                 (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                            Var (Short «v2»)]]; Lit (IntLit 9)])
                                                  (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                     (Lit (IntLit 0)) (Var (Short «k»)));
                                                App Opapp
                                                  [App Opapp [Var (Short «min»); Var (Short «v5»)]; Lit (IntLit 8)]]]];
                                       Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                         [Let (SOME «k»)
                                            (App (Arith Sub IntT)
                                               [App Opapp
                                                  [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                   App Opapp
                                                     [Var
                                                        (Long «from_labProg»
                                                           (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                      Var (Short «v2»)]]; Lit (IntLit 9)])
                                            (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                               (Lit (IntLit 0)) (Var (Short «k»)))]]);
                                   (Pcon (SOME (Long «Ast» (Short «Lsr»))) [],
                                    Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                      [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                       Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                         [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                          Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                            [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v9»)]];
                                          Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                            [App (Arith Add IntT)
                                               [App Opapp
                                                  [App Opapp [Var (Short «min»); Var (Short «v5»)]; Lit (IntLit 8)];
                                                Lit (IntLit 1)]]];
                                       Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)]]);
                                   (Pcon (SOME (Long «Ast» (Short «Asr»))) [],
                                    Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                      [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                       Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                         [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                          Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                            [Con (SOME (Long «Ast» (Short «Asr»))) [];
                                             Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                               [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                                Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                  [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v9»)]];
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
                                                               Var (Short «v2»)]]; Lit (IntLit 9)])
                                                     (If
                                                        (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                        (Lit (IntLit 0)) (Var (Short «k»)))]];
                                             Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                               [App Opapp
                                                  [App Opapp [Var (Short «min»); Var (Short «v5»)]; Lit (IntLit 8)]]];
                                          Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                            [Let (SOME «k»)
                                               (App (Arith Sub IntT)
                                                  [App Opapp
                                                     [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                      App Opapp
                                                        [Var
                                                           (Long «from_labProg»
                                                              (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                         Var (Short «v2»)]]; Lit (IntLit 8)])
                                               (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                  (Lit (IntLit 0)) (Var (Short «k»)))]];
                                       Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)]]);
                                   (Pcon (SOME (Long «Ast» (Short «Ror»))) [],
                                    Let (SOME «v1»)
                                      (App (Arith (Mod RoundDown) IntT) [Var (Short «v5»); Lit (IntLit 8)])
                                      (Con (SOME (Long «from_wordProg» (Short «Op»)))
                                         [Con (SOME (Short «Or»)) [];
                                          Con (SOME (Short «::»))
                                            [Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                               [Con (SOME (Long «Ast» (Short «Lsl»))) [];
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
                                                         Con (SOME (Long «Ast» (Short «Lsr»))) []];
                                                      App Opapp
                                                        [Var (Short «data_to_word_adjust_var»); Var (Short «v9»)]];
                                                   App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)]];
                                                Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)]];
                                             Con (SOME (Short «::»))
                                               [Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                                  [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                                   App Opapp
                                                     [App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [Var (Short «data_to_word_shiftvar»);
                                                               App Opapp
                                                                 [Var
                                                                    (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                                  App Opapp
                                                                    [Var
                                                                       (Long «from_labProg»
                                                                          (Short
                                                                             «data_to_word_recordtypeconfigseldefarch_width»));
                                                                     Var (Short «v2»)]]];
                                                            Con (SOME (Long «Ast» (Short «Lsl»))) []];
                                                         App Opapp
                                                           [Var (Short «data_to_word_adjust_var»); Var (Short «v9»)]];
                                                      Let (SOME «k»)
                                                        (App (Arith Sub IntT)
                                                           [Let (SOME «k»)
                                                              (App (Arith Sub IntT)
                                                                 [App Opapp
                                                                    [Var
                                                                       (Long «from_labProg»
                                                                          (Short «asm_arch_width_bits»));
                                                                     App Opapp
                                                                       [Var
                                                                          (Long «from_labProg»
                                                                             (Short
                                                                                «data_to_word_recordtypeconfigseldefarch_width»));
                                                                        Var (Short «v2»)]]; Lit (IntLit 1)])
                                                              (If
                                                                 (App (Test (Compare Lt) IntT)
                                                                    [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                                 (Var (Short «k»))); Var (Short «v1»)])
                                                        (If
                                                           (App (Test (Compare Lt) IntT)
                                                              [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                           (Var (Short «k»)))];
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
                                                                  Var (Short «v2»)]]; Lit (IntLit 9)])
                                                        (If
                                                           (App (Test (Compare Lt) IntT)
                                                              [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                           (Var (Short «k»)))]]; Con (SOME (Short «[]»)) []]]]))]];
                             Var (Short «v4»)])))))))) -/
def data_to_word_assign_wordshiftw8_v : v :=
  Closure (merge_env from_dataProg_env_118 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v8"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v2"))
        (Fun (implode (lit "v7"))
          (Fun (implode (lit "v4"))
            (Fun (implode (lit "v3"))
              (Fun (implode (lit "v6"))
                (Fun (implode (lit "v9"))
                  (Con none
                    [Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Assign")))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                              Ident («namespace».Short (implode (lit "v3")))],
                          Mat (Ident («namespace».Short (implode (lit "v8"))))
                            [(Pcon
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
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                Ident («namespace».Short (implode (lit "v9")))]],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Const_2")))))
                                          [App (Arith ast.Add IntT)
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
                                                              Ident («namespace».Short (implode (lit "v2")))]],
                                                      Lit (IntLit (int_of_num 9))])
                                                  (If
                                                    (App (Test (Compare Lt) IntT)
                                                      [Ident («namespace».Short (implode (lit "k"))),
                                                        Lit (IntLit (int_of_num 0))])
                                                    (Lit (IntLit (int_of_num 0)))
                                                    (Ident («namespace».Short (implode (lit "k"))))),
                                                App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "min"))),
                                                        Ident («namespace».Short (implode (lit "v5")))],
                                                    Lit (IntLit (int_of_num 8))]]]],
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
                                                  App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short
                                                            (implode
                                                              (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                                      Ident («namespace».Short (implode (lit "v2")))]],
                                              Lit (IntLit (int_of_num 9))])
                                          (If
                                            (App (Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (Lit (IntLit (int_of_num 0)))
                                            (Ident («namespace».Short (implode (lit "k")))))]]),
                              (Pcon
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
                                              («namespace».Short (implode (lit "Lsr")))))
                                          [],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Var_1")))))
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                Ident («namespace».Short (implode (lit "v9")))]],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Const_2")))))
                                          [App (Arith ast.Add IntT)
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "min"))),
                                                        Ident («namespace».Short (implode (lit "v5")))],
                                                    Lit (IntLit (int_of_num 8))],
                                                Lit (IntLit (int_of_num 1))]]],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Const_2")))))
                                      [Lit (IntLit (int_of_num 1))]]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asr")))))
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
                                              («namespace».Short (implode (lit "Lsr")))))
                                          [],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Shift_2")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Asr")))))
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
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                        Ident («namespace».Short (implode (lit "v9")))]],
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
                                                                  Ident («namespace».Short (implode (lit "v2")))]],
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
                                                  («namespace».Short (implode (lit "Const_2")))))
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "min"))),
                                                        Ident («namespace».Short (implode (lit "v5")))],
                                                    Lit (IntLit (int_of_num 8))]]],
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
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short
                                                                (implode
                                                                  (lit
                                                                    "data_to_word_recordtypeconfigseldefarch_width")))),
                                                          Ident («namespace».Short (implode (lit "v2")))]],
                                                  Lit (IntLit (int_of_num 8))])
                                              (If
                                                (App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    Lit (IntLit (int_of_num 0))])
                                                (Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k")))))]],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Const_2")))))
                                      [Lit (IntLit (int_of_num 1))]]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ror")))))
                                  [],
                                Let (some (implode (lit "v1")))
                                  (App (Arith (ast.Mod RoundDown) IntT)
                                    [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 8))])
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
                                                    («namespace».Short (implode (lit "Lsl")))))
                                                [],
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
                                                                      Ident («namespace».Short (implode (lit "v2")))]]],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Lsr")))))
                                                            []],
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "data_to_word_adjust_var"))),
                                                          Ident («namespace».Short (implode (lit "v9")))]],
                                                  App (Arith ast.Add IntT)
                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                      Lit (IntLit (int_of_num 1))]],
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
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Lsr")))))
                                                    [],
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
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "data_to_word_adjust_var"))),
                                                              Ident («namespace».Short (implode (lit "v9")))]],
                                                      Let (some (implode (lit "k")))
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
                                                                            («namespace».Long
                                                                              (implode (lit "from_labProg"))
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit
                                                                                    "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v2")))]],
                                                                  Lit (IntLit (int_of_num 1))])
                                                              (If
                                                                (App (Test (Compare Lt) IntT)
                                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                                    Lit (IntLit (int_of_num 0))])
                                                                (Lit (IntLit (int_of_num 0)))
                                                                (Ident («namespace».Short (implode (lit "k"))))),
                                                            Ident («namespace».Short (implode (lit "v1")))])
                                                        (If
                                                          (App (Test (Compare Lt) IntT)
                                                            [Ident («namespace».Short (implode (lit "k"))),
                                                              Lit (IntLit (int_of_num 0))])
                                                          (Lit (IntLit (int_of_num 0)))
                                                          (Ident («namespace».Short (implode (lit "k")))))],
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
                                                                    Ident («namespace».Short (implode (lit "v2")))]],
                                                            Lit (IntLit (int_of_num 9))])
                                                        (If
                                                          (App (Test (Compare Lt) IntT)
                                                            [Ident («namespace».Short (implode (lit "k"))),
                                                              Lit (IntLit (int_of_num 0))])
                                                          (Lit (IntLit (int_of_num 0)))
                                                          (Ident («namespace».Short (implode (lit "k")))))]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]))]],
                      Ident («namespace».Short (implode (lit "v4")))]))))))))

/- HOL4: from_dataProg_env_119 =
  write «data_to_word_assign_wordshiftw8» data_to_word_assign_wordshiftw8_v from_dataProg_env_118 -/
def from_dataProg_env_119 : sem_env v :=
  write (implode (lit "data_to_word_assign_wordshiftw8")) data_to_word_assign_wordshiftw8_v from_dataProg_env_118

/- HOL4: data_to_word_assign_wordshiftw64_v =
  Closure (merge_env from_dataProg_env_119 (merge_env from_wordProg_env_403 init_env)) «v10»
    (Fun «v7»
       (Fun «v4»
          (Fun «v9»
             (Fun «v6»
                (Fun «v5»
                   (Fun «v8»
                      (Fun «v3»
                         (Let (SOME «v2»)
                            (If
                               (App (Test (Compare Lt) IntT)
                                  [App Opapp
                                     [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                      App Opapp
                                        [Var
                                           (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                         Var (Short «v4»)]]; Lit (IntLit 64)]) (Lit (IntLit 2)) (Lit (IntLit 1)))
                            (Mat
                               (App Opapp
                                  [App Opapp
                                     [App Opapp [Var (Short «data_to_word_encode_header»); Var (Short «v4»)];
                                      Var (Short «data_to_word_word64_tag»)]; Var (Short «v2»)])
                               [(Pcon (SOME (Short «None»)) [],
                                 Con NONE [Var (Short «data_to_word_giveup»); Var (Short «v6»)]);
                                (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                                 Con NONE
                                   [If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)])
                                      (App Opapp
                                         [Var (Short «data_to_word_list_seq»);
                                          Con (SOME (Short «::»))
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp [Var (Short «data_to_word_loadword64»); Var (Short «v4»)];
                                                   Lit (IntLit 3)];
                                                App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)]];
                                             Con (SOME (Short «::»))
                                               [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                  [Lit (IntLit 3);
                                                   App Opapp
                                                     [App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [Var (Short «data_to_word_shiftvar»);
                                                               App Opapp
                                                                 [Var
                                                                    (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                                  App Opapp
                                                                    [Var
                                                                       (Long «from_labProg»
                                                                          (Short
                                                                             «data_to_word_recordtypeconfigseldefarch_width»));
                                                                     Var (Short «v4»)]]]; Var (Short «v10»)];
                                                         Lit (IntLit 3)]; Var (Short «v7»)]];
                                                Con (SOME (Short «::»))
                                                  [App Opapp
                                                     [App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [Var (Short «data_to_word_writeword64»); Var (Short «v4»)];
                                                            Var (Short «v1»)]; Var (Short «v5»)]; Lit (IntLit 3)];
                                                   Con (SOME (Short «[]»)) []]]]])
                                      (App Opapp
                                         [Var (Short «data_to_word_list_seq»);
                                          Con (SOME (Short «::»))
                                            [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                               [Lit (IntLit 15);
                                                App Opapp
                                                  [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v4»)];
                                                   App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)]]];
                                             Con (SOME (Short «::»))
                                               [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                  [Lit (IntLit 11);
                                                   Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                                     [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                        [Con (SOME (Short «Add»)) [];
                                                         Con (SOME (Short «::»))
                                                           [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                              [Lit (IntLit 15)];
                                                            Con (SOME (Short «::»))
                                                              [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                 [App Opapp
                                                                    [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                                     App Opapp
                                                                       [Var
                                                                          (Long «from_labProg»
                                                                             (Short
                                                                                «data_to_word_recordtypeconfigseldefarch_width»));
                                                                        Var (Short «v4»)]]]; Con (SOME (Short «[]»)) []]]]]];
                                                Con (SOME (Short «::»))
                                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                     [Lit (IntLit 13);
                                                      Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                                        [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                           [Con (SOME (Short «Add»)) [];
                                                            Con (SOME (Short «::»))
                                                              [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                 [Lit (IntLit 15)];
                                                               Con (SOME (Short «::»))
                                                                 [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                    [App (Arith Mul IntT)
                                                                       [Lit (IntLit 2);
                                                                        App Opapp
                                                                          [Var
                                                                             (Long «from_labProg»
                                                                                (Short «asm_arch_bytes»));
                                                                           App Opapp
                                                                             [Var
                                                                                (Long «from_labProg»
                                                                                   (Short
                                                                                      «data_to_word_recordtypeconfigseldefarch_width»));
                                                                              Var (Short «v4»)]]]];
                                                                  Con (SOME (Short «[]»)) []]]]]];
                                                   Con (SOME (Short «::»))
                                                     [App Opapp
                                                        [App Opapp
                                                           [Var (Short «data_to_word_wordshift64_on_32»);
                                                            Var (Short «v10»)]; Var (Short «v7»)];
                                                      Con (SOME (Short «::»))
                                                        [App Opapp
                                                           [App Opapp
                                                              [App Opapp
                                                                 [App Opapp
                                                                    [App Opapp
                                                                       [Var (Short «data_to_word_writeword64_on_32»);
                                                                        Var (Short «v4»)]; Var (Short «v1»)];
                                                                  Var (Short «v5»)]; Lit (IntLit 33)]; Lit (IntLit 31)];
                                                         Con (SOME (Short «[]»)) []]]]]]]); Var (Short «v6»)])]))))))))) -/
def data_to_word_assign_wordshiftw64_v : v :=
  Closure (merge_env from_dataProg_env_119 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v10"))
    (Fun (implode (lit "v7"))
      (Fun (implode (lit "v4"))
        (Fun (implode (lit "v9"))
          (Fun (implode (lit "v6"))
            (Fun (implode (lit "v5"))
              (Fun (implode (lit "v8"))
                (Fun (implode (lit "v3"))
                  (Let (some (implode (lit "v2")))
                    (If
                      (App (Test (Compare Lt) IntT)
                        [App Opapp
                            [Ident
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "asm_arch_width_bits")))),
                              App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "from_labProg"))
                                      («namespace».Short
                                        (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                  Ident («namespace».Short (implode (lit "v4")))]],
                          Lit (IntLit (int_of_num 64))])
                      (Lit (IntLit (int_of_num 2))) (Lit (IntLit (int_of_num 1))))
                    (Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_encode_header"))),
                                  Ident («namespace».Short (implode (lit "v4")))],
                              Ident («namespace».Short (implode (lit "data_to_word_word64_tag")))],
                          Ident («namespace».Short (implode (lit "v2")))])
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Con none
                            [Ident («namespace».Short (implode (lit "data_to_word_giveup"))),
                              Ident («namespace».Short (implode (lit "v6")))]),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                          Con none
                            [If
                                (App (Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
                                (App Opapp
                                  [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "data_to_word_loadword64"))),
                                                    Ident («namespace».Short (implode (lit "v4")))],
                                                Lit (IntLit (int_of_num 3))],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                Ident («namespace».Short (implode (lit "v3")))]],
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
                                                                          («namespace».Short (implode (lit "v4")))]]],
                                                            Ident («namespace».Short (implode (lit "v10")))],
                                                        Lit (IntLit (int_of_num 3))],
                                                    Ident («namespace».Short (implode (lit "v7")))]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "data_to_word_writeword64"))),
                                                                Ident («namespace».Short (implode (lit "v4")))],
                                                            Ident («namespace».Short (implode (lit "v1")))],
                                                        Ident («namespace».Short (implode (lit "v5")))],
                                                    Lit (IntLit (int_of_num 3))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                                (App Opapp
                                  [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Assign")))))
                                          [Lit (IntLit (int_of_num 15)),
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                                    Ident («namespace».Short (implode (lit "v4")))],
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                    Ident («namespace».Short (implode (lit "v3")))]]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Assign")))))
                                              [Lit (IntLit (int_of_num 11)),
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
                                                              [Lit (IntLit (int_of_num 15))],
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
                                                                                (implode (lit "v4")))]]],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]]]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Assign")))))
                                                  [Lit (IntLit (int_of_num 13)),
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
                                                                  [Lit (IntLit (int_of_num 15))],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "from_wordProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Const_2")))))
                                                                      [App (Arith ast.Mul IntT)
                                                                          [Lit (IntLit (int_of_num 2)),
                                                                            App Opapp
                                                                              [Ident
                                                                                  («namespace».Long
                                                                                    (implode (lit "from_labProg"))
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit "asm_arch_bytes")))),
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
                                                                                        (implode (lit "v4")))]]]],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]]]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "data_to_word_wordshift64_on_32"))),
                                                            Ident («namespace».Short (implode (lit "v10")))],
                                                        Ident («namespace».Short (implode (lit "v7")))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit
                                                                                    "data_to_word_writeword64_on_32"))),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v4")))],
                                                                        Ident («namespace».Short (implode (lit "v1")))],
                                                                    Ident («namespace».Short (implode (lit "v5")))],
                                                                Lit (IntLit (int_of_num 33))],
                                                            Lit (IntLit (int_of_num 31))],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]),
                              Ident («namespace».Short (implode (lit "v6")))])])))))))))

/- HOL4: from_dataProg_env_120 =
  write «data_to_word_assign_wordshiftw64» data_to_word_assign_wordshiftw64_v from_dataProg_env_119 -/
def from_dataProg_env_120 : sem_env v :=
  write (implode (lit "data_to_word_assign_wordshiftw64")) data_to_word_assign_wordshiftw64_v from_dataProg_env_119

/- HOL4: data_to_word_assign_wordshiftvarw8_v =
  Closure (merge_env from_dataProg_env_120 (merge_env from_wordProg_env_403 init_env)) «v6»
    (Fun «v1»
       (Fun «v5»
          (Fun «v3»
             (Fun «v2»
                (Fun «v4»
                   (Fun «v7»
                      (Fun «v8»
                         (Con NONE
                            [App Opapp
                               [Var (Short «data_to_word_list_seq»);
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                     [Lit (IntLit 1);
                                      Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                        [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                         Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                           [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)]];
                                         Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)]]];
                                   Con (SOME (Short «::»))
                                     [If (App Equality [Var (Short «v6»); Con (SOME (Long «Ast» (Short «Ror»))) []])
                                        (Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                           [Lit (IntLit 1);
                                            Con (SOME (Long «from_wordProg» (Short «Op»)))
                                              [Con (SOME (Short «And»)) [];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                       [Lit (IntLit 7)]; Con (SOME (Short «[]»)) []]]]])
                                        (Con (SOME (Long «from_wordProg» (Short «If»)))
                                           [Con (SOME (Short «Lower»)) []; Lit (IntLit 1);
                                            Con (SOME (Short «Imm_1»)) [Lit (IntLit 8)];
                                            Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                            Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                              [Lit (IntLit 1);
                                               Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 8)]]]);
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                           [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                                            App Opapp
                                              [App Opapp
                                                 [App Opapp
                                                    [App Opapp
                                                       [Var (Short «data_to_word_shiftw8»);
                                                        App Opapp
                                                          [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                           App Opapp
                                                             [Var
                                                                (Long «from_labProg»
                                                                   (Short
                                                                      «data_to_word_recordtypeconfigseldefarch_width»));
                                                              Var (Short «v1»)]]]; Var (Short «v6»)];
                                                  Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                    [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)]]];
                                               Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)]]];
                                         Con (SOME (Short «[]»)) []]]]]; Var (Short «v3»)])))))))) -/
def data_to_word_assign_wordshiftvarw8_v : v :=
  Closure (merge_env from_dataProg_env_120 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v5"))
        (Fun (implode (lit "v3"))
          (Fun (implode (lit "v2"))
            (Fun (implode (lit "v4"))
              (Fun (implode (lit "v7"))
                (Fun (implode (lit "v8"))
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
                                              Ident («namespace».Short (implode (lit "v8")))]],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Const_2")))))
                                        [Lit (IntLit (int_of_num 1))]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [If
                                    (App Equality
                                      [Ident («namespace».Short (implode (lit "v6"))),
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Ror")))))
                                          []])
                                    (Con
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
                                                  [Lit (IntLit (int_of_num 1))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Const_2")))))
                                                      [Lit (IntLit (int_of_num 7))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                                    (Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "If")))))
                                      [Con (some («namespace».Short (implode (lit "Lower")))) [],
                                        Lit (IntLit (int_of_num 1)),
                                        Con (some («namespace».Short (implode (lit "Imm_1"))))
                                          [Lit (IntLit (int_of_num 8))],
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
                                                  («namespace».Short (implode (lit "Const_2")))))
                                              [Lit (IntLit (int_of_num 8))]]]),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Assign")))))
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                              Ident («namespace».Short (implode (lit "v2")))],
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short (implode (lit "data_to_word_shiftw8"))),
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
                                                      Ident («namespace».Short (implode (lit "v6")))],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Var_1")))))
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "data_to_word_adjust_var"))),
                                                          Ident («namespace».Short (implode (lit "v7")))]]],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Var_1")))))
                                                [Lit (IntLit (int_of_num 1))]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                      Ident («namespace».Short (implode (lit "v3")))]))))))))

/- HOL4: from_dataProg_env_121 =
  write «data_to_word_assign_wordshiftvarw8» data_to_word_assign_wordshiftvarw8_v from_dataProg_env_120 -/
def from_dataProg_env_121 : sem_env v :=
  write (implode (lit "data_to_word_assign_wordshiftvarw8")) data_to_word_assign_wordshiftvarw8_v from_dataProg_env_120

/- HOL4: data_to_word_assign_wordshiftvarw64_v =
  Closure (merge_env from_dataProg_env_121 (merge_env from_wordProg_env_403 init_env)) «v7»
    (Fun «v2»
       (Fun «v6»
          (Fun «v4»
             (Fun «v3»
                (Fun «v5»
                   (Fun «v8»
                      (Fun «v9»
                         (Con NONE
                            [Mat
                               (App Opapp
                                  [App Opapp
                                     [App Opapp [Var (Short «data_to_word_encode_header»); Var (Short «v2»)];
                                      Var (Short «data_to_word_word64_tag»)];
                                   If
                                     (App (Test (Compare Lt) IntT)
                                        [App Opapp
                                           [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                            App Opapp
                                              [Var
                                                 (Long «from_labProg»
                                                    (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                               Var (Short «v2»)]]; Lit (IntLit 64)]) (Lit (IntLit 2)) (Lit (IntLit 1))])
                               [(Pcon (SOME (Short «None»)) [],Var (Short «data_to_word_giveup»));
                                (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                                 If
                                   (App (Test (Compare Lt) IntT)
                                      [App Opapp
                                         [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                          App Opapp
                                            [Var
                                               (Long «from_labProg»
                                                  (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                             Var (Short «v2»)]]; Lit (IntLit 64)])
                                   (App Opapp
                                      [Var (Short «data_to_word_list_seq»);
                                       Con (SOME (Short «::»))
                                         [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                            [Lit (IntLit 15);
                                             App Opapp
                                               [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v2»)];
                                                App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)]]];
                                          Con (SOME (Short «::»))
                                            [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                               [Lit (IntLit 11);
                                                Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                                  [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                     [Con (SOME (Short «Add»)) [];
                                                      Con (SOME (Short «::»))
                                                        [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                           [Lit (IntLit 15)];
                                                         Con (SOME (Short «::»))
                                                           [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                              [App Opapp
                                                                 [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                                  App Opapp
                                                                    [Var
                                                                       (Long «from_labProg»
                                                                          (Short
                                                                             «data_to_word_recordtypeconfigseldefarch_width»));
                                                                     Var (Short «v2»)]]]; Con (SOME (Short «[]»)) []]]]]];
                                             Con (SOME (Short «::»))
                                               [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                  [Lit (IntLit 13);
                                                   Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                                     [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                        [Con (SOME (Short «Add»)) [];
                                                         Con (SOME (Short «::»))
                                                           [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                              [Lit (IntLit 15)];
                                                            Con (SOME (Short «::»))
                                                              [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                 [App (Arith Mul IntT)
                                                                    [Lit (IntLit 2);
                                                                     App Opapp
                                                                       [Var
                                                                          (Long «from_labProg» (Short «asm_arch_bytes»));
                                                                        App Opapp
                                                                          [Var
                                                                             (Long «from_labProg»
                                                                                (Short
                                                                                   «data_to_word_recordtypeconfigseldefarch_width»));
                                                                           Var (Short «v2»)]]]];
                                                               Con (SOME (Short «[]»)) []]]]]];
                                                Con (SOME (Short «::»))
                                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                     [Lit (IntLit 17);
                                                      App Opapp
                                                        [App Opapp
                                                           [Var (Short «data_to_word_real_addr»); Var (Short «v2»)];
                                                         App Opapp
                                                           [Var (Short «data_to_word_adjust_var»); Var (Short «v9»)]]];
                                                   Con (SOME (Short «::»))
                                                     [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                        [Lit (IntLit 21);
                                                         Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                                           [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                              [Con (SOME (Short «Add»)) [];
                                                               Con (SOME (Short «::»))
                                                                 [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                    [Lit (IntLit 17)];
                                                                  Con (SOME (Short «::»))
                                                                    [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                       [App Opapp
                                                                          [Var
                                                                             (Long «from_labProg»
                                                                                (Short «asm_arch_bytes»));
                                                                           App Opapp
                                                                             [Var
                                                                                (Long «from_labProg»
                                                                                   (Short
                                                                                      «data_to_word_recordtypeconfigseldefarch_width»));
                                                                              Var (Short «v2»)]]];
                                                                     Con (SOME (Short «[]»)) []]]]]];
                                                      Con (SOME (Short «::»))
                                                        [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                           [Lit (IntLit 23);
                                                            Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                                              [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                                 [Con (SOME (Short «Add»)) [];
                                                                  Con (SOME (Short «::»))
                                                                    [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                       [Lit (IntLit 17)];
                                                                     Con (SOME (Short «::»))
                                                                       [Con
                                                                          (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                          [App (Arith Mul IntT)
                                                                             [Lit (IntLit 2);
                                                                              App Opapp
                                                                                [Var
                                                                                   (Long «from_labProg»
                                                                                      (Short «asm_arch_bytes»));
                                                                                 App Opapp
                                                                                   [Var
                                                                                      (Long «from_labProg»
                                                                                         (Short
                                                                                            «data_to_word_recordtypeconfigseldefarch_width»));
                                                                                    Var (Short «v2»)]]]];
                                                                        Con (SOME (Short «[]»)) []]]]]];
                                                         Con (SOME (Short «::»))
                                                           [App Opapp
                                                              [Var (Short «data_to_word_wordshiftvar64_on_32»);
                                                               Var (Short «v7»)];
                                                            Con (SOME (Short «::»))
                                                              [App Opapp
                                                                 [App Opapp
                                                                    [App Opapp
                                                                       [App Opapp
                                                                          [App Opapp
                                                                             [Var
                                                                                (Short «data_to_word_writeword64_on_32»);
                                                                              Var (Short «v2»)]; Var (Short «v1»)];
                                                                        Var (Short «v3»)]; Lit (IntLit 33)];
                                                                  Lit (IntLit 31)]; Con (SOME (Short «[]»)) []]]]]]]]]])
                                   (App Opapp
                                      [Var (Short «data_to_word_list_seq»);
                                       Con (SOME (Short «::»))
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp [Var (Short «data_to_word_loadword64»); Var (Short «v2»)];
                                                Lit (IntLit 3)];
                                             App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)]];
                                          Con (SOME (Short «::»))
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp [Var (Short «data_to_word_loadword64»); Var (Short «v2»)];
                                                   Lit (IntLit 5)];
                                                App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v9»)]];
                                             Con (SOME (Short «::»))
                                               [App Opapp [Var (Short «data_to_word_wordshiftvar64»); Var (Short «v7»)];
                                                Con (SOME (Short «::»))
                                                  [App Opapp
                                                     [App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [Var (Short «data_to_word_writeword64»); Var (Short «v2»)];
                                                            Var (Short «v1»)]; Var (Short «v3»)]; Lit (IntLit 3)];
                                                   Con (SOME (Short «[]»)) []]]]]]))]; Var (Short «v4»)])))))))) -/
def data_to_word_assign_wordshiftvarw64_v : v :=
  Closure (merge_env from_dataProg_env_121 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v6"))
        (Fun (implode (lit "v4"))
          (Fun (implode (lit "v3"))
            (Fun (implode (lit "v5"))
              (Fun (implode (lit "v8"))
                (Fun (implode (lit "v9"))
                  (Con none
                    [Mat
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "data_to_word_encode_header"))),
                                    Ident («namespace».Short (implode (lit "v2")))],
                                Ident («namespace».Short (implode (lit "data_to_word_word64_tag")))],
                            If
                              (App (Test (Compare Lt) IntT)
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "asm_arch_width_bits")))),
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short
                                                (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                          Ident («namespace».Short (implode (lit "v2")))]],
                                  Lit (IntLit (int_of_num 64))])
                              (Lit (IntLit (int_of_num 2))) (Lit (IntLit (int_of_num 1)))])
                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                            Ident («namespace».Short (implode (lit "data_to_word_giveup")))),
                          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                            If
                              (App (Test (Compare Lt) IntT)
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "asm_arch_width_bits")))),
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short
                                                (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                          Ident («namespace».Short (implode (lit "v2")))]],
                                  Lit (IntLit (int_of_num 64))])
                              (App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Assign")))))
                                        [Lit (IntLit (int_of_num 15)),
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                                  Ident («namespace».Short (implode (lit "v2")))],
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                  Ident («namespace».Short (implode (lit "v8")))]]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Assign")))))
                                            [Lit (IntLit (int_of_num 11)),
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
                                                            [Lit (IntLit (int_of_num 15))],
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
                                                                            («namespace».Long
                                                                              (implode (lit "from_labProg"))
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit
                                                                                    "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v2")))]]],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]]]]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Assign")))))
                                                [Lit (IntLit (int_of_num 13)),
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
                                                                [Lit (IntLit (int_of_num 15))],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                                        («namespace».Short (implode (lit "Const_2")))))
                                                                    [App (Arith ast.Mul IntT)
                                                                        [Lit (IntLit (int_of_num 2)),
                                                                          App Opapp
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
                                                                                      (implode (lit "v2")))]]]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Assign")))))
                                                    [Lit (IntLit (int_of_num 17)),
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "data_to_word_real_addr"))),
                                                              Ident («namespace».Short (implode (lit "v2")))],
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "data_to_word_adjust_var"))),
                                                              Ident («namespace».Short (implode (lit "v9")))]]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Assign")))))
                                                        [Lit (IntLit (int_of_num 21)),
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_wordProg"))
                                                                («namespace».Short (implode (lit "Load_1")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                                    («namespace».Short (implode (lit "Op")))))
                                                                [Con (some («namespace».Short (implode (lit "Add"))))
                                                                    [],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "from_wordProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Var_1")))))
                                                                        [Lit (IntLit (int_of_num 17))],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "from_wordProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Const_2")))))
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Long
                                                                                      (implode (lit "from_labProg"))
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit "asm_arch_bytes")))),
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
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]]]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_wordProg"))
                                                                («namespace».Short (implode (lit "Assign")))))
                                                            [Lit (IntLit (int_of_num 23)),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                                    («namespace».Short (implode (lit "Load_1")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                                        («namespace».Short (implode (lit "Op")))))
                                                                    [Con
                                                                        (some («namespace».Short (implode (lit "Add"))))
                                                                        [],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "from_wordProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Var_1")))))
                                                                            [Lit (IntLit (int_of_num 17))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "from_wordProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Const_2")))))
                                                                                [App (Arith ast.Mul IntT)
                                                                                    [Lit (IntLit (int_of_num 2)),
                                                                                      App Opapp
                                                                                        [Ident
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "from_labProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "asm_arch_bytes")))),
                                                                                          App Opapp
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
                                                                                                    (lit "v2")))]]]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
                                                                                []]]]]],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode
                                                                        (lit "data_to_word_wordshiftvar64_on_32"))),
                                                                  Ident («namespace».Short (implode (lit "v7")))],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "data_to_word_writeword64_on_32"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v2")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v1")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v3")))],
                                                                          Lit (IntLit (int_of_num 33))],
                                                                      Lit (IntLit (int_of_num 31))],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]]]]]]])
                              (App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_loadword64"))),
                                                  Ident («namespace».Short (implode (lit "v2")))],
                                              Lit (IntLit (int_of_num 3))],
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                              Ident («namespace».Short (implode (lit "v8")))]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "data_to_word_loadword64"))),
                                                      Ident («namespace».Short (implode (lit "v2")))],
                                                  Lit (IntLit (int_of_num 5))],
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                  Ident («namespace».Short (implode (lit "v9")))]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "data_to_word_wordshiftvar64"))),
                                                  Ident («namespace».Short (implode (lit "v7")))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "data_to_word_writeword64"))),
                                                                  Ident («namespace».Short (implode (lit "v2")))],
                                                              Ident («namespace».Short (implode (lit "v1")))],
                                                          Ident («namespace».Short (implode (lit "v3")))],
                                                      Lit (IntLit (int_of_num 3))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]]))],
                      Ident («namespace».Short (implode (lit "v4")))]))))))))

/- HOL4: from_dataProg_env_122 =
  write «data_to_word_assign_wordshiftvarw64» data_to_word_assign_wordshiftvarw64_v from_dataProg_env_121 -/
def from_dataProg_env_122 : sem_env v :=
  write (implode (lit "data_to_word_assign_wordshiftvarw64")) data_to_word_assign_wordshiftvarw64_v
    from_dataProg_env_121

/- HOL4: data_to_word_assign_wordfromword_v =
  Closure (merge_env from_dataProg_env_122 (merge_env from_wordProg_env_403 init_env)) «v3»
    (Fun «v4»
       (Fun «v8»
          (Fun «v6»
             (Fun «v5»
                (Fun «v7»
                   (Fun «v9»
                      (If (Var (Short «v3»))
                         (Con NONE
                            [App Opapp
                               [Var (Short «data_to_word_list_seq»);
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                     [Lit (IntLit 1);
                                      App Opapp
                                        [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v4»)];
                                         App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v9»)]]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                        [Lit (IntLit 1);
                                         Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                           [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                              [Con (SOME (Short «Add»)) [];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                       [If
                                                          (App Equality
                                                             [App Opapp
                                                                [Var
                                                                   (Long «from_labProg»
                                                                      (Short
                                                                         «data_to_word_recordtypeconfigseldefarch_width»));
                                                                 Var (Short «v4»)];
                                                              Con (SOME (Long «from_labProg» (Short «Arch32»))) []])
                                                          (App (Arith Mul IntT)
                                                             [Lit (IntLit 2);
                                                              App Opapp
                                                                [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                                 Con (SOME (Long «from_labProg» (Short «Arch32»))) []]])
                                                          (App Opapp
                                                             [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                              App Opapp
                                                                [Var
                                                                   (Long «from_labProg»
                                                                      (Short
                                                                         «data_to_word_recordtypeconfigseldefarch_width»));
                                                                 Var (Short «v4»)]])]; Con (SOME (Short «[]»)) []]]]]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                           [Lit (IntLit 1);
                                            Con (SOME (Long «from_wordProg» (Short «Op»)))
                                              [Con (SOME (Short «And»)) [];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                       [Lit (IntLit 255)]; Con (SOME (Short «[]»)) []]]]];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                              [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v5»)];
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
                                                                 Var (Short «v4»)]]];
                                                        Con (SOME (Long «Ast» (Short «Lsl»))) []]; Lit (IntLit 1)];
                                                  Lit (IntLit 1)]]; Con (SOME (Short «[]»)) []]]]]]; Var (Short «v6»)])
                         (Let (SOME «v2»)
                            (If
                               (App (Test (Compare Lt) IntT)
                                  [App Opapp
                                     [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                      App Opapp
                                        [Var
                                           (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                         Var (Short «v4»)]]; Lit (IntLit 64)]) (Lit (IntLit 2)) (Lit (IntLit 1)))
                            (Mat
                               (App Opapp
                                  [App Opapp
                                     [App Opapp [Var (Short «data_to_word_encode_header»); Var (Short «v4»)];
                                      Var (Short «data_to_word_word64_tag»)]; Var (Short «v2»)])
                               [(Pcon (SOME (Short «None»)) [],
                                 Con NONE [Var (Short «data_to_word_giveup»); Var (Short «v6»)]);
                                (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                                 If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)])
                                   (Con NONE
                                      [App Opapp
                                         [Var (Short «data_to_word_list_seq»);
                                          Con (SOME (Short «::»))
                                            [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                               [Lit (IntLit 3);
                                                Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                                  [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                                   Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                     [App Opapp
                                                        [Var (Short «data_to_word_adjust_var»); Var (Short «v9»)]];
                                                   Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)]]];
                                             Con (SOME (Short «::»))
                                               [App Opapp
                                                  [App Opapp
                                                     [App Opapp
                                                        [App Opapp
                                                           [Var (Short «data_to_word_writeword64»); Var (Short «v4»)];
                                                         Var (Short «v1»)]; Var (Short «v5»)]; Lit (IntLit 3)];
                                                Con (SOME (Short «[]»)) []]]]; Var (Short «v6»)])
                                   (Con NONE
                                      [App Opapp
                                         [Var (Short «data_to_word_list_seq»);
                                          Con (SOME (Short «::»))
                                            [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                               [Lit (IntLit 5);
                                                Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                                  [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                                   Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                     [App Opapp
                                                        [Var (Short «data_to_word_adjust_var»); Var (Short «v9»)]];
                                                   Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)]]];
                                             Con (SOME (Short «::»))
                                               [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                  [Lit (IntLit 3);
                                                   Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                                Con (SOME (Short «::»))
                                                  [App Opapp
                                                     [App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [App Opapp
                                                                 [Var (Short «data_to_word_writeword64_on_32»);
                                                                  Var (Short «v4»)]; Var (Short «v1»)];
                                                            Var (Short «v5»)]; Lit (IntLit 5)]; Lit (IntLit 3)];
                                                   Con (SOME (Short «[]»)) []]]]]; Var (Short «v6»)]))]))))))))) -/
def data_to_word_assign_wordfromword_v : v :=
  Closure (merge_env from_dataProg_env_122 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v8"))
        (Fun (implode (lit "v6"))
          (Fun (implode (lit "v5"))
            (Fun (implode (lit "v7"))
              (Fun (implode (lit "v9"))
                (If (Ident («namespace».Short (implode (lit "v3"))))
                  (Con none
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
                                          Ident («namespace».Short (implode (lit "v4")))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                          Ident («namespace».Short (implode (lit "v9")))]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Assign")))))
                                    [Lit (IntLit (int_of_num 1)),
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
                                                    [Lit (IntLit (int_of_num 1))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Const_2")))))
                                                        [If
                                                            (App Equality
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "from_labProg"))
                                                                        («namespace».Short
                                                                          (implode
                                                                            (lit
                                                                              "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                    Ident («namespace».Short (implode (lit "v4")))],
                                                                Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "from_labProg"))
                                                                      («namespace».Short (implode (lit "Arch32")))))
                                                                  []])
                                                            (App (Arith ast.Mul IntT)
                                                              [Lit (IntLit (int_of_num 2)),
                                                                App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "from_labProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "asm_arch_bytes")))),
                                                                    Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "from_labProg"))
                                                                          («namespace».Short (implode (lit "Arch32")))))
                                                                      []]])
                                                            (App Opapp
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
                                                                    Ident («namespace».Short (implode (lit "v4")))]])],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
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
                                                            («namespace».Short (implode (lit "Const_2")))))
                                                        [Lit (IntLit (int_of_num 255))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Assign")))))
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                  Ident («namespace».Short (implode (lit "v5")))],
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
                                                                      Ident («namespace».Short (implode (lit "v4")))]]],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Lsl")))))
                                                            []],
                                                      Lit (IntLit (int_of_num 1))],
                                                  Lit (IntLit (int_of_num 1))]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                      Ident («namespace».Short (implode (lit "v6")))])
                  (Let (some (implode (lit "v2")))
                    (If
                      (App (Test (Compare Lt) IntT)
                        [App Opapp
                            [Ident
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "asm_arch_width_bits")))),
                              App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "from_labProg"))
                                      («namespace».Short
                                        (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                  Ident («namespace».Short (implode (lit "v4")))]],
                          Lit (IntLit (int_of_num 64))])
                      (Lit (IntLit (int_of_num 2))) (Lit (IntLit (int_of_num 1))))
                    (Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_encode_header"))),
                                  Ident («namespace».Short (implode (lit "v4")))],
                              Ident («namespace».Short (implode (lit "data_to_word_word64_tag")))],
                          Ident («namespace».Short (implode (lit "v2")))])
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Con none
                            [Ident («namespace».Short (implode (lit "data_to_word_giveup"))),
                              Ident («namespace».Short (implode (lit "v6")))]),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                          If
                            (App (Test ast.Equal IntT)
                              [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
                            (Con none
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
                                                          («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                        Ident («namespace».Short (implode (lit "v9")))]],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Const_2")))))
                                                  [Lit (IntLit (int_of_num 1))]]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "data_to_word_writeword64"))),
                                                            Ident («namespace».Short (implode (lit "v4")))],
                                                        Ident («namespace».Short (implode (lit "v1")))],
                                                    Ident («namespace».Short (implode (lit "v5")))],
                                                Lit (IntLit (int_of_num 3))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                Ident («namespace».Short (implode (lit "v6")))])
                            (Con none
                              [App Opapp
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
                                                          («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                        Ident («namespace».Short (implode (lit "v9")))]],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Const_2")))))
                                                  [Lit (IntLit (int_of_num 1))]]],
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
                                                  [Lit (IntLit (int_of_num 0))]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode
                                                                          (lit "data_to_word_writeword64_on_32"))),
                                                                    Ident («namespace».Short (implode (lit "v4")))],
                                                                Ident («namespace».Short (implode (lit "v1")))],
                                                            Ident («namespace».Short (implode (lit "v5")))],
                                                        Lit (IntLit (int_of_num 5))],
                                                    Lit (IntLit (int_of_num 3))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Ident («namespace».Short (implode (lit "v6")))]))])))))))))

/- HOL4: from_dataProg_env_123 =
  write «data_to_word_assign_wordfromword» data_to_word_assign_wordfromword_v from_dataProg_env_122 -/
def from_dataProg_env_123 : sem_env v :=
  write (implode (lit "data_to_word_assign_wordfromword")) data_to_word_assign_wordfromword_v from_dataProg_env_122

/- HOL4: data_to_word_assign_wordfromint_v =
  Closure (merge_env from_dataProg_env_123 (merge_env from_wordProg_env_403 init_env)) «v3»
    (Fun «v7»
       (Fun «v5»
          (Fun «v4»
             (Fun «v6»
                (Fun «v8»
                   (Let (SOME «v2»)
                      (If
                         (App (Test (Compare Lt) IntT)
                            [App Opapp
                               [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                App Opapp
                                  [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                   Var (Short «v3»)]]; Lit (IntLit 64)]) (Lit (IntLit 2)) (Lit (IntLit 1)))
                      (Mat
                         (App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «data_to_word_encode_header»); Var (Short «v3»)];
                                Var (Short «data_to_word_word64_tag»)]; Var (Short «v2»)])
                         [(Pcon (SOME (Short «None»)) [],Con NONE [Var (Short «data_to_word_giveup»); Var (Short «v5»)]);
                          (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                           Con NONE
                             [If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)])
                                (Con (SOME (Long «from_wordProg» (Short «Seq_2»)))
                                   [Con (SOME (Long «from_wordProg» (Short «If»)))
                                      [Con (SOME (Short «Test»)) [];
                                       App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)];
                                       Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)];
                                       Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                         [Lit (IntLit 3);
                                          Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                            [Con (SOME (Long «Ast» (Short «Asr»))) [];
                                             Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                               [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)]];
                                             Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)]]];
                                       Con (SOME (Long «from_wordProg» (Short «Seq_2»)))
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp [Var (Short «data_to_word_loadbignum»); Var (Short «v3»)];
                                                   Lit (IntLit 1)]; Lit (IntLit 3)];
                                             App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)]];
                                          Con (SOME (Long «from_wordProg» (Short «If»)))
                                            [Con (SOME (Short «Test»)) []; Lit (IntLit 1);
                                             Con (SOME (Short «Imm_1»)) [Lit (IntLit 16)];
                                             Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                             Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                               [Lit (IntLit 3);
                                                Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                  [Con (SOME (Short «Sub»)) [];
                                                   Con (SOME (Short «::»))
                                                     [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                        [Lit (IntLit 0)];
                                                      Con (SOME (Short «::»))
                                                        [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                           [Lit (IntLit 3)]; Con (SOME (Short «[]»)) []]]]]]]];
                                    App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «data_to_word_writeword64»); Var (Short «v3»)];
                                             Var (Short «v1»)]; Var (Short «v4»)]; Lit (IntLit 3)]])
                                (Con (SOME (Long «from_wordProg» (Short «If»)))
                                   [Con (SOME (Short «Test»)) [];
                                    App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)];
                                    Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)];
                                    App Opapp
                                      [Var (Short «data_to_word_list_seq»);
                                       Con (SOME (Short «::»))
                                         [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                            [Lit (IntLit 3);
                                             Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                               [Con (SOME (Long «Ast» (Short «Asr»))) [];
                                                Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                  [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)]];
                                                Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)]]];
                                          Con (SOME (Short «::»))
                                            [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                               [Lit (IntLit 5);
                                                Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                                  [Con (SOME (Long «Ast» (Short «Asr»))) [];
                                                   Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                     [App Opapp
                                                        [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)]];
                                                   Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 31)]]];
                                             Con (SOME (Short «::»))
                                               [App Opapp
                                                  [App Opapp
                                                     [App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [Var (Short «data_to_word_writeword64_on_32»);
                                                               Var (Short «v3»)]; Var (Short «v1»)]; Var (Short «v4»)];
                                                      Lit (IntLit 3)]; Lit (IntLit 5)]; Con (SOME (Short «[]»)) []]]]];
                                    App Opapp
                                      [Var (Short «data_to_word_list_seq»);
                                       Con (SOME (Short «::»))
                                         [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                            [Lit (IntLit 1);
                                             App Opapp
                                               [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v3»)];
                                                App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)]]];
                                          Con (SOME (Short «::»))
                                            [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                               [Lit (IntLit 3);
                                                Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                                  [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)]]];
                                             Con (SOME (Short «::»))
                                               [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                  [Lit (IntLit 5);
                                                   Con (SOME (Long «from_wordProg» (Short «Load_1»)))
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
                                                                        Var (Short «v3»)]]]; Con (SOME (Short «[]»)) []]]]]];
                                                Con (SOME (Short «::»))
                                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                     [Lit (IntLit 7);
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
                                                                        Var (Short «v3»)]]];
                                                               Con (SOME (Long «Ast» (Short «Lsr»))) []];
                                                            Lit (IntLit 3)];
                                                         Let (SOME «k»)
                                                           (App (Arith Sub IntT)
                                                              [App Opapp
                                                                 [Var
                                                                    (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                                  App Opapp
                                                                    [Var
                                                                       (Long «from_labProg»
                                                                          (Short
                                                                             «data_to_word_recordtypeconfigseldefarch_width»));
                                                                     Var (Short «v3»)]];
                                                               App Opapp
                                                                 [Var
                                                                    (Long «from_labProg»
                                                                       (Short
                                                                          «data_to_word_recordtypeconfigseldeflen_size»));
                                                                  Var (Short «v3»)]])
                                                           (If
                                                              (App (Test (Compare Lt) IntT)
                                                                 [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                              (Var (Short «k»)))]];
                                                   Con (SOME (Short «::»))
                                                     [Con (SOME (Long «from_wordProg» (Short «If»)))
                                                        [Con (SOME (Short «Equal_1»)) []; Lit (IntLit 7);
                                                         Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)];
                                                         Con (SOME (Long «from_wordProg» (Short «If»)))
                                                           [Con (SOME (Short «Test»)) []; Lit (IntLit 3);
                                                            Con (SOME (Short «Imm_1»)) [Lit (IntLit 16)];
                                                            Con (SOME (Long «from_wordProg» (Short «Seq_2»)))
                                                              [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                                 [Lit (IntLit 9);
                                                                  Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                    [Lit (IntLit 0)]];
                                                               App Opapp
                                                                 [App Opapp
                                                                    [App Opapp
                                                                       [App Opapp
                                                                          [App Opapp
                                                                             [Var
                                                                                (Short «data_to_word_writeword64_on_32»);
                                                                              Var (Short «v3»)]; Var (Short «v1»)];
                                                                        Var (Short «v4»)]; Lit (IntLit 5)];
                                                                  Lit (IntLit 9)]];
                                                            Con (SOME (Long «from_wordProg» (Short «Seq_2»)))
                                                              [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                                 [Lit (IntLit 9);
                                                                  Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                    [Lit (IntLit (-1))]];
                                                               Con (SOME (Long «from_wordProg» (Short «Seq_2»)))
                                                                 [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                                    [Lit (IntLit 5);
                                                                     Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                                       [Con (SOME (Short «Sub»)) [];
                                                                        Con (SOME (Short «::»))
                                                                          [Con
                                                                             (SOME
                                                                                (Long «from_wordProg» (Short «Const_2»)))
                                                                             [Lit (IntLit 0)];
                                                                           Con (SOME (Short «::»))
                                                                             [Con
                                                                                (SOME
                                                                                   (Long «from_wordProg» (Short «Var_1»)))
                                                                                [Lit (IntLit 5)];
                                                                              Con (SOME (Short «[]»)) []]]]];
                                                                  App Opapp
                                                                    [App Opapp
                                                                       [App Opapp
                                                                          [App Opapp
                                                                             [App Opapp
                                                                                [Var
                                                                                   (Short
                                                                                      «data_to_word_writeword64_on_32»);
                                                                                 Var (Short «v3»)]; Var (Short «v1»)];
                                                                           Var (Short «v4»)]; Lit (IntLit 5)];
                                                                     Lit (IntLit 9)]]]];
                                                         Con (SOME (Long «from_wordProg» (Short «If»)))
                                                           [Con (SOME (Short «Test»)) []; Lit (IntLit 3);
                                                            Con (SOME (Short «Imm_1»)) [Lit (IntLit 16)];
                                                            Con (SOME (Long «from_wordProg» (Short «Seq_2»)))
                                                              [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                                 [Lit (IntLit 9);
                                                                  Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                                                    [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                                       [Con (SOME (Short «Add»)) [];
                                                                        Con (SOME (Short «::»))
                                                                          [Con
                                                                             (SOME
                                                                                (Long «from_wordProg» (Short «Var_1»)))
                                                                             [Lit (IntLit 1)];
                                                                           Con (SOME (Short «::»))
                                                                             [Con
                                                                                (SOME
                                                                                   (Long «from_wordProg»
                                                                                      (Short «Const_2»)))
                                                                                [App (Arith Mul IntT)
                                                                                   [Lit (IntLit 2);
                                                                                    App Opapp
                                                                                      [Var
                                                                                         (Long «from_labProg»
                                                                                            (Short «asm_arch_bytes»));
                                                                                       App Opapp
                                                                                         [Var
                                                                                            (Long «from_labProg»
                                                                                               (Short
                                                                                                  «data_to_word_recordtypeconfigseldefarch_width»));
                                                                                          Var (Short «v3»)]]]];
                                                                              Con (SOME (Short «[]»)) []]]]]];
                                                               App Opapp
                                                                 [App Opapp
                                                                    [App Opapp
                                                                       [App Opapp
                                                                          [App Opapp
                                                                             [Var
                                                                                (Short «data_to_word_writeword64_on_32»);
                                                                              Var (Short «v3»)]; Var (Short «v1»)];
                                                                        Var (Short «v4»)]; Lit (IntLit 5)];
                                                                  Lit (IntLit 9)]];
                                                            App Opapp
                                                              [Var (Short «data_to_word_list_seq»);
                                                               Con (SOME (Short «::»))
                                                                 [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                                    [Lit (IntLit 11);
                                                                     Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                       [Lit (IntLit 0)]];
                                                                  Con (SOME (Short «::»))
                                                                    [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                                       [Lit (IntLit 13);
                                                                        Con
                                                                          (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                          [Lit (IntLit 1)]];
                                                                     Con (SOME (Short «::»))
                                                                       [Con
                                                                          (SOME (Long «from_wordProg» (Short «Assign»)))
                                                                          [Lit (IntLit 9);
                                                                           Con
                                                                             (SOME
                                                                                (Long «from_wordProg» (Short «Load_1»)))
                                                                             [Con
                                                                                (SOME
                                                                                   (Long «from_wordProg» (Short «Op»)))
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
                                                                                         [App (Arith Mul IntT)
                                                                                            [Lit (IntLit 2);
                                                                                             App Opapp
                                                                                               [Var
                                                                                                  (Long «from_labProg»
                                                                                                     (Short
                                                                                                        «asm_arch_bytes»));
                                                                                                App Opapp
                                                                                                  [Var
                                                                                                     (Long
                                                                                                        «from_labProg»
                                                                                                        (Short
                                                                                                           «data_to_word_recordtypeconfigseldefarch_width»));
                                                                                                   Var (Short «v3»)]]]];
                                                                                       Con (SOME (Short «[]»)) []]]]]];
                                                                        Con (SOME (Short «::»))
                                                                          [Con
                                                                             (SOME
                                                                                (Long «from_wordProg» (Short «Assign»)))
                                                                             [Lit (IntLit 5);
                                                                              Con
                                                                                (SOME
                                                                                   (Long «from_wordProg» (Short «Op»)))
                                                                                [Con (SOME (Short «Xor»)) [];
                                                                                 Con (SOME (Short «::»))
                                                                                   [Con
                                                                                      (SOME
                                                                                         (Long «from_wordProg»
                                                                                            (Short «Const_2»)))
                                                                                      [Lit (IntLit (-1))];
                                                                                    Con (SOME (Short «::»))
                                                                                      [Con
                                                                                         (SOME
                                                                                            (Long «from_wordProg»
                                                                                               (Short «Var_1»)))
                                                                                         [Lit (IntLit 5)];
                                                                                       Con (SOME (Short «[]»)) []]]]];
                                                                           Con (SOME (Short «::»))
                                                                             [Con
                                                                                (SOME
                                                                                   (Long «from_wordProg»
                                                                                      (Short «Assign»)))
                                                                                [Lit (IntLit 9);
                                                                                 Con
                                                                                   (SOME
                                                                                      (Long «from_wordProg» (Short «Op»)))
                                                                                   [Con (SOME (Short «Xor»)) [];
                                                                                    Con (SOME (Short «::»))
                                                                                      [Con
                                                                                         (SOME
                                                                                            (Long «from_wordProg»
                                                                                               (Short «Const_2»)))
                                                                                         [Lit (IntLit (-1))];
                                                                                       Con (SOME (Short «::»))
                                                                                         [Con
                                                                                            (SOME
                                                                                               (Long «from_wordProg»
                                                                                                  (Short «Var_1»)))
                                                                                            [Lit (IntLit 9)];
                                                                                          Con (SOME (Short «[]»)) []]]]];
                                                                              Con (SOME (Short «::»))
                                                                                [Con
                                                                                   (SOME
                                                                                      (Long «from_wordProg»
                                                                                         (Short «Inst_1»)))
                                                                                   [Con (SOME (Short «Arith»))
                                                                                      [Con (SOME (Short «Addcarry»))
                                                                                         [Lit (IntLit 15);
                                                                                          Lit (IntLit 11);
                                                                                          Lit (IntLit 5);
                                                                                          Lit (IntLit 13)]]];
                                                                                 Con (SOME (Short «::»))
                                                                                   [Con
                                                                                      (SOME
                                                                                         (Long «from_wordProg»
                                                                                            (Short «Inst_1»)))
                                                                                      [Con (SOME (Short «Arith»))
                                                                                         [Con (SOME (Short «Addcarry»))
                                                                                            [Lit (IntLit 19);
                                                                                             Lit (IntLit 11);
                                                                                             Lit (IntLit 9);
                                                                                             Lit (IntLit 13)]]];
                                                                                    Con (SOME (Short «::»))
                                                                                      [App Opapp
                                                                                         [App Opapp
                                                                                            [App Opapp
                                                                                               [App Opapp
                                                                                                  [App Opapp
                                                                                                     [Var
                                                                                                        (Short
                                                                                                           «data_to_word_writeword64_on_32»);
                                                                                                      Var (Short «v3»)];
                                                                                                   Var (Short «v1»)];
                                                                                                Var (Short «v4»)];
                                                                                             Lit (IntLit 15)];
                                                                                          Lit (IntLit 19)];
                                                                                       Con (SOME (Short «[]»)) []]]]]]]]]]]];
                                                      Con (SOME (Short «[]»)) []]]]]]]]); Var (Short «v5»)])]))))))) -/
def data_to_word_assign_wordfromint_v : v :=
  Closure (merge_env from_dataProg_env_123 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v7"))
      (Fun (implode (lit "v5"))
        (Fun (implode (lit "v4"))
          (Fun (implode (lit "v6"))
            (Fun (implode (lit "v8"))
              (Let (some (implode (lit "v2")))
                (If
                  (App (Test (Compare Lt) IntT)
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "asm_arch_width_bits")))),
                          App Opapp
                            [Ident
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                              Ident («namespace».Short (implode (lit "v3")))]],
                      Lit (IntLit (int_of_num 64))])
                  (Lit (IntLit (int_of_num 2))) (Lit (IntLit (int_of_num 1))))
                (Mat
                  (App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "data_to_word_encode_header"))),
                              Ident («namespace».Short (implode (lit "v3")))],
                          Ident («namespace».Short (implode (lit "data_to_word_word64_tag")))],
                      Ident («namespace».Short (implode (lit "v2")))])
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Con none
                        [Ident («namespace».Short (implode (lit "data_to_word_giveup"))),
                          Ident («namespace».Short (implode (lit "v5")))]),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                      Con none
                        [If
                            (App (Test ast.Equal IntT)
                              [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
                            (Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Seq_2")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "If")))))
                                  [Con (some («namespace».Short (implode (lit "Test")))) [],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                        Ident («namespace».Short (implode (lit "v8")))],
                                    Con (some («namespace».Short (implode (lit "Imm_1"))))
                                      [Lit (IntLit (int_of_num 1))],
                                    Con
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
                                                  («namespace».Short (implode (lit "Asr")))))
                                              [],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Var_1")))))
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                    Ident («namespace».Short (implode (lit "v8")))]],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Const_2")))))
                                              [Lit (IntLit (int_of_num 1))]]],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Seq_2")))))
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_loadbignum"))),
                                                        Ident («namespace».Short (implode (lit "v3")))],
                                                    Lit (IntLit (int_of_num 1))],
                                                Lit (IntLit (int_of_num 3))],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                Ident («namespace».Short (implode (lit "v8")))]],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "If")))))
                                          [Con (some («namespace».Short (implode (lit "Test")))) [],
                                            Lit (IntLit (int_of_num 1)),
                                            Con (some («namespace».Short (implode (lit "Imm_1"))))
                                              [Lit (IntLit (int_of_num 16))],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Skip_1")))))
                                              [],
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
                                                            Con (some («namespace».Short (implode (lit "[]"))))
                                                              []]]]]]]],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_writeword64"))),
                                                Ident («namespace».Short (implode (lit "v3")))],
                                            Ident («namespace».Short (implode (lit "v1")))],
                                        Ident («namespace».Short (implode (lit "v4")))],
                                    Lit (IntLit (int_of_num 3))]])
                            (Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "If")))))
                              [Con (some («namespace».Short (implode (lit "Test")))) [],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                    Ident («namespace».Short (implode (lit "v8")))],
                                Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 1))],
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
                                                  («namespace».Short (implode (lit "Shift_2")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Asr")))))
                                                  [],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Var_1")))))
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                        Ident («namespace».Short (implode (lit "v8")))]],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Const_2")))))
                                                  [Lit (IntLit (int_of_num 1))]]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Assign")))))
                                              [Lit (IntLit (int_of_num 5)),
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Shift_2")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Asr")))))
                                                      [],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Var_1")))))
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "data_to_word_adjust_var"))),
                                                            Ident («namespace».Short (implode (lit "v8")))]],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Const_2")))))
                                                      [Lit (IntLit (int_of_num 31))]]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode
                                                                          (lit "data_to_word_writeword64_on_32"))),
                                                                    Ident («namespace».Short (implode (lit "v3")))],
                                                                Ident («namespace».Short (implode (lit "v1")))],
                                                            Ident («namespace».Short (implode (lit "v4")))],
                                                        Lit (IntLit (int_of_num 3))],
                                                    Lit (IntLit (int_of_num 5))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                App Opapp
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
                                                    Ident («namespace».Short (implode (lit "v3")))],
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                    Ident («namespace».Short (implode (lit "v8")))]]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Assign")))))
                                              [Lit (IntLit (int_of_num 3)),
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Load_1")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Var_1")))))
                                                      [Lit (IntLit (int_of_num 1))]]],
                                            Con (some («namespace».Short (implode (lit "::"))))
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
                                                                  [Lit (IntLit (int_of_num 1))],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "from_wordProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Const_2")))))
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
                                                                                    (implode (lit "v3")))]]],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]]]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Assign")))))
                                                      [Lit (IntLit (int_of_num 7)),
                                                        App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "data_to_word_shiftvar"))),
                                                                        App Opapp
                                                                          [Ident
                                                                              («namespace».Long
                                                                                (implode (lit "from_labProg"))
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit "asm_arch_width_bits")))),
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
                                                                                    (implode (lit "v3")))]]],
                                                                    Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "Lsr")))))
                                                                      []],
                                                                Lit (IntLit (int_of_num 3))],
                                                            Let (some (implode (lit "k")))
                                                              (App (Arith ast.Sub IntT)
                                                                [App Opapp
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
                                                                            («namespace».Short (implode (lit "v3")))]],
                                                                  App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "from_labProg"))
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit
                                                                                "data_to_word_recordtypeconfigseldeflen_size")))),
                                                                      Ident («namespace».Short (implode (lit "v3")))]])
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
                                                            Lit (IntLit (int_of_num 7)),
                                                            Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                              [Lit (IntLit (int_of_num 1))],
                                                            Con
                                                              (some
                                                                («namespace».Long (implode (lit "from_wordProg"))
                                                                  («namespace».Short (implode (lit "If")))))
                                                              [Con (some («namespace».Short (implode (lit "Test")))) [],
                                                                Lit (IntLit (int_of_num 3)),
                                                                Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                                  [Lit (IntLit (int_of_num 16))],
                                                                Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                                      («namespace».Short (implode (lit "Seq_2")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "from_wordProg"))
                                                                          («namespace».Short (implode (lit "Assign")))))
                                                                      [Lit (IntLit (int_of_num 9)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "from_wordProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Const_2")))))
                                                                          [Lit (IntLit (int_of_num 0))]],
                                                                    App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "data_to_word_writeword64_on_32"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v3")))],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v1")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v4")))],
                                                                            Lit (IntLit (int_of_num 5))],
                                                                        Lit (IntLit (int_of_num 9))]],
                                                                Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                                      («namespace».Short (implode (lit "Seq_2")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "from_wordProg"))
                                                                          («namespace».Short (implode (lit "Assign")))))
                                                                      [Lit (IntLit (int_of_num 9)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "from_wordProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Const_2")))))
                                                                          [Lit (IntLit (-int_of_num 1))]],
                                                                    Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "from_wordProg"))
                                                                          («namespace».Short (implode (lit "Seq_2")))))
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
                                                                                      (implode (lit "Sub"))))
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
                                                                                            (implode (lit "Const_2")))))
                                                                                      [Lit (IntLit (int_of_num 0))],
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
                                                                                          [Lit (IntLit (int_of_num 5))],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]]],
                                                                        App Opapp
                                                                          [App Opapp
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "data_to_word_writeword64_on_32"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v3")))],
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v1")))],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v4")))],
                                                                                Lit (IntLit (int_of_num 5))],
                                                                            Lit (IntLit (int_of_num 9))]]]],
                                                            Con
                                                              (some
                                                                («namespace».Long (implode (lit "from_wordProg"))
                                                                  («namespace».Short (implode (lit "If")))))
                                                              [Con (some («namespace».Short (implode (lit "Test")))) [],
                                                                Lit (IntLit (int_of_num 3)),
                                                                Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                                  [Lit (IntLit (int_of_num 16))],
                                                                Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                                      («namespace».Short (implode (lit "Seq_2")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "from_wordProg"))
                                                                          («namespace».Short (implode (lit "Assign")))))
                                                                      [Lit (IntLit (int_of_num 9)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "from_wordProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Load_1")))))
                                                                          [Con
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
                                                                                                (implode
                                                                                                  (lit "Const_2")))))
                                                                                          [App (Arith ast.Mul IntT)
                                                                                              [Lit
                                                                                                  (IntLit
                                                                                                    (int_of_num 2)),
                                                                                                App Opapp
                                                                                                  [Ident
                                                                                                      («namespace».Long
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "from_labProg"))
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "asm_arch_bytes")))),
                                                                                                    App Opapp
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
                                                                                                                "v3")))]]]],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]]]],
                                                                    App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "data_to_word_writeword64_on_32"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v3")))],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v1")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v4")))],
                                                                            Lit (IntLit (int_of_num 5))],
                                                                        Lit (IntLit (int_of_num 9))]],
                                                                App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "data_to_word_list_seq"))),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "from_wordProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Assign")))))
                                                                          [Lit (IntLit (int_of_num 11)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "from_wordProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Const_2")))))
                                                                              [Lit (IntLit (int_of_num 0))]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "from_wordProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Assign")))))
                                                                              [Lit (IntLit (int_of_num 13)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "from_wordProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Const_2")))))
                                                                                  [Lit (IntLit (int_of_num 1))]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "from_wordProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Assign")))))
                                                                                  [Lit (IntLit (int_of_num 9)),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode
                                                                                            (lit "from_wordProg"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Load_1")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "from_wordProg"))
                                                                                              («namespace».Short
                                                                                                (implode (lit "Op")))))
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Add"))))
                                                                                              [],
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
                                                                                                            "Var_1")))))
                                                                                                  [Lit
                                                                                                      (IntLit
                                                                                                        (int_of_num
                                                                                                          1))],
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
                                                                                                                "Const_2")))))
                                                                                                      [App
                                                                                                          (Arith ast.Mul
                                                                                                            IntT)
                                                                                                          [Lit
                                                                                                              (IntLit
                                                                                                                (int_of_num
                                                                                                                  2)),
                                                                                                            App Opapp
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
                                                                                                                            "v3")))]]]],
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "[]"))))
                                                                                                      []]]]]],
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
                                                                                            (implode (lit "Assign")))))
                                                                                      [Lit (IntLit (int_of_num 5)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "from_wordProg"))
                                                                                              («namespace».Short
                                                                                                (implode (lit "Op")))))
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Xor"))))
                                                                                              [],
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
                                                                                                            "Const_2")))))
                                                                                                  [Lit
                                                                                                      (IntLit
                                                                                                        (-int_of_num
                                                                                                            1))],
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
                                                                                                                "Var_1")))))
                                                                                                      [Lit
                                                                                                          (IntLit
                                                                                                            (int_of_num
                                                                                                              5))],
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
                                                                                          (implode (lit "::"))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "from_wordProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Assign")))))
                                                                                          [Lit (IntLit (int_of_num 9)),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "from_wordProg"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Op")))))
                                                                                              [Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "Xor"))))
                                                                                                  [],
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
                                                                                                                "Const_2")))))
                                                                                                      [Lit
                                                                                                          (IntLit
                                                                                                            (-int_of_num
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
                                                                                                                    "Var_1")))))
                                                                                                          [Lit
                                                                                                              (IntLit
                                                                                                                (int_of_num
                                                                                                                  9))],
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
                                                                                              (implode (lit "::"))))
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "from_wordProg"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Inst_1")))))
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
                                                                                                              "Addcarry"))))
                                                                                                      [Lit
                                                                                                          (IntLit
                                                                                                            (int_of_num
                                                                                                              15)),
                                                                                                        Lit
                                                                                                          (IntLit
                                                                                                            (int_of_num
                                                                                                              11)),
                                                                                                        Lit
                                                                                                          (IntLit
                                                                                                            (int_of_num
                                                                                                              5)),
                                                                                                        Lit
                                                                                                          (IntLit
                                                                                                            (int_of_num
                                                                                                              13))]]],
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
                                                                                                            "Inst_1")))))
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
                                                                                                                  "Addcarry"))))
                                                                                                          [Lit
                                                                                                              (IntLit
                                                                                                                (int_of_num
                                                                                                                  19)),
                                                                                                            Lit
                                                                                                              (IntLit
                                                                                                                (int_of_num
                                                                                                                  11)),
                                                                                                            Lit
                                                                                                              (IntLit
                                                                                                                (int_of_num
                                                                                                                  9)),
                                                                                                            Lit
                                                                                                              (IntLit
                                                                                                                (int_of_num
                                                                                                                  13))]]],
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [App Opapp
                                                                                                      [App Opapp
                                                                                                          [App Opapp
                                                                                                              [App Opapp
                                                                                                                  [App
                                                                                                                      Opapp
                                                                                                                      [Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "data_to_word_writeword64_on_32"))),
                                                                                                                        Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v3")))],
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v1")))],
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v4")))],
                                                                                                            Lit
                                                                                                              (IntLit
                                                                                                                (int_of_num
                                                                                                                  15))],
                                                                                                        Lit
                                                                                                          (IntLit
                                                                                                            (int_of_num
                                                                                                              19))],
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "[]"))))
                                                                                                      []]]]]]]]]]]],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]),
                          Ident («namespace».Short (implode (lit "v5")))])])))))))

/- HOL4: from_dataProg_env_124 =
  write «data_to_word_assign_wordfromint» data_to_word_assign_wordfromint_v from_dataProg_env_123 -/
def from_dataProg_env_124 : sem_env v :=
  write (implode (lit "data_to_word_assign_wordfromint")) data_to_word_assign_wordfromint_v from_dataProg_env_123

/- HOL4: data_to_word_assign_wordtoint_v =
  Closure (merge_env from_dataProg_env_124 (merge_env from_wordProg_env_403 init_env)) «v4»
    (Fun «v8»
       (Fun «v6»
          (Fun «v5»
             (Fun «v7»
                (Fun «v9»
                   (Let (SOME «v3»)
                      (If
                         (App (Test (Compare Lt) IntT)
                            [App Opapp
                               [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                App Opapp
                                  [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                   Var (Short «v4»)]]; Lit (IntLit 64)]) (Lit (IntLit 2)) (Lit (IntLit 1)))
                      (Mat
                         (App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «data_to_word_encode_header»); Var (Short «v4»)]; Lit (IntLit 3)];
                             Var (Short «v3»)])
                         [(Pcon (SOME (Short «None»)) [],Con NONE [Var (Short «data_to_word_giveup»); Var (Short «v6»)]);
                          (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                           If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 1)])
                             (Con NONE
                                [App Opapp
                                   [Var (Short «data_to_word_list_seq»);
                                    Con (SOME (Short «::»))
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «data_to_word_loadword64»); Var (Short «v4»)];
                                             Lit (IntLit 3)];
                                          App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v9»)]];
                                       Con (SOME (Short «::»))
                                         [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                            [Lit (IntLit 1);
                                             Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                               [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                                Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 3)];
                                                Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 62)]]];
                                          Con (SOME (Short «::»))
                                            [Con (SOME (Long «from_wordProg» (Short «If»)))
                                               [Con (SOME (Short «Equal_1»)) []; Lit (IntLit 1);
                                                Con (SOME (Short «Imm_1»)) [Lit (IntLit 0)];
                                                Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                  [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v5»)];
                                                   Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                                     [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                                      Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 3)];
                                                      Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                        [Lit (IntLit 1)]]];
                                                App Opapp
                                                  [App Opapp
                                                     [App Opapp
                                                        [App Opapp
                                                           [Var (Short «data_to_word_writeword64»); Var (Short «v4»)];
                                                         Var (Short «v2»)]; Var (Short «v5»)]; Lit (IntLit 3)]];
                                             Con (SOME (Short «[]»)) []]]]]; Var (Short «v6»)])
                             (Mat
                                (App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «data_to_word_encode_header»); Var (Short «v4»)];
                                       Lit (IntLit 3)]; Lit (IntLit 1)])
                                [(Pcon (SOME (Short «None»)) [],
                                  Con NONE [Var (Short «data_to_word_giveup»); Var (Short «v6»)]);
                                 (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                                  Con NONE
                                    [App Opapp
                                       [Var (Short «data_to_word_list_seq»);
                                        Con (SOME (Short «::»))
                                          [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                             [Lit (IntLit 15);
                                              App Opapp
                                                [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v4»)];
                                                 App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v9»)]]];
                                           Con (SOME (Short «::»))
                                             [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                [Lit (IntLit 13);
                                                 Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                                   [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                      [Con (SOME (Short «Add»)) [];
                                                       Con (SOME (Short «::»))
                                                         [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                            [Lit (IntLit 15)];
                                                          Con (SOME (Short «::»))
                                                            [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                               [App Opapp
                                                                  [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                                   App Opapp
                                                                     [Var
                                                                        (Long «from_labProg»
                                                                           (Short
                                                                              «data_to_word_recordtypeconfigseldefarch_width»));
                                                                      Var (Short «v4»)]]]; Con (SOME (Short «[]»)) []]]]]];
                                              Con (SOME (Short «::»))
                                                [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                   [Lit (IntLit 11);
                                                    Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                                      [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                         [Con (SOME (Short «Add»)) [];
                                                          Con (SOME (Short «::»))
                                                            [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                               [Lit (IntLit 15)];
                                                             Con (SOME (Short «::»))
                                                               [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                  [App (Arith Mul IntT)
                                                                     [Lit (IntLit 2);
                                                                      App Opapp
                                                                        [Var
                                                                           (Long «from_labProg» (Short «asm_arch_bytes»));
                                                                         App Opapp
                                                                           [Var
                                                                              (Long «from_labProg»
                                                                                 (Short
                                                                                    «data_to_word_recordtypeconfigseldefarch_width»));
                                                                            Var (Short «v4»)]]]];
                                                                Con (SOME (Short «[]»)) []]]]]];
                                                 Con (SOME (Short «::»))
                                                   [Con (SOME (Long «from_wordProg» (Short «If»)))
                                                      [Con (SOME (Short «Notequal»)) []; Lit (IntLit 13);
                                                       Con (SOME (Short «Imm_1»)) [Lit (IntLit 0)];
                                                       App Opapp
                                                         [App Opapp
                                                            [App Opapp
                                                               [App Opapp
                                                                  [App Opapp
                                                                     [Var (Short «data_to_word_writeword64_on_32»);
                                                                      Var (Short «v4»)]; Var (Short «v2»)];
                                                                Var (Short «v5»)]; Lit (IntLit 13)]; Lit (IntLit 11)];
                                                       App Opapp
                                                         [Var (Short «data_to_word_list_seq»);
                                                          Con (SOME (Short «::»))
                                                            [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                               [Lit (IntLit 1);
                                                                Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                                                  [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                                                   Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                     [Lit (IntLit 11)];
                                                                   Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                     [Lit (IntLit 30)]]];
                                                             Con (SOME (Short «::»))
                                                               [Con (SOME (Long «from_wordProg» (Short «If»)))
                                                                  [Con (SOME (Short «Equal_1»)) []; Lit (IntLit 1);
                                                                   Con (SOME (Short «Imm_1»)) [Lit (IntLit 0)];
                                                                   Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                                     [App Opapp
                                                                        [Var (Short «data_to_word_adjust_var»);
                                                                         Var (Short «v5»)];
                                                                      Con
                                                                        (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                                                        [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                                                         Con
                                                                           (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                           [Lit (IntLit 11)];
                                                                         Con
                                                                           (SOME
                                                                              (Long «from_wordProg» (Short «Const_2»)))
                                                                           [Lit (IntLit 1)]]];
                                                                   App Opapp
                                                                     [App Opapp
                                                                        [App Opapp
                                                                           [App Opapp
                                                                              [Var
                                                                                 (Short «data_to_word_writeword32_on_32»);
                                                                               Var (Short «v4»)]; Var (Short «v1»)];
                                                                         Var (Short «v5»)]; Lit (IntLit 11)]];
                                                                Con (SOME (Short «[]»)) []]]]];
                                                    Con (SOME (Short «[]»)) []]]]]]; Var (Short «v6»)])]))]))))))) -/
def data_to_word_assign_wordtoint_v : v :=
  Closure (merge_env from_dataProg_env_124 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v8"))
      (Fun (implode (lit "v6"))
        (Fun (implode (lit "v5"))
          (Fun (implode (lit "v7"))
            (Fun (implode (lit "v9"))
              (Let (some (implode (lit "v3")))
                (If
                  (App (Test (Compare Lt) IntT)
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "asm_arch_width_bits")))),
                          App Opapp
                            [Ident
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                              Ident («namespace».Short (implode (lit "v4")))]],
                      Lit (IntLit (int_of_num 64))])
                  (Lit (IntLit (int_of_num 2))) (Lit (IntLit (int_of_num 1))))
                (Mat
                  (App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "data_to_word_encode_header"))),
                              Ident («namespace».Short (implode (lit "v4")))],
                          Lit (IntLit (int_of_num 3))],
                      Ident («namespace».Short (implode (lit "v3")))])
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Con none
                        [Ident («namespace».Short (implode (lit "data_to_word_giveup"))),
                          Ident («namespace».Short (implode (lit "v6")))]),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                      If
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])
                        (Con none
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_loadword64"))),
                                                Ident («namespace».Short (implode (lit "v4")))],
                                            Lit (IntLit (int_of_num 3))],
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                            Ident («namespace».Short (implode (lit "v9")))]],
                                    Con (some («namespace».Short (implode (lit "::"))))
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
                                                      («namespace».Short (implode (lit "Const_2")))))
                                                  [Lit (IntLit (int_of_num 62))]]],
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
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                        Ident («namespace».Short (implode (lit "v5")))],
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
                                                App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "data_to_word_writeword64"))),
                                                                Ident («namespace».Short (implode (lit "v4")))],
                                                            Ident («namespace».Short (implode (lit "v2")))],
                                                        Ident («namespace».Short (implode (lit "v5")))],
                                                    Lit (IntLit (int_of_num 3))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                            Ident («namespace».Short (implode (lit "v6")))])
                        (Mat
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "data_to_word_encode_header"))),
                                      Ident («namespace».Short (implode (lit "v4")))],
                                  Lit (IntLit (int_of_num 3))],
                              Lit (IntLit (int_of_num 1))])
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Con none
                                [Ident («namespace».Short (implode (lit "data_to_word_giveup"))),
                                  Ident («namespace».Short (implode (lit "v6")))]),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                              Con none
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Assign")))))
                                            [Lit (IntLit (int_of_num 15)),
                                              App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                                      Ident («namespace».Short (implode (lit "v4")))],
                                                  App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                      Ident («namespace».Short (implode (lit "v9")))]]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Assign")))))
                                                [Lit (IntLit (int_of_num 13)),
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
                                                                [Lit (IntLit (int_of_num 15))],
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
                                                                                  (implode (lit "v4")))]]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Assign")))))
                                                    [Lit (IntLit (int_of_num 11)),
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
                                                                    [Lit (IntLit (int_of_num 15))],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "from_wordProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Const_2")))))
                                                                        [App (Arith ast.Mul IntT)
                                                                            [Lit (IntLit (int_of_num 2)),
                                                                              App Opapp
                                                                                [Ident
                                                                                    («namespace».Long
                                                                                      (implode (lit "from_labProg"))
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit "asm_arch_bytes")))),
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
                                                                                          (implode (lit "v4")))]]]],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]]]]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "If")))))
                                                        [Con (some («namespace».Short (implode (lit "Notequal")))) [],
                                                          Lit (IntLit (int_of_num 13)),
                                                          Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                            [Lit (IntLit (int_of_num 0))],
                                                          App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit
                                                                                      "data_to_word_writeword64_on_32"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v4")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v2")))],
                                                                      Ident («namespace».Short (implode (lit "v5")))],
                                                                  Lit (IntLit (int_of_num 13))],
                                                              Lit (IntLit (int_of_num 11))],
                                                          App Opapp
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
                                                                            [Lit (IntLit (int_of_num 11))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "from_wordProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Const_2")))))
                                                                            [Lit (IntLit (int_of_num 30))]]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "from_wordProg"))
                                                                            («namespace».Short (implode (lit "If")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Equal_1"))))
                                                                            [],
                                                                          Lit (IntLit (int_of_num 1)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Imm_1"))))
                                                                            [Lit (IntLit (int_of_num 0))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "from_wordProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Assign")))))
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "data_to_word_adjust_var"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v5")))],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "from_wordProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Shift_2")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Lsl")))))
                                                                                    [],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "from_wordProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Var_1")))))
                                                                                    [Lit (IntLit (int_of_num 11))],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "from_wordProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Const_2")))))
                                                                                    [Lit (IntLit (int_of_num 1))]]],
                                                                          App Opapp
                                                                            [App Opapp
                                                                                [App Opapp
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "data_to_word_writeword32_on_32"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v4")))],
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v1")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v5")))],
                                                                              Lit (IntLit (int_of_num 11))]],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]]]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                                  Ident («namespace».Short (implode (lit "v6")))])]))])))))))

/- HOL4: from_dataProg_env_125 =
  write «data_to_word_assign_wordtoint» data_to_word_assign_wordtoint_v from_dataProg_env_124 -/
def from_dataProg_env_125 : sem_env v :=
  write (implode (lit "data_to_word_assign_wordtoint")) data_to_word_assign_wordtoint_v from_dataProg_env_124

/- HOL4: data_to_word_assign_ffi_v =
  Closure (merge_env from_dataProg_env_125 (merge_env from_wordProg_env_403 init_env)) «v10»
    (Fun «v16»
       (Fun «v13»
          (Fun «v11»
             (Fun «v9»
                (Fun «v12»
                   (Fun «v14»
                      (Fun «v15»
                         (If
                            (Log Andalso
                               (App (Arith Not BoolT)
                                  [App Opapp
                                     [Var
                                        (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefcall_empty_ffi»));
                                      Var (Short «v16»)]]) (App (Test Equal StrT) [Var (Short «v10»); Lit (StrLit «»)]))
                            (Con NONE
                               [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                  [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v9»)];
                                   Var (Short «data_to_word_unit»)]; Var (Short «v11»)])
                            (Let (SOME «v8»)
                               (App Opapp
                                  [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v16»)];
                                   App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v14»)]])
                               (Let (SOME «v7») (Con (SOME (Long «from_wordProg» (Short «Load_1»))) [Var (Short «v8»)])
                                  (Let (SOME «v6»)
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
                                                        Var (Short «v16»)]];
                                                  App Opapp
                                                    [Var (Long «from_labProg» (Short «asm_arch_shift»));
                                                     App Opapp
                                                       [Var
                                                          (Long «from_labProg»
                                                             (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                        Var (Short «v16»)]]])
                                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                 (Lit (IntLit 0)) (Var (Short «k»)));
                                            App Opapp
                                              [Var
                                                 (Long «from_labProg»
                                                    (Short «data_to_word_recordtypeconfigseldeflen_size»));
                                               Var (Short «v16»)]])
                                        (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                           (Lit (IntLit 0)) (Var (Short «k»))))
                                     (Let (SOME «v5»)
                                        (Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                           [Con (SOME (Long «Ast» (Short «Lsr»))) []; Var (Short «v7»);
                                            Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Var (Short «v6»)]])
                                        (Let (SOME «v4»)
                                           (App Opapp
                                              [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v16»)];
                                               App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v15»)]])
                                           (Let (SOME «v3»)
                                              (Con (SOME (Long «from_wordProg» (Short «Load_1»))) [Var (Short «v4»)])
                                              (Let (SOME «v2»)
                                                 (Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                                    [Con (SOME (Long «Ast» (Short «Lsr»))) []; Var (Short «v3»);
                                                     Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                       [Var (Short «v6»)]])
                                                 (Con NONE
                                                    [App Opapp
                                                       [Var (Short «data_to_word_list_seq»);
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                             [Lit (IntLit 1);
                                                              Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                                [Con (SOME (Short «Add»)) [];
                                                                 Con (SOME (Short «::»))
                                                                   [Var (Short «v8»);
                                                                    Con (SOME (Short «::»))
                                                                      [Con
                                                                         (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                         [App Opapp
                                                                            [Var
                                                                               (Long «from_labProg»
                                                                                  (Short «asm_arch_bytes»));
                                                                             App Opapp
                                                                               [Var
                                                                                  (Long «from_labProg»
                                                                                     (Short
                                                                                        «data_to_word_recordtypeconfigseldefarch_width»));
                                                                                Var (Short «v16»)]]];
                                                                       Con (SOME (Short «[]»)) []]]]];
                                                           Con (SOME (Short «::»))
                                                             [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                                [Lit (IntLit 3);
                                                                 Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                                   [Con (SOME (Short «Sub»)) [];
                                                                    Con (SOME (Short «::»))
                                                                      [Var (Short «v5»);
                                                                       Con (SOME (Short «::»))
                                                                         [Con
                                                                            (SOME
                                                                               (Long «from_wordProg» (Short «Const_2»)))
                                                                            [App Opapp
                                                                               [Var
                                                                                  (Long «from_labProg»
                                                                                     (Short «asm_arch_bytes»));
                                                                                App Opapp
                                                                                  [Var
                                                                                     (Long «from_labProg»
                                                                                        (Short
                                                                                           «data_to_word_recordtypeconfigseldefarch_width»));
                                                                                   Var (Short «v16»)]]];
                                                                          Con (SOME (Short «[]»)) []]]]];
                                                              Con (SOME (Short «::»))
                                                                [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                                   [Lit (IntLit 5);
                                                                    If
                                                                      (App (Test Equal StrT)
                                                                         [Var (Short «v10»); Lit (StrLit «»)])
                                                                      (Con
                                                                         (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                         [Lit (IntLit 0)])
                                                                      (Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                                         [Con (SOME (Short «Add»)) [];
                                                                          Con (SOME (Short «::»))
                                                                            [Var (Short «v4»);
                                                                             Con (SOME (Short «::»))
                                                                               [Con
                                                                                  (SOME
                                                                                     (Long «from_wordProg»
                                                                                        (Short «Const_2»)))
                                                                                  [App Opapp
                                                                                     [Var
                                                                                        (Long «from_labProg»
                                                                                           (Short «asm_arch_bytes»));
                                                                                      App Opapp
                                                                                        [Var
                                                                                           (Long «from_labProg»
                                                                                              (Short
                                                                                                 «data_to_word_recordtypeconfigseldefarch_width»));
                                                                                         Var (Short «v16»)]]];
                                                                                Con (SOME (Short «[]»)) []]]])];
                                                                 Con (SOME (Short «::»))
                                                                   [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                                      [Lit (IntLit 7);
                                                                       If
                                                                         (App (Test Equal StrT)
                                                                            [Var (Short «v10»); Lit (StrLit «»)])
                                                                         (Con
                                                                            (SOME
                                                                               (Long «from_wordProg» (Short «Const_2»)))
                                                                            [Lit (IntLit 0)])
                                                                         (Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                                            [Con (SOME (Short «Sub»)) [];
                                                                             Con (SOME (Short «::»))
                                                                               [Var (Short «v2»);
                                                                                Con (SOME (Short «::»))
                                                                                  [Con
                                                                                     (SOME
                                                                                        (Long «from_wordProg»
                                                                                           (Short «Const_2»)))
                                                                                     [App Opapp
                                                                                        [Var
                                                                                           (Long «from_labProg»
                                                                                              (Short «asm_arch_bytes»));
                                                                                         App Opapp
                                                                                           [Var
                                                                                              (Long «from_labProg»
                                                                                                 (Short
                                                                                                    «data_to_word_recordtypeconfigseldefarch_width»));
                                                                                            Var (Short «v16»)]]];
                                                                                   Con (SOME (Short «[]»)) []]]])];
                                                                    Con (SOME (Short «::»))
                                                                      [Con (SOME (Long «from_wordProg» (Short «Ffi»)))
                                                                         [Var (Short «v10»); Lit (IntLit 1);
                                                                          Lit (IntLit 3); Lit (IntLit 5);
                                                                          Lit (IntLit 7);
                                                                          App Opapp
                                                                            [Var (Short «data_to_word_adjust_sets»);
                                                                             Mat (Var (Short «v12»))
                                                                               [(Pcon (SOME (Short «None»)) [],
                                                                                 Con (SOME (Short «Ln»)) []);
                                                                                (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                                                                                 Var (Short «v1»))]]];
                                                                       Con (SOME (Short «::»))
                                                                         [Con
                                                                            (SOME
                                                                               (Long «from_wordProg» (Short «Assign»)))
                                                                            [App Opapp
                                                                               [Var (Short «data_to_word_adjust_var»);
                                                                                Var (Short «v9»)];
                                                                             Var (Short «data_to_word_unit»)];
                                                                          Con (SOME (Short «[]»)) []]]]]]]];
                                                     Var (Short «v11»)])))))))))))))))) -/
def data_to_word_assign_ffi_v : v :=
  Closure (merge_env from_dataProg_env_125 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v10"))
    (Fun (implode (lit "v16"))
      (Fun (implode (lit "v13"))
        (Fun (implode (lit "v11"))
          (Fun (implode (lit "v9"))
            (Fun (implode (lit "v12"))
              (Fun (implode (lit "v14"))
                (Fun (implode (lit "v15"))
                  (If
                    (Log Andalso
                      (App (Arith ast.Not BoolT)
                        [App Opapp
                            [Ident
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short
                                    (implode (lit "data_to_word_recordtypeconfigseldefcall_empty_ffi")))),
                              Ident («namespace».Short (implode (lit "v16")))]])
                      (App (Test ast.Equal StrT)
                        [Ident («namespace».Short (implode (lit "v10"))), Lit (StrLit (implode []))]))
                    (Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Assign")))))
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                Ident («namespace».Short (implode (lit "v9")))],
                            Ident («namespace».Short (implode (lit "data_to_word_unit")))],
                        Ident («namespace».Short (implode (lit "v11")))])
                    (Let (some (implode (lit "v8")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                              Ident («namespace».Short (implode (lit "v16")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                              Ident («namespace».Short (implode (lit "v14")))]])
                      (Let (some (implode (lit "v7")))
                        (Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Load_1")))))
                          [Ident («namespace».Short (implode (lit "v8")))])
                        (Let (some (implode (lit "v6")))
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
                                              Ident («namespace».Short (implode (lit "v16")))]],
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "asm_arch_shift")))),
                                          App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short
                                                    (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                              Ident («namespace».Short (implode (lit "v16")))]]])
                                  (If
                                    (App (Test (Compare Lt) IntT)
                                      [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                    (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))),
                                App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short
                                          (implode (lit "data_to_word_recordtypeconfigseldeflen_size")))),
                                    Ident («namespace».Short (implode (lit "v16")))]])
                            (If
                              (App (Test (Compare Lt) IntT)
                                [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                              (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
                          (Let (some (implode (lit "v5")))
                            (Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Shift_2")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsr")))))
                                  [],
                                Ident («namespace».Short (implode (lit "v7"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Const_2")))))
                                  [Ident («namespace».Short (implode (lit "v6")))]])
                            (Let (some (implode (lit "v4")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                      Ident («namespace».Short (implode (lit "v16")))],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                      Ident («namespace».Short (implode (lit "v15")))]])
                              (Let (some (implode (lit "v3")))
                                (Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Load_1")))))
                                  [Ident («namespace».Short (implode (lit "v4")))])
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
                                      Ident («namespace».Short (implode (lit "v3"))),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Const_2")))))
                                        [Ident («namespace».Short (implode (lit "v6")))]])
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
                                                        [Ident («namespace».Short (implode (lit "v8"))),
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
                                                                            («namespace».Long
                                                                              (implode (lit "from_labProg"))
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit
                                                                                    "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v16")))]]],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]]]],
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
                                                            [Ident («namespace».Short (implode (lit "v5"))),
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
                                                                                  (implode (lit "v16")))]]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Assign")))))
                                                        [Lit (IntLit (int_of_num 5)),
                                                          If
                                                            (App (Test ast.Equal StrT)
                                                              [Ident («namespace».Short (implode (lit "v10"))),
                                                                Lit (StrLit (implode []))])
                                                            (Con
                                                              (some
                                                                («namespace».Long (implode (lit "from_wordProg"))
                                                                  («namespace».Short (implode (lit "Const_2")))))
                                                              [Lit (IntLit (int_of_num 0))])
                                                            (Con
                                                              (some
                                                                («namespace».Long (implode (lit "from_wordProg"))
                                                                  («namespace».Short (implode (lit "Op")))))
                                                              [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Ident («namespace».Short (implode (lit "v4"))),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "from_wordProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Const_2")))))
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Long
                                                                                    (implode (lit "from_labProg"))
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit "asm_arch_bytes")))),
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
                                                                                        (implode (lit "v16")))]]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]])],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_wordProg"))
                                                                («namespace».Short (implode (lit "Assign")))))
                                                            [Lit (IntLit (int_of_num 7)),
                                                              If
                                                                (App (Test ast.Equal StrT)
                                                                  [Ident («namespace».Short (implode (lit "v10"))),
                                                                    Lit (StrLit (implode []))])
                                                                (Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                                      («namespace».Short (implode (lit "Const_2")))))
                                                                  [Lit (IntLit (int_of_num 0))])
                                                                (Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                                      («namespace».Short (implode (lit "Op")))))
                                                                  [Con (some («namespace».Short (implode (lit "Sub"))))
                                                                      [],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Ident («namespace».Short (implode (lit "v2"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "from_wordProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Const_2")))))
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Long
                                                                                        (implode (lit "from_labProg"))
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit "asm_arch_bytes")))),
                                                                                    App Opapp
                                                                                      [Ident
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "from_labProg"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v16")))]]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]]])],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                                    («namespace».Short (implode (lit "Ffi")))))
                                                                [Ident («namespace».Short (implode (lit "v10"))),
                                                                  Lit (IntLit (int_of_num 1)),
                                                                  Lit (IntLit (int_of_num 3)),
                                                                  Lit (IntLit (int_of_num 5)),
                                                                  Lit (IntLit (int_of_num 7)),
                                                                  App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "data_to_word_adjust_sets"))),
                                                                      Mat
                                                                        (Ident
                                                                          («namespace».Short (implode (lit "v12"))))
                                                                        [(Pcon
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "None"))))
                                                                              [],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Ln"))))
                                                                              []),
                                                                          (Pcon
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Some"))))
                                                                              [Pvar (implode (lit "v1"))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v1"))))]]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                                        («namespace».Short (implode (lit "Assign")))))
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "data_to_word_adjust_var"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v9")))],
                                                                      Ident
                                                                        («namespace».Short
                                                                          (implode (lit "data_to_word_unit")))],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]]]]],
                                      Ident («namespace».Short (implode (lit "v11")))]))))))))))))))))

/- HOL4: from_dataProg_env_126 = write «data_to_word_assign_ffi» data_to_word_assign_ffi_v from_dataProg_env_125 -/
def from_dataProg_env_126 : sem_env v :=
  write (implode (lit "data_to_word_assign_ffi")) data_to_word_assign_ffi_v from_dataProg_env_125

/- HOL4: data_to_word_assign_equalconst_v =
  Closure (merge_env from_dataProg_env_126 (merge_env from_wordProg_env_403 init_env)) «v15»
    (Fun «v11»
       (Fun «v16»
          (Fun «v13»
             (Fun «v12»
                (Fun «v14»
                   (Fun «v17»
                      (Mat
                         (App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «data_to_word_part_to_words»); Var (Short «v11»)];
                                   Con (SOME (Short «Ln»)) []]; Var (Short «v15»)]; Lit (IntLit 0)])
                         [(Pcon (SOME (Short «None»)) [],
                           Con NONE
                             [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v12»)];
                                 Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                              Var (Short «v13»)]);
                          (Pcon (SOME (Short «Some»)) [Pvar «v10»],
                           Mat (Var (Short «v10»))
                             [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                               Mat (Var (Short «v9»))
                                 [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                                   If (Var (Short «v7»))
                                     (Con NONE
                                        [Mat (Var (Short «v15»))
                                           [(Pcon (SOME (Long «explorerProg» (Short «Con_1»))) [Pvar «v2»; Pvar «v1»],
                                             Con (SOME (Long «from_wordProg» (Short «Skip_1»))) []);
                                            (Pcon (SOME (Long «explorerProg» (Short «Int_1»))) [Pvar «v3»],
                                             Con (SOME (Long «from_wordProg» (Short «If»)))
                                               [Con (SOME (Short «Test»)) [];
                                                App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v17»)];
                                                Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)];
                                                Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                  [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v12»)];
                                                   Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                                App Opapp
                                                  [Var (Short «data_to_word_list_seq»);
                                                   Con (SOME (Short «::»))
                                                     [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                        [Lit (IntLit 1);
                                                         Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                           [Lit (IntLit 0)]];
                                                      Con (SOME (Short «::»))
                                                        [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                           [Lit (IntLit 3);
                                                            App Opapp
                                                              [App Opapp
                                                                 [Var (Short «data_to_word_real_addr»);
                                                                  Var (Short «v11»)];
                                                               App Opapp
                                                                 [Var (Short «data_to_word_adjust_var»);
                                                                  Var (Short «v17»)]]];
                                                         Con (SOME (Short «::»))
                                                           [App Opapp
                                                              [App Opapp
                                                                 [App Opapp
                                                                    [Var (Short «data_to_word_memeqlist»);
                                                                     Var (Short «v11»)]; Lit (IntLit 0)];
                                                               App Opapp
                                                                 [App Opapp
                                                                    [Var (Long «List» (Short «map»)); Var (Short «snd»)];
                                                                  Var (Short «v8»)]];
                                                            Con (SOME (Short «::»))
                                                              [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                                 [App Opapp
                                                                    [Var (Short «data_to_word_adjust_var»);
                                                                     Var (Short «v12»)];
                                                                  Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                    [Lit (IntLit 1)]]; Con (SOME (Short «[]»)) []]]]]]]);
                                            (Pcon (SOME (Long «explorerProg» (Short «Str»))) [Pvar «v4»],
                                             App Opapp
                                               [Var (Short «data_to_word_list_seq»);
                                                Con (SOME (Short «::»))
                                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                     [Lit (IntLit 1);
                                                      Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                        [Lit (IntLit 0)]];
                                                   Con (SOME (Short «::»))
                                                     [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                        [Lit (IntLit 3);
                                                         App Opapp
                                                           [App Opapp
                                                              [Var (Short «data_to_word_real_addr»); Var (Short «v11»)];
                                                            App Opapp
                                                              [Var (Short «data_to_word_adjust_var»); Var (Short «v17»)]]];
                                                      Con (SOME (Short «::»))
                                                        [App Opapp
                                                           [App Opapp
                                                              [App Opapp
                                                                 [Var (Short «data_to_word_memeqlist»);
                                                                  Var (Short «v11»)]; Lit (IntLit 0)];
                                                            App Opapp
                                                              [App Opapp
                                                                 [Var (Long «List» (Short «map»)); Var (Short «snd»)];
                                                               Var (Short «v8»)]];
                                                         Con (SOME (Short «::»))
                                                           [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                              [App Opapp
                                                                 [Var (Short «data_to_word_adjust_var»);
                                                                  Var (Short «v12»)];
                                                               Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                 [Lit (IntLit 1)]]; Con (SOME (Short «[]»)) []]]]]]);
                                            (Pcon (SOME (Long «explorerProg» (Short «W64»))) [Pvar «v5»],
                                             App Opapp
                                               [Var (Short «data_to_word_list_seq»);
                                                Con (SOME (Short «::»))
                                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                     [Lit (IntLit 1);
                                                      Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                        [Lit (IntLit 0)]];
                                                   Con (SOME (Short «::»))
                                                     [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                        [Lit (IntLit 3);
                                                         Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                           [Con (SOME (Short «Add»)) [];
                                                            Con (SOME (Short «::»))
                                                              [App Opapp
                                                                 [App Opapp
                                                                    [Var (Short «data_to_word_real_addr»);
                                                                     Var (Short «v11»)];
                                                                  App Opapp
                                                                    [Var (Short «data_to_word_adjust_var»);
                                                                     Var (Short «v17»)]];
                                                               Con (SOME (Short «::»))
                                                                 [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                    [App Opapp
                                                                       [Var
                                                                          (Long «from_labProg» (Short «asm_arch_bytes»));
                                                                        App Opapp
                                                                          [Var
                                                                             (Long «from_labProg»
                                                                                (Short
                                                                                   «data_to_word_recordtypeconfigseldefarch_width»));
                                                                           Var (Short «v11»)]]];
                                                                  Con (SOME (Short «[]»)) []]]]];
                                                      Con (SOME (Short «::»))
                                                        [App Opapp
                                                           [App Opapp
                                                              [App Opapp
                                                                 [Var (Short «data_to_word_memeqlist»);
                                                                  Var (Short «v11»)]; Lit (IntLit 0)];
                                                            App Opapp
                                                              [App Opapp
                                                                 [Var (Long «List» (Short «map»)); Var (Short «snd»)];
                                                               App Opapp
                                                                 [Var (Long «List» (Short «tl»)); Var (Short «v8»)]]];
                                                         Con (SOME (Short «::»))
                                                           [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                              [App Opapp
                                                                 [Var (Short «data_to_word_adjust_var»);
                                                                  Var (Short «v12»)];
                                                               Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                 [Lit (IntLit 1)]]; Con (SOME (Short «[]»)) []]]]]])];
                                         Var (Short «v13»)])
                                     (Con NONE
                                        [Con (SOME (Long «from_wordProg» (Short «If»)))
                                           [Con (SOME (Short «Equal_1»)) [];
                                            App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v17»)];
                                            Con (SOME (Short «Imm_1»)) [Var (Short «v6»)];
                                            Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                              [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v12»)];
                                               Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 2)]];
                                            Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                              [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v12»)];
                                               Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]]];
                                         Var (Short «v13»)]))])])]))))))) -/
def data_to_word_assign_equalconst_v : v :=
  Closure (merge_env from_dataProg_env_126 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v15"))
    (Fun (implode (lit "v11"))
      (Fun (implode (lit "v16"))
        (Fun (implode (lit "v13"))
          (Fun (implode (lit "v12"))
            (Fun (implode (lit "v14"))
              (Fun (implode (lit "v17"))
                (Mat
                  (App Opapp
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_part_to_words"))),
                                  Ident («namespace».Short (implode (lit "v11")))],
                              Con (some («namespace».Short (implode (lit "Ln")))) []],
                          Ident («namespace».Short (implode (lit "v15")))],
                      Lit (IntLit (int_of_num 0))])
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Con none
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Assign")))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                  Ident («namespace».Short (implode (lit "v12")))],
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Const_2")))))
                                [Lit (IntLit (int_of_num 0))]],
                          Ident («namespace».Short (implode (lit "v13")))]),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v10"))],
                      Mat (Ident («namespace».Short (implode (lit "v10"))))
                        [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                            Mat (Ident («namespace».Short (implode (lit "v9"))))
                              [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                  If (Ident («namespace».Short (implode (lit "v7"))))
                                    (Con none
                                      [Mat (Ident («namespace».Short (implode (lit "v15"))))
                                          [(Pcon
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Con_1")))))
                                                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Skip_1")))))
                                                []),
                                            (Pcon
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Int_1")))))
                                                [Pvar (implode (lit "v3"))],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "If")))))
                                                [Con (some («namespace».Short (implode (lit "Test")))) [],
                                                  App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                      Ident («namespace».Short (implode (lit "v17")))],
                                                  Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                    [Lit (IntLit (int_of_num 1))],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Assign")))))
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "data_to_word_adjust_var"))),
                                                          Ident («namespace».Short (implode (lit "v12")))],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Const_2")))))
                                                        [Lit (IntLit (int_of_num 0))]],
                                                  App Opapp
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
                                                                    («namespace».Short (implode (lit "Assign")))))
                                                                [Lit (IntLit (int_of_num 3)),
                                                                  App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "data_to_word_real_addr"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v11")))],
                                                                      App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "data_to_word_adjust_var"))),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v17")))]]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit "data_to_word_memeqlist"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v11")))],
                                                                          Lit (IntLit (int_of_num 0))],
                                                                      App Opapp
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Long (implode (lit "List"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "map")))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "snd")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v8")))]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "from_wordProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Assign")))))
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit "data_to_word_adjust_var"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v12")))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "from_wordProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Var_1")))))
                                                                            [Lit (IntLit (int_of_num 1))]],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]]]]]]),
                                            (Pcon
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Str")))))
                                                [Pvar (implode (lit "v4"))],
                                              App Opapp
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
                                                                («namespace».Short (implode (lit "Assign")))))
                                                            [Lit (IntLit (int_of_num 3)),
                                                              App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "data_to_word_real_addr"))),
                                                                      Ident («namespace».Short (implode (lit "v11")))],
                                                                  App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "data_to_word_adjust_var"))),
                                                                      Ident
                                                                        («namespace».Short (implode (lit "v17")))]]],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "data_to_word_memeqlist"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v11")))],
                                                                      Lit (IntLit (int_of_num 0))],
                                                                  App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Long (implode (lit "List"))
                                                                              («namespace».Short
                                                                                (implode (lit "map")))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "snd")))],
                                                                      Ident («namespace».Short (implode (lit "v8")))]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                                        («namespace».Short (implode (lit "Assign")))))
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "data_to_word_adjust_var"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v12")))],
                                                                      Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "from_wordProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Var_1")))))
                                                                        [Lit (IntLit (int_of_num 1))]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]]]),
                                            (Pcon
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "W64")))))
                                                [Pvar (implode (lit "v5"))],
                                              App Opapp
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
                                                                («namespace».Short (implode (lit "Assign")))))
                                                            [Lit (IntLit (int_of_num 3)),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                                    («namespace».Short (implode (lit "Op")))))
                                                                [Con (some («namespace».Short (implode (lit "Add"))))
                                                                    [],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit "data_to_word_real_addr"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v11")))],
                                                                          App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit "data_to_word_adjust_var"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v17")))]],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "from_wordProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Const_2")))))
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Long
                                                                                      (implode (lit "from_labProg"))
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit "asm_arch_bytes")))),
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
                                                                                          (implode (lit "v11")))]]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]]],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "data_to_word_memeqlist"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v11")))],
                                                                      Lit (IntLit (int_of_num 0))],
                                                                  App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Long (implode (lit "List"))
                                                                              («namespace».Short
                                                                                (implode (lit "map")))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "snd")))],
                                                                      App Opapp
                                                                        [Ident
                                                                            («namespace».Long (implode (lit "List"))
                                                                              («namespace».Short (implode (lit "tl")))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v8")))]]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                                        («namespace».Short (implode (lit "Assign")))))
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "data_to_word_adjust_var"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v12")))],
                                                                      Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "from_wordProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Var_1")))))
                                                                        [Lit (IntLit (int_of_num 1))]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]]])],
                                        Ident («namespace».Short (implode (lit "v13")))])
                                    (Con none
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "If")))))
                                          [Con (some («namespace».Short (implode (lit "Equal_1")))) [],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                Ident («namespace».Short (implode (lit "v17")))],
                                            Con (some («namespace».Short (implode (lit "Imm_1"))))
                                              [Ident («namespace».Short (implode (lit "v6")))],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Assign")))))
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                    Ident («namespace».Short (implode (lit "v12")))],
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
                                                    Ident («namespace».Short (implode (lit "v12")))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Const_2")))))
                                                  [Lit (IntLit (int_of_num 0))]]],
                                        Ident («namespace».Short (implode (lit "v13")))]))])])])))))))

/- HOL4: from_dataProg_env_127 =
  write «data_to_word_assign_equalconst» data_to_word_assign_equalconst_v from_dataProg_env_126 -/
def from_dataProg_env_127 : sem_env v :=
  write (implode (lit "data_to_word_assign_equalconst")) data_to_word_assign_equalconst_v from_dataProg_env_126

/- HOL4: data_to_word_assign_install_v =
  Closure (merge_env from_dataProg_env_127 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v5»
       (Fun «v3»
          (Fun «v2»
             (Fun «v4»
                (Fun «v6»
                   (Fun «v7»
                      (Fun «v8»
                         (Con NONE
                            [App Opapp
                               [Var (Short «data_to_word_list_seq»);
                                Con (SOME (Short «::»))
                                  [App Opapp
                                     [Var (Short «data_to_word_bignumhalt»);
                                      App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                        [Lit (IntLit 1);
                                         Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                                           [Con (SOME (Long «from_stackProg» (Short «Bitmapbuffer»))) []]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                           [Lit (IntLit 3);
                                            Con (SOME (Long «from_wordProg» (Short «Op»)))
                                              [Con (SOME (Short «Sub»)) [];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                                                    [Con (SOME (Long «from_stackProg» (Short «Bitmapbufferend»))) []];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                                     Con (SOME (Short «[]»)) []]]]];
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
                                                                 Var (Short «v1»)]]];
                                                        Con (SOME (Long «Ast» (Short «Lsr»))) []];
                                                     App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)]];
                                                  Lit (IntLit 1)]];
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
                                                                         (Short
                                                                            «data_to_word_recordtypeconfigseldefarch_width»));
                                                                    Var (Short «v1»)]]];
                                                           Con (SOME (Long «Ast» (Short «Lsr»))) []]; Lit (IntLit 3)];
                                                     App Opapp
                                                       [Var (Long «from_labProg» (Short «asm_arch_shift»));
                                                        App Opapp
                                                          [Var
                                                             (Long «from_labProg»
                                                                (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                           Var (Short «v1»)]]]];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «If»)))
                                                    [Con (SOME (Short «Lower»)) []; Lit (IntLit 3);
                                                     Con (SOME (Short «Reg_1»)) [Lit (IntLit 5)];
                                                     Var (Short «data_to_word_giveup»);
                                                     Con (SOME (Long «from_wordProg» (Short «Skip_1»))) []];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                       [Lit (IntLit 1);
                                                        Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                                                          [Con (SOME (Long «from_stackProg» (Short «Codebuffer»))) []]];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                          [Lit (IntLit 3);
                                                           Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                             [Con (SOME (Short «Sub»)) [];
                                                              Con (SOME (Short «::»))
                                                                [Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                                                                   [Con
                                                                      (SOME
                                                                         (Long «from_stackProg» (Short «Codebufferend»)))
                                                                      []];
                                                                 Con (SOME (Short «::»))
                                                                   [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                      [Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]]]];
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                             [Lit (IntLit 5);
                                                              App Opapp
                                                                [App Opapp
                                                                   [Var (Short «data_to_word_real_addr»);
                                                                    Var (Short «v1»)];
                                                                 App Opapp
                                                                   [Var (Short «data_to_word_adjust_var»);
                                                                    Var (Short «v6»)]]];
                                                           Con (SOME (Short «::»))
                                                             [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                                [Lit (IntLit 5);
                                                                 Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                                                   [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                                                    Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                                                      [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                         [Lit (IntLit 5)]];
                                                                    Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                      [Let (SOME «k»)
                                                                         (App (Arith Sub IntT)
                                                                            [Let (SOME «k»)
                                                                               (App (Arith Sub IntT)
                                                                                  [App Opapp
                                                                                     [Var
                                                                                        (Long «from_labProg»
                                                                                           (Short «asm_arch_width_bits»));
                                                                                      App Opapp
                                                                                        [Var
                                                                                           (Long «from_labProg»
                                                                                              (Short
                                                                                                 «data_to_word_recordtypeconfigseldefarch_width»));
                                                                                         Var (Short «v1»)]];
                                                                                   App Opapp
                                                                                     [Var
                                                                                        (Long «from_labProg»
                                                                                           (Short «asm_arch_shift»));
                                                                                      App Opapp
                                                                                        [Var
                                                                                           (Long «from_labProg»
                                                                                              (Short
                                                                                                 «data_to_word_recordtypeconfigseldefarch_width»));
                                                                                         Var (Short «v1»)]]])
                                                                               (If
                                                                                  (App (Test (Compare Lt) IntT)
                                                                                     [Var (Short «k»); Lit (IntLit 0)])
                                                                                  (Lit (IntLit 0)) (Var (Short «k»)));
                                                                             App Opapp
                                                                               [Var
                                                                                  (Long «from_labProg»
                                                                                     (Short
                                                                                        «data_to_word_recordtypeconfigseldeflen_size»));
                                                                                Var (Short «v1»)]])
                                                                         (If
                                                                            (App (Test (Compare Lt) IntT)
                                                                               [Var (Short «k»); Lit (IntLit 0)])
                                                                            (Lit (IntLit 0)) (Var (Short «k»)))]]];
                                                              Con (SOME (Short «::»))
                                                                [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                                   [Lit (IntLit 5);
                                                                    Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                                      [Con (SOME (Short «Sub»)) [];
                                                                       Con (SOME (Short «::»))
                                                                         [Con
                                                                            (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                            [Lit (IntLit 5)];
                                                                          Con (SOME (Short «::»))
                                                                            [Con
                                                                               (SOME
                                                                                  (Long «from_wordProg»
                                                                                     (Short «Const_2»)))
                                                                               [App Opapp
                                                                                  [Var
                                                                                     (Long «from_labProg»
                                                                                        (Short «asm_arch_bytes»));
                                                                                   App Opapp
                                                                                     [Var
                                                                                        (Long «from_labProg»
                                                                                           (Short
                                                                                              «data_to_word_recordtypeconfigseldefarch_width»));
                                                                                      Var (Short «v1»)]]];
                                                                             Con (SOME (Short «[]»)) []]]]];
                                                                 Con (SOME (Short «::»))
                                                                   [Con (SOME (Long «from_wordProg» (Short «If»)))
                                                                      [Con (SOME (Short «Lower»)) []; Lit (IntLit 3);
                                                                       Con (SOME (Short «Reg_1»)) [Lit (IntLit 5)];
                                                                       Var (Short «data_to_word_giveup»);
                                                                       Con
                                                                         (SOME (Long «from_wordProg» (Short «Skip_1»)))
                                                                         []];
                                                                    Con (SOME (Short «::»))
                                                                      [Con
                                                                         (SOME (Long «from_wordProg» (Short «Assign»)))
                                                                         [Lit (IntLit 1);
                                                                          Con
                                                                            (SOME
                                                                               (Long «from_wordProg» (Short «Lookup»)))
                                                                            [Con
                                                                               (SOME
                                                                                  (Long «from_stackProg»
                                                                                     (Short «Bitmapbuffer»))) []]];
                                                                       Con (SOME (Short «::»))
                                                                         [Con
                                                                            (SOME
                                                                               (Long «from_wordProg»
                                                                                  (Short «Mustterminate»)))
                                                                            [Con
                                                                               (SOME
                                                                                  (Long «from_wordProg» (Short «Call_1»)))
                                                                               [Con (SOME (Short «Some»))
                                                                                  [Con NONE
                                                                                     [Con (SOME (Short «::»))
                                                                                        [App Opapp
                                                                                           [Var
                                                                                              (Short
                                                                                                 «data_to_word_adjust_var»);
                                                                                            Var (Short «v2»)];
                                                                                         Con (SOME (Short «[]»)) []];
                                                                                      Con NONE
                                                                                        [App Opapp
                                                                                           [Var
                                                                                              (Short
                                                                                                 «data_to_word_adjust_sets»);
                                                                                            App Opapp
                                                                                              [Var
                                                                                                 (Short
                                                                                                    «data_to_word_get_names»);
                                                                                               Var (Short «v4»)]];
                                                                                         Con NONE
                                                                                           [Con
                                                                                              (SOME
                                                                                                 (Long «from_wordProg»
                                                                                                    (Short «Skip_1»)))
                                                                                              [];
                                                                                            Con NONE
                                                                                              [Var (Short «v5»);
                                                                                               Var (Short «v3»)]]]]];
                                                                                Con (SOME (Short «Some»))
                                                                                  [Lit (IntLit 31)];
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit (IntLit 1);
                                                                                   Con (SOME (Short «::»))
                                                                                     [App Opapp
                                                                                        [Var
                                                                                           (Short
                                                                                              «data_to_word_adjust_var»);
                                                                                         Var (Short «v7»)];
                                                                                      Con (SOME (Short «::»))
                                                                                        [App Opapp
                                                                                           [Var
                                                                                              (Short
                                                                                                 «data_to_word_adjust_var»);
                                                                                            Var (Short «v6»)];
                                                                                         Con (SOME (Short «[]»)) []]]];
                                                                                Con (SOME (Short «None»)) []]];
                                                                          Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]];
                             App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]])))))))) -/
def data_to_word_assign_install_v : v :=
  Closure (merge_env from_dataProg_env_127 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v2"))
          (Fun (implode (lit "v4"))
            (Fun (implode (lit "v6"))
              (Fun (implode (lit "v7"))
                (Fun (implode (lit "v8"))
                  (Con none
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_bignumhalt"))),
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                      Ident («namespace».Short (implode (lit "v8")))]],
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
                                                («namespace».Short (implode (lit "Bitmapbuffer")))))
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
                                                            («namespace».Short (implode (lit "Bitmapbufferend")))))
                                                        []],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Var_1")))))
                                                        [Lit (IntLit (int_of_num 1))],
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
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "data_to_word_adjust_var"))),
                                                          Ident («namespace».Short (implode (lit "v8")))]],
                                                  Lit (IntLit (int_of_num 1))]],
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
                                                                    («namespace».Short (implode (lit "Lsr")))))
                                                                []],
                                                          Lit (IntLit (int_of_num 3))],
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
                                                              Ident («namespace».Short (implode (lit "v1")))]]]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "If")))))
                                                    [Con (some («namespace».Short (implode (lit "Lower")))) [],
                                                      Lit (IntLit (int_of_num 3)),
                                                      Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                        [Lit (IntLit (int_of_num 5))],
                                                      Ident («namespace».Short (implode (lit "data_to_word_giveup"))),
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
                                                        [Lit (IntLit (int_of_num 1)),
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_wordProg"))
                                                                («namespace».Short (implode (lit "Lookup")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "from_stackProg"))
                                                                    («namespace».Short (implode (lit "Codebuffer")))))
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
                                                                    («namespace».Short (implode (lit "Op")))))
                                                                [Con (some («namespace».Short (implode (lit "Sub"))))
                                                                    [],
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
                                                                                  (implode (lit "Codebufferend")))))
                                                                            []],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "from_wordProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Var_1")))))
                                                                            [Lit (IntLit (int_of_num 1))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]]],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                                    («namespace».Short (implode (lit "Assign")))))
                                                                [Lit (IntLit (int_of_num 5)),
                                                                  App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "data_to_word_real_addr"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v1")))],
                                                                      App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "data_to_word_adjust_var"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v6")))]]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                                        («namespace».Short (implode (lit "Assign")))))
                                                                    [Lit (IntLit (int_of_num 5)),
                                                                      Con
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
                                                                                  (implode (lit "Load_1")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "from_wordProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Var_1")))))
                                                                                [Lit (IntLit (int_of_num 5))]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "from_wordProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Const_2")))))
                                                                            [Let (some (implode (lit "k")))
                                                                                (App (Arith ast.Sub IntT)
                                                                                  [Let (some (implode (lit "k")))
                                                                                      (App (Arith ast.Sub IntT)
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
                                                                                              App Opapp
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
                                                                                                        (lit "v1")))]],
                                                                                          App Opapp
                                                                                            [Ident
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "from_labProg"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "asm_arch_shift")))),
                                                                                              App Opapp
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
                                                                                                        (lit "v1")))]]])
                                                                                      (If
                                                                                        (App (Test (Compare Lt) IntT)
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "k"))),
                                                                                            Lit
                                                                                              (IntLit (int_of_num 0))])
                                                                                        (Lit (IntLit (int_of_num 0)))
                                                                                        (Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "k"))))),
                                                                                    App Opapp
                                                                                      [Ident
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "from_labProg"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "data_to_word_recordtypeconfigseldeflen_size")))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v1")))]])
                                                                                (If
                                                                                  (App (Test (Compare Lt) IntT)
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "k"))),
                                                                                      Lit (IntLit (int_of_num 0))])
                                                                                  (Lit (IntLit (int_of_num 0)))
                                                                                  (Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "k")))))]]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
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
                                                                                    [Lit (IntLit (int_of_num 5))],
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
                                                                                        [App Opapp
                                                                                            [Ident
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "from_labProg"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "asm_arch_bytes")))),
                                                                                              App Opapp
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
                                                                                                        (lit "v1")))]]],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "[]"))))
                                                                                        []]]]],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "from_wordProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "If")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Lower"))))
                                                                                [],
                                                                              Lit (IntLit (int_of_num 3)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Reg_1"))))
                                                                                [Lit (IntLit (int_of_num 5))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit "data_to_word_giveup"))),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "from_wordProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Skip_1")))))
                                                                                []],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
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
                                                                                            (implode
                                                                                              (lit "from_stackProg"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Bitmapbuffer")))))
                                                                                        []]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "from_wordProg"))
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit "Mustterminate")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "from_wordProg"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Call_1")))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "Some"))))
                                                                                            [Con none
                                                                                                [Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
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
                                                                                                                  "v2")))],
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "[]"))))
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
                                                                                                                      "v4")))]],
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
                                                                                                                      "v5"))),
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v3")))]]]]],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "Some"))))
                                                                                            [Lit
                                                                                                (IntLit
                                                                                                  (int_of_num 31))],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Lit
                                                                                                (IntLit (int_of_num 1)),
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
                                                                                                              "data_to_word_adjust_var"))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v7")))],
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
                                                                                                                  "data_to_word_adjust_var"))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v6")))],
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "[]"))))
                                                                                                        []]]],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "None"))))
                                                                                            []]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "[]"))))
                                                                                    []]]]]]]]]]]]]]]],
                      App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))]]))))))))

/- HOL4: from_dataProg_env_128 = write «data_to_word_assign_install» data_to_word_assign_install_v from_dataProg_env_127 -/
def from_dataProg_env_128 : sem_env v :=
  write (implode (lit "data_to_word_assign_install")) data_to_word_assign_install_v from_dataProg_env_127

/- HOL4: data_to_word_fp_cmp_inst_v =
  Closure (merge_env from_dataProg_env_128 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Long «explorerProg» (Short «Fp_less»))) [],
         Con (SOME (Short «Fpless»)) [Lit (IntLit 3); Lit (IntLit 0); Lit (IntLit 1)]);
        (Pcon (SOME (Long «explorerProg» (Short «Fp_lessequal»))) [],
         Con (SOME (Short «Fplessequal»)) [Lit (IntLit 3); Lit (IntLit 0); Lit (IntLit 1)]);
        (Pcon (SOME (Long «explorerProg» (Short «Fp_greater»))) [],
         Con (SOME (Short «Fpless»)) [Lit (IntLit 3); Lit (IntLit 1); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Fp_greaterequal»))) [],
         Con (SOME (Short «Fplessequal»)) [Lit (IntLit 3); Lit (IntLit 1); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Fp_equal»))) [],
         Con (SOME (Short «Fpequal»)) [Lit (IntLit 3); Lit (IntLit 0); Lit (IntLit 1)])]) -/
def data_to_word_fp_cmp_inst_v : v :=
  Closure (merge_env from_dataProg_env_128 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fp_less"))))) [],
          Con (some («namespace».Short (implode (lit "Fpless"))))
            [Lit (IntLit (int_of_num 3)), Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 1))]),
        (Pcon
            (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fp_lessequal")))))
            [],
          Con (some («namespace».Short (implode (lit "Fplessequal"))))
            [Lit (IntLit (int_of_num 3)), Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 1))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fp_greater")))))
            [],
          Con (some («namespace».Short (implode (lit "Fpless"))))
            [Lit (IntLit (int_of_num 3)), Lit (IntLit (int_of_num 1)), Lit (IntLit (int_of_num 0))]),
        (Pcon
            (some
              («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fp_greaterequal")))))
            [],
          Con (some («namespace».Short (implode (lit "Fplessequal"))))
            [Lit (IntLit (int_of_num 3)), Lit (IntLit (int_of_num 1)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fp_equal")))))
            [],
          Con (some («namespace».Short (implode (lit "Fpequal"))))
            [Lit (IntLit (int_of_num 3)), Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 1))])])

/- HOL4: from_dataProg_env_129 = write «data_to_word_fp_cmp_inst» data_to_word_fp_cmp_inst_v from_dataProg_env_128 -/
def from_dataProg_env_129 : sem_env v :=
  write (implode (lit "data_to_word_fp_cmp_inst")) data_to_word_fp_cmp_inst_v from_dataProg_env_128

/- HOL4: data_to_word_assign_fp_cmp_v =
  Closure (merge_env from_dataProg_env_129 (merge_env from_wordProg_env_403 init_env)) «v3»
    (Fun «v1»
       (Fun «v6»
          (Fun «v4»
             (Fun «v2»
                (Fun «v5»
                   (Fun «v7»
                      (Fun «v8»
                         (If
                            (App (Arith Not BoolT)
                               [App Opapp
                                  [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefhas_fp_ops»));
                                   Var (Short «v1»)]]) (Con NONE [Var (Short «data_to_word_giveup»); Var (Short «v4»)])
                            (If
                               (App (Test Equal IntT)
                                  [App Opapp
                                     [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                      App Opapp
                                        [Var
                                           (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                         Var (Short «v1»)]]; Lit (IntLit 64)])
                               (Con NONE
                                  [App Opapp
                                     [Var (Short «data_to_word_list_seq»);
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                           [Lit (IntLit 3);
                                            Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                              [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                 [Con (SOME (Short «Add»)) [];
                                                  Con (SOME (Short «::»))
                                                    [App Opapp
                                                       [App Opapp
                                                          [Var (Short «data_to_word_real_addr»); Var (Short «v1»)];
                                                        App Opapp
                                                          [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)]];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                          [App Opapp
                                                             [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                              App Opapp
                                                                [Var
                                                                   (Long «from_labProg»
                                                                      (Short
                                                                         «data_to_word_recordtypeconfigseldefarch_width»));
                                                                 Var (Short «v1»)]]]; Con (SOME (Short «[]»)) []]]]]];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                              [Lit (IntLit 5);
                                               Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                                 [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                    [Con (SOME (Short «Add»)) [];
                                                     Con (SOME (Short «::»))
                                                       [App Opapp
                                                          [App Opapp
                                                             [Var (Short «data_to_word_real_addr»); Var (Short «v1»)];
                                                           App Opapp
                                                             [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)]];
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                             [App Opapp
                                                                [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                                 App Opapp
                                                                   [Var
                                                                      (Long «from_labProg»
                                                                         (Short
                                                                            «data_to_word_recordtypeconfigseldefarch_width»));
                                                                    Var (Short «v1»)]]]; Con (SOME (Short «[]»)) []]]]]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «from_wordProg» (Short «Inst_1»)))
                                                 [Con (SOME (Short «Fp»))
                                                    [Con (SOME (Short «Fpmovfromreg»))
                                                       [Lit (IntLit 0); Lit (IntLit 3); Lit (IntLit 3)]]];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «Inst_1»)))
                                                    [Con (SOME (Short «Fp»))
                                                       [Con (SOME (Short «Fpmovfromreg»))
                                                          [Lit (IntLit 1); Lit (IntLit 5); Lit (IntLit 5)]]];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «from_wordProg» (Short «Inst_1»)))
                                                       [Con (SOME (Short «Fp»))
                                                          [App Opapp
                                                             [Var (Short «data_to_word_fp_cmp_inst»); Var (Short «v3»)]]];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                          [App Opapp
                                                             [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                                                           App Opapp
                                                             [App Opapp
                                                                [App Opapp
                                                                   [App Opapp
                                                                      [Var (Short «data_to_word_shiftvar»);
                                                                       Lit (IntLit 64)];
                                                                    Con (SOME (Long «Ast» (Short «Lsl»))) []];
                                                                 Lit (IntLit 3)]; Lit (IntLit 1)]];
                                                        Con (SOME (Short «[]»)) []]]]]]]]; Var (Short «v4»)])
                               (Con NONE
                                  [App Opapp
                                     [Var (Short «data_to_word_list_seq»);
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                           [Lit (IntLit 15);
                                            App Opapp
                                              [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v1»)];
                                               App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)]]];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                              [Lit (IntLit 17);
                                               App Opapp
                                                 [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v1»)];
                                                  App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)]]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                 [Lit (IntLit 11);
                                                  Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                                    [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                       [Con (SOME (Short «Add»)) [];
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                             [Lit (IntLit 15)];
                                                           Con (SOME (Short «::»))
                                                             [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                [App Opapp
                                                                   [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                                    App Opapp
                                                                      [Var
                                                                         (Long «from_labProg»
                                                                            (Short
                                                                               «data_to_word_recordtypeconfigseldefarch_width»));
                                                                       Var (Short «v1»)]]]; Con (SOME (Short «[]»)) []]]]]];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                    [Lit (IntLit 13);
                                                     Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                                       [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                          [Con (SOME (Short «Add»)) [];
                                                           Con (SOME (Short «::»))
                                                             [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                [Lit (IntLit 15)];
                                                              Con (SOME (Short «::»))
                                                                [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                   [App (Arith Mul IntT)
                                                                      [Lit (IntLit 2);
                                                                       App Opapp
                                                                         [Var
                                                                            (Long «from_labProg»
                                                                               (Short «asm_arch_bytes»));
                                                                          App Opapp
                                                                            [Var
                                                                               (Long «from_labProg»
                                                                                  (Short
                                                                                     «data_to_word_recordtypeconfigseldefarch_width»));
                                                                             Var (Short «v1»)]]]];
                                                                 Con (SOME (Short «[]»)) []]]]]];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                       [Lit (IntLit 21);
                                                        Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                                          [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                             [Con (SOME (Short «Add»)) [];
                                                              Con (SOME (Short «::»))
                                                                [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                   [Lit (IntLit 17)];
                                                                 Con (SOME (Short «::»))
                                                                   [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                      [App Opapp
                                                                         [Var
                                                                            (Long «from_labProg»
                                                                               (Short «asm_arch_bytes»));
                                                                          App Opapp
                                                                            [Var
                                                                               (Long «from_labProg»
                                                                                  (Short
                                                                                     «data_to_word_recordtypeconfigseldefarch_width»));
                                                                             Var (Short «v1»)]]];
                                                                    Con (SOME (Short «[]»)) []]]]]];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                          [Lit (IntLit 23);
                                                           Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                                             [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                                [Con (SOME (Short «Add»)) [];
                                                                 Con (SOME (Short «::»))
                                                                   [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                      [Lit (IntLit 17)];
                                                                    Con (SOME (Short «::»))
                                                                      [Con
                                                                         (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                         [App (Arith Mul IntT)
                                                                            [Lit (IntLit 2);
                                                                             App Opapp
                                                                               [Var
                                                                                  (Long «from_labProg»
                                                                                     (Short «asm_arch_bytes»));
                                                                                App Opapp
                                                                                  [Var
                                                                                     (Long «from_labProg»
                                                                                        (Short
                                                                                           «data_to_word_recordtypeconfigseldefarch_width»));
                                                                                   Var (Short «v1»)]]]];
                                                                       Con (SOME (Short «[]»)) []]]]]];
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Long «from_wordProg» (Short «Inst_1»)))
                                                             [Con (SOME (Short «Fp»))
                                                                [Con (SOME (Short «Fpmovfromreg»))
                                                                   [Lit (IntLit 0); Lit (IntLit 13); Lit (IntLit 11)]]];
                                                           Con (SOME (Short «::»))
                                                             [Con (SOME (Long «from_wordProg» (Short «Inst_1»)))
                                                                [Con (SOME (Short «Fp»))
                                                                   [Con (SOME (Short «Fpmovfromreg»))
                                                                      [Lit (IntLit 1); Lit (IntLit 23); Lit (IntLit 21)]]];
                                                              Con (SOME (Short «::»))
                                                                [Con (SOME (Long «from_wordProg» (Short «Inst_1»)))
                                                                   [Con (SOME (Short «Fp»))
                                                                      [App Opapp
                                                                         [Var (Short «data_to_word_fp_cmp_inst»);
                                                                          Var (Short «v3»)]]];
                                                                 Con (SOME (Short «::»))
                                                                   [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                                      [App Opapp
                                                                         [Var (Short «data_to_word_adjust_var»);
                                                                          Var (Short «v2»)];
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
                                                                                         Var (Short «v1»)]]];
                                                                                Con (SOME (Long «Ast» (Short «Lsl»))) []];
                                                                             Lit (IntLit 3)]; Lit (IntLit 1)]];
                                                                    Con (SOME (Short «[]»)) []]]]]]]]]]]];
                                   Var (Short «v4»)])))))))))) -/
def data_to_word_assign_fp_cmp_v : v :=
  Closure (merge_env from_dataProg_env_129 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v6"))
        (Fun (implode (lit "v4"))
          (Fun (implode (lit "v2"))
            (Fun (implode (lit "v5"))
              (Fun (implode (lit "v7"))
                (Fun (implode (lit "v8"))
                  (If
                    (App (Arith ast.Not BoolT)
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldefhas_fp_ops")))),
                            Ident («namespace».Short (implode (lit "v1")))]])
                    (Con none
                      [Ident («namespace».Short (implode (lit "data_to_word_giveup"))),
                        Ident («namespace».Short (implode (lit "v4")))])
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
                                  Ident («namespace».Short (implode (lit "v1")))]],
                          Lit (IntLit (int_of_num 64))])
                      (Con none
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
                                            («namespace».Short (implode (lit "Load_1")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Op")))))
                                            [Con (some («namespace».Short (implode (lit "Add")))) [],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "data_to_word_real_addr"))),
                                                          Ident («namespace».Short (implode (lit "v1")))],
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "data_to_word_adjust_var"))),
                                                          Ident («namespace».Short (implode (lit "v7")))]],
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
                                  Con (some («namespace».Short (implode (lit "::"))))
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
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "data_to_word_real_addr"))),
                                                              Ident («namespace».Short (implode (lit "v1")))],
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "data_to_word_adjust_var"))),
                                                              Ident («namespace».Short (implode (lit "v8")))]],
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
                                                                      Ident («namespace».Short (implode (lit "v1")))]]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Inst_1")))))
                                            [Con (some («namespace».Short (implode (lit "Fp"))))
                                                [Con (some («namespace».Short (implode (lit "Fpmovfromreg"))))
                                                    [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 3)),
                                                      Lit (IntLit (int_of_num 3))]]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Inst_1")))))
                                                [Con (some («namespace».Short (implode (lit "Fp"))))
                                                    [Con (some («namespace».Short (implode (lit "Fpmovfromreg"))))
                                                        [Lit (IntLit (int_of_num 1)), Lit (IntLit (int_of_num 5)),
                                                          Lit (IntLit (int_of_num 5))]]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Inst_1")))))
                                                    [Con (some («namespace».Short (implode (lit "Fp"))))
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "data_to_word_fp_cmp_inst"))),
                                                              Ident («namespace».Short (implode (lit "v3")))]]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Assign")))))
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "data_to_word_adjust_var"))),
                                                              Ident («namespace».Short (implode (lit "v2")))],
                                                          App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "data_to_word_shiftvar"))),
                                                                          Lit (IntLit (int_of_num 64))],
                                                                      Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short (implode (lit "Lsl")))))
                                                                        []],
                                                                  Lit (IntLit (int_of_num 3))],
                                                              Lit (IntLit (int_of_num 1))]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]],
                          Ident («namespace».Short (implode (lit "v4")))])
                      (Con none
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Assign")))))
                                    [Lit (IntLit (int_of_num 15)),
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                              Ident («namespace».Short (implode (lit "v1")))],
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                              Ident («namespace».Short (implode (lit "v7")))]]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Assign")))))
                                        [Lit (IntLit (int_of_num 17)),
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                                  Ident («namespace».Short (implode (lit "v1")))],
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                  Ident («namespace».Short (implode (lit "v8")))]]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Assign")))))
                                            [Lit (IntLit (int_of_num 11)),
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
                                                            [Lit (IntLit (int_of_num 15))],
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
                                                                            («namespace».Long
                                                                              (implode (lit "from_labProg"))
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit
                                                                                    "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v1")))]]],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]]]]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Assign")))))
                                                [Lit (IntLit (int_of_num 13)),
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
                                                                [Lit (IntLit (int_of_num 15))],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                                        («namespace».Short (implode (lit "Const_2")))))
                                                                    [App (Arith ast.Mul IntT)
                                                                        [Lit (IntLit (int_of_num 2)),
                                                                          App Opapp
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
                                                                                      (implode (lit "v1")))]]]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Assign")))))
                                                    [Lit (IntLit (int_of_num 21)),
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
                                                                    [Lit (IntLit (int_of_num 17))],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "from_wordProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Const_2")))))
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
                                                                                      (implode (lit "v1")))]]],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]]]]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Assign")))))
                                                        [Lit (IntLit (int_of_num 23)),
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_wordProg"))
                                                                («namespace».Short (implode (lit "Load_1")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                                    («namespace».Short (implode (lit "Op")))))
                                                                [Con (some («namespace».Short (implode (lit "Add"))))
                                                                    [],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "from_wordProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Var_1")))))
                                                                        [Lit (IntLit (int_of_num 17))],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "from_wordProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Const_2")))))
                                                                            [App (Arith ast.Mul IntT)
                                                                                [Lit (IntLit (int_of_num 2)),
                                                                                  App Opapp
                                                                                    [Ident
                                                                                        («namespace».Long
                                                                                          (implode (lit "from_labProg"))
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "asm_arch_bytes")))),
                                                                                      App Opapp
                                                                                        [Ident
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "from_labProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v1")))]]]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]]]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_wordProg"))
                                                                («namespace».Short (implode (lit "Inst_1")))))
                                                            [Con (some («namespace».Short (implode (lit "Fp"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Short
                                                                        (implode (lit "Fpmovfromreg"))))
                                                                    [Lit (IntLit (int_of_num 0)),
                                                                      Lit (IntLit (int_of_num 13)),
                                                                      Lit (IntLit (int_of_num 11))]]],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                                    («namespace».Short (implode (lit "Inst_1")))))
                                                                [Con (some («namespace».Short (implode (lit "Fp"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short
                                                                            (implode (lit "Fpmovfromreg"))))
                                                                        [Lit (IntLit (int_of_num 1)),
                                                                          Lit (IntLit (int_of_num 23)),
                                                                          Lit (IntLit (int_of_num 21))]]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                                        («namespace».Short (implode (lit "Inst_1")))))
                                                                    [Con (some («namespace».Short (implode (lit "Fp"))))
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit "data_to_word_fp_cmp_inst"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v3")))]]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "from_wordProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Assign")))))
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit "data_to_word_adjust_var"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v2")))],
                                                                          App Opapp
                                                                            [App Opapp
                                                                                [App Opapp
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "data_to_word_shiftvar"))),
                                                                                          App Opapp
                                                                                            [Ident
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "from_labProg"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "asm_arch_width_bits")))),
                                                                                              App Opapp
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
                                                                                                        (lit "v1")))]]],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode (lit "Lsl")))))
                                                                                        []],
                                                                                  Lit (IntLit (int_of_num 3))],
                                                                              Lit (IntLit (int_of_num 1))]],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]]]]]]]]]]],
                          Ident («namespace».Short (implode (lit "v4")))]))))))))))

/- HOL4: from_dataProg_env_130 = write «data_to_word_assign_fp_cmp» data_to_word_assign_fp_cmp_v from_dataProg_env_129 -/
def from_dataProg_env_130 : sem_env v :=
  write (implode (lit "data_to_word_assign_fp_cmp")) data_to_word_assign_fp_cmp_v from_dataProg_env_129

/- HOL4: data_to_word_fp_top_inst_v =
  Closure (merge_env from_dataProg_env_130 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Con (SOME (Short «Fpfma»)) [Lit (IntLit 0); Lit (IntLit 1); Lit (IntLit 2)]) -/
def data_to_word_fp_top_inst_v : v :=
  Closure (merge_env from_dataProg_env_130 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Short (implode (lit "Fpfma"))))
      [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 1)), Lit (IntLit (int_of_num 2))])

/- HOL4: from_dataProg_env_131 = write «data_to_word_fp_top_inst» data_to_word_fp_top_inst_v from_dataProg_env_130 -/
def from_dataProg_env_131 : sem_env v :=
  write (implode (lit "data_to_word_fp_top_inst")) data_to_word_fp_top_inst_v from_dataProg_env_130

end from_dataProg
