import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg1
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

/- HOL4: data_to_word_assign_build_v =
  Closure (merge_env from_dataProg_env_73 (merge_env from_wordProg_env_403 init_env)) «v4»
    (Fun «v9»
       (Fun «v6»
          (Fun «v5»
             (Fun «v7»
                (Fun «v8»
                   (Mat
                      (App Opapp
                         [App Opapp [Var (Short «data_to_word_const_parts_to_words»); Var (Short «v4»)];
                          Var (Short «v8»)])
                      [(Pcon (SOME (Short «None»)) [],Con NONE [Var (Short «data_to_word_giveup»); Var (Short «v6»)]);
                       (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                        Mat (Var (Short «v3»))
                          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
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
                                           Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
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
                                                          Var (Short «v4»)];
                                                       App Opapp
                                                         [Var (Long «from_labProg» (Short «asm_arch_shift»));
                                                          App Opapp
                                                            [Var
                                                               (Long «from_labProg»
                                                                  (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                             Var (Short «v4»)]]])
                                                   (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                      (Lit (IntLit 0)) (Var (Short «k»)))]]];
                                        Con (SOME (Short «::»))
                                          [App Opapp
                                             [App Opapp
                                                [App Opapp
                                                   [App Opapp
                                                      [App Opapp
                                                         [Var (Short «data_to_word_storeanyconsts»);
                                                          App Opapp
                                                            [Var (Short «data_to_word_adjust_var»); Var (Short «v5»)]];
                                                       Lit (IntLit 1)]; Lit (IntLit 3)]; Var (Short «v1»)];
                                              Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]]; Var (Short «v6»)])])])))))) -/
def data_to_word_assign_build_v : v :=
  Closure (merge_env from_dataProg_env_73 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v9"))
      (Fun (implode (lit "v6"))
        (Fun (implode (lit "v5"))
          (Fun (implode (lit "v7"))
            (Fun (implode (lit "v8"))
              (Mat
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "data_to_word_const_parts_to_words"))),
                        Ident («namespace».Short (implode (lit "v4")))],
                    Ident («namespace».Short (implode (lit "v8")))])
                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                    Con none
                      [Ident («namespace».Short (implode (lit "data_to_word_giveup"))),
                        Ident («namespace».Short (implode (lit "v6")))]),
                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                    Mat (Ident («namespace».Short (implode (lit "v3"))))
                      [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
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
                                                                      («namespace».Long (implode (lit "from_stackProg"))
                                                                        («namespace».Short (implode (lit "Currheap")))))
                                                                    []],
                                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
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
                                                                Ident («namespace».Short (implode (lit "v4")))],
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode (lit "asm_arch_shift")))),
                                                                App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "from_labProg"))
                                                                        («namespace».Short
                                                                          (implode
                                                                            (lit
                                                                              "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                    Ident («namespace».Short (implode (lit "v4")))]]])
                                                        (If
                                                          (App (Test (Compare Lt) IntT)
                                                            [Ident («namespace».Short (implode (lit "k"))),
                                                              Lit (IntLit (int_of_num 0))])
                                                          (Lit (IntLit (int_of_num 0)))
                                                          (Ident («namespace».Short (implode (lit "k")))))]]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "data_to_word_storeanyconsts"))),
                                                                  App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "data_to_word_adjust_var"))),
                                                                      Ident («namespace».Short (implode (lit "v5")))]],
                                                              Lit (IntLit (int_of_num 1))],
                                                          Lit (IntLit (int_of_num 3))],
                                                      Ident («namespace».Short (implode (lit "v1")))],
                                                  Ident («namespace».Short (implode (lit "v2")))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              Ident («namespace».Short (implode (lit "v6")))])])]))))))

/- HOL4: from_dataProg_env_74 = write «data_to_word_assign_build» data_to_word_assign_build_v from_dataProg_env_73 -/
def from_dataProg_env_74 : sem_env v :=
  write (implode (lit "data_to_word_assign_build")) data_to_word_assign_build_v from_dataProg_env_73

/- HOL4: data_to_word_bignumhalt_v =
  Closure (merge_env from_dataProg_env_74 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Con (SOME (Long «from_wordProg» (Short «If»)))
       [Con (SOME (Short «Test»)) []; Var (Short «v1»); Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)];
        Con (SOME (Long «from_wordProg» (Short «Skip_1»))) []; Var (Short «data_to_word_giveup»)]) -/
def data_to_word_bignumhalt_v : v :=
  Closure (merge_env from_dataProg_env_74 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "If")))))
      [Con (some («namespace».Short (implode (lit "Test")))) [], Ident («namespace».Short (implode (lit "v1"))),
        Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 1))],
        Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Skip_1"))))) [],
        Ident («namespace».Short (implode (lit "data_to_word_giveup")))])

/- HOL4: from_dataProg_env_75 = write «data_to_word_bignumhalt» data_to_word_bignumhalt_v from_dataProg_env_74 -/
def from_dataProg_env_75 : sem_env v :=
  write (implode (lit "data_to_word_bignumhalt")) data_to_word_bignumhalt_v from_dataProg_env_74

/- HOL4: data_to_word_allocvar_v =
  Closure (merge_env from_dataProg_env_75 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (App Opapp
             [Var (Short «data_to_word_list_seq»);
              Con (SOME (Short «::»))
                [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                   [Lit (IntLit 1);
                    Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                      [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                       Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)];
                       Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)]]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «from_wordProg» (Short «If»)))
                      [Con (SOME (Short «Lower»)) []; Lit (IntLit 1); Con (SOME (Short «Imm_1»)) [Var (Short «v2»)];
                       Con (SOME (Long «from_wordProg» (Short «Assign»)))
                         [Lit (IntLit 1);
                          Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                            [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                             Con (SOME (Long «from_wordProg» (Short «Op»)))
                               [Con (SOME (Short «Add»)) [];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)];
                                      Con (SOME (Short «[]»)) []]]];
                             Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                               [App Opapp
                                  [Var (Long «from_labProg» (Short «asm_arch_shift»));
                                   App Opapp
                                     [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                      Var (Short «v1»)]]]]];
                       Con (SOME (Long «from_wordProg» (Short «Assign»)))
                         [Lit (IntLit 1); Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit (-1))]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                         [Lit (IntLit 3);
                          Con (SOME (Long «from_wordProg» (Short «Op»)))
                            [Con (SOME (Short «Sub»)) [];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                                  [Con (SOME (Long «from_stackProg» (Short «Triggergc»))) []];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                                     [Con (SOME (Long «from_stackProg» (Short «Nextfree»))) []];
                                   Con (SOME (Short «[]»)) []]]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_wordProg» (Short «If»)))
                            [Con (SOME (Short «Lower»)) []; Lit (IntLit 3); Con (SOME (Short «Reg_1»)) [Lit (IntLit 1)];
                             App Opapp
                               [Var (Short «data_to_word_list_seq»);
                                Con (SOME (Short «::»))
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «data_to_word_silentffi»); Var (Short «v1»)];
                                         Lit (IntLit 3)];
                                      Con NONE
                                        [App Opapp
                                           [Var (Short «fst»);
                                            App Opapp [Var (Short «data_to_word_adjust_sets»); Var (Short «v3»)]];
                                         App Opapp
                                           [App Opapp
                                              [App Opapp [Var (Short «sptree_insert_1»); Lit (IntLit 1)]; Con NONE []];
                                            App Opapp
                                              [Var (Short «snd»);
                                               App Opapp [Var (Short «data_to_word_adjust_sets»); Var (Short «v3»)]]]]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Alloc»)))
                                        [Lit (IntLit 1);
                                         App Opapp [Var (Short «data_to_word_adjust_sets»); Var (Short «v3»)]];
                                      Con (SOME (Short «::»))
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp [Var (Short «data_to_word_silentffi»); Var (Short «v1»)];
                                               Lit (IntLit 3)];
                                            App Opapp [Var (Short «data_to_word_adjust_sets»); Var (Short «v3»)]];
                                         Con (SOME (Short «[]»)) []]]]];
                             Con (SOME (Long «from_wordProg» (Short «Skip_1»))) []]; Con (SOME (Short «[]»)) []]]]]]))) -/
def data_to_word_allocvar_v : v :=
  Closure (merge_env from_dataProg_env_75 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (App Opapp
          [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
            Con (some («namespace».Short (implode (lit "::"))))
              [Con
                  (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                  [Lit (IntLit (int_of_num 1)),
                    Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg"))
                          («namespace».Short (implode (lit "Shift_2")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsr"))))) [],
                        Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Var_1")))))
                          [Lit (IntLit (int_of_num 1))],
                        Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Const_2")))))
                          [Lit (IntLit (int_of_num 1))]]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con
                      (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "If")))))
                      [Con (some («namespace».Short (implode (lit "Lower")))) [], Lit (IntLit (int_of_num 1)),
                        Con (some («namespace».Short (implode (lit "Imm_1"))))
                          [Ident («namespace».Short (implode (lit "v2")))],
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
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsl")))))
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
                                              [Lit (IntLit (int_of_num 1))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Const_2")))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_labProg"))
                                            («namespace».Short (implode (lit "asm_arch_shift")))),
                                        App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short
                                                  (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                            Ident («namespace».Short (implode (lit "v1")))]]]]],
                        Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Assign")))))
                          [Lit (IntLit (int_of_num 1)),
                            Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Const_2")))))
                              [Lit (IntLit (-int_of_num 1))]]],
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
                                              («namespace».Short (implode (lit "Triggergc")))))
                                          []],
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
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "If")))))
                              [Con (some («namespace».Short (implode (lit "Lower")))) [], Lit (IntLit (int_of_num 3)),
                                Con (some («namespace».Short (implode (lit "Reg_1")))) [Lit (IntLit (int_of_num 1))],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "data_to_word_silentffi"))),
                                                    Ident («namespace».Short (implode (lit "v1")))],
                                                Lit (IntLit (int_of_num 3))],
                                            Con none
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "fst"))),
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "data_to_word_adjust_sets"))),
                                                        Ident («namespace».Short (implode (lit "v3")))]],
                                                App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                            Lit (IntLit (int_of_num 1))],
                                                        Con none []],
                                                    App Opapp
                                                      [Ident («namespace».Short (implode (lit "snd"))),
                                                        App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "data_to_word_adjust_sets"))),
                                                            Ident («namespace».Short (implode (lit "v3")))]]]]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Alloc")))))
                                              [Lit (IntLit (int_of_num 1)),
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "data_to_word_adjust_sets"))),
                                                    Ident («namespace».Short (implode (lit "v3")))]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "data_to_word_silentffi"))),
                                                            Ident («namespace».Short (implode (lit "v1")))],
                                                        Lit (IntLit (int_of_num 3))],
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "data_to_word_adjust_sets"))),
                                                        Ident («namespace».Short (implode (lit "v3")))]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Skip_1")))))
                                  []],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]])))

/- HOL4: from_dataProg_env_76 = write «data_to_word_allocvar» data_to_word_allocvar_v from_dataProg_env_75 -/
def from_dataProg_env_76 : sem_env v :=
  write (implode (lit "data_to_word_allocvar")) data_to_word_allocvar_v from_dataProg_env_75

/- HOL4: data_to_word_maxout_bits_code_v =
  Closure (merge_env from_dataProg_env_76 (merge_env from_wordProg_env_403 init_env)) «v4»
    (Fun «v2»
       (Fun «v1»
          (Fun «v3»
             (Con (SOME (Long «from_wordProg» (Short «If»)))
                [Con (SOME (Short «Lower»)) []; Var (Short «v3»);
                 Con (SOME (Short «Imm_1»))
                   [Let (SOME «k»)
                      (App (Arith Sub IntT)
                         [App Opapp [App Opapp [Var (Short «exp»); Lit (IntLit 2)]; Var (Short «v4»)]; Lit (IntLit 1)])
                      (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                         (Var (Short «k»)))];
                 Con (SOME (Long «from_wordProg» (Short «Assign»)))
                   [Var (Short «v1»);
                    Con (SOME (Long «from_wordProg» (Short «Op»)))
                      [Con (SOME (Short «Or»)) [];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Var (Short «v1»)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                               [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Var (Short «v3»)];
                                Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Var (Short «v2»)]];
                             Con (SOME (Short «[]»)) []]]]];
                 Con (SOME (Long «from_wordProg» (Short «Assign»)))
                   [Var (Short «v1»);
                    Con (SOME (Long «from_wordProg» (Short «Op»)))
                      [Con (SOME (Short «Or»)) [];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Var (Short «v1»)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                               [App Opapp
                                  [App Opapp
                                     [Var (Short «data_to_word_all_ones»);
                                      App (Arith Add IntT) [Var (Short «v2»); Var (Short «v4»)]]; Var (Short «v2»)]];
                             Con (SOME (Short «[]»)) []]]]]])))) -/
def data_to_word_maxout_bits_code_v : v :=
  Closure (merge_env from_dataProg_env_76 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v1"))
        (Fun (implode (lit "v3"))
          (Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "If")))))
            [Con (some («namespace».Short (implode (lit "Lower")))) [], Ident («namespace».Short (implode (lit "v3"))),
              Con (some («namespace».Short (implode (lit "Imm_1"))))
                [Let (some (implode (lit "k")))
                    (App (Arith ast.Sub IntT)
                      [App Opapp
                          [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                            Ident («namespace».Short (implode (lit "v4")))],
                        Lit (IntLit (int_of_num 1))])
                    (If
                      (App (Test (Compare Lt) IntT)
                        [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                      (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
              Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                [Ident («namespace».Short (implode (lit "v1"))),
                  Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Op")))))
                    [Con (some («namespace».Short (implode (lit "Or")))) [],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Var_1")))))
                            [Ident («namespace».Short (implode (lit "v1")))],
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
                                    [Ident («namespace».Short (implode (lit "v3")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Const_2")))))
                                    [Ident («namespace».Short (implode (lit "v2")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
              Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                [Ident («namespace».Short (implode (lit "v1"))),
                  Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Op")))))
                    [Con (some («namespace».Short (implode (lit "Or")))) [],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Var_1")))))
                            [Ident («namespace».Short (implode (lit "v1")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Const_2")))))
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "data_to_word_all_ones"))),
                                          App (Arith ast.Add IntT)
                                            [Ident («namespace».Short (implode (lit "v2"))),
                                              Ident («namespace».Short (implode (lit "v4")))]],
                                      Ident («namespace».Short (implode (lit "v2")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]]))))

/- HOL4: from_dataProg_env_77 =
  write «data_to_word_maxout_bits_code» data_to_word_maxout_bits_code_v from_dataProg_env_76 -/
def from_dataProg_env_77 : sem_env v :=
  write (implode (lit "data_to_word_maxout_bits_code")) data_to_word_maxout_bits_code_v from_dataProg_env_76

/- HOL4: data_to_word_make_ptr_bits_code_v =
  Closure (merge_env from_dataProg_env_77 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v4»
       (Fun «v3»
          (Fun «v2»
             (App Opapp
                [Var (Short «data_to_word_list_seq»);
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                      [Var (Short «v2»);
                       Con (SOME (Long «from_wordProg» (Short «Op»)))
                         [Con (SOME (Short «Or»)) [];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                  [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                   Con (SOME (Long «from_wordProg» (Short «Op»)))
                                     [Con (SOME (Short «Sub»)) [];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                                           [Con (SOME (Long «from_stackProg» (Short «Nextfree»))) []];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                                              [Con (SOME (Long «from_stackProg» (Short «Currheap»))) []];
                                            Con (SOME (Short «[]»)) []]]];
                                   Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                     [Let (SOME «k»)
                                        (App (Arith Sub IntT)
                                           [App Opapp
                                              [Var (Long «from_stackProg» (Short «data_to_word_shift_length»));
                                               Var (Short «v1»)];
                                            App Opapp
                                              [Var (Long «from_labProg» (Short «asm_arch_shift»));
                                               App Opapp
                                                 [Var
                                                    (Long «from_labProg»
                                                       (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                  Var (Short «v1»)]]])
                                        (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                           (Lit (IntLit 0)) (Var (Short «k»)))]]; Con (SOME (Short «[]»)) []]]]];
                    Con (SOME (Short «::»))
                      [App Opapp
                         [App Opapp
                            [App Opapp
                               [App Opapp
                                  [Var (Short «data_to_word_maxout_bits_code»);
                                   App Opapp
                                     [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldeftag_bits»));
                                      Var (Short «v1»)]];
                                App (Arith Add IntT)
                                  [Lit (IntLit 1);
                                   App Opapp
                                     [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldeflen_bits»));
                                      Var (Short «v1»)]]]; Var (Short «v2»)]; Var (Short «v4»)];
                       Con (SOME (Short «::»))
                         [App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp
                                     [Var (Short «data_to_word_maxout_bits_code»);
                                      App Opapp
                                        [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldeflen_bits»));
                                         Var (Short «v1»)]]; Lit (IntLit 1)]; Var (Short «v2»)]; Var (Short «v3»)];
                          Con (SOME (Short «[]»)) []]]]])))) -/
def data_to_word_make_ptr_bits_code_v : v :=
  Closure (merge_env from_dataProg_env_77 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v2"))
          (App Opapp
            [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                    [Ident («namespace».Short (implode (lit "v2"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Op")))))
                        [Con (some («namespace».Short (implode (lit "Or")))) [],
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
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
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
                                                        («namespace».Short (implode (lit "asm_arch_shift")))),
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "from_labProg"))
                                                            («namespace».Short
                                                              (implode
                                                                (lit
                                                                  "data_to_word_recordtypeconfigseldefarch_width")))),
                                                        Ident («namespace».Short (implode (lit "v1")))]]])
                                            (If
                                              (App (Test (Compare Lt) IntT)
                                                [Ident («namespace».Short (implode (lit "k"))),
                                                  Lit (IntLit (int_of_num 0))])
                                              (Lit (IntLit (int_of_num 0)))
                                              (Ident («namespace».Short (implode (lit "k")))))]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "data_to_word_maxout_bits_code"))),
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short
                                                (implode (lit "data_to_word_recordtypeconfigseldeftag_bits")))),
                                          Ident («namespace».Short (implode (lit "v1")))]],
                                  App (Arith ast.Add IntT)
                                    [Lit (IntLit (int_of_num 1)),
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short
                                                (implode (lit "data_to_word_recordtypeconfigseldeflen_bits")))),
                                          Ident («namespace».Short (implode (lit "v1")))]]],
                              Ident («namespace».Short (implode (lit "v2")))],
                          Ident («namespace».Short (implode (lit "v4")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "data_to_word_maxout_bits_code"))),
                                          App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short
                                                    (implode (lit "data_to_word_recordtypeconfigseldeflen_bits")))),
                                              Ident («namespace».Short (implode (lit "v1")))]],
                                      Lit (IntLit (int_of_num 1))],
                                  Ident («namespace».Short (implode (lit "v2")))],
                              Ident («namespace».Short (implode (lit "v3")))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]))))

/- HOL4: from_dataProg_env_78 =
  write «data_to_word_make_ptr_bits_code» data_to_word_make_ptr_bits_code_v from_dataProg_env_77 -/
def from_dataProg_env_78 : sem_env v :=
  write (implode (lit "data_to_word_make_ptr_bits_code")) data_to_word_make_ptr_bits_code_v from_dataProg_env_77

/- HOL4: data_to_word_assign_consextend_v =
  Closure (merge_env from_dataProg_env_78 (merge_env from_wordProg_env_403 init_env)) «v13»
    (Fun «v17»
       (Fun «v15»
          (Fun «v14»
             (Fun «v16»
                (Fun «v18»
                   (Fun «v12»
                      (Mat (Var (Short «v12»))
                         [(Pcon (SOME (Short «[]»)) [],
                           Con NONE [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) []; Var (Short «v15»)]);
                          (Pcon (SOME (Short «::»)) [Pvar «v11»; Pvar «v10»],
                           Mat (Var (Short «v10»))
                             [(Pcon (SOME (Short «[]»)) [],
                               Con NONE [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) []; Var (Short «v15»)]);
                              (Pcon (SOME (Short «::»)) [Pvar «v9»; Pvar «v8»],
                               Mat (Var (Short «v8»))
                                 [(Pcon (SOME (Short «[]»)) [],
                                   Con NONE [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) []; Var (Short «v15»)]);
                                  (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                                   Mat (Var (Short «v6»))
                                     [(Pcon (SOME (Short «[]»)) [],
                                       Con NONE
                                         [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) []; Var (Short «v15»)]);
                                      (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
                                       Mat
                                         (App Opapp
                                            [App Opapp
                                               [App Opapp [Var (Short «data_to_word_encode_header»); Var (Short «v13»)];
                                                App (Arith Mul IntT) [Lit (IntLit 4); Var (Short «v18»)]];
                                             Lit (IntLit 0)])
                                         [(Pcon (SOME (Short «None»)) [],
                                           Con NONE [Var (Short «data_to_word_giveup»); Var (Short «v15»)]);
                                          (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                           Let (SOME «v2»)
                                             (App Opapp
                                                [App Opapp
                                                   [Var (Short «min»);
                                                    App Opapp
                                                      [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                                                       App Opapp
                                                         [Var
                                                            (Long «from_labProg»
                                                               (Short «data_to_word_recordtypeconfigseldeflen_size»));
                                                          Var (Short «v13»)]]];
                                                 App (Arith (Div RoundDown) IntT)
                                                   [App Opapp
                                                      [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                                                       App Opapp
                                                         [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                          App Opapp
                                                            [Var
                                                               (Long «from_labProg»
                                                                  (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                             Var (Short «v13»)]]]; Lit (IntLit 16)]])
                                             (Let (SOME «v1»)
                                                (Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                                   [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                                    Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                      [App Opapp
                                                         [Var (Short «data_to_word_adjust_var»); Var (Short «v5»)]];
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
                                                                         Var (Short «v13»)]];
                                                                   App Opapp
                                                                     [Var
                                                                        (Long «from_labProg»
                                                                           (Short
                                                                              «data_to_word_recordtypeconfigseldeflen_size»));
                                                                      Var (Short «v13»)]])
                                                               (If
                                                                  (App (Test (Compare Lt) IntT)
                                                                     [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                                  (Var (Short «k»))); Lit (IntLit 1)])
                                                         (If
                                                            (App (Test (Compare Lt) IntT)
                                                               [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                            (Var (Short «k»)))]])
                                                (Con NONE
                                                   [App Opapp
                                                      [Var (Short «data_to_word_list_seq»);
                                                       Con (SOME (Short «::»))
                                                         [App Opapp
                                                            [Var (Short «data_to_word_bignumhalt»);
                                                             App Opapp
                                                               [Var (Short «data_to_word_adjust_var»); Var (Short «v5»)]];
                                                          Con (SOME (Short «::»))
                                                            [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                               [Lit (IntLit 1);
                                                                Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                  [App Opapp
                                                                     [Var (Short «data_to_word_adjust_var»);
                                                                      Var (Short «v5»)]]];
                                                             Con (SOME (Short «::»))
                                                               [App Opapp
                                                                  [App Opapp
                                                                     [App Opapp
                                                                        [Var (Short «data_to_word_allocvar»);
                                                                         Var (Short «v13»)]; Var (Short «v2»)];
                                                                   App Opapp
                                                                     [App Opapp
                                                                        [Var
                                                                           (Long «from_wordProg»
                                                                              (Short «sptree_list_insert»));
                                                                         Var (Short «v12»)];
                                                                      App Opapp
                                                                        [Var (Short «data_to_word_get_names»);
                                                                         Var (Short «v16»)]]];
                                                                Con (SOME (Short «::»))
                                                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                                     [Lit (IntLit 1);
                                                                      Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                                                                        [Con
                                                                           (SOME
                                                                              (Long «from_stackProg» (Short «Nextfree»)))
                                                                           []]];
                                                                   Con (SOME (Short «::»))
                                                                     [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                                        [Lit (IntLit 5);
                                                                         Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                                           [Con (SOME (Short «Or»)) [];
                                                                            Con (SOME (Short «::»))
                                                                              [Var (Short «v1»);
                                                                               Con (SOME (Short «::»))
                                                                                 [Con
                                                                                    (SOME
                                                                                       (Long «from_wordProg»
                                                                                          (Short «Const_2»)))
                                                                                    [Var (Short «v3»)];
                                                                                  Con (SOME (Short «[]»)) []]]]];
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
                                                                                     Var (Short «v5»)]];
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
                                                                                 [Var (Short «v18»)]];
                                                                            Con (SOME (Short «::»))
                                                                              [App Opapp
                                                                                 [App Opapp
                                                                                    [App Opapp
                                                                                       [App Opapp
                                                                                          [Var
                                                                                             (Short
                                                                                                «data_to_word_storeeach»);
                                                                                           Var (Short «v13»)];
                                                                                        Lit (IntLit 1)];
                                                                                     Con (SOME (Short «::»))
                                                                                       [Lit (IntLit 5);
                                                                                        App Opapp
                                                                                          [App Opapp
                                                                                             [Var
                                                                                                (Long «List»
                                                                                                   (Short «map»));
                                                                                              Var
                                                                                                (Short
                                                                                                   «data_to_word_adjust_var»)];
                                                                                           Var (Short «v4»)]]];
                                                                                  Lit (IntLit 0)];
                                                                               Con (SOME (Short «::»))
                                                                                 [App Opapp
                                                                                    [App Opapp
                                                                                       [App Opapp
                                                                                          [App Opapp
                                                                                             [Var
                                                                                                (Short
                                                                                                   «data_to_word_make_ptr_bits_code»);
                                                                                              Var (Short «v13»)];
                                                                                           Lit (IntLit 9)];
                                                                                        Lit (IntLit 7)]; Lit (IntLit 3)];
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
                                                                                                [Lit (IntLit 1)];
                                                                                              Con (SOME (Short «::»))
                                                                                                [Con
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
                                                                                                               «asm_arch_bytes»));
                                                                                                       App Opapp
                                                                                                         [Var
                                                                                                            (Long
                                                                                                               «from_labProg»
                                                                                                               (Short
                                                                                                                  «data_to_word_recordtypeconfigseldefarch_width»));
                                                                                                          Var
                                                                                                            (Short «v13»)]]];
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
                                                                                                               (Short
                                                                                                                  «Lsl»)))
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
                                                                                                                     «v13»)]]]];
                                                                                                    Con
                                                                                                      (SOME (Short «[]»))
                                                                                                      []]]]]];
                                                                                     Con (SOME (Short «::»))
                                                                                       [Con
                                                                                          (SOME
                                                                                             (Long «from_wordProg»
                                                                                                (Short «Assign»)))
                                                                                          [Lit (IntLit 15);
                                                                                           Con
                                                                                             (SOME
                                                                                                (Long «from_wordProg»
                                                                                                   (Short «Var_1»)))
                                                                                             [App Opapp
                                                                                                [Var
                                                                                                   (Short
                                                                                                      «data_to_word_adjust_var»);
                                                                                                 Var (Short «v7»)]]];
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
                                                                                                [Con
                                                                                                   (SOME (Short «Add»))
                                                                                                   [];
                                                                                                 Con (SOME (Short «::»))
                                                                                                   [Con
                                                                                                      (SOME
                                                                                                         (Long
                                                                                                            «from_wordProg»
                                                                                                            (Short
                                                                                                               «Var_1»)))
                                                                                                      [Lit (IntLit 1)];
                                                                                                    Con
                                                                                                      (SOME (Short «::»))
                                                                                                      [Con
                                                                                                         (SOME
                                                                                                            (Long
                                                                                                               «from_wordProg»
                                                                                                               (Short
                                                                                                                  «Const_2»)))
                                                                                                         [App
                                                                                                            (Arith Mul
                                                                                                               IntT)
                                                                                                            [App Opapp
                                                                                                               [Var
                                                                                                                  (Long
                                                                                                                     «from_labProg»
                                                                                                                     (Short
                                                                                                                        «asm_arch_bytes»));
                                                                                                                App
                                                                                                                  Opapp
                                                                                                                  [Var
                                                                                                                     (Long
                                                                                                                        «from_labProg»
                                                                                                                        (Short
                                                                                                                           «data_to_word_recordtypeconfigseldefarch_width»));
                                                                                                                   Var
                                                                                                                     (Short
                                                                                                                        «v13»)]];
                                                                                                             App
                                                                                                               (Arith
                                                                                                                  Add
                                                                                                                  IntT)
                                                                                                               [App
                                                                                                                  Opapp
                                                                                                                  [Var
                                                                                                                     (Long
                                                                                                                        «List»
                                                                                                                        (Short
                                                                                                                           «length»));
                                                                                                                   Var
                                                                                                                     (Short
                                                                                                                        «v4»)];
                                                                                                                Lit
                                                                                                                  (IntLit
                                                                                                                     1)]]];
                                                                                                       Con
                                                                                                         (SOME
                                                                                                            (Short «[]»))
                                                                                                         []]]]];
                                                                                           Con (SOME (Short «::»))
                                                                                             [Con
                                                                                                (SOME
                                                                                                   (Long «from_wordProg»
                                                                                                      (Short «Assign»)))
                                                                                                [Lit (IntLit 11);
                                                                                                 Con
                                                                                                   (SOME
                                                                                                      (Long
                                                                                                         «from_wordProg»
                                                                                                         (Short «Op»)))
                                                                                                   [Con
                                                                                                      (SOME
                                                                                                         (Short «Add»))
                                                                                                      [];
                                                                                                    Con
                                                                                                      (SOME (Short «::»))
                                                                                                      [App Opapp
                                                                                                         [App Opapp
                                                                                                            [Var
                                                                                                               (Short
                                                                                                                  «data_to_word_real_addr»);
                                                                                                             Var
                                                                                                               (Short
                                                                                                                  «v13»)];
                                                                                                          App Opapp
                                                                                                            [Var
                                                                                                               (Short
                                                                                                                  «data_to_word_adjust_var»);
                                                                                                             Var
                                                                                                               (Short
                                                                                                                  «v11»)]];
                                                                                                       Con
                                                                                                         (SOME
                                                                                                            (Short «::»))
                                                                                                         [Con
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
                                                                                                                        «asm_arch_bytes»));
                                                                                                                App
                                                                                                                  Opapp
                                                                                                                  [Var
                                                                                                                     (Long
                                                                                                                        «from_labProg»
                                                                                                                        (Short
                                                                                                                           «data_to_word_recordtypeconfigseldefarch_width»));
                                                                                                                   Var
                                                                                                                     (Short
                                                                                                                        «v13»)]]];
                                                                                                          Con
                                                                                                            (SOME
                                                                                                               (Short
                                                                                                                  «::»))
                                                                                                            [App Opapp
                                                                                                               [App
                                                                                                                  Opapp
                                                                                                                  [App
                                                                                                                     Opapp
                                                                                                                     [App
                                                                                                                        Opapp
                                                                                                                        [Var
                                                                                                                           (Short
                                                                                                                              «data_to_word_shiftvar»);
                                                                                                                         App
                                                                                                                           Opapp
                                                                                                                           [Var
                                                                                                                              (Long
                                                                                                                                 «from_labProg»
                                                                                                                                 (Short
                                                                                                                                    «asm_arch_width_bits»));
                                                                                                                            App
                                                                                                                              Opapp
                                                                                                                              [Var
                                                                                                                                 (Long
                                                                                                                                    «from_labProg»
                                                                                                                                    (Short
                                                                                                                                       «data_to_word_recordtypeconfigseldefarch_width»));
                                                                                                                               Var
                                                                                                                                 (Short
                                                                                                                                    «v13»)]]];
                                                                                                                      Con
                                                                                                                        (SOME
                                                                                                                           (Long
                                                                                                                              «Ast»
                                                                                                                              (Short
                                                                                                                                 «Lsl»)))
                                                                                                                        []];
                                                                                                                   App
                                                                                                                     Opapp
                                                                                                                     [Var
                                                                                                                        (Short
                                                                                                                           «data_to_word_adjust_var»);
                                                                                                                      Var
                                                                                                                        (Short
                                                                                                                           «v9»)]];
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
                                                                                                                           (Long
                                                                                                                              «from_labProg»
                                                                                                                              (Short
                                                                                                                                 «asm_arch_shift»));
                                                                                                                         App
                                                                                                                           Opapp
                                                                                                                           [Var
                                                                                                                              (Long
                                                                                                                                 «from_labProg»
                                                                                                                                 (Short
                                                                                                                                    «data_to_word_recordtypeconfigseldefarch_width»));
                                                                                                                            Var
                                                                                                                              (Short
                                                                                                                                 «v13»)]];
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
                                                                                                                     «[]»))
                                                                                                               []]]]]];
                                                                                              Con (SOME (Short «::»))
                                                                                                [Con
                                                                                                   (SOME
                                                                                                      (Long
                                                                                                         «from_wordProg»
                                                                                                         (Short «If»)))
                                                                                                   [Con
                                                                                                      (SOME
                                                                                                         (Short «Test»))
                                                                                                      [];
                                                                                                    Lit (IntLit 15);
                                                                                                    Con
                                                                                                      (SOME
                                                                                                         (Short «Reg_1»))
                                                                                                      [Lit (IntLit 15)];
                                                                                                    Con
                                                                                                      (SOME
                                                                                                         (Long
                                                                                                            «from_wordProg»
                                                                                                            (Short
                                                                                                               «Assign»)))
                                                                                                      [App Opapp
                                                                                                         [Var
                                                                                                            (Short
                                                                                                               «data_to_word_adjust_var»);
                                                                                                          Var
                                                                                                            (Short «v14»)];
                                                                                                       Con
                                                                                                         (SOME
                                                                                                            (Long
                                                                                                               «from_wordProg»
                                                                                                               (Short
                                                                                                                  «Var_1»)))
                                                                                                         [Lit (IntLit 3)]];
                                                                                                    App Opapp
                                                                                                      [Var
                                                                                                         (Short
                                                                                                            «data_to_word_list_seq»);
                                                                                                       Con
                                                                                                         (SOME
                                                                                                            (Short «::»))
                                                                                                         [Con
                                                                                                            (SOME
                                                                                                               (Long
                                                                                                                  «from_wordProg»
                                                                                                                  (Short
                                                                                                                     «Mustterminate»)))
                                                                                                            [Con
                                                                                                               (SOME
                                                                                                                  (Long
                                                                                                                     «from_wordProg»
                                                                                                                     (Short
                                                                                                                        «Call_1»)))
                                                                                                               [Con
                                                                                                                  (SOME
                                                                                                                     (Short
                                                                                                                        «Some»))
                                                                                                                  [Con
                                                                                                                     NONE
                                                                                                                     [Con
                                                                                                                        (SOME
                                                                                                                           (Short
                                                                                                                              «::»))
                                                                                                                        [App
                                                                                                                           Opapp
                                                                                                                           [Var
                                                                                                                              (Short
                                                                                                                                 «data_to_word_adjust_var»);
                                                                                                                            Var
                                                                                                                              (Short
                                                                                                                                 «v14»)];
                                                                                                                         Con
                                                                                                                           (SOME
                                                                                                                              (Short
                                                                                                                                 «[]»))
                                                                                                                           []];
                                                                                                                      Con
                                                                                                                        NONE
                                                                                                                        [App
                                                                                                                           Opapp
                                                                                                                           [Var
                                                                                                                              (Short
                                                                                                                                 «data_to_word_adjust_sets»);
                                                                                                                            App
                                                                                                                              Opapp
                                                                                                                              [Var
                                                                                                                                 (Short
                                                                                                                                    «data_to_word_get_names»);
                                                                                                                               Var
                                                                                                                                 (Short
                                                                                                                                    «v16»)]];
                                                                                                                         Con
                                                                                                                           NONE
                                                                                                                           [Con
                                                                                                                              (SOME
                                                                                                                                 (Long
                                                                                                                                    «from_wordProg»
                                                                                                                                    (Short
                                                                                                                                       «Skip_1»)))
                                                                                                                              [];
                                                                                                                            Con
                                                                                                                              NONE
                                                                                                                              [Var
                                                                                                                                 (Short
                                                                                                                                    «v17»);
                                                                                                                               Var
                                                                                                                                 (Short
                                                                                                                                    «v15»)]]]]];
                                                                                                                Con
                                                                                                                  (SOME
                                                                                                                     (Short
                                                                                                                        «Some»))
                                                                                                                  [Lit
                                                                                                                     (IntLit
                                                                                                                        24)];
                                                                                                                Con
                                                                                                                  (SOME
                                                                                                                     (Short
                                                                                                                        «::»))
                                                                                                                  [Lit
                                                                                                                     (IntLit
                                                                                                                        15);
                                                                                                                   Con
                                                                                                                     (SOME
                                                                                                                        (Short
                                                                                                                           «::»))
                                                                                                                     [Lit
                                                                                                                        (IntLit
                                                                                                                           11);
                                                                                                                      Con
                                                                                                                        (SOME
                                                                                                                           (Short
                                                                                                                              «::»))
                                                                                                                        [Lit
                                                                                                                           (IntLit
                                                                                                                              13);
                                                                                                                         Con
                                                                                                                           (SOME
                                                                                                                              (Short
                                                                                                                                 «::»))
                                                                                                                           [Lit
                                                                                                                              (IntLit
                                                                                                                                 3);
                                                                                                                            Con
                                                                                                                              (SOME
                                                                                                                                 (Short
                                                                                                                                    «[]»))
                                                                                                                              []]]]];
                                                                                                                Con
                                                                                                                  (SOME
                                                                                                                     (Short
                                                                                                                        «None»))
                                                                                                                  []]];
                                                                                                          Con
                                                                                                            (SOME
                                                                                                               (Short
                                                                                                                  «[]»))
                                                                                                            []]]];
                                                                                                 Con (SOME (Short «[]»))
                                                                                                   []]]]]]]]]]]]]]]];
                                                    App (Arith Add IntT) [Var (Short «v15»); Lit (IntLit 1)]])))])])])])]))))))) -/
def data_to_word_assign_consextend_v : v :=
  Closure (merge_env from_dataProg_env_78 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v13"))
    (Fun (implode (lit "v17"))
      (Fun (implode (lit "v15"))
        (Fun (implode (lit "v14"))
          (Fun (implode (lit "v16"))
            (Fun (implode (lit "v18"))
              (Fun (implode (lit "v12"))
                (Mat (Ident («namespace».Short (implode (lit "v12"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con none
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Skip_1")))))
                            [],
                          Ident («namespace».Short (implode (lit "v15")))]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                      Mat (Ident («namespace».Short (implode (lit "v10"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Skip_1")))))
                                  [],
                                Ident («namespace».Short (implode (lit "v15")))]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                            Mat (Ident («namespace».Short (implode (lit "v8"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Skip_1")))))
                                        [],
                                      Ident («namespace».Short (implode (lit "v15")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Skip_1")))))
                                              [],
                                            Ident («namespace».Short (implode (lit "v15")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                        Mat
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "data_to_word_encode_header"))),
                                                      Ident («namespace».Short (implode (lit "v13")))],
                                                  App (Arith ast.Mul IntT)
                                                    [Lit (IntLit (int_of_num 4)),
                                                      Ident («namespace».Short (implode (lit "v18")))]],
                                              Lit (IntLit (int_of_num 0))])
                                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                              Con none
                                                [Ident («namespace».Short (implode (lit "data_to_word_giveup"))),
                                                  Ident («namespace».Short (implode (lit "v15")))]),
                                            (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                [Pvar (implode (lit "v3"))],
                                              Let (some (implode (lit "v2")))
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
                                                                Ident («namespace».Short (implode (lit "v13")))]]],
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
                                                                    Ident («namespace».Short (implode (lit "v13")))]]],
                                                        Lit (IntLit (int_of_num 16))]])
                                                (Let (some (implode (lit "v1")))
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
                                                        [Let (some (implode (lit "k")))
                                                            (App (Arith ast.Sub IntT)
                                                              [Let (some (implode (lit "k")))
                                                                  (App (Arith ast.Sub IntT)
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Long
                                                                              (implode (lit "from_labProg"))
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
                                                                                («namespace».Short
                                                                                  (implode (lit "v13")))]],
                                                                      App Opapp
                                                                        [Ident
                                                                            («namespace».Long
                                                                              (implode (lit "from_labProg"))
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit
                                                                                    "data_to_word_recordtypeconfigseldeflen_size")))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v13")))]])
                                                                  (If
                                                                    (App (Test (Compare Lt) IntT)
                                                                      [Ident («namespace».Short (implode (lit "k"))),
                                                                        Lit (IntLit (int_of_num 0))])
                                                                    (Lit (IntLit (int_of_num 0)))
                                                                    (Ident («namespace».Short (implode (lit "k"))))),
                                                                Lit (IntLit (int_of_num 1))])
                                                            (If
                                                              (App (Test (Compare Lt) IntT)
                                                                [Ident («namespace».Short (implode (lit "k"))),
                                                                  Lit (IntLit (int_of_num 0))])
                                                              (Lit (IntLit (int_of_num 0)))
                                                              (Ident («namespace».Short (implode (lit "k")))))]])
                                                  (Con none
                                                    [App Opapp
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
                                                                      Ident («namespace».Short (implode (lit "v5")))]],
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
                                                                                  (implode (lit "v5")))]]],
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
                                                                                      (implode (lit "v13")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v2")))],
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
                                                                                      (implode (lit "v12")))],
                                                                              App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "data_to_word_get_names"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v16")))]]],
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
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v1"))),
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
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v3")))],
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
                                                                                          (implode (lit "Assign")))))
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
                                                                                                (implode (lit "Ast"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Lsr")))))
                                                                                            [],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode
                                                                                                  (lit "from_wordProg"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Var_1")))))
                                                                                            [App Opapp
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "data_to_word_adjust_var"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v5")))]],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode
                                                                                                  (lit "from_wordProg"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Const_2")))))
                                                                                            [Lit
                                                                                                (IntLit
                                                                                                  (int_of_num 1))]]],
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
                                                                                                  (lit "from_wordProg"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Const_2")))))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v18")))]],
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
                                                                                                                  "data_to_word_storeeach"))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v13")))],
                                                                                                      Lit
                                                                                                        (IntLit
                                                                                                          (int_of_num
                                                                                                            1))],
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [Lit
                                                                                                        (IntLit
                                                                                                          (int_of_num
                                                                                                            5)),
                                                                                                      App Opapp
                                                                                                        [App Opapp
                                                                                                            [Ident
                                                                                                                («namespace».Long
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "List"))
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "map")))),
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "data_to_word_adjust_var")))],
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v4")))]]],
                                                                                              Lit
                                                                                                (IntLit
                                                                                                  (int_of_num 0))],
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
                                                                                                                      "v13")))],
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
                                                                                                                                      "v13")))]]],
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
                                                                                                                                              "v13")))]]]],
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
                                                                                                                15)),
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
                                                                                                                          "v7")))]]],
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
                                                                                                                                (Arith
                                                                                                                                  ast.Mul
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
                                                                                                                                                  "v13")))]],
                                                                                                                                  App
                                                                                                                                    (Arith
                                                                                                                                      ast.Add
                                                                                                                                      IntT)
                                                                                                                                    [App
                                                                                                                                        Opapp
                                                                                                                                        [Ident
                                                                                                                                            («namespace».Long
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "List"))
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "length")))),
                                                                                                                                          Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "v4")))],
                                                                                                                                      Lit
                                                                                                                                        (IntLit
                                                                                                                                          (int_of_num
                                                                                                                                            1))]]],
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
                                                                                                                                          "v13")))],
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
                                                                                                                                          "v11")))]],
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
                                                                                                                                                  "v13")))]]],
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
                                                                                                                                            [App
                                                                                                                                                Opapp
                                                                                                                                                [Ident
                                                                                                                                                    («namespace».Short
                                                                                                                                                      (implode
                                                                                                                                                        (lit
                                                                                                                                                          "data_to_word_shiftvar"))),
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
                                                                                                                                                                  "v13")))]]],
                                                                                                                                              Con
                                                                                                                                                (some
                                                                                                                                                  («namespace».Long
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        "Ast"))
                                                                                                                                                    («namespace».Short
                                                                                                                                                      (implode
                                                                                                                                                        (lit
                                                                                                                                                          "Lsl")))))
                                                                                                                                                []],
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
                                                                                                                                                      "v9")))]],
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
                                                                                                                                                            "v13")))]],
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
                                                                                                                                                  "k")))))],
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
                                                                                                                              "If")))))
                                                                                                                    [Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "Test"))))
                                                                                                                        [],
                                                                                                                      Lit
                                                                                                                        (IntLit
                                                                                                                          (int_of_num
                                                                                                                            15)),
                                                                                                                      Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "Reg_1"))))
                                                                                                                        [Lit
                                                                                                                            (IntLit
                                                                                                                              (int_of_num
                                                                                                                                15))],
                                                                                                                      Con
                                                                                                                        (some
                                                                                                                          («namespace».Long
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "from_wordProg"))
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "Assign")))))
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
                                                                                                                                      "v14")))],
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
                                                                                                                                    3))]],
                                                                                                                      App
                                                                                                                        Opapp
                                                                                                                        [Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "data_to_word_list_seq"))),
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
                                                                                                                                                              "v14")))],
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
                                                                                                                                                                  "v16")))]],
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
                                                                                                                                                                  "v17"))),
                                                                                                                                                          Ident
                                                                                                                                                            («namespace».Short
                                                                                                                                                              (implode
                                                                                                                                                                (lit
                                                                                                                                                                  "v15")))]]]]],
                                                                                                                                      Con
                                                                                                                                        (some
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "Some"))))
                                                                                                                                        [Lit
                                                                                                                                            (IntLit
                                                                                                                                              (int_of_num
                                                                                                                                                24))],
                                                                                                                                      Con
                                                                                                                                        (some
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "::"))))
                                                                                                                                        [Lit
                                                                                                                                            (IntLit
                                                                                                                                              (int_of_num
                                                                                                                                                15)),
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
                                                                                                                                []]]],
                                                                                                                  Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "[]"))))
                                                                                                                    []]]]]]]]]]]]]]]],
                                                      App (Arith ast.Add IntT)
                                                        [Ident («namespace».Short (implode (lit "v15"))),
                                                          Lit (IntLit (int_of_num 1))]])))])])])])])))))))

/- HOL4: from_dataProg_env_79 =
  write «data_to_word_assign_consextend» data_to_word_assign_consextend_v from_dataProg_env_78 -/
def from_dataProg_env_79 : sem_env v :=
  write (implode (lit "data_to_word_assign_consextend")) data_to_word_assign_consextend_v from_dataProg_env_78

/- HOL4: data_to_word_assign_ref_v =
  Closure (merge_env from_dataProg_env_79 (merge_env from_wordProg_env_403 init_env)) «v3»
    (Fun «v7»
       (Fun «v5»
          (Fun «v4»
             (Fun «v6»
                (Fun «v2»
                   (Mat
                      (App Opapp
                         [App Opapp
                            [App Opapp [Var (Short «data_to_word_encode_header»); Var (Short «v3»)]; Lit (IntLit 2)];
                          App Opapp [Var (Long «List» (Short «length»)); Var (Short «v2»)]])
                      [(Pcon (SOME (Short «None»)) [],Con NONE [Var (Short «data_to_word_giveup»); Var (Short «v5»)]);
                       (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                        Con NONE
                          [App Opapp
                             [Var (Short «data_to_word_list_seq»);
                              Con (SOME (Short «::»))
                                [Con (SOME (Long «from_wordProg» (Short «Set_1»)))
                                   [Con (SOME (Long «from_stackProg» (Short «Triggergc»))) [];
                                    Con (SOME (Long «from_wordProg» (Short «Op»)))
                                      [Con (SOME (Short «Sub»)) [];
                                       Con (SOME (Short «::»))
                                         [Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                                            [Con (SOME (Long «from_stackProg» (Short «Triggergc»))) []];
                                          Con (SOME (Short «::»))
                                            [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                               [App (Arith Mul IntT)
                                                  [App Opapp
                                                     [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                      App Opapp
                                                        [Var
                                                           (Long «from_labProg»
                                                              (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                         Var (Short «v3»)]];
                                                   App (Arith Add IntT)
                                                     [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v2»)];
                                                      Lit (IntLit 1)]]]; Con (SOME (Short «[]»)) []]]]];
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                      [Lit (IntLit 1);
                                       Con (SOME (Long «from_wordProg» (Short «Op»)))
                                         [Con (SOME (Short «Sub»)) [];
                                          Con (SOME (Short «::»))
                                            [Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                                               [Con (SOME (Long «from_stackProg» (Short «Endofheap»))) []];
                                             Con (SOME (Short «::»))
                                               [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                  [App (Arith Mul IntT)
                                                     [App Opapp
                                                        [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                         App Opapp
                                                           [Var
                                                              (Long «from_labProg»
                                                                 (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                            Var (Short «v3»)]];
                                                      App (Arith Add IntT)
                                                        [App Opapp
                                                           [Var (Long «List» (Short «length»)); Var (Short «v2»)];
                                                         Lit (IntLit 1)]]]; Con (SOME (Short «[]»)) []]]]];
                                    Con (SOME (Short «::»))
                                      [Con (SOME (Long «from_wordProg» (Short «Set_1»)))
                                         [Con (SOME (Long «from_stackProg» (Short «Endofheap»))) [];
                                          Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)]];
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
                                                                       [Con
                                                                          (SOME
                                                                             (Long «from_stackProg» (Short «Currheap»)))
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
                                                                       [Var
                                                                          (Long «from_labProg» (Short «asm_arch_shift»));
                                                                        App Opapp
                                                                          [Var
                                                                             (Long «from_labProg»
                                                                                (Short
                                                                                   «data_to_word_recordtypeconfigseldefarch_width»));
                                                                           Var (Short «v3»)]]])
                                                                 (If
                                                                    (App (Test (Compare Lt) IntT)
                                                                       [Var (Short «k»); Lit (IntLit 0)])
                                                                    (Lit (IntLit 0)) (Var (Short «k»)))]];
                                                         Con (SOME (Short «::»))
                                                           [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                              [Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]]]];
                                                Con (SOME (Short «[]»)) []]]]]]]]; Var (Short «v5»)])])))))) -/
def data_to_word_assign_ref_v : v :=
  Closure (merge_env from_dataProg_env_79 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v7"))
      (Fun (implode (lit "v5"))
        (Fun (implode (lit "v4"))
          (Fun (implode (lit "v6"))
            (Fun (implode (lit "v2"))
              (Mat
                (App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "data_to_word_encode_header"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Lit (IntLit (int_of_num 2))],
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
                                      («namespace».Short (implode (lit "Set_1")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_stackProg"))
                                          («namespace».Short (implode (lit "Triggergc")))))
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
                                                  («namespace».Short (implode (lit "Lookup")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_stackProg"))
                                                      («namespace».Short (implode (lit "Triggergc")))))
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
                                                                        (lit
                                                                          "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                Ident («namespace».Short (implode (lit "v3")))]],
                                                        App (Arith ast.Add IntT)
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "List"))
                                                                    («namespace».Short (implode (lit "length")))),
                                                                Ident («namespace».Short (implode (lit "v2")))],
                                                            Lit (IntLit (int_of_num 1))]]],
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
                                          [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Lookup")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_stackProg"))
                                                          («namespace».Short (implode (lit "Endofheap")))))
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
                                                                    («namespace».Short
                                                                      (implode (lit "asm_arch_bytes")))),
                                                                App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "from_labProg"))
                                                                        («namespace».Short
                                                                          (implode
                                                                            (lit
                                                                              "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                    Ident («namespace».Short (implode (lit "v3")))]],
                                                            App (Arith ast.Add IntT)
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "List"))
                                                                        («namespace».Short (implode (lit "length")))),
                                                                    Ident («namespace».Short (implode (lit "v2")))],
                                                                Lit (IntLit (int_of_num 1))]]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Set_1")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_stackProg"))
                                                  («namespace».Short (implode (lit "Endofheap")))))
                                              [],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Var_1")))))
                                              [Lit (IntLit (int_of_num 1))]],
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
                                                                  («namespace».Short
                                                                    (implode (lit "data_to_word_storeeach"))),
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
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "data_to_word_adjust_var"))),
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
                                                                        («namespace».Long
                                                                          (implode (lit "from_wordProg"))
                                                                          («namespace».Short (implode (lit "Op")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Sub"))))
                                                                          [],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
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
                                                                                              (lit "Currheap")))))
                                                                                      []],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []]]],
                                                                    Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "from_wordProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Const_2")))))
                                                                      [Let (some (implode (lit "k")))
                                                                          (App (Arith ast.Sub IntT)
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Long
                                                                                      (implode (lit "from_stackProg"))
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "data_to_word_shift_length")))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v3")))],
                                                                              App Opapp
                                                                                [Ident
                                                                                    («namespace».Long
                                                                                      (implode (lit "from_labProg"))
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit "asm_arch_shift")))),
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
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "k"))),
                                                                                Lit (IntLit (int_of_num 0))])
                                                                            (Lit (IntLit (int_of_num 0)))
                                                                            (Ident
                                                                              («namespace».Short
                                                                                (implode (lit "k")))))]],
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
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]],
                        Ident («namespace».Short (implode (lit "v5")))])]))))))

/- HOL4: from_dataProg_env_80 = write «data_to_word_assign_ref» data_to_word_assign_ref_v from_dataProg_env_79 -/
def from_dataProg_env_80 : sem_env v :=
  write (implode (lit "data_to_word_assign_ref")) data_to_word_assign_ref_v from_dataProg_env_79

/- HOL4: data_to_word_assign_allocthunk_v =
  Closure (merge_env from_dataProg_env_80 (merge_env from_wordProg_env_403 init_env)) «v6»
    (Fun «v4»
       (Fun «v9»
          (Fun «v7»
             (Fun «v5»
                (Fun «v8»
                   (Fun «v3»
                      (Let (SOME «v2»)
                         (Mat (Var (Short «v6»))
                            [(Pcon (SOME (Long «Ast» (Short «Evaluated»))) [],Lit (IntLit 14));
                             (Pcon (SOME (Long «Ast» (Short «Notevaluated»))) [],Lit (IntLit 6))])
                         (Mat
                            (App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «data_to_word_encode_header»); Var (Short «v4»)];
                                   Var (Short «v2»)]; Lit (IntLit 1)])
                            [(Pcon (SOME (Short «None»)) [],
                              Con NONE [Var (Short «data_to_word_giveup»); Var (Short «v7»)]);
                             (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                              Con NONE
                                [App Opapp
                                   [Var (Short «data_to_word_list_seq»);
                                    Con (SOME (Short «::»))
                                      [Con (SOME (Long «from_wordProg» (Short «Set_1»)))
                                         [Con (SOME (Long «from_stackProg» (Short «Triggergc»))) [];
                                          Con (SOME (Long «from_wordProg» (Short «Op»)))
                                            [Con (SOME (Short «Sub»)) [];
                                             Con (SOME (Short «::»))
                                               [Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                                                  [Con (SOME (Long «from_stackProg» (Short «Triggergc»))) []];
                                                Con (SOME (Short «::»))
                                                  [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                     [App (Arith Mul IntT)
                                                        [Lit (IntLit 2);
                                                         App Opapp
                                                           [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                            App Opapp
                                                              [Var
                                                                 (Long «from_labProg»
                                                                    (Short
                                                                       «data_to_word_recordtypeconfigseldefarch_width»));
                                                               Var (Short «v4»)]]]]; Con (SOME (Short «[]»)) []]]]];
                                       Con (SOME (Short «::»))
                                         [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                            [Lit (IntLit 1);
                                             Con (SOME (Long «from_wordProg» (Short «Op»)))
                                               [Con (SOME (Short «Sub»)) [];
                                                Con (SOME (Short «::»))
                                                  [Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                                                     [Con (SOME (Long «from_stackProg» (Short «Endofheap»))) []];
                                                   Con (SOME (Short «::»))
                                                     [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                        [App (Arith Mul IntT)
                                                           [Lit (IntLit 2);
                                                            App Opapp
                                                              [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                               App Opapp
                                                                 [Var
                                                                    (Long «from_labProg»
                                                                       (Short
                                                                          «data_to_word_recordtypeconfigseldefarch_width»));
                                                                  Var (Short «v4»)]]]]; Con (SOME (Short «[]»)) []]]]];
                                          Con (SOME (Short «::»))
                                            [Con (SOME (Long «from_wordProg» (Short «Set_1»)))
                                               [Con (SOME (Long «from_stackProg» (Short «Endofheap»))) [];
                                                Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)]];
                                             Con (SOME (Short «::»))
                                               [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                  [Lit (IntLit 3);
                                                   Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                     [Var (Short «v1»)]];
                                                Con (SOME (Short «::»))
                                                  [App Opapp
                                                     [App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [Var (Short «data_to_word_storeeach»); Var (Short «v4»)];
                                                            Lit (IntLit 1)];
                                                         Con (SOME (Short «::»))
                                                           [Lit (IntLit 3);
                                                            Con (SOME (Short «::»))
                                                              [App Opapp
                                                                 [Var (Short «data_to_word_adjust_var»);
                                                                  Var (Short «v3»)]; Con (SOME (Short «[]»)) []]]];
                                                      Lit (IntLit 0)];
                                                   Con (SOME (Short «::»))
                                                     [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                        [App Opapp
                                                           [Var (Short «data_to_word_adjust_var»); Var (Short «v5»)];
                                                         Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                           [Con (SOME (Short «Or»)) [];
                                                            Con (SOME (Short «::»))
                                                              [Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                                                 [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                                                  Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                                    [Con (SOME (Short «Sub»)) [];
                                                                     Con (SOME (Short «::»))
                                                                       [Con
                                                                          (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                          [Lit (IntLit 1)];
                                                                        Con (SOME (Short «::»))
                                                                          [Con
                                                                             (SOME
                                                                                (Long «from_wordProg» (Short «Lookup»)))
                                                                             [Con
                                                                                (SOME
                                                                                   (Long «from_stackProg»
                                                                                      (Short «Currheap»))) []];
                                                                           Con (SOME (Short «[]»)) []]]];
                                                                  Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                    [Let (SOME «k»)
                                                                       (App (Arith Sub IntT)
                                                                          [App Opapp
                                                                             [Var
                                                                                (Long «from_stackProg»
                                                                                   (Short «data_to_word_shift_length»));
                                                                              Var (Short «v4»)];
                                                                           App Opapp
                                                                             [Var
                                                                                (Long «from_labProg»
                                                                                   (Short «asm_arch_shift»));
                                                                              App Opapp
                                                                                [Var
                                                                                   (Long «from_labProg»
                                                                                      (Short
                                                                                         «data_to_word_recordtypeconfigseldefarch_width»));
                                                                                 Var (Short «v4»)]]])
                                                                       (If
                                                                          (App (Test (Compare Lt) IntT)
                                                                             [Var (Short «k»); Lit (IntLit 0)])
                                                                          (Lit (IntLit 0)) (Var (Short «k»)))]];
                                                               Con (SOME (Short «::»))
                                                                 [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                    [Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]]]];
                                                      Con (SOME (Short «[]»)) []]]]]]]]; Var (Short «v7»)])])))))))) -/
def data_to_word_assign_allocthunk_v : v :=
  Closure (merge_env from_dataProg_env_80 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v9"))
        (Fun (implode (lit "v7"))
          (Fun (implode (lit "v5"))
            (Fun (implode (lit "v8"))
              (Fun (implode (lit "v3"))
                (Let (some (implode (lit "v2")))
                  (Mat (Ident («namespace».Short (implode (lit "v6"))))
                    [(Pcon
                          (some
                            («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Evaluated")))))
                          [],
                        Lit (IntLit (int_of_num 14))),
                      (Pcon
                          (some
                            («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Notevaluated")))))
                          [],
                        Lit (IntLit (int_of_num 6)))])
                  (Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "data_to_word_encode_header"))),
                                Ident («namespace».Short (implode (lit "v4")))],
                            Ident («namespace».Short (implode (lit "v2")))],
                        Lit (IntLit (int_of_num 1))])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con none
                          [Ident («namespace».Short (implode (lit "data_to_word_giveup"))),
                            Ident («namespace».Short (implode (lit "v7")))]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                        Con none
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Set_1")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_stackProg"))
                                              («namespace».Short (implode (lit "Triggergc")))))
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
                                                      («namespace».Short (implode (lit "Lookup")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_stackProg"))
                                                          («namespace».Short (implode (lit "Triggergc")))))
                                                      []],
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
                                                                    («namespace».Short
                                                                      (implode (lit "asm_arch_bytes")))),
                                                                App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "from_labProg"))
                                                                        («namespace».Short
                                                                          (implode
                                                                            (lit
                                                                              "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                    Ident («namespace».Short (implode (lit "v4")))]]]],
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
                                              [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Lookup")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "from_stackProg"))
                                                              («namespace».Short (implode (lit "Endofheap")))))
                                                          []],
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
                                                                          («namespace».Short (implode (lit "v4")))]]]],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Set_1")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_stackProg"))
                                                      («namespace».Short (implode (lit "Endofheap")))))
                                                  [],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Var_1")))))
                                                  [Lit (IntLit (int_of_num 1))]],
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
                                                                      («namespace».Short
                                                                        (implode (lit "data_to_word_storeeach"))),
                                                                    Ident («namespace».Short (implode (lit "v4")))],
                                                                Lit (IntLit (int_of_num 1))],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (IntLit (int_of_num 3)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "data_to_word_adjust_var"))),
                                                                        Ident («namespace».Short (implode (lit "v3")))],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]],
                                                        Lit (IntLit (int_of_num 0))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "from_wordProg"))
                                                              («namespace».Short (implode (lit "Assign")))))
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "data_to_word_adjust_var"))),
                                                                Ident («namespace».Short (implode (lit "v5")))],
                                                            Con
                                                              (some
                                                                («namespace».Long (implode (lit "from_wordProg"))
                                                                  («namespace».Short (implode (lit "Op")))))
                                                              [Con (some («namespace».Short (implode (lit "Or")))) [],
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
                                                                                            (implode (lit "Lookup")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "from_stackProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Currheap")))))
                                                                                          []],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      []]]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "from_wordProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Const_2")))))
                                                                          [Let (some (implode (lit "k")))
                                                                              (App (Arith ast.Sub IntT)
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Long
                                                                                          (implode
                                                                                            (lit "from_stackProg"))
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "data_to_word_shift_length")))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v4")))],
                                                                                  App Opapp
                                                                                    [Ident
                                                                                        («namespace».Long
                                                                                          (implode (lit "from_labProg"))
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "asm_arch_shift")))),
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
                                                                                              (implode (lit "v4")))]]])
                                                                              (If
                                                                                (App (Test (Compare Lt) IntT)
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "k"))),
                                                                                    Lit (IntLit (int_of_num 0))])
                                                                                (Lit (IntLit (int_of_num 0)))
                                                                                (Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "k")))))]],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "from_wordProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Const_2")))))
                                                                          [Lit (IntLit (int_of_num 1))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]]],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]],
                            Ident («namespace».Short (implode (lit "v7")))])]))))))))

/- HOL4: from_dataProg_env_81 =
  write «data_to_word_assign_allocthunk» data_to_word_assign_allocthunk_v from_dataProg_env_80 -/
def from_dataProg_env_81 : sem_env v :=
  write (implode (lit "data_to_word_assign_allocthunk")) data_to_word_assign_allocthunk_v from_dataProg_env_80

/- HOL4: data_to_word_assign_refbyte_v =
  Closure (merge_env from_dataProg_env_81 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v6»
       (Fun «v4»
          (Fun «v2»
             (Fun «v5»
                (Fun «v3»
                   (Fun «v7»
                      (Fun «v8»
                         (Con NONE
                            [Con (SOME (Long «from_wordProg» (Short «Seq_2»)))
                               [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                  [Lit (IntLit 1);
                                   Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                     [If (Var (Short «v3»)) (Lit (IntLit 0)) (Lit (IntLit 16))]];
                                Con (SOME (Long «from_wordProg» (Short «Mustterminate»)))
                                  [Con (SOME (Long «from_wordProg» (Short «Call_1»)))
                                     [Con (SOME (Short «Some»))
                                        [Con NONE
                                           [Con (SOME (Short «::»))
                                              [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                                               Con (SOME (Short «[]»)) []];
                                            Con NONE
                                              [App Opapp
                                                 [Var (Short «data_to_word_adjust_sets»);
                                                  App Opapp [Var (Short «data_to_word_get_names»); Var (Short «v5»)]];
                                               Con NONE
                                                 [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                                  Con NONE [Var (Short «v6»); Var (Short «v4»)]]]]];
                                      Con (SOME (Short «Some»)) [Lit (IntLit 9)];
                                      Con (SOME (Short «::»))
                                        [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)];
                                         Con (SOME (Short «::»))
                                           [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)];
                                            Con (SOME (Short «::»)) [Lit (IntLit 1); Con (SOME (Short «[]»)) []]]];
                                      Con (SOME (Short «None»)) []]]];
                             App (Arith Add IntT) [Var (Short «v4»); Lit (IntLit 1)]])))))))) -/
def data_to_word_assign_refbyte_v : v :=
  Closure (merge_env from_dataProg_env_81 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v6"))
      (Fun (implode (lit "v4"))
        (Fun (implode (lit "v2"))
          (Fun (implode (lit "v5"))
            (Fun (implode (lit "v3"))
              (Fun (implode (lit "v7"))
                (Fun (implode (lit "v8"))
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
                                    («namespace».Short (implode (lit "Const_2")))))
                                [If (Ident («namespace».Short (implode (lit "v3")))) (Lit (IntLit (int_of_num 0)))
                                    (Lit (IntLit (int_of_num 16)))]],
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
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                  Ident («namespace».Short (implode (lit "v2")))],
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
                                  Con (some («namespace».Short (implode (lit "Some")))) [Lit (IntLit (int_of_num 9))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                          Ident («namespace».Short (implode (lit "v7")))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                              Ident («namespace».Short (implode (lit "v8")))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (IntLit (int_of_num 1)),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                  Con (some («namespace».Short (implode (lit "None")))) []]]],
                      App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 1))]]))))))))

/- HOL4: from_dataProg_env_82 = write «data_to_word_assign_refbyte» data_to_word_assign_refbyte_v from_dataProg_env_81 -/
def from_dataProg_env_82 : sem_env v :=
  write (implode (lit "data_to_word_assign_refbyte")) data_to_word_assign_refbyte_v from_dataProg_env_81

/- HOL4: data_to_word_assign_scanbyte_v =
  Closure (merge_env from_dataProg_env_82 (merge_env from_wordProg_env_403 init_env)) «v3»
    (Fun «v10»
       (Fun «v6»
          (Fun «v4»
             (Fun «v7»
                (Fun «v9»
                   (Fun «v1»
                      (Fun «v5»
                         (Fun «v8»
                            (Fun «v2»
                               (Con NONE
                                  [Con (SOME (Long «from_wordProg» (Short «If»)))
                                     [Con (SOME (Short «Lower»)) [];
                                      App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v1»)];
                                      Con (SOME (Short «Reg_1»))
                                        [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v5»)]];
                                      App Opapp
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
                                              [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                 [Lit (IntLit 3);
                                                  App Opapp
                                                    [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v3»)];
                                                     App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)]]];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                    [Lit (IntLit 3);
                                                     Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                       [Con (SOME (Short «Add»)) [];
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                             [Lit (IntLit 3)];
                                                           Con (SOME (Short «::»))
                                                             [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                [App Opapp
                                                                   [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                                    App Opapp
                                                                      [Var
                                                                         (Long «from_labProg»
                                                                            (Short
                                                                               «data_to_word_recordtypeconfigseldefarch_width»));
                                                                       Var (Short «v3»)]]];
                                                              Con (SOME (Short «::»))
                                                                [Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                                                   [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                                                    Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                      [App Opapp
                                                                         [Var (Short «data_to_word_adjust_var»);
                                                                          Var (Short «v1»)]];
                                                                    Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                      [Lit (IntLit 1)]]; Con (SOME (Short «[]»)) []]]]]];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                       [Lit (IntLit 5);
                                                        Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                                          [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                                           Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                             [Con (SOME (Short «Sub»)) [];
                                                              Con (SOME (Short «::»))
                                                                [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                   [App Opapp
                                                                      [Var (Short «data_to_word_adjust_var»);
                                                                       Var (Short «v5»)]];
                                                                 Con (SOME (Short «::»))
                                                                   [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                      [App Opapp
                                                                         [Var (Short «data_to_word_adjust_var»);
                                                                          Var (Short «v1»)]];
                                                                    Con (SOME (Short «[]»)) []]]];
                                                           Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                             [Lit (IntLit 1)]]];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                          [Lit (IntLit 7);
                                                           Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                             [App Opapp
                                                                [Var (Short «data_to_word_adjust_var»);
                                                                 Var (Short «v1»)]]];
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Long «from_wordProg» (Short «Mustterminate»)))
                                                             [Con (SOME (Long «from_wordProg» (Short «Call_1»)))
                                                                [Con (SOME (Short «Some»))
                                                                   [Con NONE
                                                                      [Con (SOME (Short «::»))
                                                                         [App Opapp
                                                                            [Var (Short «data_to_word_adjust_var»);
                                                                             Var (Short «v4»)];
                                                                          Con (SOME (Short «[]»)) []];
                                                                       Con NONE
                                                                         [App Opapp
                                                                            [Var (Short «data_to_word_adjust_sets»);
                                                                             App Opapp
                                                                               [Var (Short «data_to_word_get_names»);
                                                                                Var (Short «v7»)]];
                                                                          Con NONE
                                                                            [Con
                                                                               (SOME
                                                                                  (Long «from_wordProg» (Short «Skip_1»)))
                                                                               [];
                                                                             Con NONE
                                                                               [Var (Short «v10»); Var (Short «v6»)]]]]];
                                                                 Con (SOME (Short «Some»))
                                                                   [If (Var (Short «v9»)) (Lit (IntLit 40))
                                                                      (Lit (IntLit 39))];
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (IntLit 1);
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (IntLit 3);
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (IntLit 5);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (IntLit 7); Con (SOME (Short «[]»)) []]]]];
                                                                 Con (SOME (Short «None»)) []]];
                                                           Con (SOME (Short «[]»)) []]]]]]]];
                                      Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                        [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v4»)];
                                         Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                           [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v5»)]]]];
                                   App (Arith Add IntT) [Var (Short «v6»); Lit (IntLit 1)]])))))))))) -/
def data_to_word_assign_scanbyte_v : v :=
  Closure (merge_env from_dataProg_env_82 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v10"))
      (Fun (implode (lit "v6"))
        (Fun (implode (lit "v4"))
          (Fun (implode (lit "v7"))
            (Fun (implode (lit "v9"))
              (Fun (implode (lit "v1"))
                (Fun (implode (lit "v5"))
                  (Fun (implode (lit "v8"))
                    (Fun (implode (lit "v2"))
                      (Con none
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "If")))))
                            [Con (some («namespace».Short (implode (lit "Lower")))) [],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                  Ident («namespace».Short (implode (lit "v1")))],
                              Con (some («namespace».Short (implode (lit "Reg_1"))))
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                      Ident («namespace».Short (implode (lit "v5")))]],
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
                                            [Lit (IntLit (int_of_num 3)),
                                              App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                                      Ident («namespace».Short (implode (lit "v3")))],
                                                  App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                      Ident («namespace».Short (implode (lit "v2")))]]],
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
                                                                            («namespace».Short (implode (lit "v3")))]]],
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
                                                                                  (implode (lit "v1")))]],
                                                                      Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "from_wordProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Const_2")))))
                                                                        [Lit (IntLit (int_of_num 1))]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]]],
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
                                                                («namespace».Short (implode (lit "Op")))))
                                                            [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                                        («namespace».Short (implode (lit "Var_1")))))
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "data_to_word_adjust_var"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v5")))]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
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
                                                                                    (lit "data_to_word_adjust_var"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v1")))]],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]]],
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
                                                        [Lit (IntLit (int_of_num 7)),
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_wordProg"))
                                                                («namespace».Short (implode (lit "Var_1")))))
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "data_to_word_adjust_var"))),
                                                                  Ident («namespace».Short (implode (lit "v1")))]]],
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
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "data_to_word_adjust_var"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v4")))],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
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
                                                                                          (implode (lit "v7")))]],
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
                                                                                          (implode (lit "v10"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v6")))]]]]],
                                                                  Con (some («namespace».Short (implode (lit "Some"))))
                                                                    [If (Ident («namespace».Short (implode (lit "v9"))))
                                                                        (Lit (IntLit (int_of_num 40)))
                                                                        (Lit (IntLit (int_of_num 39)))],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (IntLit (int_of_num 1)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (IntLit (int_of_num 3)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (IntLit (int_of_num 5)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Lit (IntLit (int_of_num 7)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "[]"))))
                                                                                    []]]]],
                                                                  Con (some («namespace».Short (implode (lit "None"))))
                                                                    []]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]],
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
                                        («namespace».Short (implode (lit "Var_1")))))
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                          Ident («namespace».Short (implode (lit "v5")))]]]],
                          App (Arith ast.Add IntT)
                            [Ident («namespace».Short (implode (lit "v6"))), Lit (IntLit (int_of_num 1))]]))))))))))

/- HOL4: from_dataProg_env_83 = write «data_to_word_assign_scanbyte» data_to_word_assign_scanbyte_v from_dataProg_env_82 -/
def from_dataProg_env_83 : sem_env v :=
  write (implode (lit "data_to_word_assign_scanbyte")) data_to_word_assign_scanbyte_v from_dataProg_env_82

/- HOL4: data_to_word_smalllsr_v =
  Closure (merge_env from_dataProg_env_83 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v2»
       (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)]) (Var (Short «v1»))
          (Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
             [Con (SOME (Long «Ast» (Short «Lsr»))) []; Var (Short «v1»);
              Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Var (Short «v2»)]]))) -/
def data_to_word_smalllsr_v : v :=
  Closure (merge_env from_dataProg_env_83 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
        (Ident («namespace».Short (implode (lit "v1"))))
        (Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Shift_2")))))
          [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsr"))))) [],
            Ident («namespace».Short (implode (lit "v1"))),
            Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Const_2")))))
              [Ident («namespace».Short (implode (lit "v2")))]])))

/- HOL4: from_dataProg_env_84 = write «data_to_word_smalllsr» data_to_word_smalllsr_v from_dataProg_env_83 -/
def from_dataProg_env_84 : sem_env v :=
  write (implode (lit "data_to_word_smalllsr")) data_to_word_smalllsr_v from_dataProg_env_83

/- HOL4: data_to_word_assign_xorbyte_v =
  Closure (merge_env from_dataProg_env_84 (merge_env from_wordProg_env_403 init_env)) «v1»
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
                                   App Opapp
                                     [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v1»)];
                                      App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)]]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                     [Lit (IntLit 3);
                                      App Opapp
                                        [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v1»)];
                                         App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)]]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                        [Lit (IntLit 5);
                                         App Opapp
                                           [App Opapp
                                              [Var (Short «data_to_word_smalllsr»);
                                               Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                                 [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 3)]]];
                                            Let (SOME «k»)
                                              (App (Arith Sub IntT)
                                                 [App Opapp
                                                    [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                     App Opapp
                                                       [Var
                                                          (Long «from_labProg»
                                                             (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                        Var (Short «v1»)]];
                                                  App Opapp
                                                    [Var
                                                       (Long «from_labProg»
                                                          (Short «data_to_word_recordtypeconfigseldeflen_size»));
                                                     Var (Short «v1»)]])
                                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                 (Lit (IntLit 0)) (Var (Short «k»)))]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                           [Lit (IntLit 1);
                                            Con (SOME (Long «from_wordProg» (Short «Op»)))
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
                                                                   (Short
                                                                      «data_to_word_recordtypeconfigseldefarch_width»));
                                                              Var (Short «v1»)]]]; Con (SOME (Short «[]»)) []]]]];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                              [Lit (IntLit 3);
                                               Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                 [Con (SOME (Short «Add»)) [];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 3)];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                          [App Opapp
                                                             [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                              App Opapp
                                                                [Var
                                                                   (Long «from_labProg»
                                                                      (Short
                                                                         «data_to_word_recordtypeconfigseldefarch_width»));
                                                                 Var (Short «v1»)]]]; Con (SOME (Short «[]»)) []]]]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «from_wordProg» (Short «Mustterminate»)))
                                                 [Con (SOME (Long «from_wordProg» (Short «Call_1»)))
                                                    [Con (SOME (Short «Some»))
                                                       [Con NONE
                                                          [Con (SOME (Short «::»))
                                                             [App Opapp
                                                                [Var (Short «data_to_word_adjust_var»);
                                                                 Var (Short «v2»)]; Con (SOME (Short «[]»)) []];
                                                           Con NONE
                                                             [App Opapp
                                                                [Var (Short «data_to_word_adjust_sets»);
                                                                 App Opapp
                                                                   [Var (Short «data_to_word_get_names»);
                                                                    Var (Short «v4»)]];
                                                              Con NONE
                                                                [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                                                 Con NONE [Var (Short «v5»); Var (Short «v3»)]]]]];
                                                     Con (SOME (Short «Some»)) [Lit (IntLit 36)];
                                                     Con (SOME (Short «::»))
                                                       [Lit (IntLit 1);
                                                        Con (SOME (Short «::»))
                                                          [Lit (IntLit 3);
                                                           Con (SOME (Short «::»))
                                                             [Lit (IntLit 5); Con (SOME (Short «[]»)) []]]];
                                                     Con (SOME (Short «None»)) []]]; Con (SOME (Short «[]»)) []]]]]]]];
                          App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]]))))))) -/
def data_to_word_assign_xorbyte_v : v :=
  Closure (merge_env from_dataProg_env_84 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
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
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                        Ident («namespace».Short (implode (lit "v6")))]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Assign")))))
                                  [Lit (IntLit (int_of_num 3)),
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
                                      [Lit (IntLit (int_of_num 5)),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_smalllsr"))),
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Load_1")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Var_1")))))
                                                      [Lit (IntLit (int_of_num 3))]]],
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
                                                          Ident («namespace».Short (implode (lit "v1")))]],
                                                  App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short
                                                            (implode
                                                              (lit "data_to_word_recordtypeconfigseldeflen_size")))),
                                                      Ident («namespace».Short (implode (lit "v1")))]])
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
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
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
                                                                        Ident («namespace».Short (implode (lit "v2")))],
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
                                                          [Lit (IntLit (int_of_num 36))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (IntLit (int_of_num 1)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (IntLit (int_of_num 3)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (IntLit (int_of_num 5)),
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]],
                                                        Con (some («namespace».Short (implode (lit "None")))) []]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]],
                    App (Arith ast.Add IntT)
                      [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))]])))))))

/- HOL4: from_dataProg_env_85 = write «data_to_word_assign_xorbyte» data_to_word_assign_xorbyte_v from_dataProg_env_84 -/
def from_dataProg_env_85 : sem_env v :=
  write (implode (lit "data_to_word_assign_xorbyte")) data_to_word_assign_xorbyte_v from_dataProg_env_84

/- HOL4: data_to_word_assign_stringcmp_v =
  Closure (merge_env from_dataProg_env_85 (merge_env from_wordProg_env_403 init_env)) «v4»
    (Fun «v9»
       (Fun «v7»
          (Fun «v6»
             (Fun «v8»
                (Fun «v3»
                   (Fun «v5»
                      (Fun «v10»
                         (Fun «v2»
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
                                                       (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                  Var (Short «v4»)]];
                                            App Opapp
                                              [Var
                                                 (Long «from_labProg»
                                                    (Short «data_to_word_recordtypeconfigseldeflen_size»));
                                               Var (Short «v4»)]])
                                        (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                           (Lit (IntLit 0)) (Var (Short «k»)));
                                      App Opapp
                                        [Var (Long «from_labProg» (Short «asm_arch_shift»));
                                         App Opapp
                                           [Var
                                              (Long «from_labProg»
                                                 (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                            Var (Short «v4»)]]])
                                  (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                     (Var (Short «k»))))
                               (Con NONE
                                  [App Opapp
                                     [Var (Short «data_to_word_list_seq»);
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                           [Lit (IntLit 1);
                                            App Opapp
                                              [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v4»)];
                                               App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v10»)]]];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                              [Lit (IntLit 3);
                                               App Opapp
                                                 [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v4»)];
                                                  App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)]]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                 [Lit (IntLit 5);
                                                  Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                                    [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                                     Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                                       [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                          [Lit (IntLit 1)]];
                                                     Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                       [Var (Short «v1»)]]];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                    [Lit (IntLit 7);
                                                     Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                                       [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                                        Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                                          [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                             [Lit (IntLit 3)]];
                                                        Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                          [Var (Short «v1»)]]];
                                                  Con (SOME (Short «::»))
                                                    [If (Var (Short «v3»))
                                                       (Con (SOME (Long «from_wordProg» (Short «If»)))
                                                          [Con (SOME (Short «Equal_1»)) []; Lit (IntLit 5);
                                                           Con (SOME (Short «Reg_1»)) [Lit (IntLit 7)];
                                                           App Opapp
                                                             [Var (Short «data_to_word_list_seq»);
                                                              Con (SOME (Short «::»))
                                                                [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                                   [Lit (IntLit 11);
                                                                    Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                                      [Con (SOME (Short «Add»)) [];
                                                                       Con (SOME (Short «::»))
                                                                         [Con
                                                                            (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                            [Lit (IntLit 1)];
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
                                                                                      Var (Short «v4»)]]];
                                                                             Con (SOME (Short «[]»)) []]]]];
                                                                 Con (SOME (Short «::»))
                                                                   [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                                      [Lit (IntLit 13);
                                                                       Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                                         [Con (SOME (Short «Add»)) [];
                                                                          Con (SOME (Short «::»))
                                                                            [Con
                                                                               (SOME
                                                                                  (Long «from_wordProg» (Short «Var_1»)))
                                                                               [Lit (IntLit 3)];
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
                                                                                         Var (Short «v4»)]]];
                                                                                Con (SOME (Short «[]»)) []]]]];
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
                                                                                     [Lit (IntLit 5);
                                                                                      Con (SOME (Short «::»))
                                                                                        [Lit (IntLit 7);
                                                                                         Con (SOME (Short «[]»)) []]];
                                                                                   Con NONE
                                                                                     [App Opapp
                                                                                        [Var
                                                                                           (Short
                                                                                              «data_to_word_adjust_sets»);
                                                                                         App Opapp
                                                                                           [Var
                                                                                              (Short
                                                                                                 «data_to_word_get_names»);
                                                                                            Var (Short «v8»)]];
                                                                                      Con NONE
                                                                                        [Con
                                                                                           (SOME
                                                                                              (Long «from_wordProg»
                                                                                                 (Short «Skip_1»))) [];
                                                                                         Con NONE
                                                                                           [Var (Short «v9»);
                                                                                            Var (Short «v7»)]]]]];
                                                                             Con (SOME (Short «Some»)) [Lit (IntLit 38)];
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (IntLit 11);
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit (IntLit 13);
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit (IntLit 7);
                                                                                      Con (SOME (Short «::»))
                                                                                        [Lit (IntLit 7);
                                                                                         Con (SOME (Short «::»))
                                                                                           [Lit (IntLit 7);
                                                                                            Con (SOME (Short «[]»)) []]]]]];
                                                                             Con (SOME (Short «None»)) []]];
                                                                       Con (SOME (Short «[]»)) []]]]];
                                                           Con (SOME (Long «from_wordProg» (Short «Skip_1»))) []])
                                                       (App Opapp
                                                          [Var (Short «data_to_word_list_seq»);
                                                           Con (SOME (Short «::»))
                                                             [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                                [Lit (IntLit 11);
                                                                 Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                                   [Con (SOME (Short «Add»)) [];
                                                                    Con (SOME (Short «::»))
                                                                      [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                         [Lit (IntLit 1)];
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
                                                                                   Var (Short «v4»)]]];
                                                                          Con (SOME (Short «[]»)) []]]]];
                                                              Con (SOME (Short «::»))
                                                                [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                                   [Lit (IntLit 13);
                                                                    Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                                      [Con (SOME (Short «Add»)) [];
                                                                       Con (SOME (Short «::»))
                                                                         [Con
                                                                            (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                            [Lit (IntLit 3)];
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
                                                                                      Var (Short «v4»)]]];
                                                                             Con (SOME (Short «[]»)) []]]]];
                                                                 Con (SOME (Short «::»))
                                                                   [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                                      [Lit (IntLit 9);
                                                                       Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                         [Lit (IntLit 5)]];
                                                                    Con (SOME (Short «::»))
                                                                      [Con (SOME (Long «from_wordProg» (Short «If»)))
                                                                         [Con (SOME (Short «Lower»)) []; Lit (IntLit 7);
                                                                          Con (SOME (Short «Reg_1»)) [Lit (IntLit 5)];
                                                                          Con
                                                                            (SOME
                                                                               (Long «from_wordProg» (Short «Assign»)))
                                                                            [Lit (IntLit 9);
                                                                             Con
                                                                               (SOME
                                                                                  (Long «from_wordProg» (Short «Var_1»)))
                                                                               [Lit (IntLit 7)]];
                                                                          Con
                                                                            (SOME
                                                                               (Long «from_wordProg» (Short «Skip_1»)))
                                                                            []];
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
                                                                                        [Lit (IntLit 5);
                                                                                         Con (SOME (Short «::»))
                                                                                           [Lit (IntLit 7);
                                                                                            Con (SOME (Short «[]»)) []]];
                                                                                      Con NONE
                                                                                        [App Opapp
                                                                                           [Var
                                                                                              (Short
                                                                                                 «data_to_word_adjust_sets»);
                                                                                            App Opapp
                                                                                              [Var
                                                                                                 (Short
                                                                                                    «data_to_word_get_names»);
                                                                                               Var (Short «v8»)]];
                                                                                         Con NONE
                                                                                           [Con
                                                                                              (SOME
                                                                                                 (Long «from_wordProg»
                                                                                                    (Short «Skip_1»)))
                                                                                              [];
                                                                                            Con NONE
                                                                                              [Var (Short «v9»);
                                                                                               Var (Short «v7»)]]]]];
                                                                                Con (SOME (Short «Some»))
                                                                                  [Lit (IntLit 38)];
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit (IntLit 11);
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit (IntLit 13);
                                                                                      Con (SOME (Short «::»))
                                                                                        [Lit (IntLit 9);
                                                                                         Con (SOME (Short «::»))
                                                                                           [Lit (IntLit 5);
                                                                                            Con (SOME (Short «::»))
                                                                                              [Lit (IntLit 7);
                                                                                               Con (SOME (Short «[]»))
                                                                                                 []]]]]];
                                                                                Con (SOME (Short «None»)) []]];
                                                                          Con (SOME (Short «[]»)) []]]]]]]);
                                                     Con (SOME (Short «::»))
                                                       [App Opapp
                                                          [App Opapp
                                                             [App Opapp
                                                                [App Opapp
                                                                   [Var (Short «data_to_word_assigncmp»);
                                                                    App Opapp
                                                                      [Var (Short «data_to_word_adjust_var»);
                                                                       Var (Short «v6»)]]; Var (Short «v5»)];
                                                              Lit (IntLit 5)]; Lit (IntLit 7)];
                                                        Con (SOME (Short «[]»)) []]]]]]]];
                                   App (Arith Add IntT) [Var (Short «v7»); Lit (IntLit 1)]])))))))))) -/
def data_to_word_assign_stringcmp_v : v :=
  Closure (merge_env from_dataProg_env_85 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v9"))
      (Fun (implode (lit "v7"))
        (Fun (implode (lit "v6"))
          (Fun (implode (lit "v8"))
            (Fun (implode (lit "v3"))
              (Fun (implode (lit "v5"))
                (Fun (implode (lit "v10"))
                  (Fun (implode (lit "v2"))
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
                                                (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                          Ident («namespace».Short (implode (lit "v4")))]],
                                  App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short
                                            (implode (lit "data_to_word_recordtypeconfigseldeflen_size")))),
                                      Ident («namespace».Short (implode (lit "v4")))]])
                              (If
                                (App (Test (Compare Lt) IntT)
                                  [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))),
                            App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "asm_arch_shift")))),
                                App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short
                                          (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                    Ident («namespace».Short (implode (lit "v4")))]]])
                        (If
                          (App (Test (Compare Lt) IntT)
                            [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                          (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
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
                                              Ident («namespace».Short (implode (lit "v10")))]]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Assign")))))
                                        [Lit (IntLit (int_of_num 3)),
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                                  Ident («namespace».Short (implode (lit "v4")))],
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                  Ident («namespace».Short (implode (lit "v2")))]]],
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
                                                        («namespace».Short (implode (lit "Load_1")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Var_1")))))
                                                        [Lit (IntLit (int_of_num 1))]],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Const_2")))))
                                                    [Ident («namespace».Short (implode (lit "v1")))]]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Assign")))))
                                                [Lit (IntLit (int_of_num 7)),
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
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_wordProg"))
                                                                («namespace».Short (implode (lit "Var_1")))))
                                                            [Lit (IntLit (int_of_num 3))]],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Const_2")))))
                                                        [Ident («namespace».Short (implode (lit "v1")))]]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [If (Ident («namespace».Short (implode (lit "v3"))))
                                                    (Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "If")))))
                                                      [Con (some («namespace».Short (implode (lit "Equal_1")))) [],
                                                        Lit (IntLit (int_of_num 5)),
                                                        Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                          [Lit (IntLit (int_of_num 7))],
                                                        App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "data_to_word_list_seq"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                                      («namespace».Short (implode (lit "Assign")))))
                                                                  [Lit (IntLit (int_of_num 11)),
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
                                                                                      (implode (lit "from_wordProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Const_2")))))
                                                                                  [App Opapp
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
                                                                                                  (lit "from_labProg"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "v4")))]]],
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
                                                                          («namespace».Short (implode (lit "Assign")))))
                                                                      [Lit (IntLit (int_of_num 13)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "from_wordProg"))
                                                                              («namespace».Short (implode (lit "Op")))))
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
                                                                                      (implode (lit "from_wordProg"))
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
                                                                                            (implode (lit "Const_2")))))
                                                                                      [App Opapp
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
                                                                                                      (lit "v4")))]]],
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
                                                                                          [Lit (IntLit (int_of_num 5)),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Lit
                                                                                                  (IntLit
                                                                                                    (int_of_num 7)),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "[]"))))
                                                                                                  []]],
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
                                                                                                            "v8")))]],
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
                                                                                                          (lit "v9"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v7")))]]]]],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Some"))))
                                                                                  [Lit (IntLit (int_of_num 38))],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit (IntLit (int_of_num 11)),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (IntLit (int_of_num 13)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit (IntLit (int_of_num 7)),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Lit
                                                                                                  (IntLit
                                                                                                    (int_of_num 7)),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Lit
                                                                                                      (IntLit
                                                                                                        (int_of_num 7)),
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
                                                                                      (implode (lit "None"))))
                                                                                  []]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]]],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "from_wordProg"))
                                                              («namespace».Short (implode (lit "Skip_1")))))
                                                          []])
                                                    (App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_list_seq"))),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "from_wordProg"))
                                                                  («namespace».Short (implode (lit "Assign")))))
                                                              [Lit (IntLit (int_of_num 11)),
                                                                Con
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
                                                                          [Lit (IntLit (int_of_num 1))],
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
                                                                                            (implode (lit "v4")))]]],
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
                                                                  [Lit (IntLit (int_of_num 13)),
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
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "from_wordProg"))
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
                                                                                      (implode (lit "from_wordProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Const_2")))))
                                                                                  [App Opapp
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
                                                                                                  (lit "from_labProg"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "v4")))]]],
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
                                                                          («namespace».Short (implode (lit "Assign")))))
                                                                      [Lit (IntLit (int_of_num 9)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "from_wordProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Var_1")))))
                                                                          [Lit (IntLit (int_of_num 5))]],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "from_wordProg"))
                                                                              («namespace».Short (implode (lit "If")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Lower"))))
                                                                              [],
                                                                            Lit (IntLit (int_of_num 7)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Reg_1"))))
                                                                              [Lit (IntLit (int_of_num 5))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "from_wordProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Assign")))))
                                                                              [Lit (IntLit (int_of_num 9)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "from_wordProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Var_1")))))
                                                                                  [Lit (IntLit (int_of_num 7))]],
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
                                                                                              [Lit
                                                                                                  (IntLit
                                                                                                    (int_of_num 5)),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Lit
                                                                                                      (IntLit
                                                                                                        (int_of_num 7)),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "[]"))))
                                                                                                      []]],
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
                                                                                                                "v8")))]],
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
                                                                                                                "v9"))),
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v7")))]]]]],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "Some"))))
                                                                                      [Lit (IntLit (int_of_num 38))],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (IntLit (int_of_num 11)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit (IntLit (int_of_num 13)),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Lit
                                                                                                  (IntLit
                                                                                                    (int_of_num 9)),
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
                                                                                                            (lit
                                                                                                              "::"))))
                                                                                                      [Lit
                                                                                                          (IntLit
                                                                                                            (int_of_num
                                                                                                              7)),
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
                                                                                          (implode (lit "None"))))
                                                                                      []]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]]]]]]),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "data_to_word_assigncmp"))),
                                                                      App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "data_to_word_adjust_var"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v6")))]],
                                                                  Ident («namespace».Short (implode (lit "v5")))],
                                                              Lit (IntLit (int_of_num 5))],
                                                          Lit (IntLit (int_of_num 7))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]],
                          App (Arith ast.Add IntT)
                            [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 1))]]))))))))))

/- HOL4: from_dataProg_env_86 =
  write «data_to_word_assign_stringcmp» data_to_word_assign_stringcmp_v from_dataProg_env_85 -/
def from_dataProg_env_86 : sem_env v :=
  write (implode (lit "data_to_word_assign_stringcmp")) data_to_word_assign_stringcmp_v from_dataProg_env_85

/- HOL4: data_to_word_assign_copybyte_v =
  Closure (merge_env from_dataProg_env_86 (merge_env from_wordProg_env_403 init_env)) «v14»
    (Fun «v18»
       (Fun «v16»
          (Fun «v15»
             (Fun «v17»
                (Fun «v13»
                   (Mat (Var (Short «v13»))
                      [(Pcon (SOME (Short «[]»)) [],
                        Con NONE [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) []; Var (Short «v16»)]);
                       (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
                        Mat (Var (Short «v11»))
                          [(Pcon (SOME (Short «[]»)) [],
                            Con NONE [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) []; Var (Short «v16»)]);
                           (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
                            Mat (Var (Short «v9»))
                              [(Pcon (SOME (Short «[]»)) [],
                                Con NONE [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) []; Var (Short «v16»)]);
                               (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                                Mat (Var (Short «v7»))
                                  [(Pcon (SOME (Short «[]»)) [],
                                    Con NONE
                                      [Con (SOME (Long «from_wordProg» (Short «Mustterminate»)))
                                         [Con (SOME (Long «from_wordProg» (Short «Call_1»)))
                                            [Con (SOME (Short «Some»))
                                               [Con NONE
                                                  [Con (SOME (Short «::»))
                                                     [App Opapp
                                                        [Var (Short «data_to_word_adjust_var»); Var (Short «v15»)];
                                                      Con (SOME (Short «[]»)) []];
                                                   Con NONE
                                                     [App Opapp
                                                        [Var (Short «data_to_word_adjust_sets»);
                                                         App Opapp
                                                           [Var (Short «data_to_word_get_names»); Var (Short «v17»)]];
                                                      Con NONE
                                                        [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                                         Con NONE [Var (Short «v18»); Var (Short «v16»)]]]]];
                                             Con (SOME (Short «Some»)) [Lit (IntLit 28)];
                                             Con (SOME (Short «::»))
                                               [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v12»)];
                                                Con (SOME (Short «::»))
                                                  [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v10»)];
                                                   Con (SOME (Short «::»))
                                                     [App Opapp
                                                        [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)];
                                                      Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «None»)) []]];
                                       App (Arith Add IntT) [Var (Short «v16»); Lit (IntLit 1)]]);
                                   (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                                    Mat (Var (Short «v5»))
                                      [(Pcon (SOME (Short «[]»)) [],
                                        Con NONE
                                          [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) []; Var (Short «v16»)]);
                                       (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                                        Mat (Var (Short «v3»))
                                          [(Pcon (SOME (Short «[]»)) [],
                                            Con NONE
                                              [Con (SOME (Long «from_wordProg» (Short «Mustterminate»)))
                                                 [Con (SOME (Long «from_wordProg» (Short «Call_1»)))
                                                    [Con (SOME (Short «Some»))
                                                       [Con NONE
                                                          [Con (SOME (Short «::»))
                                                             [App Opapp
                                                                [Var (Short «data_to_word_adjust_var»);
                                                                 Var (Short «v15»)]; Con (SOME (Short «[]»)) []];
                                                           Con NONE
                                                             [App Opapp
                                                                [Var (Short «data_to_word_adjust_sets»);
                                                                 App Opapp
                                                                   [Var (Short «data_to_word_get_names»);
                                                                    Var (Short «v17»)]];
                                                              Con NONE
                                                                [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                                                 Con NONE [Var (Short «v18»); Var (Short «v16»)]]]]];
                                                     Con (SOME (Short «Some»)) [Lit (IntLit 25)];
                                                     Con (SOME (Short «::»))
                                                       [App Opapp
                                                          [Var (Short «data_to_word_adjust_var»); Var (Short «v12»)];
                                                        Con (SOME (Short «::»))
                                                          [App Opapp
                                                             [Var (Short «data_to_word_adjust_var»); Var (Short «v10»)];
                                                           Con (SOME (Short «::»))
                                                             [App Opapp
                                                                [Var (Short «data_to_word_adjust_var»);
                                                                 Var (Short «v8»)];
                                                              Con (SOME (Short «::»))
                                                                [App Opapp
                                                                   [Var (Short «data_to_word_adjust_var»);
                                                                    Var (Short «v6»)];
                                                                 Con (SOME (Short «::»))
                                                                   [App Opapp
                                                                      [Var (Short «data_to_word_adjust_var»);
                                                                       Var (Short «v4»)]; Con (SOME (Short «[]»)) []]]]]];
                                                     Con (SOME (Short «None»)) []]];
                                               App (Arith Add IntT) [Var (Short «v16»); Lit (IntLit 1)]]);
                                           (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                                            Con NONE
                                              [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) []; Var (Short «v16»)])])])])])])])))))) -/
def data_to_word_assign_copybyte_v : v :=
  Closure (merge_env from_dataProg_env_86 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v14"))
    (Fun (implode (lit "v18"))
      (Fun (implode (lit "v16"))
        (Fun (implode (lit "v15"))
          (Fun (implode (lit "v17"))
            (Fun (implode (lit "v13"))
              (Mat (Ident («namespace».Short (implode (lit "v13"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Skip_1")))))
                          [],
                        Ident («namespace».Short (implode (lit "v16")))]),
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
                              Ident («namespace».Short (implode (lit "v16")))]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                          Mat (Ident («namespace».Short (implode (lit "v9"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                Con none
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Skip_1")))))
                                      [],
                                    Ident («namespace».Short (implode (lit "v16")))]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                Mat (Ident («namespace».Short (implode (lit "v7"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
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
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "data_to_word_adjust_var"))),
                                                                  Ident («namespace».Short (implode (lit "v15")))],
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
                                                                      Ident («namespace».Short (implode (lit "v17")))]],
                                                              Con none
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                                        («namespace».Short (implode (lit "Skip_1")))))
                                                                    [],
                                                                  Con none
                                                                    [Ident («namespace».Short (implode (lit "v18"))),
                                                                      Ident
                                                                        («namespace».Short (implode (lit "v16")))]]]]],
                                                  Con (some («namespace».Short (implode (lit "Some"))))
                                                    [Lit (IntLit (int_of_num 28))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "data_to_word_adjust_var"))),
                                                          Ident («namespace».Short (implode (lit "v12")))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "data_to_word_adjust_var"))),
                                                              Ident («namespace».Short (implode (lit "v10")))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "data_to_word_adjust_var"))),
                                                                  Ident («namespace».Short (implode (lit "v8")))],
                                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                                  Con (some («namespace».Short (implode (lit "None")))) []]],
                                          App (Arith ast.Add IntT)
                                            [Ident («namespace».Short (implode (lit "v16"))),
                                              Lit (IntLit (int_of_num 1))]]),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                      Mat (Ident («namespace».Short (implode (lit "v5"))))
                                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Skip_1")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v16")))]),
                                          (Pcon (some («namespace».Short (implode (lit "::"))))
                                              [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                            Mat (Ident («namespace».Short (implode (lit "v3"))))
                                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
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
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit "data_to_word_adjust_var"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v15")))],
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
                                                                                        (lit
                                                                                          "data_to_word_get_names"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v17")))]],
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
                                                                                      (implode (lit "v18"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v16")))]]]]],
                                                              Con (some («namespace».Short (implode (lit "Some"))))
                                                                [Lit (IntLit (int_of_num 25))],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "data_to_word_adjust_var"))),
                                                                      Ident («namespace».Short (implode (lit "v12")))],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "data_to_word_adjust_var"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v10")))],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit "data_to_word_adjust_var"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v8")))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "data_to_word_adjust_var"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v6")))],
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
                                                                                          (implode (lit "v4")))],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "[]"))))
                                                                                    []]]]]],
                                                              Con (some («namespace».Short (implode (lit "None"))))
                                                                []]],
                                                      App (Arith ast.Add IntT)
                                                        [Ident («namespace».Short (implode (lit "v16"))),
                                                          Lit (IntLit (int_of_num 1))]]),
                                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                  Con none
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Skip_1")))))
                                                        [],
                                                      Ident («namespace».Short (implode (lit "v16")))])])])])])])]))))))

/- HOL4: from_dataProg_env_87 = write «data_to_word_assign_copybyte» data_to_word_assign_copybyte_v from_dataProg_env_86 -/
def from_dataProg_env_87 : sem_env v :=
  write (implode (lit "data_to_word_assign_copybyte")) data_to_word_assign_copybyte_v from_dataProg_env_86

end from_dataProg
