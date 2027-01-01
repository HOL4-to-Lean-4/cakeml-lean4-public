import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg9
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

/- HOL4: from_dataProg_env_229 =
  write «word_bignum_generated_bignum_stubs» word_bignum_generated_bignum_stubs_v from_dataProg_env_228 -/
def from_dataProg_env_229 : sem_env v :=
  write (implode (lit "word_bignum_generated_bignum_stubs")) word_bignum_generated_bignum_stubs_v from_dataProg_env_228

/- HOL4: data_to_word_stub_names_v =
  Closure (merge_env from_dataProg_env_229 (merge_env from_wordProg_env_403 init_env)) «v2»
    (App ListAppend
       [Con (SOME (Short «::»))
          [Con NONE [Var (Short «data_to_word_fromlist_location»); Lit (StrLit «_FromList»)];
           Con (SOME (Short «::»))
             [Con NONE [Var (Short «data_to_word_fromlist1_location»); Lit (StrLit «_FromList1»)];
              Con (SOME (Short «::»))
                [Con NONE [Var (Short «data_to_word_refbyte_location»); Lit (StrLit «_RefByte»)];
                 Con (SOME (Short «::»))
                   [Con NONE [Var (Short «data_to_word_refarray_location»); Lit (StrLit «_RefArray»)];
                    Con (SOME (Short «::»))
                      [Con NONE [Var (Short «data_to_word_replicate_location»); Lit (StrLit «_Replicate»)];
                       Con (SOME (Short «::»))
                         [Con NONE [Var (Short «data_to_word_anyarith_location»); Lit (StrLit «_AnyArith»)];
                          Con (SOME (Short «::»))
                            [Con NONE [Var (Short «data_to_word_add_location»); Lit (StrLit «_Add»)];
                             Con (SOME (Short «::»))
                               [Con NONE [Var (Short «data_to_word_sub_location»); Lit (StrLit «_Sub»)];
                                Con (SOME (Short «::»))
                                  [Con NONE [Var (Short «data_to_word_mul_location»); Lit (StrLit «_Mul»)];
                                   Con (SOME (Short «::»))
                                     [Con NONE [Var (Short «data_to_word_div_location»); Lit (StrLit «_Div»)];
                                      Con (SOME (Short «::»))
                                        [Con NONE [Var (Short «data_to_word_mod_location»); Lit (StrLit «_Mod»)];
                                         Con (SOME (Short «::»))
                                           [Con NONE
                                              [Var (Short «data_to_word_compare1_location»); Lit (StrLit «_Compare1»)];
                                            Con (SOME (Short «::»))
                                              [Con NONE
                                                 [Var (Short «data_to_word_compare_location»); Lit (StrLit «_Compare»)];
                                               Con (SOME (Short «::»))
                                                 [Con NONE
                                                    [Var (Short «data_to_word_equal1_location»); Lit (StrLit «_Equal1»)];
                                                  Con (SOME (Short «::»))
                                                    [Con NONE
                                                       [Var (Short «data_to_word_equal_location»);
                                                        Lit (StrLit «_Equal»)];
                                                     Con (SOME (Short «::»))
                                                       [Con NONE
                                                          [Var (Short «data_to_word_longdiv1_location»);
                                                           Lit (StrLit «_LongDiv1»)];
                                                        Con (SOME (Short «::»))
                                                          [Con NONE
                                                             [Var (Short «data_to_word_longdiv_location»);
                                                              Lit (StrLit «_LongDiv»)];
                                                           Con (SOME (Short «::»))
                                                             [Con NONE
                                                                [Var (Short «data_to_word_install_location»);
                                                                 Lit (StrLit «_Install»)];
                                                              Con (SOME (Short «::»))
                                                                [Con NONE
                                                                   [Var (Short «data_to_word_bytecopyalign_location»);
                                                                    Lit (StrLit «_ByteCopyAlign»)];
                                                                 Con (SOME (Short «::»))
                                                                   [Con NONE
                                                                      [Var (Short «data_to_word_installdata_location»);
                                                                       Lit (StrLit «_InstallData»)];
                                                                    Con (SOME (Short «::»))
                                                                      [Con NONE
                                                                         [Var (Short «data_to_word_append_location»);
                                                                          Lit (StrLit «_Append»)];
                                                                       Con (SOME (Short «::»))
                                                                         [Con NONE
                                                                            [Var
                                                                               (Short
                                                                                  «data_to_word_appendmainloop_location»);
                                                                             Lit (StrLit «_AppendMainLoop»)];
                                                                          Con (SOME (Short «::»))
                                                                            [Con NONE
                                                                               [Var
                                                                                  (Short
                                                                                     «data_to_word_appendlenloop_location»);
                                                                                Lit (StrLit «_AppendLenLoop»)];
                                                                             Con (SOME (Short «::»))
                                                                               [Con NONE
                                                                                  [Var
                                                                                     (Short
                                                                                        «data_to_word_xorloop_location»);
                                                                                   Lit (StrLit «_XorLoop»)];
                                                                                Con (SOME (Short «::»))
                                                                                  [Con NONE
                                                                                     [Var
                                                                                        (Short
                                                                                           «data_to_word_smallnumdivmod_location»);
                                                                                      Lit (StrLit «_SmallnumDivMod»)];
                                                                                   Con (SOME (Short «::»))
                                                                                     [Con NONE
                                                                                        [Var
                                                                                           (Short
                                                                                              «data_to_word_stringcmploop_location»);
                                                                                         Lit (StrLit «_StringCmpLoop»)];
                                                                                      Con (SOME (Short «::»))
                                                                                        [Con NONE
                                                                                           [Var
                                                                                              (Short
                                                                                                 «data_to_word_scaneq_location»);
                                                                                            Lit (StrLit «_ScanEq»)];
                                                                                         Con (SOME (Short «::»))
                                                                                           [Con NONE
                                                                                              [Var
                                                                                                 (Short
                                                                                                    «data_to_word_scanneq_location»);
                                                                                               Lit (StrLit «_ScanNeq»)];
                                                                                            Con (SOME (Short «::»))
                                                                                              [Con NONE
                                                                                                 [Var
                                                                                                    (Short
                                                                                                       «data_to_word_memcopy_location»);
                                                                                                  Lit
                                                                                                    (StrLit «_MemCopy»)];
                                                                                               Con (SOME (Short «::»))
                                                                                                 [Con NONE
                                                                                                    [Var
                                                                                                       (Short
                                                                                                          «data_to_word_bytecopy_location»);
                                                                                                     Lit
                                                                                                       (StrLit
                                                                                                          «_ByteCopy»)];
                                                                                                  Con
                                                                                                    (SOME (Short «::»))
                                                                                                    [Con NONE
                                                                                                       [Var
                                                                                                          (Short
                                                                                                             «data_to_word_bytecopyadd_location»);
                                                                                                        Lit
                                                                                                          (StrLit
                                                                                                             «_ByteCopyAdd»)];
                                                                                                     Con
                                                                                                       (SOME
                                                                                                          (Short «::»))
                                                                                                       [Con NONE
                                                                                                          [Var
                                                                                                             (Short
                                                                                                                «data_to_word_bytecopysub_location»);
                                                                                                           Lit
                                                                                                             (StrLit
                                                                                                                «_ByteCopySub»)];
                                                                                                        Con
                                                                                                          (SOME
                                                                                                             (Short «::»))
                                                                                                          [Con NONE
                                                                                                             [Var
                                                                                                                (Short
                                                                                                                   «data_to_word_bytecopynew_location»);
                                                                                                              Lit
                                                                                                                (StrLit
                                                                                                                   «_ByteCopyNew»)];
                                                                                                           Con
                                                                                                             (SOME
                                                                                                                (Short
                                                                                                                   «::»))
                                                                                                             [Con NONE
                                                                                                                [Var
                                                                                                                   (Short
                                                                                                                      «data_to_word_wordcopy_location»);
                                                                                                                 Lit
                                                                                                                   (StrLit
                                                                                                                      «_WordCopy»)];
                                                                                                              Con
                                                                                                                (SOME
                                                                                                                   (Short
                                                                                                                      «::»))
                                                                                                                [Con
                                                                                                                   NONE
                                                                                                                   [Var
                                                                                                                      (Short
                                                                                                                         «data_to_word_wordcopyloop_location»);
                                                                                                                    Lit
                                                                                                                      (StrLit
                                                                                                                         «_WordCopyLoop»)];
                                                                                                                 Con
                                                                                                                   (SOME
                                                                                                                      (Short
                                                                                                                         «::»))
                                                                                                                   [Con
                                                                                                                      NONE
                                                                                                                      [Var
                                                                                                                         (Short
                                                                                                                            «data_to_word_wordcopyadd_location»);
                                                                                                                       Lit
                                                                                                                         (StrLit
                                                                                                                            «_WordCopyAdd»)];
                                                                                                                    Con
                                                                                                                      (SOME
                                                                                                                         (Short
                                                                                                                            «::»))
                                                                                                                      [Con
                                                                                                                         NONE
                                                                                                                         [Var
                                                                                                                            (Short
                                                                                                                               «data_to_word_wordcopysub_location»);
                                                                                                                          Lit
                                                                                                                            (StrLit
                                                                                                                               «_WordCopySub»)];
                                                                                                                       Con
                                                                                                                         (SOME
                                                                                                                            (Short
                                                                                                                               «::»))
                                                                                                                         [Con
                                                                                                                            NONE
                                                                                                                            [Var
                                                                                                                               (Short
                                                                                                                                  «data_to_word_bytecopyloop_location»);
                                                                                                                             Lit
                                                                                                                               (StrLit
                                                                                                                                  «_ByteCopyLoop»)];
                                                                                                                          Con
                                                                                                                            (SOME
                                                                                                                               (Short
                                                                                                                                  «[]»))
                                                                                                                            []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]];
        App Opapp
          [App Opapp
             [Var (Long «List» (Short «genlist»));
              Fun «v1»
                (Con NONE
                   [App (Arith Add IntT) [Var (Short «v1»); Var (Short «data_to_word_bignum_location»)];
                    Lit (StrLit «_Bignum»)])];
           Let (SOME «k»)
             (App (Arith Sub IntT)
                [Var (Long «from_stackProg» (Short «backend_common_data_num_stubs»));
                 Var (Short «data_to_word_bignum_location»)])
             (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0)) (Var (Short «k»)))]]) -/
def data_to_word_stub_names_v : v :=
  Closure (merge_env from_dataProg_env_229 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v2"))
    (App ListAppend
      [Con (some («namespace».Short (implode (lit "::"))))
          [Con none
              [Ident («namespace».Short (implode (lit "data_to_word_fromlist_location"))),
                Lit (StrLit (implode (lit "_FromList")))],
            Con (some («namespace».Short (implode (lit "::"))))
              [Con none
                  [Ident («namespace».Short (implode (lit "data_to_word_fromlist1_location"))),
                    Lit (StrLit (implode (lit "_FromList1")))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con none
                      [Ident («namespace».Short (implode (lit "data_to_word_refbyte_location"))),
                        Lit (StrLit (implode (lit "_RefByte")))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con none
                          [Ident («namespace».Short (implode (lit "data_to_word_refarray_location"))),
                            Lit (StrLit (implode (lit "_RefArray")))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con none
                              [Ident («namespace».Short (implode (lit "data_to_word_replicate_location"))),
                                Lit (StrLit (implode (lit "_Replicate")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con none
                                  [Ident («namespace».Short (implode (lit "data_to_word_anyarith_location"))),
                                    Lit (StrLit (implode (lit "_AnyArith")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con none
                                      [Ident («namespace».Short (implode (lit "data_to_word_add_location"))),
                                        Lit (StrLit (implode (lit "_Add")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con none
                                          [Ident («namespace».Short (implode (lit "data_to_word_sub_location"))),
                                            Lit (StrLit (implode (lit "_Sub")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con none
                                              [Ident («namespace».Short (implode (lit "data_to_word_mul_location"))),
                                                Lit (StrLit (implode (lit "_Mul")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con none
                                                  [Ident
                                                      («namespace».Short (implode (lit "data_to_word_div_location"))),
                                                    Lit (StrLit (implode (lit "_Div")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con none
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "data_to_word_mod_location"))),
                                                        Lit (StrLit (implode (lit "_Mod")))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con none
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "data_to_word_compare1_location"))),
                                                            Lit (StrLit (implode (lit "_Compare1")))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con none
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "data_to_word_compare_location"))),
                                                                Lit (StrLit (implode (lit "_Compare")))],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con none
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "data_to_word_equal1_location"))),
                                                                    Lit (StrLit (implode (lit "_Equal1")))],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con none
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit "data_to_word_equal_location"))),
                                                                        Lit (StrLit (implode (lit "_Equal")))],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Con none
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit
                                                                                    "data_to_word_longdiv1_location"))),
                                                                            Lit (StrLit (implode (lit "_LongDiv1")))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con none
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "data_to_word_longdiv_location"))),
                                                                                Lit
                                                                                  (StrLit (implode (lit "_LongDiv")))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con none
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "data_to_word_install_location"))),
                                                                                    Lit
                                                                                      (StrLit
                                                                                        (implode (lit "_Install")))],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Con none
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "data_to_word_bytecopyalign_location"))),
                                                                                        Lit
                                                                                          (StrLit
                                                                                            (implode
                                                                                              (lit "_ByteCopyAlign")))],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Con none
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "data_to_word_installdata_location"))),
                                                                                            Lit
                                                                                              (StrLit
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "_InstallData")))],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Con none
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "data_to_word_append_location"))),
                                                                                                Lit
                                                                                                  (StrLit
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "_Append")))],
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Con none
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "data_to_word_appendmainloop_location"))),
                                                                                                    Lit
                                                                                                      (StrLit
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "_AppendMainLoop")))],
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Con none
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "data_to_word_appendlenloop_location"))),
                                                                                                        Lit
                                                                                                          (StrLit
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "_AppendLenLoop")))],
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "::"))))
                                                                                                      [Con none
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "data_to_word_xorloop_location"))),
                                                                                                            Lit
                                                                                                              (StrLit
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "_XorLoop")))],
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "::"))))
                                                                                                          [Con none
                                                                                                              [Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "data_to_word_smallnumdivmod_location"))),
                                                                                                                Lit
                                                                                                                  (StrLit
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "_SmallnumDivMod")))],
                                                                                                            Con
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "::"))))
                                                                                                              [Con none
                                                                                                                  [Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "data_to_word_stringcmploop_location"))),
                                                                                                                    Lit
                                                                                                                      (StrLit
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "_StringCmpLoop")))],
                                                                                                                Con
                                                                                                                  (some
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "::"))))
                                                                                                                  [Con
                                                                                                                      none
                                                                                                                      [Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "data_to_word_scaneq_location"))),
                                                                                                                        Lit
                                                                                                                          (StrLit
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "_ScanEq")))],
                                                                                                                    Con
                                                                                                                      (some
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "::"))))
                                                                                                                      [Con
                                                                                                                          none
                                                                                                                          [Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "data_to_word_scanneq_location"))),
                                                                                                                            Lit
                                                                                                                              (StrLit
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "_ScanNeq")))],
                                                                                                                        Con
                                                                                                                          (some
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "::"))))
                                                                                                                          [Con
                                                                                                                              none
                                                                                                                              [Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "data_to_word_memcopy_location"))),
                                                                                                                                Lit
                                                                                                                                  (StrLit
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "_MemCopy")))],
                                                                                                                            Con
                                                                                                                              (some
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "::"))))
                                                                                                                              [Con
                                                                                                                                  none
                                                                                                                                  [Ident
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "data_to_word_bytecopy_location"))),
                                                                                                                                    Lit
                                                                                                                                      (StrLit
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "_ByteCopy")))],
                                                                                                                                Con
                                                                                                                                  (some
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "::"))))
                                                                                                                                  [Con
                                                                                                                                      none
                                                                                                                                      [Ident
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "data_to_word_bytecopyadd_location"))),
                                                                                                                                        Lit
                                                                                                                                          (StrLit
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "_ByteCopyAdd")))],
                                                                                                                                    Con
                                                                                                                                      (some
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "::"))))
                                                                                                                                      [Con
                                                                                                                                          none
                                                                                                                                          [Ident
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "data_to_word_bytecopysub_location"))),
                                                                                                                                            Lit
                                                                                                                                              (StrLit
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "_ByteCopySub")))],
                                                                                                                                        Con
                                                                                                                                          (some
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "::"))))
                                                                                                                                          [Con
                                                                                                                                              none
                                                                                                                                              [Ident
                                                                                                                                                  («namespace».Short
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        "data_to_word_bytecopynew_location"))),
                                                                                                                                                Lit
                                                                                                                                                  (StrLit
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        "_ByteCopyNew")))],
                                                                                                                                            Con
                                                                                                                                              (some
                                                                                                                                                («namespace».Short
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "::"))))
                                                                                                                                              [Con
                                                                                                                                                  none
                                                                                                                                                  [Ident
                                                                                                                                                      («namespace».Short
                                                                                                                                                        (implode
                                                                                                                                                          (lit
                                                                                                                                                            "data_to_word_wordcopy_location"))),
                                                                                                                                                    Lit
                                                                                                                                                      (StrLit
                                                                                                                                                        (implode
                                                                                                                                                          (lit
                                                                                                                                                            "_WordCopy")))],
                                                                                                                                                Con
                                                                                                                                                  (some
                                                                                                                                                    («namespace».Short
                                                                                                                                                      (implode
                                                                                                                                                        (lit
                                                                                                                                                          "::"))))
                                                                                                                                                  [Con
                                                                                                                                                      none
                                                                                                                                                      [Ident
                                                                                                                                                          («namespace».Short
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "data_to_word_wordcopyloop_location"))),
                                                                                                                                                        Lit
                                                                                                                                                          (StrLit
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "_WordCopyLoop")))],
                                                                                                                                                    Con
                                                                                                                                                      (some
                                                                                                                                                        («namespace».Short
                                                                                                                                                          (implode
                                                                                                                                                            (lit
                                                                                                                                                              "::"))))
                                                                                                                                                      [Con
                                                                                                                                                          none
                                                                                                                                                          [Ident
                                                                                                                                                              («namespace».Short
                                                                                                                                                                (implode
                                                                                                                                                                  (lit
                                                                                                                                                                    "data_to_word_wordcopyadd_location"))),
                                                                                                                                                            Lit
                                                                                                                                                              (StrLit
                                                                                                                                                                (implode
                                                                                                                                                                  (lit
                                                                                                                                                                    "_WordCopyAdd")))],
                                                                                                                                                        Con
                                                                                                                                                          (some
                                                                                                                                                            («namespace».Short
                                                                                                                                                              (implode
                                                                                                                                                                (lit
                                                                                                                                                                  "::"))))
                                                                                                                                                          [Con
                                                                                                                                                              none
                                                                                                                                                              [Ident
                                                                                                                                                                  («namespace».Short
                                                                                                                                                                    (implode
                                                                                                                                                                      (lit
                                                                                                                                                                        "data_to_word_wordcopysub_location"))),
                                                                                                                                                                Lit
                                                                                                                                                                  (StrLit
                                                                                                                                                                    (implode
                                                                                                                                                                      (lit
                                                                                                                                                                        "_WordCopySub")))],
                                                                                                                                                            Con
                                                                                                                                                              (some
                                                                                                                                                                («namespace».Short
                                                                                                                                                                  (implode
                                                                                                                                                                    (lit
                                                                                                                                                                      "::"))))
                                                                                                                                                              [Con
                                                                                                                                                                  none
                                                                                                                                                                  [Ident
                                                                                                                                                                      («namespace».Short
                                                                                                                                                                        (implode
                                                                                                                                                                          (lit
                                                                                                                                                                            "data_to_word_bytecopyloop_location"))),
                                                                                                                                                                    Lit
                                                                                                                                                                      (StrLit
                                                                                                                                                                        (implode
                                                                                                                                                                          (lit
                                                                                                                                                                            "_ByteCopyLoop")))],
                                                                                                                                                                Con
                                                                                                                                                                  (some
                                                                                                                                                                    («namespace».Short
                                                                                                                                                                      (implode
                                                                                                                                                                        (lit
                                                                                                                                                                          "[]"))))
                                                                                                                                                                  []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]],
        App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "genlist")))),
                Fun (implode (lit "v1"))
                  (Con none
                    [App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v1"))),
                          Ident («namespace».Short (implode (lit "data_to_word_bignum_location")))],
                      Lit (StrLit (implode (lit "_Bignum")))])],
            Let (some (implode (lit "k")))
              (App (Arith ast.Sub IntT)
                [Ident
                    («namespace».Long (implode (lit "from_stackProg"))
                      («namespace».Short (implode (lit "backend_common_data_num_stubs")))),
                  Ident («namespace».Short (implode (lit "data_to_word_bignum_location")))])
              (If
                (App (Test (Compare Lt) IntT)
                  [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]])

/- HOL4: from_dataProg_env_230 = write «data_to_word_stub_names» data_to_word_stub_names_v from_dataProg_env_229 -/
def from_dataProg_env_230 : sem_env v :=
  write (implode (lit "data_to_word_stub_names")) data_to_word_stub_names_v from_dataProg_env_229

/- HOL4: word_to_stack_stub_names_v =
  Closure (merge_env from_dataProg_env_230 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Con (SOME (Short «::»))
       [Con NONE [Var (Long «from_wordProg» (Short «wordlang_raise_stub_location»)); Lit (StrLit «_Raise»)];
        Con (SOME (Short «::»))
          [Con NONE
             [Var (Long «from_wordProg» (Short «wordlang_store_consts_stub_location»)); Lit (StrLit «_StoreConsts»)];
           Con (SOME (Short «[]»)) []]]) -/
def word_to_stack_stub_names_v : v :=
  Closure (merge_env from_dataProg_env_230 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Short (implode (lit "::"))))
      [Con none
          [Ident
              («namespace».Long (implode (lit "from_wordProg"))
                («namespace».Short (implode (lit "wordlang_raise_stub_location")))),
            Lit (StrLit (implode (lit "_Raise")))],
        Con (some («namespace».Short (implode (lit "::"))))
          [Con none
              [Ident
                  («namespace».Long (implode (lit "from_wordProg"))
                    («namespace».Short (implode (lit "wordlang_store_consts_stub_location")))),
                Lit (StrLit (implode (lit "_StoreConsts")))],
            Con (some («namespace».Short (implode (lit "[]")))) []]])

/- HOL4: from_dataProg_env_231 = write «word_to_stack_stub_names» word_to_stack_stub_names_v from_dataProg_env_230 -/
def from_dataProg_env_231 : sem_env v :=
  write (implode (lit "word_to_stack_stub_names")) word_to_stack_stub_names_v from_dataProg_env_230

/- HOL4: stack_alloc_stub_names_v =
  Closure (merge_env from_dataProg_env_231 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Con (SOME (Short «::»))
       [Con NONE [Var (Long «from_stackProg» (Short «stacklang_gc_stub_location»)); Lit (StrLit «_GC»)];
        Con (SOME (Short «[]»)) []]) -/
def stack_alloc_stub_names_v : v :=
  Closure (merge_env from_dataProg_env_231 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Short (implode (lit "::"))))
      [Con none
          [Ident
              («namespace».Long (implode (lit "from_stackProg"))
                («namespace».Short (implode (lit "stacklang_gc_stub_location")))),
            Lit (StrLit (implode (lit "_GC")))],
        Con (some («namespace».Short (implode (lit "[]")))) []])

/- HOL4: from_dataProg_env_232 = write «stack_alloc_stub_names» stack_alloc_stub_names_v from_dataProg_env_231 -/
def from_dataProg_env_232 : sem_env v :=
  write (implode (lit "stack_alloc_stub_names")) stack_alloc_stub_names_v from_dataProg_env_231

/- HOL4: stack_remove_stub_names_v =
  Closure (merge_env from_dataProg_env_232 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Con (SOME (Short «::»))
       [Con NONE [Lit (IntLit 0); Lit (StrLit «_Init»)];
        Con (SOME (Short «::»))
          [Con NONE [Lit (IntLit 1); Lit (StrLit «_Halt0»)];
           Con (SOME (Short «::»)) [Con NONE [Lit (IntLit 2); Lit (StrLit «_Halt2»)]; Con (SOME (Short «[]»)) []]]]) -/
def stack_remove_stub_names_v : v :=
  Closure (merge_env from_dataProg_env_232 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Short (implode (lit "::"))))
      [Con none [Lit (IntLit (int_of_num 0)), Lit (StrLit (implode (lit "_Init")))],
        Con (some («namespace».Short (implode (lit "::"))))
          [Con none [Lit (IntLit (int_of_num 1)), Lit (StrLit (implode (lit "_Halt0")))],
            Con (some («namespace».Short (implode (lit "::"))))
              [Con none [Lit (IntLit (int_of_num 2)), Lit (StrLit (implode (lit "_Halt2")))],
                Con (some («namespace».Short (implode (lit "[]")))) []]]])

/- HOL4: from_dataProg_env_233 = write «stack_remove_stub_names» stack_remove_stub_names_v from_dataProg_env_232 -/
def from_dataProg_env_233 : sem_env v :=
  write (implode (lit "stack_remove_stub_names")) stack_remove_stub_names_v from_dataProg_env_232

/- HOL4: data_to_word_wordcopy_code_v =
  Closure (merge_env from_dataProg_env_233 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Con (SOME (Long «from_wordProg» (Short «If»)))
       [Con (SOME (Short «Equal_1»)) []; Lit (IntLit 2); Con (SOME (Short «Imm_1»)) [Lit (IntLit 0)];
        Con (SOME (Long «from_wordProg» (Short «Return_1»)))
          [Lit (IntLit 0); Con (SOME (Short «::»)) [Lit (IntLit 8); Con (SOME (Short «[]»)) []]];
        App Opapp
          [Var (Short «data_to_word_list_seq»);
           Con (SOME (Short «::»))
             [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                [Lit (IntLit 1);
                 Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                   [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                    Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 2)];
                    Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                      [Let (SOME «k»)
                         (App (Arith Sub IntT)
                            [App Opapp
                               [Var (Long «from_labProg» (Short «asm_arch_shift»));
                                App Opapp
                                  [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                   Var (Short «v1»)]]; Lit (IntLit 1)])
                         (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                            (Var (Short «k»)))]]];
              Con (SOME (Short «::»))
                [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                   [Lit (IntLit 3);
                    Con (SOME (Long «from_wordProg» (Short «Op»)))
                      [Con (SOME (Short «Sub»)) [];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 6)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 4)];
                             Con (SOME (Short «[]»)) []]]]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «from_wordProg» (Short «If»)))
                      [Con (SOME (Short «Lower»)) []; Lit (IntLit 3); Con (SOME (Short «Reg_1»)) [Lit (IntLit 1)];
                       App Opapp
                         [Var (Short «data_to_word_list_seq»);
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                               [Lit (IntLit 4);
                                Con (SOME (Long «from_wordProg» (Short «Op»)))
                                  [Con (SOME (Short «Add»)) [];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 4)];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                         Con (SOME (Short «[]»)) []]]]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                  [Lit (IntLit 6);
                                   Con (SOME (Long «from_wordProg» (Short «Op»)))
                                     [Con (SOME (Short «Add»)) [];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 6)];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                            Con (SOME (Short «[]»)) []]]]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Call_1»)))
                                     [Con (SOME (Short «None»)) [];
                                      Con (SOME (Short «Some»)) [Var (Short «data_to_word_wordcopysub_location»)];
                                      Con (SOME (Short «::»))
                                        [Lit (IntLit 0);
                                         Con (SOME (Short «::»))
                                           [Lit (IntLit 2);
                                            Con (SOME (Short «::»))
                                              [Lit (IntLit 4);
                                               Con (SOME (Short «::»))
                                                 [Lit (IntLit 6);
                                                  Con (SOME (Short «::»)) [Lit (IntLit 8); Con (SOME (Short «[]»)) []]]]]];
                                      Con (SOME (Short «None»)) []]; Con (SOME (Short «[]»)) []]]]];
                       App Opapp
                         [Var (Short «data_to_word_list_seq»);
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                               [Lit (IntLit 3);
                                Con (SOME (Long «from_wordProg» (Short «Op»)))
                                  [Con (SOME (Short «Sub»)) [];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 4)];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 6)];
                                         Con (SOME (Short «[]»)) []]]]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «If»)))
                                  [Con (SOME (Short «Lower»)) []; Lit (IntLit 3);
                                   Con (SOME (Short «Reg_1»)) [Lit (IntLit 1)];
                                   Con (SOME (Long «from_wordProg» (Short «Call_1»)))
                                     [Con (SOME (Short «None»)) [];
                                      Con (SOME (Short «Some»)) [Var (Short «data_to_word_wordcopyadd_location»)];
                                      Con (SOME (Short «::»))
                                        [Lit (IntLit 0);
                                         Con (SOME (Short «::»))
                                           [Lit (IntLit 2);
                                            Con (SOME (Short «::»))
                                              [Lit (IntLit 4);
                                               Con (SOME (Short «::»))
                                                 [Lit (IntLit 6);
                                                  Con (SOME (Short «::»)) [Lit (IntLit 8); Con (SOME (Short «[]»)) []]]]]];
                                      Con (SOME (Short «None»)) []];
                                   Con (SOME (Long «from_wordProg» (Short «Call_1»)))
                                     [Con (SOME (Short «None»)) [];
                                      Con (SOME (Short «Some»)) [Var (Short «data_to_word_wordcopyloop_location»)];
                                      Con (SOME (Short «::»))
                                        [Lit (IntLit 0);
                                         Con (SOME (Short «::»))
                                           [Lit (IntLit 2);
                                            Con (SOME (Short «::»))
                                              [Lit (IntLit 4);
                                               Con (SOME (Short «::»))
                                                 [Lit (IntLit 6);
                                                  Con (SOME (Short «::»)) [Lit (IntLit 8); Con (SOME (Short «[]»)) []]]]]];
                                      Con (SOME (Short «None»)) []]]; Con (SOME (Short «[]»)) []]]]];
                    Con (SOME (Short «[]»)) []]]]]]) -/
def data_to_word_wordcopy_code_v : v :=
  Closure (merge_env from_dataProg_env_233 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "If")))))
      [Con (some («namespace».Short (implode (lit "Equal_1")))) [], Lit (IntLit (int_of_num 2)),
        Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 0))],
        Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Return_1")))))
          [Lit (IntLit (int_of_num 0)),
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (IntLit (int_of_num 8)), Con (some («namespace».Short (implode (lit "[]")))) []]],
        App Opapp
          [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
            Con (some («namespace».Short (implode (lit "::"))))
              [Con
                  (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                  [Lit (IntLit (int_of_num 1)),
                    Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg"))
                          («namespace».Short (implode (lit "Shift_2")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsl"))))) [],
                        Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Var_1")))))
                          [Lit (IntLit (int_of_num 2))],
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
                                (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                      [Lit (IntLit (int_of_num 3)),
                        Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Op")))))
                          [Con (some («namespace».Short (implode (lit "Sub")))) [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Var_1")))))
                                  [Lit (IntLit (int_of_num 6))],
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
                            («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "If")))))
                          [Con (some («namespace».Short (implode (lit "Lower")))) [], Lit (IntLit (int_of_num 3)),
                            Con (some («namespace».Short (implode (lit "Reg_1")))) [Lit (IntLit (int_of_num 1))],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Assign")))))
                                      [Lit (IntLit (int_of_num 4)),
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
                                                  [Lit (IntLit (int_of_num 4))],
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
                                          [Lit (IntLit (int_of_num 6)),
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
                                                      [Lit (IntLit (int_of_num 6))],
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
                                                  («namespace».Short (implode (lit "Call_1")))))
                                              [Con (some («namespace».Short (implode (lit "None")))) [],
                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "data_to_word_wordcopysub_location")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (IntLit (int_of_num 0)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (IntLit (int_of_num 2)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (IntLit (int_of_num 4)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (IntLit (int_of_num 6)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (IntLit (int_of_num 8)),
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]]]],
                                                Con (some («namespace».Short (implode (lit "None")))) []],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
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
                                                  [Lit (IntLit (int_of_num 4))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Var_1")))))
                                                      [Lit (IntLit (int_of_num 6))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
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
                                                  («namespace».Short (implode (lit "Call_1")))))
                                              [Con (some («namespace».Short (implode (lit "None")))) [],
                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "data_to_word_wordcopyadd_location")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (IntLit (int_of_num 0)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (IntLit (int_of_num 2)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (IntLit (int_of_num 4)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (IntLit (int_of_num 6)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (IntLit (int_of_num 8)),
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]]]],
                                                Con (some («namespace».Short (implode (lit "None")))) []],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Call_1")))))
                                              [Con (some («namespace».Short (implode (lit "None")))) [],
                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "data_to_word_wordcopyloop_location")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (IntLit (int_of_num 0)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (IntLit (int_of_num 2)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (IntLit (int_of_num 4)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (IntLit (int_of_num 6)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (IntLit (int_of_num 8)),
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]]]],
                                                Con (some («namespace».Short (implode (lit "None")))) []]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]])

/- HOL4: from_dataProg_env_234 = write «data_to_word_wordcopy_code» data_to_word_wordcopy_code_v from_dataProg_env_233 -/
def from_dataProg_env_234 : sem_env v :=
  write (implode (lit "data_to_word_wordcopy_code")) data_to_word_wordcopy_code_v from_dataProg_env_233

/- HOL4: data_to_word_wordcopyloop_code_v =
  Closure (merge_env from_dataProg_env_234 (merge_env from_wordProg_env_403 init_env)) «v3»
    (Con (SOME (Long «from_wordProg» (Short «If»)))
       [Con (SOME (Short «Lower»)) []; Lit (IntLit 2); Con (SOME (Short «Imm_1»)) [Lit (IntLit 12)];
        Con (SOME (Long «from_wordProg» (Short «Call_1»)))
          [Con (SOME (Short «None»)) []; Con (SOME (Short «Some»)) [Var (Short «data_to_word_wordcopyadd_location»)];
           Con (SOME (Short «::»))
             [Lit (IntLit 0);
              Con (SOME (Short «::»))
                [Lit (IntLit 2);
                 Con (SOME (Short «::»))
                   [Lit (IntLit 4);
                    Con (SOME (Short «::»))
                      [Lit (IntLit 6); Con (SOME (Short «::»)) [Lit (IntLit 8); Con (SOME (Short «[]»)) []]]]]];
           Con (SOME (Short «None»)) []];
        App Opapp
          [Var (Short «data_to_word_list_seq»);
           App ListAppend
             [App ListAppend
                [App Opapp
                   [App Opapp
                      [Var (Long «List» (Short «genlist»));
                       Fun «v1»
                         (Con (SOME (Long «from_wordProg» (Short «Assign»)))
                            [App (Arith Add IntT)
                               [App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v1»)]; Lit (IntLit 1)];
                             Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                               [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                  [Con (SOME (Short «Add»)) [];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 4)];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                           [App (Arith Mul IntT)
                                              [Var (Short «v1»);
                                               App Opapp
                                                 [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                  App Opapp
                                                    [Var
                                                       (Long «from_labProg»
                                                          (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                     Var (Short «v3»)]]]]; Con (SOME (Short «[]»)) []]]]]])];
                    Lit (IntLit 6)];
                 App Opapp
                   [App Opapp
                      [Var (Long «List» (Short «genlist»));
                       Fun «v2»
                         (Con (SOME (Long «from_wordProg» (Short «Store_1»)))
                            [Con (SOME (Long «from_wordProg» (Short «Op»)))
                               [Con (SOME (Short «Add»)) [];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 6)];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                        [App (Arith Mul IntT)
                                           [Var (Short «v2»);
                                            App Opapp
                                              [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                               App Opapp
                                                 [Var
                                                    (Long «from_labProg»
                                                       (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                  Var (Short «v3»)]]]]; Con (SOME (Short «[]»)) []]]];
                             App (Arith Add IntT)
                               [App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v2»)]; Lit (IntLit 1)]])];
                    Lit (IntLit 6)]];
              Con (SOME (Short «::»))
                [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                   [Lit (IntLit 2);
                    Con (SOME (Long «from_wordProg» (Short «Op»)))
                      [Con (SOME (Short «Sub»)) [];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 2)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 12)];
                             Con (SOME (Short «[]»)) []]]]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                      [Lit (IntLit 4);
                       Con (SOME (Long «from_wordProg» (Short «Op»)))
                         [Con (SOME (Short «Add»)) [];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 4)];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                  [App (Arith Mul IntT)
                                     [Lit (IntLit 6);
                                      App Opapp
                                        [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                         App Opapp
                                           [Var
                                              (Long «from_labProg»
                                                 (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                            Var (Short «v3»)]]]]; Con (SOME (Short «[]»)) []]]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                         [Lit (IntLit 6);
                          Con (SOME (Long «from_wordProg» (Short «Op»)))
                            [Con (SOME (Short «Add»)) [];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 6)];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                     [App (Arith Mul IntT)
                                        [Lit (IntLit 6);
                                         App Opapp
                                           [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                            App Opapp
                                              [Var
                                                 (Long «from_labProg»
                                                    (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                               Var (Short «v3»)]]]]; Con (SOME (Short «[]»)) []]]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_wordProg» (Short «Call_1»)))
                            [Con (SOME (Short «None»)) [];
                             Con (SOME (Short «Some»)) [Var (Short «data_to_word_wordcopyloop_location»)];
                             Con (SOME (Short «::»))
                               [Lit (IntLit 0);
                                Con (SOME (Short «::»))
                                  [Lit (IntLit 2);
                                   Con (SOME (Short «::»))
                                     [Lit (IntLit 4);
                                      Con (SOME (Short «::»))
                                        [Lit (IntLit 6);
                                         Con (SOME (Short «::»)) [Lit (IntLit 8); Con (SOME (Short «[]»)) []]]]]];
                             Con (SOME (Short «None»)) []]; Con (SOME (Short «[]»)) []]]]]]]]) -/
def data_to_word_wordcopyloop_code_v : v :=
  Closure (merge_env from_dataProg_env_234 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v3"))
    (Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "If")))))
      [Con (some («namespace».Short (implode (lit "Lower")))) [], Lit (IntLit (int_of_num 2)),
        Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 12))],
        Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Call_1")))))
          [Con (some («namespace».Short (implode (lit "None")))) [],
            Con (some («namespace».Short (implode (lit "Some"))))
              [Ident («namespace».Short (implode (lit "data_to_word_wordcopyadd_location")))],
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (IntLit (int_of_num 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (IntLit (int_of_num 2)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (IntLit (int_of_num 4)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (IntLit (int_of_num 6)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (IntLit (int_of_num 8)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
            Con (some («namespace».Short (implode (lit "None")))) []],
        App Opapp
          [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
            App ListAppend
              [App ListAppend
                  [App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "genlist")))),
                            Fun (implode (lit "v1"))
                              (Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Assign")))))
                                [App (Arith ast.Add IntT)
                                    [App (Arith ast.Mul IntT)
                                        [Lit (IntLit (int_of_num 2)), Ident («namespace».Short (implode (lit "v1")))],
                                      Lit (IntLit (int_of_num 1))],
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
                                                [Lit (IntLit (int_of_num 4))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Const_2")))))
                                                    [App (Arith ast.Mul IntT)
                                                        [Ident («namespace».Short (implode (lit "v1"))),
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
                                                                  Ident («namespace».Short (implode (lit "v3")))]]]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]])],
                        Lit (IntLit (int_of_num 6))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "genlist")))),
                            Fun (implode (lit "v2"))
                              (Con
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
                                            [Lit (IntLit (int_of_num 6))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Const_2")))))
                                                [App (Arith ast.Mul IntT)
                                                    [Ident («namespace».Short (implode (lit "v2"))),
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
                                                              Ident («namespace».Short (implode (lit "v3")))]]]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                  App (Arith ast.Add IntT)
                                    [App (Arith ast.Mul IntT)
                                        [Lit (IntLit (int_of_num 2)), Ident («namespace».Short (implode (lit "v2")))],
                                      Lit (IntLit (int_of_num 1))]])],
                        Lit (IntLit (int_of_num 6))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                      [Lit (IntLit (int_of_num 2)),
                        Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Op")))))
                          [Con (some («namespace».Short (implode (lit "Sub")))) [],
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
                                          («namespace».Short (implode (lit "Const_2")))))
                                      [Lit (IntLit (int_of_num 12))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Assign")))))
                          [Lit (IntLit (int_of_num 4)),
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
                                      [Lit (IntLit (int_of_num 4))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Const_2")))))
                                          [App (Arith ast.Mul IntT)
                                              [Lit (IntLit (int_of_num 6)),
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
                                                        Ident («namespace».Short (implode (lit "v3")))]]]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Assign")))))
                              [Lit (IntLit (int_of_num 6)),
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
                                          [Lit (IntLit (int_of_num 6))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Const_2")))))
                                              [App (Arith ast.Mul IntT)
                                                  [Lit (IntLit (int_of_num 6)),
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
                                                            Ident («namespace».Short (implode (lit "v3")))]]]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Call_1")))))
                                  [Con (some («namespace».Short (implode (lit "None")))) [],
                                    Con (some («namespace».Short (implode (lit "Some"))))
                                      [Ident («namespace».Short (implode (lit "data_to_word_wordcopyloop_location")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (IntLit (int_of_num 0)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (IntLit (int_of_num 2)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (IntLit (int_of_num 4)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (IntLit (int_of_num 6)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (IntLit (int_of_num 8)),
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                                    Con (some («namespace».Short (implode (lit "None")))) []],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]])

/- HOL4: from_dataProg_env_235 =
  write «data_to_word_wordcopyloop_code» data_to_word_wordcopyloop_code_v from_dataProg_env_234 -/
def from_dataProg_env_235 : sem_env v :=
  write (implode (lit "data_to_word_wordcopyloop_code")) data_to_word_wordcopyloop_code_v from_dataProg_env_234

/- HOL4: data_to_word_wordcopyadd_code_v =
  Closure (merge_env from_dataProg_env_235 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Con (SOME (Long «from_wordProg» (Short «If»)))
       [Con (SOME (Short «Equal_1»)) []; Lit (IntLit 2); Con (SOME (Short «Imm_1»)) [Lit (IntLit 0)];
        Con (SOME (Long «from_wordProg» (Short «Return_1»)))
          [Lit (IntLit 0); Con (SOME (Short «::»)) [Lit (IntLit 8); Con (SOME (Short «[]»)) []]];
        App Opapp
          [Var (Short «data_to_word_list_seq»);
           Con (SOME (Short «::»))
             [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                [Lit (IntLit 1);
                 Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                   [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 4)]]];
              Con (SOME (Short «::»))
                [Con (SOME (Long «from_wordProg» (Short «Store_1»)))
                   [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 6)]; Lit (IntLit 1)];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                      [Lit (IntLit 2);
                       Con (SOME (Long «from_wordProg» (Short «Op»)))
                         [Con (SOME (Short «Sub»)) [];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 2)];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 2)];
                                Con (SOME (Short «[]»)) []]]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                         [Lit (IntLit 4);
                          Con (SOME (Long «from_wordProg» (Short «Op»)))
                            [Con (SOME (Short «Add»)) [];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 4)];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                     [App Opapp
                                        [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                         App Opapp
                                           [Var
                                              (Long «from_labProg»
                                                 (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                            Var (Short «v1»)]]]; Con (SOME (Short «[]»)) []]]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                            [Lit (IntLit 6);
                             Con (SOME (Long «from_wordProg» (Short «Op»)))
                               [Con (SOME (Short «Add»)) [];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 6)];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                        [App Opapp
                                           [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                            App Opapp
                                              [Var
                                                 (Long «from_labProg»
                                                    (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                               Var (Short «v1»)]]]; Con (SOME (Short «[]»)) []]]]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «Call_1»)))
                               [Con (SOME (Short «None»)) [];
                                Con (SOME (Short «Some»)) [Var (Short «data_to_word_wordcopyadd_location»)];
                                Con (SOME (Short «::»))
                                  [Lit (IntLit 0);
                                   Con (SOME (Short «::»))
                                     [Lit (IntLit 2);
                                      Con (SOME (Short «::»))
                                        [Lit (IntLit 4);
                                         Con (SOME (Short «::»))
                                           [Lit (IntLit 6);
                                            Con (SOME (Short «::»)) [Lit (IntLit 8); Con (SOME (Short «[]»)) []]]]]];
                                Con (SOME (Short «None»)) []]; Con (SOME (Short «[]»)) []]]]]]]]]) -/
def data_to_word_wordcopyadd_code_v : v :=
  Closure (merge_env from_dataProg_env_235 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "If")))))
      [Con (some («namespace».Short (implode (lit "Equal_1")))) [], Lit (IntLit (int_of_num 2)),
        Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 0))],
        Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Return_1")))))
          [Lit (IntLit (int_of_num 0)),
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (IntLit (int_of_num 8)), Con (some («namespace».Short (implode (lit "[]")))) []]],
        App Opapp
          [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
            Con (some («namespace».Short (implode (lit "::"))))
              [Con
                  (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                  [Lit (IntLit (int_of_num 1)),
                    Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Load_1")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Var_1")))))
                          [Lit (IntLit (int_of_num 4))]]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg"))
                          («namespace».Short (implode (lit "Store_1")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Var_1")))))
                          [Lit (IntLit (int_of_num 6))],
                        Lit (IntLit (int_of_num 1))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Assign")))))
                          [Lit (IntLit (int_of_num 2)),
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
                                      [Lit (IntLit (int_of_num 2))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Const_2")))))
                                          [Lit (IntLit (int_of_num 2))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Assign")))))
                              [Lit (IntLit (int_of_num 4)),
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
                                          [Lit (IntLit (int_of_num 4))],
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
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Assign")))))
                                  [Lit (IntLit (int_of_num 6)),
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
                                              [Lit (IntLit (int_of_num 6))],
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
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Call_1")))))
                                      [Con (some («namespace».Short (implode (lit "None")))) [],
                                        Con (some («namespace».Short (implode (lit "Some"))))
                                          [Ident
                                              («namespace».Short (implode (lit "data_to_word_wordcopyadd_location")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (IntLit (int_of_num 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (IntLit (int_of_num 2)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (IntLit (int_of_num 4)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (IntLit (int_of_num 6)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (IntLit (int_of_num 8)),
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                                        Con (some («namespace».Short (implode (lit "None")))) []],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]])

/- HOL4: from_dataProg_env_236 =
  write «data_to_word_wordcopyadd_code» data_to_word_wordcopyadd_code_v from_dataProg_env_235 -/
def from_dataProg_env_236 : sem_env v :=
  write (implode (lit "data_to_word_wordcopyadd_code")) data_to_word_wordcopyadd_code_v from_dataProg_env_235

/- HOL4: data_to_word_wordcopysub_code_v =
  Closure (merge_env from_dataProg_env_236 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Con (SOME (Long «from_wordProg» (Short «If»)))
       [Con (SOME (Short «Equal_1»)) []; Lit (IntLit 2); Con (SOME (Short «Imm_1»)) [Lit (IntLit 0)];
        Con (SOME (Long «from_wordProg» (Short «Return_1»)))
          [Lit (IntLit 0); Con (SOME (Short «::»)) [Lit (IntLit 8); Con (SOME (Short «[]»)) []]];
        App Opapp
          [Var (Short «data_to_word_list_seq»);
           Con (SOME (Short «::»))
             [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                [Lit (IntLit 4);
                 Con (SOME (Long «from_wordProg» (Short «Op»)))
                   [Con (SOME (Short «Sub»)) [];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 4)];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                            [App Opapp
                               [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                App Opapp
                                  [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                   Var (Short «v1»)]]]; Con (SOME (Short «[]»)) []]]]];
              Con (SOME (Short «::»))
                [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                   [Lit (IntLit 6);
                    Con (SOME (Long «from_wordProg» (Short «Op»)))
                      [Con (SOME (Short «Sub»)) [];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 6)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                               [App Opapp
                                  [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                   App Opapp
                                     [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                      Var (Short «v1»)]]]; Con (SOME (Short «[]»)) []]]]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                      [Lit (IntLit 1);
                       Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                         [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 4)]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «from_wordProg» (Short «Store_1»)))
                         [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 6)]; Lit (IntLit 1)];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                            [Lit (IntLit 2);
                             Con (SOME (Long «from_wordProg» (Short «Op»)))
                               [Con (SOME (Short «Sub»)) [];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 2)];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 2)];
                                      Con (SOME (Short «[]»)) []]]]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «Call_1»)))
                               [Con (SOME (Short «None»)) [];
                                Con (SOME (Short «Some»)) [Var (Short «data_to_word_wordcopysub_location»)];
                                Con (SOME (Short «::»))
                                  [Lit (IntLit 0);
                                   Con (SOME (Short «::»))
                                     [Lit (IntLit 2);
                                      Con (SOME (Short «::»))
                                        [Lit (IntLit 4);
                                         Con (SOME (Short «::»))
                                           [Lit (IntLit 6);
                                            Con (SOME (Short «::»)) [Lit (IntLit 8); Con (SOME (Short «[]»)) []]]]]];
                                Con (SOME (Short «None»)) []]; Con (SOME (Short «[]»)) []]]]]]]]]) -/
def data_to_word_wordcopysub_code_v : v :=
  Closure (merge_env from_dataProg_env_236 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "If")))))
      [Con (some («namespace».Short (implode (lit "Equal_1")))) [], Lit (IntLit (int_of_num 2)),
        Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 0))],
        Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Return_1")))))
          [Lit (IntLit (int_of_num 0)),
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (IntLit (int_of_num 8)), Con (some («namespace».Short (implode (lit "[]")))) []]],
        App Opapp
          [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
            Con (some («namespace».Short (implode (lit "::"))))
              [Con
                  (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                  [Lit (IntLit (int_of_num 4)),
                    Con
                      (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Op")))))
                      [Con (some («namespace».Short (implode (lit "Sub")))) [],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Var_1")))))
                              [Lit (IntLit (int_of_num 4))],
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
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                      [Lit (IntLit (int_of_num 6)),
                        Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Op")))))
                          [Con (some («namespace».Short (implode (lit "Sub")))) [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Var_1")))))
                                  [Lit (IntLit (int_of_num 6))],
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
                                  («namespace».Short (implode (lit "Load_1")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Var_1")))))
                                  [Lit (IntLit (int_of_num 4))]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Store_1")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Var_1")))))
                                  [Lit (IntLit (int_of_num 6))],
                                Lit (IntLit (int_of_num 1))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Assign")))))
                                  [Lit (IntLit (int_of_num 2)),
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
                                              [Lit (IntLit (int_of_num 2))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Const_2")))))
                                                  [Lit (IntLit (int_of_num 2))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Call_1")))))
                                      [Con (some («namespace».Short (implode (lit "None")))) [],
                                        Con (some («namespace».Short (implode (lit "Some"))))
                                          [Ident
                                              («namespace».Short (implode (lit "data_to_word_wordcopysub_location")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (IntLit (int_of_num 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (IntLit (int_of_num 2)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (IntLit (int_of_num 4)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (IntLit (int_of_num 6)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (IntLit (int_of_num 8)),
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                                        Con (some («namespace».Short (implode (lit "None")))) []],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]])

/- HOL4: from_dataProg_env_237 =
  write «data_to_word_wordcopysub_code» data_to_word_wordcopysub_code_v from_dataProg_env_236 -/
def from_dataProg_env_237 : sem_env v :=
  write (implode (lit "data_to_word_wordcopysub_code")) data_to_word_wordcopysub_code_v from_dataProg_env_236

/- HOL4: data_to_word_compile_part_v =
  Closure (merge_env from_dataProg_env_237 (merge_env from_wordProg_env_403 init_env)) «v7»
    (Fun «v8»
       (Mat (Var (Short «v8»))
          [(Pcon NONE [Pvar «v6»; Pvar «v5»],
            Mat (Var (Short «v5»))
              [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v3»))
                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                    Con NONE
                      [Var (Short «v6»);
                       Con NONE
                         [App (Arith Add IntT) [Var (Short «v4»); Lit (IntLit 1)];
                          Con NONE
                            [App Opapp
                               [Var (Short «fst»);
                                App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «data_to_word_comp»); Var (Short «v7»)];
                                         Var (Short «v6»)]; Lit (IntLit 2)]; Var (Short «v2»)]]; Var (Short «v1»)]]])])])])) -/
def data_to_word_compile_part_v : v :=
  Closure (merge_env from_dataProg_env_237 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Mat (Ident («namespace».Short (implode (lit "v8"))))
        [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
            Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Mat (Ident («namespace».Short (implode (lit "v3"))))
                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        Con none
                          [Ident («namespace».Short (implode (lit "v6"))),
                            Con none
                              [App (Arith ast.Add IntT)
                                  [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 1))],
                                Con none
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "fst"))),
                                        App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "data_to_word_comp"))),
                                                        Ident («namespace».Short (implode (lit "v7")))],
                                                    Ident («namespace».Short (implode (lit "v6")))],
                                                Lit (IntLit (int_of_num 2))],
                                            Ident («namespace».Short (implode (lit "v2")))]],
                                    Ident («namespace».Short (implode (lit "v1")))]]])])])]))

/- HOL4: from_dataProg_env_238 = write «data_to_word_compile_part» data_to_word_compile_part_v from_dataProg_env_237 -/
def from_dataProg_env_238 : sem_env v :=
  write (implode (lit "data_to_word_compile_part")) data_to_word_compile_part_v from_dataProg_env_237

/- HOL4: data_to_word_compile_v =
  Closure (merge_env from_dataProg_env_238 (merge_env from_wordProg_env_403 init_env)) «v9»
    (Fun «v11»
       (Fun «v12»
          (Fun «v10»
             (Let (SOME «v8»)
                (App Opapp
                   [App Opapp
                      [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefhas_fp_ops_fupd»));
                       App Opapp
                         [Var (Short «const»);
                          App (Test (Compare Lt) IntT)
                            [Lit (IntLit 1);
                             App Opapp [Var (Short «recordtypeasm_configseldeffp_reg_count»); Var (Short «v12»)]]]];
                    App Opapp
                      [App Opapp
                         [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefhas_fp_tern_fupd»));
                          App Opapp
                            [Var (Short «const»);
                             Log Andalso
                               (App Equality
                                  [App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v12»)];
                                   Con (SOME (Short «Armv7»)) []])
                               (App (Test (Compare Lt) IntT)
                                  [Lit (IntLit 2);
                                   App Opapp [Var (Short «recordtypeasm_configseldeffp_reg_count»); Var (Short «v12»)]])]];
                       Var (Short «v9»)]])
                (Let (SOME «v1»)
                   (App ListAppend
                      [App Opapp
                         [App Opapp
                            [Var (Long «List» (Short «map»));
                             Fun «v7»
                               (Mat (Var (Short «v7»))
                                  [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                                    Mat (Var (Short «v5»))
                                      [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                        Con NONE
                                          [Var (Short «v6»);
                                           Con NONE
                                             [Var (Short «v4»);
                                              Con NONE
                                                [Var (Short «v3»);
                                                 Con (SOME (Long «explorerProg» (Short «Metadata»)))
                                                   [Mat
                                                      (App Opapp
                                                         [App Opapp
                                                            [Var (Long «Alist» (Short «lookup»));
                                                             App Opapp
                                                               [Var (Short «data_to_word_stub_names»); Con NONE []]];
                                                          Var (Short «v6»)])
                                                      [(Pcon (SOME (Short «None»)) [],Lit (StrLit «»));
                                                       (Pcon (SOME (Short «Some»)) [Pvar «v2»],Var (Short «v2»))];
                                                    Con (SOME (Short «::»))
                                                      [Con (SOME (Long «explorerProg» (Short «Stub»))) [];
                                                       Con (SOME (Short «[]»)) []]]]]])])])];
                          App ListAppend
                            [Con (SOME (Short «::»))
                               [Con NONE
                                  [Lit (IntLit 7);
                                   Con NONE
                                     [Lit (IntLit 4);
                                      App Opapp [Var (Short «data_to_word_fromlist_code»); Var (Short «v8»)]]];
                                Con (SOME (Short «::»))
                                  [Con NONE
                                     [Lit (IntLit 8);
                                      Con NONE
                                        [Lit (IntLit 6);
                                         App Opapp [Var (Short «data_to_word_fromlist1_code»); Var (Short «v8»)]]];
                                   Con (SOME (Short «::»))
                                     [Con NONE
                                        [Lit (IntLit 9);
                                         Con NONE
                                           [Lit (IntLit 4);
                                            App Opapp [Var (Short «data_to_word_refbyte_code»); Var (Short «v8»)]]];
                                      Con (SOME (Short «::»))
                                        [Con NONE
                                           [Lit (IntLit 10);
                                            Con NONE
                                              [Lit (IntLit 3);
                                               App Opapp [Var (Short «data_to_word_refarray_code»); Var (Short «v8»)]]];
                                         Con (SOME (Short «::»))
                                           [Con NONE
                                              [Lit (IntLit 11);
                                               Con NONE
                                                 [Lit (IntLit 5);
                                                  App Opapp
                                                    [Var (Short «data_to_word_replicate_code»); Var (Short «v8»)]]];
                                            Con (SOME (Short «::»))
                                              [Con NONE
                                                 [Lit (IntLit 12);
                                                  Con NONE
                                                    [Lit (IntLit 4);
                                                     App Opapp
                                                       [Var (Short «data_to_word_anyarith_code»); Var (Short «v8»)]]];
                                               Con (SOME (Short «::»))
                                                 [Con NONE
                                                    [Lit (IntLit 13);
                                                     Con NONE [Lit (IntLit 3); Var (Short «data_to_word_add_code»)]];
                                                  Con (SOME (Short «::»))
                                                    [Con NONE
                                                       [Lit (IntLit 14);
                                                        Con NONE [Lit (IntLit 3); Var (Short «data_to_word_sub_code»)]];
                                                     Con (SOME (Short «::»))
                                                       [Con NONE
                                                          [Lit (IntLit 15);
                                                           Con NONE
                                                             [Lit (IntLit 3); Var (Short «data_to_word_mul_code»)]];
                                                        Con (SOME (Short «::»))
                                                          [Con NONE
                                                             [Lit (IntLit 16);
                                                              Con NONE
                                                                [Lit (IntLit 3); Var (Short «data_to_word_div_code»)]];
                                                           Con (SOME (Short «::»))
                                                             [Con NONE
                                                                [Lit (IntLit 17);
                                                                 Con NONE
                                                                   [Lit (IntLit 3); Var (Short «data_to_word_mod_code»)]];
                                                              Con (SOME (Short «::»))
                                                                [Con NONE
                                                                   [Lit (IntLit 18);
                                                                    Con NONE
                                                                      [Lit (IntLit 4);
                                                                       App Opapp
                                                                         [Var (Short «data_to_word_compare1_code»);
                                                                          Var (Short «v8»)]]];
                                                                 Con (SOME (Short «::»))
                                                                   [Con NONE
                                                                      [Lit (IntLit 19);
                                                                       Con NONE
                                                                         [Lit (IntLit 3);
                                                                          App Opapp
                                                                            [Var (Short «data_to_word_compare_code»);
                                                                             Var (Short «v8»)]]];
                                                                    Con (SOME (Short «::»))
                                                                      [Con NONE
                                                                         [Lit (IntLit 20);
                                                                          Con NONE
                                                                            [Lit (IntLit 4);
                                                                             App Opapp
                                                                               [Var (Short «data_to_word_equal1_code»);
                                                                                Var (Short «v8»)]]];
                                                                       Con (SOME (Short «::»))
                                                                         [Con NONE
                                                                            [Lit (IntLit 21);
                                                                             Con NONE
                                                                               [Lit (IntLit 3);
                                                                                App Opapp
                                                                                  [Var (Short «data_to_word_equal_code»);
                                                                                   Var (Short «v8»)]]];
                                                                          Con (SOME (Short «::»))
                                                                            [Con NONE
                                                                               [Lit (IntLit 22);
                                                                                Con NONE
                                                                                  [Lit (IntLit 7);
                                                                                   App Opapp
                                                                                     [Var
                                                                                        (Short
                                                                                           «data_to_word_longdiv1_code»);
                                                                                      Var (Short «v8»)]]];
                                                                             Con (SOME (Short «::»))
                                                                               [Con NONE
                                                                                  [Lit (IntLit 23);
                                                                                   Con NONE
                                                                                     [Lit (IntLit 4);
                                                                                      App Opapp
                                                                                        [Var
                                                                                           (Short
                                                                                              «data_to_word_longdiv_code»);
                                                                                         Var (Short «v8»)]]];
                                                                                Con (SOME (Short «::»))
                                                                                  [Con NONE
                                                                                     [Lit (IntLit 29);
                                                                                      Con NONE
                                                                                        [Lit (IntLit 3);
                                                                                         App Opapp
                                                                                           [Var
                                                                                              (Short
                                                                                                 «data_to_word_install_code»);
                                                                                            Var (Short «v8»)]]];
                                                                                   Con (SOME (Short «::»))
                                                                                     [Con NONE
                                                                                        [Lit (IntLit 30);
                                                                                         Con NONE
                                                                                           [Lit (IntLit 5);
                                                                                            App Opapp
                                                                                              [Var
                                                                                                 (Short
                                                                                                    «data_to_word_bytecopyalign_code»);
                                                                                               Var (Short «v8»)]]];
                                                                                      Con (SOME (Short «::»))
                                                                                        [Con NONE
                                                                                           [Lit (IntLit 31);
                                                                                            Con NONE
                                                                                              [Lit (IntLit 4);
                                                                                               App Opapp
                                                                                                 [Var
                                                                                                    (Short
                                                                                                       «data_to_word_installdata_code»);
                                                                                                  Var (Short «v8»)]]];
                                                                                         Con (SOME (Short «::»))
                                                                                           [Con NONE
                                                                                              [Lit (IntLit 33);
                                                                                               Con NONE
                                                                                                 [Lit (IntLit 3);
                                                                                                  App Opapp
                                                                                                    [Var
                                                                                                       (Short
                                                                                                          «data_to_word_append_code»);
                                                                                                     Var (Short «v8»)]]];
                                                                                            Con (SOME (Short «::»))
                                                                                              [Con NONE
                                                                                                 [Lit (IntLit 34);
                                                                                                  Con NONE
                                                                                                    [Lit (IntLit 6);
                                                                                                     App Opapp
                                                                                                       [Var
                                                                                                          (Short
                                                                                                             «data_to_word_appendmainloop_code»);
                                                                                                        Var (Short «v8»)]]];
                                                                                               Con (SOME (Short «::»))
                                                                                                 [Con NONE
                                                                                                    [Lit (IntLit 35);
                                                                                                     Con NONE
                                                                                                       [Lit (IntLit 3);
                                                                                                        App Opapp
                                                                                                          [Var
                                                                                                             (Short
                                                                                                                «data_to_word_appendlenloop_code»);
                                                                                                           Var
                                                                                                             (Short «v8»)]]];
                                                                                                  Con
                                                                                                    (SOME (Short «::»))
                                                                                                    [Con NONE
                                                                                                       [Lit (IntLit 36);
                                                                                                        Con NONE
                                                                                                          [Lit
                                                                                                             (IntLit 4);
                                                                                                           App Opapp
                                                                                                             [Var
                                                                                                                (Short
                                                                                                                   «data_to_word_xorloop_code»);
                                                                                                              Var
                                                                                                                (Short
                                                                                                                   «v8»)]]];
                                                                                                     Con
                                                                                                       (SOME
                                                                                                          (Short «::»))
                                                                                                       [Con NONE
                                                                                                          [Lit
                                                                                                             (IntLit 37);
                                                                                                           Con NONE
                                                                                                             [Lit
                                                                                                                (IntLit
                                                                                                                   3);
                                                                                                              App Opapp
                                                                                                                [Var
                                                                                                                   (Short
                                                                                                                      «data_to_word_smallnumdivmod_code»);
                                                                                                                 Var
                                                                                                                   (Short
                                                                                                                      «v8»)]]];
                                                                                                        Con
                                                                                                          (SOME
                                                                                                             (Short «::»))
                                                                                                          [Con NONE
                                                                                                             [Lit
                                                                                                                (IntLit
                                                                                                                   38);
                                                                                                              Con NONE
                                                                                                                [Lit
                                                                                                                   (IntLit
                                                                                                                      6);
                                                                                                                 App
                                                                                                                   Opapp
                                                                                                                   [Var
                                                                                                                      (Short
                                                                                                                         «data_to_word_stringcmploop_code»);
                                                                                                                    Var
                                                                                                                      (Short
                                                                                                                         «v8»)]]];
                                                                                                           Con
                                                                                                             (SOME
                                                                                                                (Short
                                                                                                                   «::»))
                                                                                                             [Con NONE
                                                                                                                [Lit
                                                                                                                   (IntLit
                                                                                                                      39);
                                                                                                                 Con
                                                                                                                   NONE
                                                                                                                   [Lit
                                                                                                                      (IntLit
                                                                                                                         5);
                                                                                                                    App
                                                                                                                      Opapp
                                                                                                                      [Var
                                                                                                                         (Short
                                                                                                                            «data_to_word_scaneq_code»);
                                                                                                                       Var
                                                                                                                         (Short
                                                                                                                            «v8»)]]];
                                                                                                              Con
                                                                                                                (SOME
                                                                                                                   (Short
                                                                                                                      «::»))
                                                                                                                [Con
                                                                                                                   NONE
                                                                                                                   [Lit
                                                                                                                      (IntLit
                                                                                                                         40);
                                                                                                                    Con
                                                                                                                      NONE
                                                                                                                      [Lit
                                                                                                                         (IntLit
                                                                                                                            5);
                                                                                                                       App
                                                                                                                         Opapp
                                                                                                                         [Var
                                                                                                                            (Short
                                                                                                                               «data_to_word_scanneq_code»);
                                                                                                                          Var
                                                                                                                            (Short
                                                                                                                               «v8»)]]];
                                                                                                                 Con
                                                                                                                   (SOME
                                                                                                                      (Short
                                                                                                                         «::»))
                                                                                                                   [Con
                                                                                                                      NONE
                                                                                                                      [Lit
                                                                                                                         (IntLit
                                                                                                                            24);
                                                                                                                       Con
                                                                                                                         NONE
                                                                                                                         [Lit
                                                                                                                            (IntLit
                                                                                                                               5);
                                                                                                                          App
                                                                                                                            Opapp
                                                                                                                            [Var
                                                                                                                               (Short
                                                                                                                                  «data_to_word_memcopy_code»);
                                                                                                                             Var
                                                                                                                               (Short
                                                                                                                                  «v8»)]]];
                                                                                                                    Con
                                                                                                                      (SOME
                                                                                                                         (Short
                                                                                                                            «::»))
                                                                                                                      [Con
                                                                                                                         NONE
                                                                                                                         [Lit
                                                                                                                            (IntLit
                                                                                                                               25);
                                                                                                                          Con
                                                                                                                            NONE
                                                                                                                            [Lit
                                                                                                                               (IntLit
                                                                                                                                  6);
                                                                                                                             App
                                                                                                                               Opapp
                                                                                                                               [Var
                                                                                                                                  (Short
                                                                                                                                     «data_to_word_bytecopy_code»);
                                                                                                                                Var
                                                                                                                                  (Short
                                                                                                                                     «v8»)]]];
                                                                                                                       Con
                                                                                                                         (SOME
                                                                                                                            (Short
                                                                                                                               «::»))
                                                                                                                         [Con
                                                                                                                            NONE
                                                                                                                            [Lit
                                                                                                                               (IntLit
                                                                                                                                  26);
                                                                                                                             Con
                                                                                                                               NONE
                                                                                                                               [Lit
                                                                                                                                  (IntLit
                                                                                                                                     5);
                                                                                                                                Var
                                                                                                                                  (Short
                                                                                                                                     «data_to_word_bytecopyadd_code»)]];
                                                                                                                          Con
                                                                                                                            (SOME
                                                                                                                               (Short
                                                                                                                                  «::»))
                                                                                                                            [Con
                                                                                                                               NONE
                                                                                                                               [Lit
                                                                                                                                  (IntLit
                                                                                                                                     27);
                                                                                                                                Con
                                                                                                                                  NONE
                                                                                                                                  [Lit
                                                                                                                                     (IntLit
                                                                                                                                        5);
                                                                                                                                   Var
                                                                                                                                     (Short
                                                                                                                                        «data_to_word_bytecopysub_code»)]];
                                                                                                                             Con
                                                                                                                               (SOME
                                                                                                                                  (Short
                                                                                                                                     «::»))
                                                                                                                               [Con
                                                                                                                                  NONE
                                                                                                                                  [Lit
                                                                                                                                     (IntLit
                                                                                                                                        28);
                                                                                                                                   Con
                                                                                                                                     NONE
                                                                                                                                     [Lit
                                                                                                                                        (IntLit
                                                                                                                                           4);
                                                                                                                                      App
                                                                                                                                        Opapp
                                                                                                                                        [Var
                                                                                                                                           (Short
                                                                                                                                              «data_to_word_bytecopynew_code»);
                                                                                                                                         Var
                                                                                                                                           (Short
                                                                                                                                              «v8»)]]];
                                                                                                                                Con
                                                                                                                                  (SOME
                                                                                                                                     (Short
                                                                                                                                        «::»))
                                                                                                                                  [Con
                                                                                                                                     NONE
                                                                                                                                     [Lit
                                                                                                                                        (IntLit
                                                                                                                                           41);
                                                                                                                                      Con
                                                                                                                                        NONE
                                                                                                                                        [Lit
                                                                                                                                           (IntLit
                                                                                                                                              5);
                                                                                                                                         App
                                                                                                                                           Opapp
                                                                                                                                           [Var
                                                                                                                                              (Short
                                                                                                                                                 «data_to_word_wordcopy_code»);
                                                                                                                                            Var
                                                                                                                                              (Short
                                                                                                                                                 «v8»)]]];
                                                                                                                                   Con
                                                                                                                                     (SOME
                                                                                                                                        (Short
                                                                                                                                           «::»))
                                                                                                                                     [Con
                                                                                                                                        NONE
                                                                                                                                        [Lit
                                                                                                                                           (IntLit
                                                                                                                                              42);
                                                                                                                                         Con
                                                                                                                                           NONE
                                                                                                                                           [Lit
                                                                                                                                              (IntLit
                                                                                                                                                 5);
                                                                                                                                            App
                                                                                                                                              Opapp
                                                                                                                                              [Var
                                                                                                                                                 (Short
                                                                                                                                                    «data_to_word_wordcopyloop_code»);
                                                                                                                                               Var
                                                                                                                                                 (Short
                                                                                                                                                    «v8»)]]];
                                                                                                                                      Con
                                                                                                                                        (SOME
                                                                                                                                           (Short
                                                                                                                                              «::»))
                                                                                                                                        [Con
                                                                                                                                           NONE
                                                                                                                                           [Lit
                                                                                                                                              (IntLit
                                                                                                                                                 43);
                                                                                                                                            Con
                                                                                                                                              NONE
                                                                                                                                              [Lit
                                                                                                                                                 (IntLit
                                                                                                                                                    5);
                                                                                                                                               App
                                                                                                                                                 Opapp
                                                                                                                                                 [Var
                                                                                                                                                    (Short
                                                                                                                                                       «data_to_word_wordcopyadd_code»);
                                                                                                                                                  Var
                                                                                                                                                    (Short
                                                                                                                                                       «v8»)]]];
                                                                                                                                         Con
                                                                                                                                           (SOME
                                                                                                                                              (Short
                                                                                                                                                 «::»))
                                                                                                                                           [Con
                                                                                                                                              NONE
                                                                                                                                              [Lit
                                                                                                                                                 (IntLit
                                                                                                                                                    44);
                                                                                                                                               Con
                                                                                                                                                 NONE
                                                                                                                                                 [Lit
                                                                                                                                                    (IntLit
                                                                                                                                                       5);
                                                                                                                                                  App
                                                                                                                                                    Opapp
                                                                                                                                                    [Var
                                                                                                                                                       (Short
                                                                                                                                                          «data_to_word_wordcopysub_code»);
                                                                                                                                                     Var
                                                                                                                                                       (Short
                                                                                                                                                          «v8»)]]];
                                                                                                                                            Con
                                                                                                                                              (SOME
                                                                                                                                                 (Short
                                                                                                                                                    «::»))
                                                                                                                                              [Con
                                                                                                                                                 NONE
                                                                                                                                                 [Lit
                                                                                                                                                    (IntLit
                                                                                                                                                       32);
                                                                                                                                                  Con
                                                                                                                                                    NONE
                                                                                                                                                    [Lit
                                                                                                                                                       (IntLit
                                                                                                                                                          8);
                                                                                                                                                     App
                                                                                                                                                       Opapp
                                                                                                                                                       [Var
                                                                                                                                                          (Short
                                                                                                                                                             «data_to_word_bytecopyloop_code»);
                                                                                                                                                        Var
                                                                                                                                                          (Short
                                                                                                                                                             «v8»)]]];
                                                                                                                                               Con
                                                                                                                                                 (SOME
                                                                                                                                                    (Short
                                                                                                                                                       «[]»))
                                                                                                                                                 []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]];
                             App Opapp
                               [App Opapp
                                  [Var (Short «word_bignum_generated_bignum_stubs»);
                                   App Opapp
                                     [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                      App Opapp
                                        [Var
                                           (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                         Var (Short «v8»)]]]; Lit (IntLit 45)]]];
                       App Opapp
                         [App Opapp
                            [Var (Long «List» (Short «map»));
                             App Opapp [Var (Short «data_to_word_compile_part»); Var (Short «v8»)]]; Var (Short «v10»)]])
                   (App Opapp
                      [App Opapp
                         [App Opapp [Var (Long «from_wordProg» (Short «word_to_word_compile»)); Var (Short «v11»)];
                          Var (Short «v12»)]; Var (Short «v1»)])))))) -/
def data_to_word_compile_v : v :=
  Closure (merge_env from_dataProg_env_238 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v9"))
    (Fun (implode (lit "v11"))
      (Fun (implode (lit "v12"))
        (Fun (implode (lit "v10"))
          (Let (some (implode (lit "v8")))
            (App Opapp
              [App Opapp
                  [Ident
                      («namespace».Long (implode (lit "from_labProg"))
                        («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldefhas_fp_ops_fupd")))),
                    App Opapp
                      [Ident («namespace».Short (implode (lit "const"))),
                        App (Test (Compare Lt) IntT)
                          [Lit (IntLit (int_of_num 1)),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "recordtypeasm_configseldeffp_reg_count"))),
                                Ident («namespace».Short (implode (lit "v12")))]]]],
                App Opapp
                  [App Opapp
                      [Ident
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldefhas_fp_tern_fupd")))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "const"))),
                            Log Andalso
                              (App Equality
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                                      Ident («namespace».Short (implode (lit "v12")))],
                                  Con (some («namespace».Short (implode (lit "Armv7")))) []])
                              (App (Test (Compare Lt) IntT)
                                [Lit (IntLit (int_of_num 2)),
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "recordtypeasm_configseldeffp_reg_count"))),
                                      Ident («namespace».Short (implode (lit "v12")))]])]],
                    Ident («namespace».Short (implode (lit "v9")))]])
            (Let (some (implode (lit "v1")))
              (App ListAppend
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Fun (implode (lit "v7"))
                            (Mat (Ident («namespace».Short (implode (lit "v7"))))
                              [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                  Mat (Ident («namespace».Short (implode (lit "v5"))))
                                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v6"))),
                                            Con none
                                              [Ident («namespace».Short (implode (lit "v4"))),
                                                Con none
                                                  [Ident («namespace».Short (implode (lit "v3"))),
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Metadata")))))
                                                      [Mat
                                                          (App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "Alist"))
                                                                      («namespace».Short (implode (lit "lookup")))),
                                                                  App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "data_to_word_stub_names"))),
                                                                      Con none []]],
                                                              Ident («namespace».Short (implode (lit "v6")))])
                                                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                              Lit (StrLit (implode []))),
                                                            (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                                [Pvar (implode (lit "v2"))],
                                                              Ident («namespace».Short (implode (lit "v2"))))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Stub")))))
                                                              [],
                                                            Con (some («namespace».Short (implode (lit "[]"))))
                                                              []]]]]])])])],
                      App ListAppend
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [Con none
                                [Lit (IntLit (int_of_num 7)),
                                  Con none
                                    [Lit (IntLit (int_of_num 4)),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "data_to_word_fromlist_code"))),
                                          Ident («namespace».Short (implode (lit "v8")))]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con none
                                    [Lit (IntLit (int_of_num 8)),
                                      Con none
                                        [Lit (IntLit (int_of_num 6)),
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "data_to_word_fromlist1_code"))),
                                              Ident («namespace».Short (implode (lit "v8")))]]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con none
                                        [Lit (IntLit (int_of_num 9)),
                                          Con none
                                            [Lit (IntLit (int_of_num 4)),
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_refbyte_code"))),
                                                  Ident («namespace».Short (implode (lit "v8")))]]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con none
                                            [Lit (IntLit (int_of_num 10)),
                                              Con none
                                                [Lit (IntLit (int_of_num 3)),
                                                  App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "data_to_word_refarray_code"))),
                                                      Ident («namespace».Short (implode (lit "v8")))]]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con none
                                                [Lit (IntLit (int_of_num 11)),
                                                  Con none
                                                    [Lit (IntLit (int_of_num 5)),
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "data_to_word_replicate_code"))),
                                                          Ident («namespace».Short (implode (lit "v8")))]]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con none
                                                    [Lit (IntLit (int_of_num 12)),
                                                      Con none
                                                        [Lit (IntLit (int_of_num 4)),
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "data_to_word_anyarith_code"))),
                                                              Ident («namespace».Short (implode (lit "v8")))]]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con none
                                                        [Lit (IntLit (int_of_num 13)),
                                                          Con none
                                                            [Lit (IntLit (int_of_num 3)),
                                                              Ident
                                                                («namespace».Short
                                                                  (implode (lit "data_to_word_add_code")))]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con none
                                                            [Lit (IntLit (int_of_num 14)),
                                                              Con none
                                                                [Lit (IntLit (int_of_num 3)),
                                                                  Ident
                                                                    («namespace».Short
                                                                      (implode (lit "data_to_word_sub_code")))]],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con none
                                                                [Lit (IntLit (int_of_num 15)),
                                                                  Con none
                                                                    [Lit (IntLit (int_of_num 3)),
                                                                      Ident
                                                                        («namespace».Short
                                                                          (implode (lit "data_to_word_mul_code")))]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con none
                                                                    [Lit (IntLit (int_of_num 16)),
                                                                      Con none
                                                                        [Lit (IntLit (int_of_num 3)),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "data_to_word_div_code")))]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con none
                                                                        [Lit (IntLit (int_of_num 17)),
                                                                          Con none
                                                                            [Lit (IntLit (int_of_num 3)),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit "data_to_word_mod_code")))]],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Con none
                                                                            [Lit (IntLit (int_of_num 18)),
                                                                              Con none
                                                                                [Lit (IntLit (int_of_num 4)),
                                                                                  App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "data_to_word_compare1_code"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v8")))]]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Con none
                                                                                [Lit (IntLit (int_of_num 19)),
                                                                                  Con none
                                                                                    [Lit (IntLit (int_of_num 3)),
                                                                                      App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "data_to_word_compare_code"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v8")))]]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Con none
                                                                                    [Lit (IntLit (int_of_num 20)),
                                                                                      Con none
                                                                                        [Lit (IntLit (int_of_num 4)),
                                                                                          App Opapp
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "data_to_word_equal1_code"))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v8")))]]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Con none
                                                                                        [Lit (IntLit (int_of_num 21)),
                                                                                          Con none
                                                                                            [Lit
                                                                                                (IntLit (int_of_num 3)),
                                                                                              App Opapp
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "data_to_word_equal_code"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v8")))]]],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Con none
                                                                                            [Lit
                                                                                                (IntLit
                                                                                                  (int_of_num 22)),
                                                                                              Con none
                                                                                                [Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 7)),
                                                                                                  App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "data_to_word_longdiv1_code"))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v8")))]]],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Con none
                                                                                                [Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 23)),
                                                                                                  Con none
                                                                                                    [Lit
                                                                                                        (IntLit
                                                                                                          (int_of_num
                                                                                                            4)),
                                                                                                      App Opapp
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "data_to_word_longdiv_code"))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v8")))]]],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Con none
                                                                                                    [Lit
                                                                                                        (IntLit
                                                                                                          (int_of_num
                                                                                                            29)),
                                                                                                      Con none
                                                                                                        [Lit
                                                                                                            (IntLit
                                                                                                              (int_of_num
                                                                                                                3)),
                                                                                                          App Opapp
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "data_to_word_install_code"))),
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v8")))]]],
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [Con none
                                                                                                        [Lit
                                                                                                            (IntLit
                                                                                                              (int_of_num
                                                                                                                30)),
                                                                                                          Con none
                                                                                                            [Lit
                                                                                                                (IntLit
                                                                                                                  (int_of_num
                                                                                                                    5)),
                                                                                                              App Opapp
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "data_to_word_bytecopyalign_code"))),
                                                                                                                  Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v8")))]]],
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [Con none
                                                                                                            [Lit
                                                                                                                (IntLit
                                                                                                                  (int_of_num
                                                                                                                    31)),
                                                                                                              Con none
                                                                                                                [Lit
                                                                                                                    (IntLit
                                                                                                                      (int_of_num
                                                                                                                        4)),
                                                                                                                  App
                                                                                                                    Opapp
                                                                                                                    [Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "data_to_word_installdata_code"))),
                                                                                                                      Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v8")))]]],
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "::"))))
                                                                                                            [Con none
                                                                                                                [Lit
                                                                                                                    (IntLit
                                                                                                                      (int_of_num
                                                                                                                        33)),
                                                                                                                  Con
                                                                                                                    none
                                                                                                                    [Lit
                                                                                                                        (IntLit
                                                                                                                          (int_of_num
                                                                                                                            3)),
                                                                                                                      App
                                                                                                                        Opapp
                                                                                                                        [Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "data_to_word_append_code"))),
                                                                                                                          Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v8")))]]],
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "::"))))
                                                                                                                [Con
                                                                                                                    none
                                                                                                                    [Lit
                                                                                                                        (IntLit
                                                                                                                          (int_of_num
                                                                                                                            34)),
                                                                                                                      Con
                                                                                                                        none
                                                                                                                        [Lit
                                                                                                                            (IntLit
                                                                                                                              (int_of_num
                                                                                                                                6)),
                                                                                                                          App
                                                                                                                            Opapp
                                                                                                                            [Ident
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "data_to_word_appendmainloop_code"))),
                                                                                                                              Ident
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "v8")))]]],
                                                                                                                  Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "::"))))
                                                                                                                    [Con
                                                                                                                        none
                                                                                                                        [Lit
                                                                                                                            (IntLit
                                                                                                                              (int_of_num
                                                                                                                                35)),
                                                                                                                          Con
                                                                                                                            none
                                                                                                                            [Lit
                                                                                                                                (IntLit
                                                                                                                                  (int_of_num
                                                                                                                                    3)),
                                                                                                                              App
                                                                                                                                Opapp
                                                                                                                                [Ident
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "data_to_word_appendlenloop_code"))),
                                                                                                                                  Ident
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "v8")))]]],
                                                                                                                      Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "::"))))
                                                                                                                        [Con
                                                                                                                            none
                                                                                                                            [Lit
                                                                                                                                (IntLit
                                                                                                                                  (int_of_num
                                                                                                                                    36)),
                                                                                                                              Con
                                                                                                                                none
                                                                                                                                [Lit
                                                                                                                                    (IntLit
                                                                                                                                      (int_of_num
                                                                                                                                        4)),
                                                                                                                                  App
                                                                                                                                    Opapp
                                                                                                                                    [Ident
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "data_to_word_xorloop_code"))),
                                                                                                                                      Ident
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "v8")))]]],
                                                                                                                          Con
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "::"))))
                                                                                                                            [Con
                                                                                                                                none
                                                                                                                                [Lit
                                                                                                                                    (IntLit
                                                                                                                                      (int_of_num
                                                                                                                                        37)),
                                                                                                                                  Con
                                                                                                                                    none
                                                                                                                                    [Lit
                                                                                                                                        (IntLit
                                                                                                                                          (int_of_num
                                                                                                                                            3)),
                                                                                                                                      App
                                                                                                                                        Opapp
                                                                                                                                        [Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "data_to_word_smallnumdivmod_code"))),
                                                                                                                                          Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "v8")))]]],
                                                                                                                              Con
                                                                                                                                (some
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "::"))))
                                                                                                                                [Con
                                                                                                                                    none
                                                                                                                                    [Lit
                                                                                                                                        (IntLit
                                                                                                                                          (int_of_num
                                                                                                                                            38)),
                                                                                                                                      Con
                                                                                                                                        none
                                                                                                                                        [Lit
                                                                                                                                            (IntLit
                                                                                                                                              (int_of_num
                                                                                                                                                6)),
                                                                                                                                          App
                                                                                                                                            Opapp
                                                                                                                                            [Ident
                                                                                                                                                («namespace».Short
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "data_to_word_stringcmploop_code"))),
                                                                                                                                              Ident
                                                                                                                                                («namespace».Short
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "v8")))]]],
                                                                                                                                  Con
                                                                                                                                    (some
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "::"))))
                                                                                                                                    [Con
                                                                                                                                        none
                                                                                                                                        [Lit
                                                                                                                                            (IntLit
                                                                                                                                              (int_of_num
                                                                                                                                                39)),
                                                                                                                                          Con
                                                                                                                                            none
                                                                                                                                            [Lit
                                                                                                                                                (IntLit
                                                                                                                                                  (int_of_num
                                                                                                                                                    5)),
                                                                                                                                              App
                                                                                                                                                Opapp
                                                                                                                                                [Ident
                                                                                                                                                    («namespace».Short
                                                                                                                                                      (implode
                                                                                                                                                        (lit
                                                                                                                                                          "data_to_word_scaneq_code"))),
                                                                                                                                                  Ident
                                                                                                                                                    («namespace».Short
                                                                                                                                                      (implode
                                                                                                                                                        (lit
                                                                                                                                                          "v8")))]]],
                                                                                                                                      Con
                                                                                                                                        (some
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "::"))))
                                                                                                                                        [Con
                                                                                                                                            none
                                                                                                                                            [Lit
                                                                                                                                                (IntLit
                                                                                                                                                  (int_of_num
                                                                                                                                                    40)),
                                                                                                                                              Con
                                                                                                                                                none
                                                                                                                                                [Lit
                                                                                                                                                    (IntLit
                                                                                                                                                      (int_of_num
                                                                                                                                                        5)),
                                                                                                                                                  App
                                                                                                                                                    Opapp
                                                                                                                                                    [Ident
                                                                                                                                                        («namespace».Short
                                                                                                                                                          (implode
                                                                                                                                                            (lit
                                                                                                                                                              "data_to_word_scanneq_code"))),
                                                                                                                                                      Ident
                                                                                                                                                        («namespace».Short
                                                                                                                                                          (implode
                                                                                                                                                            (lit
                                                                                                                                                              "v8")))]]],
                                                                                                                                          Con
                                                                                                                                            (some
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "::"))))
                                                                                                                                            [Con
                                                                                                                                                none
                                                                                                                                                [Lit
                                                                                                                                                    (IntLit
                                                                                                                                                      (int_of_num
                                                                                                                                                        24)),
                                                                                                                                                  Con
                                                                                                                                                    none
                                                                                                                                                    [Lit
                                                                                                                                                        (IntLit
                                                                                                                                                          (int_of_num
                                                                                                                                                            5)),
                                                                                                                                                      App
                                                                                                                                                        Opapp
                                                                                                                                                        [Ident
                                                                                                                                                            («namespace».Short
                                                                                                                                                              (implode
                                                                                                                                                                (lit
                                                                                                                                                                  "data_to_word_memcopy_code"))),
                                                                                                                                                          Ident
                                                                                                                                                            («namespace».Short
                                                                                                                                                              (implode
                                                                                                                                                                (lit
                                                                                                                                                                  "v8")))]]],
                                                                                                                                              Con
                                                                                                                                                (some
                                                                                                                                                  («namespace».Short
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        "::"))))
                                                                                                                                                [Con
                                                                                                                                                    none
                                                                                                                                                    [Lit
                                                                                                                                                        (IntLit
                                                                                                                                                          (int_of_num
                                                                                                                                                            25)),
                                                                                                                                                      Con
                                                                                                                                                        none
                                                                                                                                                        [Lit
                                                                                                                                                            (IntLit
                                                                                                                                                              (int_of_num
                                                                                                                                                                6)),
                                                                                                                                                          App
                                                                                                                                                            Opapp
                                                                                                                                                            [Ident
                                                                                                                                                                («namespace».Short
                                                                                                                                                                  (implode
                                                                                                                                                                    (lit
                                                                                                                                                                      "data_to_word_bytecopy_code"))),
                                                                                                                                                              Ident
                                                                                                                                                                («namespace».Short
                                                                                                                                                                  (implode
                                                                                                                                                                    (lit
                                                                                                                                                                      "v8")))]]],
                                                                                                                                                  Con
                                                                                                                                                    (some
                                                                                                                                                      («namespace».Short
                                                                                                                                                        (implode
                                                                                                                                                          (lit
                                                                                                                                                            "::"))))
                                                                                                                                                    [Con
                                                                                                                                                        none
                                                                                                                                                        [Lit
                                                                                                                                                            (IntLit
                                                                                                                                                              (int_of_num
                                                                                                                                                                26)),
                                                                                                                                                          Con
                                                                                                                                                            none
                                                                                                                                                            [Lit
                                                                                                                                                                (IntLit
                                                                                                                                                                  (int_of_num
                                                                                                                                                                    5)),
                                                                                                                                                              Ident
                                                                                                                                                                («namespace».Short
                                                                                                                                                                  (implode
                                                                                                                                                                    (lit
                                                                                                                                                                      "data_to_word_bytecopyadd_code")))]],
                                                                                                                                                      Con
                                                                                                                                                        (some
                                                                                                                                                          («namespace».Short
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "::"))))
                                                                                                                                                        [Con
                                                                                                                                                            none
                                                                                                                                                            [Lit
                                                                                                                                                                (IntLit
                                                                                                                                                                  (int_of_num
                                                                                                                                                                    27)),
                                                                                                                                                              Con
                                                                                                                                                                none
                                                                                                                                                                [Lit
                                                                                                                                                                    (IntLit
                                                                                                                                                                      (int_of_num
                                                                                                                                                                        5)),
                                                                                                                                                                  Ident
                                                                                                                                                                    («namespace».Short
                                                                                                                                                                      (implode
                                                                                                                                                                        (lit
                                                                                                                                                                          "data_to_word_bytecopysub_code")))]],
                                                                                                                                                          Con
                                                                                                                                                            (some
                                                                                                                                                              («namespace».Short
                                                                                                                                                                (implode
                                                                                                                                                                  (lit
                                                                                                                                                                    "::"))))
                                                                                                                                                            [Con
                                                                                                                                                                none
                                                                                                                                                                [Lit
                                                                                                                                                                    (IntLit
                                                                                                                                                                      (int_of_num
                                                                                                                                                                        28)),
                                                                                                                                                                  Con
                                                                                                                                                                    none
                                                                                                                                                                    [Lit
                                                                                                                                                                        (IntLit
                                                                                                                                                                          (int_of_num
                                                                                                                                                                            4)),
                                                                                                                                                                      App
                                                                                                                                                                        Opapp
                                                                                                                                                                        [Ident
                                                                                                                                                                            («namespace».Short
                                                                                                                                                                              (implode
                                                                                                                                                                                (lit
                                                                                                                                                                                  "data_to_word_bytecopynew_code"))),
                                                                                                                                                                          Ident
                                                                                                                                                                            («namespace».Short
                                                                                                                                                                              (implode
                                                                                                                                                                                (lit
                                                                                                                                                                                  "v8")))]]],
                                                                                                                                                              Con
                                                                                                                                                                (some
                                                                                                                                                                  («namespace».Short
                                                                                                                                                                    (implode
                                                                                                                                                                      (lit
                                                                                                                                                                        "::"))))
                                                                                                                                                                [Con
                                                                                                                                                                    none
                                                                                                                                                                    [Lit
                                                                                                                                                                        (IntLit
                                                                                                                                                                          (int_of_num
                                                                                                                                                                            41)),
                                                                                                                                                                      Con
                                                                                                                                                                        none
                                                                                                                                                                        [Lit
                                                                                                                                                                            (IntLit
                                                                                                                                                                              (int_of_num
                                                                                                                                                                                5)),
                                                                                                                                                                          App
                                                                                                                                                                            Opapp
                                                                                                                                                                            [Ident
                                                                                                                                                                                («namespace».Short
                                                                                                                                                                                  (implode
                                                                                                                                                                                    (lit
                                                                                                                                                                                      "data_to_word_wordcopy_code"))),
                                                                                                                                                                              Ident
                                                                                                                                                                                («namespace».Short
                                                                                                                                                                                  (implode
                                                                                                                                                                                    (lit
                                                                                                                                                                                      "v8")))]]],
                                                                                                                                                                  Con
                                                                                                                                                                    (some
                                                                                                                                                                      («namespace».Short
                                                                                                                                                                        (implode
                                                                                                                                                                          (lit
                                                                                                                                                                            "::"))))
                                                                                                                                                                    [Con
                                                                                                                                                                        none
                                                                                                                                                                        [Lit
                                                                                                                                                                            (IntLit
                                                                                                                                                                              (int_of_num
                                                                                                                                                                                42)),
                                                                                                                                                                          Con
                                                                                                                                                                            none
                                                                                                                                                                            [Lit
                                                                                                                                                                                (IntLit
                                                                                                                                                                                  (int_of_num
                                                                                                                                                                                    5)),
                                                                                                                                                                              App
                                                                                                                                                                                Opapp
                                                                                                                                                                                [Ident
                                                                                                                                                                                    («namespace».Short
                                                                                                                                                                                      (implode
                                                                                                                                                                                        (lit
                                                                                                                                                                                          "data_to_word_wordcopyloop_code"))),
                                                                                                                                                                                  Ident
                                                                                                                                                                                    («namespace».Short
                                                                                                                                                                                      (implode
                                                                                                                                                                                        (lit
                                                                                                                                                                                          "v8")))]]],
                                                                                                                                                                      Con
                                                                                                                                                                        (some
                                                                                                                                                                          («namespace».Short
                                                                                                                                                                            (implode
                                                                                                                                                                              (lit
                                                                                                                                                                                "::"))))
                                                                                                                                                                        [Con
                                                                                                                                                                            none
                                                                                                                                                                            [Lit
                                                                                                                                                                                (IntLit
                                                                                                                                                                                  (int_of_num
                                                                                                                                                                                    43)),
                                                                                                                                                                              Con
                                                                                                                                                                                none
                                                                                                                                                                                [Lit
                                                                                                                                                                                    (IntLit
                                                                                                                                                                                      (int_of_num
                                                                                                                                                                                        5)),
                                                                                                                                                                                  App
                                                                                                                                                                                    Opapp
                                                                                                                                                                                    [Ident
                                                                                                                                                                                        («namespace».Short
                                                                                                                                                                                          (implode
                                                                                                                                                                                            (lit
                                                                                                                                                                                              "data_to_word_wordcopyadd_code"))),
                                                                                                                                                                                      Ident
                                                                                                                                                                                        («namespace».Short
                                                                                                                                                                                          (implode
                                                                                                                                                                                            (lit
                                                                                                                                                                                              "v8")))]]],
                                                                                                                                                                          Con
                                                                                                                                                                            (some
                                                                                                                                                                              («namespace».Short
                                                                                                                                                                                (implode
                                                                                                                                                                                  (lit
                                                                                                                                                                                    "::"))))
                                                                                                                                                                            [Con
                                                                                                                                                                                none
                                                                                                                                                                                [Lit
                                                                                                                                                                                    (IntLit
                                                                                                                                                                                      (int_of_num
                                                                                                                                                                                        44)),
                                                                                                                                                                                  Con
                                                                                                                                                                                    none
                                                                                                                                                                                    [Lit
                                                                                                                                                                                        (IntLit
                                                                                                                                                                                          (int_of_num
                                                                                                                                                                                            5)),
                                                                                                                                                                                      App
                                                                                                                                                                                        Opapp
                                                                                                                                                                                        [Ident
                                                                                                                                                                                            («namespace».Short
                                                                                                                                                                                              (implode
                                                                                                                                                                                                (lit
                                                                                                                                                                                                  "data_to_word_wordcopysub_code"))),
                                                                                                                                                                                          Ident
                                                                                                                                                                                            («namespace».Short
                                                                                                                                                                                              (implode
                                                                                                                                                                                                (lit
                                                                                                                                                                                                  "v8")))]]],
                                                                                                                                                                              Con
                                                                                                                                                                                (some
                                                                                                                                                                                  («namespace».Short
                                                                                                                                                                                    (implode
                                                                                                                                                                                      (lit
                                                                                                                                                                                        "::"))))
                                                                                                                                                                                [Con
                                                                                                                                                                                    none
                                                                                                                                                                                    [Lit
                                                                                                                                                                                        (IntLit
                                                                                                                                                                                          (int_of_num
                                                                                                                                                                                            32)),
                                                                                                                                                                                      Con
                                                                                                                                                                                        none
                                                                                                                                                                                        [Lit
                                                                                                                                                                                            (IntLit
                                                                                                                                                                                              (int_of_num
                                                                                                                                                                                                8)),
                                                                                                                                                                                          App
                                                                                                                                                                                            Opapp
                                                                                                                                                                                            [Ident
                                                                                                                                                                                                («namespace».Short
                                                                                                                                                                                                  (implode
                                                                                                                                                                                                    (lit
                                                                                                                                                                                                      "data_to_word_bytecopyloop_code"))),
                                                                                                                                                                                              Ident
                                                                                                                                                                                                («namespace».Short
                                                                                                                                                                                                  (implode
                                                                                                                                                                                                    (lit
                                                                                                                                                                                                      "v8")))]]],
                                                                                                                                                                                  Con
                                                                                                                                                                                    (some
                                                                                                                                                                                      («namespace».Short
                                                                                                                                                                                        (implode
                                                                                                                                                                                          (lit
                                                                                                                                                                                            "[]"))))
                                                                                                                                                                                    []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_bignum_generated_bignum_stubs"))),
                                  App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "asm_arch_width_bits")))),
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short
                                                (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                          Ident («namespace».Short (implode (lit "v8")))]]],
                              Lit (IntLit (int_of_num 45))]]],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          App Opapp
                            [Ident («namespace».Short (implode (lit "data_to_word_compile_part"))),
                              Ident («namespace».Short (implode (lit "v8")))]],
                      Ident («namespace».Short (implode (lit "v10")))]])
              (App Opapp
                [App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "word_to_word_compile")))),
                          Ident («namespace».Short (implode (lit "v11")))],
                      Ident («namespace».Short (implode (lit "v12")))],
                  Ident («namespace».Short (implode (lit "v1")))]))))))

/- HOL4: from_dataProg_env_239 = write «data_to_word_compile» data_to_word_compile_v from_dataProg_env_238 -/
def from_dataProg_env_239 : sem_env v :=
  write (implode (lit "data_to_word_compile")) data_to_word_compile_v from_dataProg_env_238

/- HOL4: backend_from_data_v =
  Closure (merge_env from_dataProg_env_239 (merge_env from_wordProg_env_403 init_env)) «v6»
    (Fun «v7»
       (Fun «v8»
          (Let (SOME «v5»)
             (App Opapp
                [App Opapp
                   [App Opapp
                      [App Opapp
                         [Var (Short «data_to_word_compile»);
                          App Opapp
                            [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldefdata_conf»));
                             Var (Short «v7»)]];
                       App Opapp
                         [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldefword_to_word_conf»));
                          Var (Short «v7»)]]; Var (Short «v6»)]; Var (Short «v8»)])
             (Mat (Var (Short «v5»))
                [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                  Let (SOME «v1»)
                    (App Opapp
                       [App Opapp
                          [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldefword_to_word_conf_fupd»));
                           Fun «v2»
                             (App Opapp
                                [App Opapp
                                   [Var
                                      (Long «from_labProg» (Short «word_to_word_recordtypeconfigseldefcol_oracle_fupd»));
                                    App Opapp [Var (Short «const»); Var (Short «v4»)]]; Var (Short «v2»)])];
                        Var (Short «v7»)])
                    (App Opapp
                       [App Opapp
                          [App Opapp [Var (Long «from_wordProg» (Short «backend_from_word»)); Var (Short «v6»)];
                           Var (Short «v1»)]; Var (Short «v3»)]))])))) -/
def backend_from_data_v : v :=
  Closure (merge_env from_dataProg_env_239 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Fun (implode (lit "v8"))
        (Let (some (implode (lit "v5")))
          (App Opapp
            [App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "data_to_word_compile"))),
                          App Opapp
                            [Ident
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "backend_recordtypeconfigseldefdata_conf")))),
                              Ident («namespace».Short (implode (lit "v7")))]],
                      App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "backend_recordtypeconfigseldefword_to_word_conf")))),
                          Ident («namespace».Short (implode (lit "v7")))]],
                  Ident («namespace».Short (implode (lit "v6")))],
              Ident («namespace».Short (implode (lit "v8")))])
          (Mat (Ident («namespace».Short (implode (lit "v5"))))
            [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Let (some (implode (lit "v1")))
                  (App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short
                                (implode (lit "backend_recordtypeconfigseldefword_to_word_conf_fupd")))),
                          Fun (implode (lit "v2"))
                            (App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short
                                          (implode (lit "word_to_word_recordtypeconfigseldefcol_oracle_fupd")))),
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "const"))),
                                        Ident («namespace».Short (implode (lit "v4")))]],
                                Ident («namespace».Short (implode (lit "v2")))])],
                      Ident («namespace».Short (implode (lit "v7")))])
                  (App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "backend_from_word")))),
                              Ident («namespace».Short (implode (lit "v6")))],
                          Ident («namespace».Short (implode (lit "v1")))],
                      Ident («namespace».Short (implode (lit "v3")))]))]))))

/- HOL4: from_dataProg_env_240 = write «backend_from_data» backend_from_data_v from_dataProg_env_239 -/
def from_dataProg_env_240 : sem_env v :=
  write (implode (lit "backend_from_data")) backend_from_data_v from_dataProg_env_239

/- HOL4: from_dataProg_env_241 = write_mod «from_dataProg» from_dataProg_env_240 from_wordProg_env_403 -/
def from_dataProg_env_241 : sem_env v :=
  write_mod (implode (lit "from_dataProg")) from_dataProg_env_240 from_wordProg_env_403

/- HOL4: (∀x_1_x1_1_ v.
     DATA_TO_WORD_WORD_OP_TYPE_TYPE (Bitwise x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Bitwise» 151 0)) [v2_1] ∧ ASM_BINOP_TYPE x_1_x1_1_ v2_1) ∧
  ∀x_2_x2_1_ v.
    DATA_TO_WORD_WORD_OP_TYPE_TYPE (Carried x_2_x2_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Carried» 151 1)) [v1_1] ∧ ASM_BINOP_TYPE x_2_x2_1_ v1_1 -/
def DATA_TO_WORD_WORD_OP_TYPE_TYPE : word_op_type → semanticPrimitives.v → Prop
  | Bitwise x_1_x1_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "Bitwise")) 151 0)) [v2_1] ∧ ASM_BINOP_TYPE x_1_x1_1_ v2_1
  | Carried x_2_x2_1_, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "Carried")) 151 1)) [v1_1] ∧ ASM_BINOP_TYPE x_2_x2_1_ v1_1

end from_dataProg
