import CakeML.Compiler.Bootstrap.Translation.Generated.FromLabProg1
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

/- HOL4: preslang_asm_arith_to_display_v =
  Closure (merge_env from_labProg_env_269 (merge_env from_labProg_env init_env)) «v41»
    (Mat (Var (Short «v41»))
       [(Pcon (SOME (Short «Binop»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
         Con (SOME (Long «explorerProg» (Short «Item»)))
           [Con (SOME (Short «None»)) []; Lit (StrLit «Binop»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Short «preslang_asm_binop_to_display»); Var (Short «v4»)];
               Con (SOME (Short «::»))
                 [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v3»)];
                  Con (SOME (Short «::»))
                    [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v2»)];
                     Con (SOME (Short «::»))
                       [App Opapp [Var (Short «preslang_asm_reg_imm_to_display»); Var (Short «v1»)];
                        Con (SOME (Short «[]»)) []]]]]]);
        (Pcon (SOME (Short «Shift_1»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»],
         Con (SOME (Long «explorerProg» (Short «Item»)))
           [Con (SOME (Short «None»)) []; Lit (StrLit «Shift»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Long «explorerProg» (Short «shift_to_display»)); Var (Short «v8»)];
               Con (SOME (Short «::»))
                 [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v7»)];
                  Con (SOME (Short «::»))
                    [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v6»)];
                     Con (SOME (Short «::»))
                       [App Opapp [Var (Short «preslang_asm_reg_imm_to_display»); Var (Short «v5»)];
                        Con (SOME (Short «[]»)) []]]]]]);
        (Pcon (SOME (Short «Div_1»)) [Pvar «v11»; Pvar «v10»; Pvar «v9»],
         App Opapp
           [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «Div»)];
            Con (SOME (Short «::»))
              [Var (Short «v11»);
               Con (SOME (Short «::»))
                 [Var (Short «v10»); Con (SOME (Short «::»)) [Var (Short «v9»); Con (SOME (Short «[]»)) []]]]]);
        (Pcon (SOME (Short «Longmul»)) [Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»],
         App Opapp
           [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «LongMul»)];
            Con (SOME (Short «::»))
              [Var (Short «v15»);
               Con (SOME (Short «::»))
                 [Var (Short «v14»);
                  Con (SOME (Short «::»))
                    [Var (Short «v13»); Con (SOME (Short «::»)) [Var (Short «v12»); Con (SOME (Short «[]»)) []]]]]]);
        (Pcon (SOME (Short «Longdiv»)) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»; Pvar «v16»],
         App Opapp
           [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «LongDiv»)];
            Con (SOME (Short «::»))
              [Var (Short «v20»);
               Con (SOME (Short «::»))
                 [Var (Short «v19»);
                  Con (SOME (Short «::»))
                    [Var (Short «v18»);
                     Con (SOME (Short «::»))
                       [Var (Short «v17»); Con (SOME (Short «::»)) [Var (Short «v16»); Con (SOME (Short «[]»)) []]]]]]]);
        (Pcon (SOME (Short «Addcarry»)) [Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],
         App Opapp
           [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «AddCarry»)];
            Con (SOME (Short «::»))
              [Var (Short «v24»);
               Con (SOME (Short «::»))
                 [Var (Short «v23»);
                  Con (SOME (Short «::»))
                    [Var (Short «v22»); Con (SOME (Short «::»)) [Var (Short «v21»); Con (SOME (Short «[]»)) []]]]]]);
        (Pcon (SOME (Short «Addoverflow»)) [Pvar «v28»; Pvar «v27»; Pvar «v26»; Pvar «v25»],
         App Opapp
           [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «AddOverflow»)];
            Con (SOME (Short «::»))
              [Var (Short «v28»);
               Con (SOME (Short «::»))
                 [Var (Short «v27»);
                  Con (SOME (Short «::»))
                    [Var (Short «v26»); Con (SOME (Short «::»)) [Var (Short «v25»); Con (SOME (Short «[]»)) []]]]]]);
        (Pcon (SOME (Short «Suboverflow»)) [Pvar «v32»; Pvar «v31»; Pvar «v30»; Pvar «v29»],
         App Opapp
           [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «SubOverflow»)];
            Con (SOME (Short «::»))
              [Var (Short «v32»);
               Con (SOME (Short «::»))
                 [Var (Short «v31»);
                  Con (SOME (Short «::»))
                    [Var (Short «v30»); Con (SOME (Short «::»)) [Var (Short «v29»); Con (SOME (Short «[]»)) []]]]]]);
        (Pcon (SOME (Short «Imul»)) [Pvar «v36»; Pvar «v35»; Pvar «v34»; Pvar «v33»],
         App Opapp
           [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «IMul»)];
            Con (SOME (Short «::»))
              [Var (Short «v36»);
               Con (SOME (Short «::»))
                 [Var (Short «v35»);
                  Con (SOME (Short «::»))
                    [Var (Short «v34»); Con (SOME (Short «::»)) [Var (Short «v33»); Con (SOME (Short «[]»)) []]]]]]);
        (Pcon (SOME (Short «Idiv»)) [Pvar «v40»; Pvar «v39»; Pvar «v38»; Pvar «v37»],
         App Opapp
           [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «IDiv»)];
            Con (SOME (Short «::»))
              [Var (Short «v40»);
               Con (SOME (Short «::»))
                 [Var (Short «v39»);
                  Con (SOME (Short «::»))
                    [Var (Short «v38»); Con (SOME (Short «::»)) [Var (Short «v37»); Con (SOME (Short «[]»)) []]]]]])]) -/
def preslang_asm_arith_to_display_v : v :=
  Closure (merge_env from_labProg_env_269 (merge_env from_labProg_env init_env)) (implode (lit "v41"))
    (Mat (Ident («namespace».Short (implode (lit "v41"))))
      [(Pcon (some («namespace».Short (implode (lit "Binop"))))
            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
            [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "Binop"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "preslang_asm_binop_to_display"))),
                      Ident («namespace».Short (implode (lit "v4")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "num_to_display")))),
                          Ident («namespace».Short (implode (lit "v3")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [Ident
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "num_to_display")))),
                              Ident («namespace».Short (implode (lit "v2")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "preslang_asm_reg_imm_to_display"))),
                                  Ident («namespace».Short (implode (lit "v1")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
        (Pcon (some («namespace».Short (implode (lit "Shift_1"))))
            [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
            [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "Shift"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [Ident
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "shift_to_display")))),
                      Ident («namespace».Short (implode (lit "v8")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "num_to_display")))),
                          Ident («namespace».Short (implode (lit "v7")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [Ident
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "num_to_display")))),
                              Ident («namespace».Short (implode (lit "v6")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "preslang_asm_reg_imm_to_display"))),
                                  Ident («namespace».Short (implode (lit "v5")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
        (Pcon (some («namespace».Short (implode (lit "Div_1"))))
            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
          App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "item_with_nums")))),
                  Lit (StrLit (implode (lit "Div")))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v11"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v10"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v9"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
        (Pcon (some («namespace».Short (implode (lit "Longmul"))))
            [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13")),
              Pvar (implode (lit "v12"))],
          App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "item_with_nums")))),
                  Lit (StrLit (implode (lit "LongMul")))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v15"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v14"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v13"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v12"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
        (Pcon (some («namespace».Short (implode (lit "Longdiv"))))
            [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18")),
              Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
          App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "item_with_nums")))),
                  Lit (StrLit (implode (lit "LongDiv")))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v20"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v19"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v18"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v17"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v16"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]),
        (Pcon (some («namespace».Short (implode (lit "Addcarry"))))
            [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
              Pvar (implode (lit "v21"))],
          App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "item_with_nums")))),
                  Lit (StrLit (implode (lit "AddCarry")))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v24"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v23"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v22"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v21"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
        (Pcon (some («namespace».Short (implode (lit "Addoverflow"))))
            [Pvar (implode (lit "v28")), Pvar (implode (lit "v27")), Pvar (implode (lit "v26")),
              Pvar (implode (lit "v25"))],
          App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "item_with_nums")))),
                  Lit (StrLit (implode (lit "AddOverflow")))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v28"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v27"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v26"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v25"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
        (Pcon (some («namespace».Short (implode (lit "Suboverflow"))))
            [Pvar (implode (lit "v32")), Pvar (implode (lit "v31")), Pvar (implode (lit "v30")),
              Pvar (implode (lit "v29"))],
          App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "item_with_nums")))),
                  Lit (StrLit (implode (lit "SubOverflow")))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v32"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v31"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v30"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v29"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
        (Pcon (some («namespace».Short (implode (lit "Imul"))))
            [Pvar (implode (lit "v36")), Pvar (implode (lit "v35")), Pvar (implode (lit "v34")),
              Pvar (implode (lit "v33"))],
          App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "item_with_nums")))),
                  Lit (StrLit (implode (lit "IMul")))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v36"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v35"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v34"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v33"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
        (Pcon (some («namespace».Short (implode (lit "Idiv"))))
            [Pvar (implode (lit "v40")), Pvar (implode (lit "v39")), Pvar (implode (lit "v38")),
              Pvar (implode (lit "v37"))],
          App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "item_with_nums")))),
                  Lit (StrLit (implode (lit "IDiv")))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v40"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v39"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v38"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v37"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]])])

/- HOL4: from_labProg_env_270 =
  write «preslang_asm_arith_to_display» preslang_asm_arith_to_display_v from_labProg_env_269 -/
def from_labProg_env_270 : sem_env v :=
  write (implode (lit "preslang_asm_arith_to_display")) preslang_asm_arith_to_display_v from_labProg_env_269

/- HOL4: preslang_asm_memop_to_display_v =
  Closure (merge_env from_labProg_env_270 (merge_env from_labProg_env init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Load»)) [],App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «Load»)]);
        (Pcon (SOME (Short «Load8»)) [],App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «Load8»)]);
        (Pcon (SOME (Short «Load16»)) [],
         App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «Load16»)]);
        (Pcon (SOME (Short «Load32»)) [],
         App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «Load32»)]);
        (Pcon (SOME (Short «Store»)) [],App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «Store»)]);
        (Pcon (SOME (Short «Store8»)) [],
         App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «Store8»)]);
        (Pcon (SOME (Short «Store16»)) [],
         App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «Store16»)]);
        (Pcon (SOME (Short «Store32»)) [],
         App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «Store32»)])]) -/
def preslang_asm_memop_to_display_v : v :=
  Closure (merge_env from_labProg_env_270 (merge_env from_labProg_env init_env)) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Short (implode (lit "Load")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "Load")))]),
        (Pcon (some («namespace».Short (implode (lit "Load8")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "Load8")))]),
        (Pcon (some («namespace».Short (implode (lit "Load16")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "Load16")))]),
        (Pcon (some («namespace».Short (implode (lit "Load32")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "Load32")))]),
        (Pcon (some («namespace».Short (implode (lit "Store")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "Store")))]),
        (Pcon (some («namespace».Short (implode (lit "Store8")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "Store8")))]),
        (Pcon (some («namespace».Short (implode (lit "Store16")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "Store16")))]),
        (Pcon (some («namespace».Short (implode (lit "Store32")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "Store32")))])])

/- HOL4: from_labProg_env_271 =
  write «preslang_asm_memop_to_display» preslang_asm_memop_to_display_v from_labProg_env_270 -/
def from_labProg_env_271 : sem_env v :=
  write (implode (lit "preslang_asm_memop_to_display")) preslang_asm_memop_to_display_v from_labProg_env_270

/- HOL4: preslang_asm_addr_to_display_v =
  Closure (merge_env from_labProg_env_271 (merge_env from_labProg_env init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Addr»)) [Pvar «v2»; Pvar «v1»],
         Con (SOME (Long «explorerProg» (Short «Item»)))
           [Con (SOME (Short «None»)) []; Lit (StrLit «Addr»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v2»)];
               Con (SOME (Short «::»))
                 [App Opapp [Var (Long «explorerProg» (Short «int_to_display»)); Var (Short «v1»)];
                  Con (SOME (Short «[]»)) []]]])]) -/
def preslang_asm_addr_to_display_v : v :=
  Closure (merge_env from_labProg_env_271 (merge_env from_labProg_env init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Addr")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
            [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "Addr"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [Ident
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "num_to_display")))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "int_to_display")))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]])])

/- HOL4: from_labProg_env_272 = write «preslang_asm_addr_to_display» preslang_asm_addr_to_display_v from_labProg_env_271 -/
def from_labProg_env_272 : sem_env v :=
  write (implode (lit "preslang_asm_addr_to_display")) preslang_asm_addr_to_display_v from_labProg_env_271

/- HOL4: preslang_asm_fp_to_display_v =
  Closure (merge_env from_labProg_env_272 (merge_env from_labProg_env init_env)) «v43»
    (Mat (Var (Short «v43»))
       [(Pcon (SOME (Short «Fpless»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
         App Opapp
           [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «FPLess»)];
            Con (SOME (Short «::»))
              [Var (Short «v3»);
               Con (SOME (Short «::»))
                 [Var (Short «v2»); Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]]]]);
        (Pcon (SOME (Short «Fplessequal»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
         App Opapp
           [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «FPLessEqual»)];
            Con (SOME (Short «::»))
              [Var (Short «v6»);
               Con (SOME (Short «::»))
                 [Var (Short «v5»); Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]]]);
        (Pcon (SOME (Short «Fpequal»)) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
         App Opapp
           [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «FPEqual»)];
            Con (SOME (Short «::»))
              [Var (Short «v9»);
               Con (SOME (Short «::»))
                 [Var (Short «v8»); Con (SOME (Short «::»)) [Var (Short «v7»); Con (SOME (Short «[]»)) []]]]]);
        (Pcon (SOME (Short «Fpabs»)) [Pvar «v11»; Pvar «v10»],
         App Opapp
           [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «FPAbs»)];
            Con (SOME (Short «::»))
              [Var (Short «v11»); Con (SOME (Short «::»)) [Var (Short «v10»); Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Short «Fpneg»)) [Pvar «v13»; Pvar «v12»],
         App Opapp
           [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «FPNeg»)];
            Con (SOME (Short «::»))
              [Var (Short «v13»); Con (SOME (Short «::»)) [Var (Short «v12»); Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Short «Fpsqrt»)) [Pvar «v15»; Pvar «v14»],
         App Opapp
           [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «FPSqrt»)];
            Con (SOME (Short «::»))
              [Var (Short «v15»); Con (SOME (Short «::»)) [Var (Short «v14»); Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Short «Fpadd»)) [Pvar «v18»; Pvar «v17»; Pvar «v16»],
         App Opapp
           [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «FPAdd»)];
            Con (SOME (Short «::»))
              [Var (Short «v18»);
               Con (SOME (Short «::»))
                 [Var (Short «v17»); Con (SOME (Short «::»)) [Var (Short «v16»); Con (SOME (Short «[]»)) []]]]]);
        (Pcon (SOME (Short «Fpsub»)) [Pvar «v21»; Pvar «v20»; Pvar «v19»],
         App Opapp
           [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «FPSub»)];
            Con (SOME (Short «::»))
              [Var (Short «v21»);
               Con (SOME (Short «::»))
                 [Var (Short «v20»); Con (SOME (Short «::»)) [Var (Short «v19»); Con (SOME (Short «[]»)) []]]]]);
        (Pcon (SOME (Short «Fpmul»)) [Pvar «v24»; Pvar «v23»; Pvar «v22»],
         App Opapp
           [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «FPMul»)];
            Con (SOME (Short «::»))
              [Var (Short «v24»);
               Con (SOME (Short «::»))
                 [Var (Short «v23»); Con (SOME (Short «::»)) [Var (Short «v22»); Con (SOME (Short «[]»)) []]]]]);
        (Pcon (SOME (Short «Fpdiv»)) [Pvar «v27»; Pvar «v26»; Pvar «v25»],
         App Opapp
           [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «FPDiv»)];
            Con (SOME (Short «::»))
              [Var (Short «v27»);
               Con (SOME (Short «::»))
                 [Var (Short «v26»); Con (SOME (Short «::»)) [Var (Short «v25»); Con (SOME (Short «[]»)) []]]]]);
        (Pcon (SOME (Short «Fpfma»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»],
         App Opapp
           [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «FPFma»)];
            Con (SOME (Short «::»))
              [Var (Short «v30»);
               Con (SOME (Short «::»))
                 [Var (Short «v29»); Con (SOME (Short «::»)) [Var (Short «v28»); Con (SOME (Short «[]»)) []]]]]);
        (Pcon (SOME (Short «Fpmov»)) [Pvar «v32»; Pvar «v31»],
         App Opapp
           [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «FPMov»)];
            Con (SOME (Short «::»))
              [Var (Short «v32»); Con (SOME (Short «::»)) [Var (Short «v31»); Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Short «Fpmovtoreg»)) [Pvar «v35»; Pvar «v34»; Pvar «v33»],
         App Opapp
           [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «FPMovToReg»)];
            Con (SOME (Short «::»))
              [Var (Short «v35»);
               Con (SOME (Short «::»))
                 [Var (Short «v34»); Con (SOME (Short «::»)) [Var (Short «v33»); Con (SOME (Short «[]»)) []]]]]);
        (Pcon (SOME (Short «Fpmovfromreg»)) [Pvar «v38»; Pvar «v37»; Pvar «v36»],
         App Opapp
           [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «FPMovFromReg»)];
            Con (SOME (Short «::»))
              [Var (Short «v38»);
               Con (SOME (Short «::»))
                 [Var (Short «v37»); Con (SOME (Short «::»)) [Var (Short «v36»); Con (SOME (Short «[]»)) []]]]]);
        (Pcon (SOME (Short «Fptoint»)) [Pvar «v40»; Pvar «v39»],
         App Opapp
           [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «FPToInt»)];
            Con (SOME (Short «::»))
              [Var (Short «v40»); Con (SOME (Short «::»)) [Var (Short «v39»); Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Short «Fpfromint»)) [Pvar «v42»; Pvar «v41»],
         App Opapp
           [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «FPFromInt»)];
            Con (SOME (Short «::»))
              [Var (Short «v42»); Con (SOME (Short «::»)) [Var (Short «v41»); Con (SOME (Short «[]»)) []]]])]) -/
def preslang_asm_fp_to_display_v : v :=
  Closure (merge_env from_labProg_env_272 (merge_env from_labProg_env init_env)) (implode (lit "v43"))
    (Mat (Ident («namespace».Short (implode (lit "v43"))))
      [(Pcon (some («namespace».Short (implode (lit "Fpless"))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "item_with_nums")))),
                  Lit (StrLit (implode (lit "FPLess")))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v3"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v2"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v1"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
        (Pcon (some («namespace».Short (implode (lit "Fplessequal"))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
          App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "item_with_nums")))),
                  Lit (StrLit (implode (lit "FPLessEqual")))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v6"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v5"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v4"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
        (Pcon (some («namespace».Short (implode (lit "Fpequal"))))
            [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
          App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "item_with_nums")))),
                  Lit (StrLit (implode (lit "FPEqual")))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v9"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v8"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v7"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
        (Pcon (some («namespace».Short (implode (lit "Fpabs"))))
            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
          App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "item_with_nums")))),
                  Lit (StrLit (implode (lit "FPAbs")))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v11"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v10"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (Pcon (some («namespace».Short (implode (lit "Fpneg"))))
            [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
          App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "item_with_nums")))),
                  Lit (StrLit (implode (lit "FPNeg")))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v13"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v12"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (Pcon (some («namespace».Short (implode (lit "Fpsqrt"))))
            [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
          App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "item_with_nums")))),
                  Lit (StrLit (implode (lit "FPSqrt")))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v15"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v14"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (Pcon (some («namespace».Short (implode (lit "Fpadd"))))
            [Pvar (implode (lit "v18")), Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
          App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "item_with_nums")))),
                  Lit (StrLit (implode (lit "FPAdd")))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v18"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v17"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v16"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
        (Pcon (some («namespace».Short (implode (lit "Fpsub"))))
            [Pvar (implode (lit "v21")), Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
          App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "item_with_nums")))),
                  Lit (StrLit (implode (lit "FPSub")))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v21"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v20"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v19"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
        (Pcon (some («namespace».Short (implode (lit "Fpmul"))))
            [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
          App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "item_with_nums")))),
                  Lit (StrLit (implode (lit "FPMul")))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v24"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v23"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v22"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
        (Pcon (some («namespace».Short (implode (lit "Fpdiv"))))
            [Pvar (implode (lit "v27")), Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
          App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "item_with_nums")))),
                  Lit (StrLit (implode (lit "FPDiv")))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v27"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v26"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v25"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
        (Pcon (some («namespace».Short (implode (lit "Fpfma"))))
            [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
          App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "item_with_nums")))),
                  Lit (StrLit (implode (lit "FPFma")))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v30"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v29"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v28"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
        (Pcon (some («namespace».Short (implode (lit "Fpmov"))))
            [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
          App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "item_with_nums")))),
                  Lit (StrLit (implode (lit "FPMov")))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v32"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v31"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (Pcon (some («namespace».Short (implode (lit "Fpmovtoreg"))))
            [Pvar (implode (lit "v35")), Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
          App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "item_with_nums")))),
                  Lit (StrLit (implode (lit "FPMovToReg")))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v35"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v34"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v33"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
        (Pcon (some («namespace».Short (implode (lit "Fpmovfromreg"))))
            [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
          App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "item_with_nums")))),
                  Lit (StrLit (implode (lit "FPMovFromReg")))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v38"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v37"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v36"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
        (Pcon (some («namespace».Short (implode (lit "Fptoint"))))
            [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
          App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "item_with_nums")))),
                  Lit (StrLit (implode (lit "FPToInt")))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v40"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v39"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (Pcon (some («namespace».Short (implode (lit "Fpfromint"))))
            [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
          App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "item_with_nums")))),
                  Lit (StrLit (implode (lit "FPFromInt")))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v42"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v41"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]])])

/- HOL4: from_labProg_env_273 = write «preslang_asm_fp_to_display» preslang_asm_fp_to_display_v from_labProg_env_272 -/
def from_labProg_env_273 : sem_env v :=
  write (implode (lit "preslang_asm_fp_to_display")) preslang_asm_fp_to_display_v from_labProg_env_272

/- HOL4: preslang_asm_inst_to_display_v =
  Closure (merge_env from_labProg_env_273 (merge_env from_labProg_env init_env)) «v8»
    (Mat (Var (Short «v8»))
       [(Pcon (SOME (Short «Skip»)) [],App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «Skip»)]);
        (Pcon (SOME (Short «Const_1»)) [Pvar «v2»; Pvar «v1»],
         Con (SOME (Long «explorerProg» (Short «Item»)))
           [Con (SOME (Short «None»)) []; Lit (StrLit «Const»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v2»)];
               Con (SOME (Short «::»))
                 [App Opapp [Var (Long «explorerProg» (Short «int_to_display»)); Var (Short «v1»)];
                  Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Short «Arith»)) [Pvar «v3»],
         Con (SOME (Long «explorerProg» (Short «Item»)))
           [Con (SOME (Short «None»)) []; Lit (StrLit «Arith»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Short «preslang_asm_arith_to_display»); Var (Short «v3»)]; Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Short «Mem»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
         Con (SOME (Long «explorerProg» (Short «Item»)))
           [Con (SOME (Short «None»)) []; Lit (StrLit «Mem»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Short «preslang_asm_memop_to_display»); Var (Short «v6»)];
               Con (SOME (Short «::»))
                 [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v5»)];
                  Con (SOME (Short «::»))
                    [App Opapp [Var (Short «preslang_asm_addr_to_display»); Var (Short «v4»)];
                     Con (SOME (Short «[]»)) []]]]]);
        (Pcon (SOME (Short «Fp»)) [Pvar «v7»],
         Con (SOME (Long «explorerProg» (Short «Item»)))
           [Con (SOME (Short «None»)) []; Lit (StrLit «FP»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Short «preslang_asm_fp_to_display»); Var (Short «v7»)]; Con (SOME (Short «[]»)) []]])]) -/
def preslang_asm_inst_to_display_v : v :=
  Closure (merge_env from_labProg_env_273 (merge_env from_labProg_env init_env)) (implode (lit "v8"))
    (Mat (Ident («namespace».Short (implode (lit "v8"))))
      [(Pcon (some («namespace».Short (implode (lit "Skip")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "Skip")))]),
        (Pcon (some («namespace».Short (implode (lit "Const_1"))))
            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
            [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "Const"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [Ident
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "num_to_display")))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "int_to_display")))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (Pcon (some («namespace».Short (implode (lit "Arith")))) [Pvar (implode (lit "v3"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
            [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "Arith"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "preslang_asm_arith_to_display"))),
                      Ident («namespace».Short (implode (lit "v3")))],
                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (Pcon (some («namespace».Short (implode (lit "Mem"))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
            [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "Mem"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "preslang_asm_memop_to_display"))),
                      Ident («namespace».Short (implode (lit "v6")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "num_to_display")))),
                          Ident («namespace».Short (implode (lit "v5")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "preslang_asm_addr_to_display"))),
                              Ident («namespace».Short (implode (lit "v4")))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
        (Pcon (some («namespace».Short (implode (lit "Fp")))) [Pvar (implode (lit "v7"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
            [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "FP"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "preslang_asm_fp_to_display"))),
                      Ident («namespace».Short (implode (lit "v7")))],
                  Con (some («namespace».Short (implode (lit "[]")))) []]])])

/- HOL4: from_labProg_env_274 = write «preslang_asm_inst_to_display» preslang_asm_inst_to_display_v from_labProg_env_273 -/
def from_labProg_env_274 : sem_env v :=
  write (implode (lit "preslang_asm_inst_to_display")) preslang_asm_inst_to_display_v from_labProg_env_273

/- HOL4: preslang_asm_cmp_to_display_v =
  Closure (merge_env from_labProg_env_274 (merge_env from_labProg_env init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Equal_1»)) [],
         App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «Equal»)]);
        (Pcon (SOME (Short «Lower»)) [],App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «Lower»)]);
        (Pcon (SOME (Short «Less_1»)) [],App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «Less»)]);
        (Pcon (SOME (Short «Test»)) [],App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «Test»)]);
        (Pcon (SOME (Short «Notequal»)) [],
         App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «NotEqual»)]);
        (Pcon (SOME (Short «Notlower»)) [],
         App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «NotLower»)]);
        (Pcon (SOME (Short «Notless»)) [],
         App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «NotLess»)]);
        (Pcon (SOME (Short «Nottest»)) [],
         App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «NotTest»)])]) -/
def preslang_asm_cmp_to_display_v : v :=
  Closure (merge_env from_labProg_env_274 (merge_env from_labProg_env init_env)) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Short (implode (lit "Equal_1")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "Equal")))]),
        (Pcon (some («namespace».Short (implode (lit "Lower")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "Lower")))]),
        (Pcon (some («namespace».Short (implode (lit "Less_1")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "Less")))]),
        (Pcon (some («namespace».Short (implode (lit "Test")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "Test")))]),
        (Pcon (some («namespace».Short (implode (lit "Notequal")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "NotEqual")))]),
        (Pcon (some («namespace».Short (implode (lit "Notlower")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "NotLower")))]),
        (Pcon (some («namespace».Short (implode (lit "Notless")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "NotLess")))]),
        (Pcon (some («namespace».Short (implode (lit "Nottest")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "NotTest")))])])

/- HOL4: from_labProg_env_275 = write «preslang_asm_cmp_to_display» preslang_asm_cmp_to_display_v from_labProg_env_274 -/
def from_labProg_env_275 : sem_env v :=
  write (implode (lit "preslang_asm_cmp_to_display")) preslang_asm_cmp_to_display_v from_labProg_env_274

/- HOL4: preslang_asm_asm_to_display_v =
  Closure (merge_env from_labProg_env_275 (merge_env from_labProg_env init_env)) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Inst»)) [Pvar «v1»],App Opapp [Var (Short «preslang_asm_inst_to_display»); Var (Short «v1»)]);
        (Pcon (SOME (Short «Jump_1»)) [Pvar «v2»],
         Con (SOME (Long «explorerProg» (Short «Item»)))
           [Con (SOME (Short «None»)) []; Lit (StrLit «Jump»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Long «explorerProg» (Short «int_to_display»)); Var (Short «v2»)];
               Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Short «Jumpcmp»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
         Con (SOME (Long «explorerProg» (Short «Item»)))
           [Con (SOME (Short «None»)) []; Lit (StrLit «JumpCmp»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Short «preslang_asm_cmp_to_display»); Var (Short «v6»)];
               Con (SOME (Short «::»))
                 [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v5»)];
                  Con (SOME (Short «::»))
                    [App Opapp [Var (Short «preslang_asm_reg_imm_to_display»); Var (Short «v4»)];
                     Con (SOME (Short «::»))
                       [App Opapp [Var (Long «explorerProg» (Short «int_to_display»)); Var (Short «v3»)];
                        Con (SOME (Short «[]»)) []]]]]]);
        (Pcon (SOME (Short «Call»)) [Pvar «v7»],
         Con (SOME (Long «explorerProg» (Short «Item»)))
           [Con (SOME (Short «None»)) []; Lit (StrLit «Call»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Long «explorerProg» (Short «int_to_display»)); Var (Short «v7»)];
               Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Short «Jumpreg»)) [Pvar «v8»],
         App Opapp
           [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «JumpReg>»)]; Var (Short «v8»)]);
        (Pcon (SOME (Short «Loc»)) [Pvar «v10»; Pvar «v9»],
         Con (SOME (Long «explorerProg» (Short «Item»)))
           [Con (SOME (Short «None»)) []; Lit (StrLit «Loc»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v10»)];
               Con (SOME (Short «::»))
                 [App Opapp [Var (Long «explorerProg» (Short «int_to_display»)); Var (Short «v9»)];
                  Con (SOME (Short «[]»)) []]]])]) -/
def preslang_asm_asm_to_display_v : v :=
  Closure (merge_env from_labProg_env_275 (merge_env from_labProg_env init_env)) (implode (lit "v11"))
    (Mat (Ident («namespace».Short (implode (lit "v11"))))
      [(Pcon (some («namespace».Short (implode (lit "Inst")))) [Pvar (implode (lit "v1"))],
          App Opapp
            [Ident («namespace».Short (implode (lit "preslang_asm_inst_to_display"))),
              Ident («namespace».Short (implode (lit "v1")))]),
        (Pcon (some («namespace».Short (implode (lit "Jump_1")))) [Pvar (implode (lit "v2"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
            [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "Jump"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [Ident
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "int_to_display")))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (Pcon (some («namespace».Short (implode (lit "Jumpcmp"))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
            [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "JumpCmp"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "preslang_asm_cmp_to_display"))),
                      Ident («namespace».Short (implode (lit "v6")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "num_to_display")))),
                          Ident («namespace».Short (implode (lit "v5")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "preslang_asm_reg_imm_to_display"))),
                              Ident («namespace».Short (implode (lit "v4")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "int_to_display")))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
        (Pcon (some («namespace».Short (implode (lit "Call")))) [Pvar (implode (lit "v7"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
            [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "Call"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [Ident
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "int_to_display")))),
                      Ident («namespace».Short (implode (lit "v7")))],
                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (Pcon (some («namespace».Short (implode (lit "Jumpreg")))) [Pvar (implode (lit "v8"))],
          App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "item_with_num")))),
                  Lit (StrLit (implode (lit "JumpReg>")))],
              Ident («namespace».Short (implode (lit "v8")))]),
        (Pcon (some («namespace».Short (implode (lit "Loc")))) [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
            [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "Loc"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [Ident
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "num_to_display")))),
                      Ident («namespace».Short (implode (lit "v10")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "int_to_display")))),
                          Ident («namespace».Short (implode (lit "v9")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]])])

/- HOL4: from_labProg_env_276 = write «preslang_asm_asm_to_display» preslang_asm_asm_to_display_v from_labProg_env_275 -/
def from_labProg_env_276 : sem_env v :=
  write (implode (lit "preslang_asm_asm_to_display")) preslang_asm_asm_to_display_v from_labProg_env_275

/- HOL4: preslang_lab_asm_to_display_v =
  Closure (merge_env from_labProg_env_276 (merge_env from_labProg_env init_env)) «v19»
    (Fun «v18»
       (Mat (Var (Short «v18»))
          [(Pcon (SOME (Short «Jump_2»)) [Pvar «v3»],
            Mat (Var (Short «v3»))
              [(Pcon (SOME (Short «Lab»)) [Pvar «v2»; Pvar «v1»],
                Con (SOME (Long «explorerProg» (Short «Item»)))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «jump»);
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «explorerProg» (Short «String_1»)))
                        [App Opapp
                           [App Opapp [Var (Long «explorerProg» (Short «attach_name»)); Var (Short «v19»)];
                            Con (SOME (Short «Some»)) [Var (Short «v2»)]]];
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v1»)];
                         Con (SOME (Short «[]»)) []]]])]);
           (Pcon (SOME (Short «Jumpcmp_1»)) [Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»],
            Mat (Var (Short «v6»))
              [(Pcon (SOME (Short «Lab»)) [Pvar «v5»; Pvar «v4»],
                Con (SOME (Long «explorerProg» (Short «Item»)))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «jump_cmp»);
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «explorerProg» (Short «Tuple»)))
                        [Con (SOME (Short «::»))
                           [App Opapp [Var (Short «preslang_asm_cmp_to_display»); Var (Short «v9»)];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v8»)];
                               Con (SOME (Short «::»))
                                 [App Opapp [Var (Short «preslang_asm_reg_imm_to_display»); Var (Short «v7»)];
                                  Con (SOME (Short «[]»)) []]]]];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «String_1»)))
                           [App Opapp
                              [App Opapp [Var (Long «explorerProg» (Short «attach_name»)); Var (Short «v19»)];
                               Con (SOME (Short «Some»)) [Var (Short «v5»)]]];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v4»)];
                            Con (SOME (Short «[]»)) []]]]])]);
           (Pcon (SOME (Short «Call_1»)) [Pvar «v12»],
            Mat (Var (Short «v12»))
              [(Pcon (SOME (Short «Lab»)) [Pvar «v11»; Pvar «v10»],
                Con (SOME (Long «explorerProg» (Short «Item»)))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «call»);
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «explorerProg» (Short «String_1»)))
                        [App Opapp
                           [App Opapp [Var (Long «explorerProg» (Short «attach_name»)); Var (Short «v19»)];
                            Con (SOME (Short «Some»)) [Var (Short «v11»)]]];
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v10»)];
                         Con (SOME (Short «[]»)) []]]])]);
           (Pcon (SOME (Short «Locvalue»)) [Pvar «v16»; Pvar «v15»],
            Mat (Var (Short «v15»))
              [(Pcon (SOME (Short «Lab»)) [Pvar «v14»; Pvar «v13»],
                Con (SOME (Long «explorerProg» (Short «Item»)))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «loc_value»);
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v16»)];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «String_1»)))
                           [App Opapp
                              [App Opapp [Var (Long «explorerProg» (Short «attach_name»)); Var (Short «v19»)];
                               Con (SOME (Short «Some»)) [Var (Short «v14»)]]];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v13»)];
                            Con (SOME (Short «[]»)) []]]]])]);
           (Pcon (SOME (Short «Callffi»)) [Pvar «v17»],
            Con (SOME (Long «explorerProg» (Short «Item»)))
              [Con (SOME (Short «None»)) []; Lit (StrLit «call_FFI»);
               Con (SOME (Short «::»))
                 [Con (SOME (Long «explorerProg» (Short «String_1»))) [Var (Short «v17»)]; Con (SOME (Short «[]»)) []]]);
           (Pcon (SOME (Short «Install»)) [],
            App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «install»)]);
           (Pcon (SOME (Short «Halt»)) [],
            App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «halt»)])])) -/
def preslang_lab_asm_to_display_v : v :=
  Closure (merge_env from_labProg_env_276 (merge_env from_labProg_env init_env)) (implode (lit "v19"))
    (Fun (implode (lit "v18"))
      (Mat (Ident («namespace».Short (implode (lit "v18"))))
        [(Pcon (some («namespace».Short (implode (lit "Jump_2")))) [Pvar (implode (lit "v3"))],
            Mat (Ident («namespace».Short (implode (lit "v3"))))
              [(Pcon (some («namespace».Short (implode (lit "Lab"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                    [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "jump"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "String_1")))))
                            [App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "attach_name")))),
                                      Ident («namespace».Short (implode (lit "v19")))],
                                  Con (some («namespace».Short (implode (lit "Some"))))
                                    [Ident («namespace».Short (implode (lit "v2")))]]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "num_to_display")))),
                                  Ident («namespace».Short (implode (lit "v1")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]])]),
          (Pcon (some («namespace».Short (implode (lit "Jumpcmp_1"))))
              [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
                Pvar (implode (lit "v6"))],
            Mat (Ident («namespace».Short (implode (lit "v6"))))
              [(Pcon (some («namespace».Short (implode (lit "Lab"))))
                    [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                    [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "jump_cmp"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Tuple")))))
                            [Con (some («namespace».Short (implode (lit "::"))))
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "preslang_asm_cmp_to_display"))),
                                      Ident («namespace».Short (implode (lit "v9")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "num_to_display")))),
                                          Ident («namespace».Short (implode (lit "v8")))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App Opapp
                                            [Ident
                                                («namespace».Short (implode (lit "preslang_asm_reg_imm_to_display"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "String_1")))))
                                [App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "attach_name")))),
                                          Ident («namespace».Short (implode (lit "v19")))],
                                      Con (some («namespace».Short (implode (lit "Some"))))
                                        [Ident («namespace».Short (implode (lit "v5")))]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "num_to_display")))),
                                      Ident («namespace».Short (implode (lit "v4")))],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]])]),
          (Pcon (some («namespace».Short (implode (lit "Call_1")))) [Pvar (implode (lit "v12"))],
            Mat (Ident («namespace».Short (implode (lit "v12"))))
              [(Pcon (some («namespace».Short (implode (lit "Lab"))))
                    [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                    [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "call"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "String_1")))))
                            [App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "attach_name")))),
                                      Ident («namespace».Short (implode (lit "v19")))],
                                  Con (some («namespace».Short (implode (lit "Some"))))
                                    [Ident («namespace».Short (implode (lit "v11")))]]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "num_to_display")))),
                                  Ident («namespace».Short (implode (lit "v10")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]])]),
          (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
              [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
            Mat (Ident («namespace».Short (implode (lit "v15"))))
              [(Pcon (some («namespace».Short (implode (lit "Lab"))))
                    [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                    [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "loc_value"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [Ident
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "num_to_display")))),
                              Ident («namespace».Short (implode (lit "v16")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "String_1")))))
                                [App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "attach_name")))),
                                          Ident («namespace».Short (implode (lit "v19")))],
                                      Con (some («namespace».Short (implode (lit "Some"))))
                                        [Ident («namespace».Short (implode (lit "v14")))]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "num_to_display")))),
                                      Ident («namespace».Short (implode (lit "v13")))],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]])]),
          (Pcon (some («namespace».Short (implode (lit "Callffi")))) [Pvar (implode (lit "v17"))],
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
              [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "call_FFI"))),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "String_1")))))
                      [Ident («namespace».Short (implode (lit "v17")))],
                    Con (some («namespace».Short (implode (lit "[]")))) []]]),
          (Pcon (some («namespace».Short (implode (lit "Install")))) [],
            App Opapp
              [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
                Lit (StrLit (implode (lit "install")))]),
          (Pcon (some («namespace».Short (implode (lit "Halt")))) [],
            App Opapp
              [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
                Lit (StrLit (implode (lit "halt")))])]))

/- HOL4: from_labProg_env_277 = write «preslang_lab_asm_to_display» preslang_lab_asm_to_display_v from_labProg_env_276 -/
def from_labProg_env_277 : sem_env v :=
  write (implode (lit "preslang_lab_asm_to_display")) preslang_lab_asm_to_display_v from_labProg_env_276

/- HOL4: preslang_lab_line_to_display_v =
  Closure (merge_env from_labProg_env_277 (merge_env from_labProg_env init_env)) «v16»
    (Fun «v15»
       (Mat (Var (Short «v15»))
          [(Pcon (SOME (Short «Label»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Long «explorerProg» (Short «Item»)))
              [Con (SOME (Short «None»)) []; Lit (StrLit «label»);
               Con (SOME (Short «::»))
                 [Con (SOME (Long «explorerProg» (Short «String_1»)))
                    [App Opapp
                       [App Opapp [Var (Long «explorerProg» (Short «attach_name»)); Var (Short «v16»)];
                        Con (SOME (Short «Some»)) [Var (Short «v3»)]]];
                  Con (SOME (Short «::»))
                    [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v2»)];
                     Con (SOME (Short «[]»)) []]]]);
           (Pcon (SOME (Short «Asm»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»],
            Mat (Var (Short «v10»))
              [(Pcon (SOME (Short «Asmi»)) [Pvar «v4»],
                Con (SOME (Long «explorerProg» (Short «Item»)))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «asm»);
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «preslang_asm_asm_to_display»); Var (Short «v4»)];
                      Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Sharemem»)) [Pvar «v7»; Pvar «v6»; Pvar «v5»],
                Con (SOME (Long «explorerProg» (Short «Item»)))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «share_mem»);
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «preslang_asm_memop_to_display»); Var (Short «v7»)];
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v6»)];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Short «preslang_asm_addr_to_display»); Var (Short «v5»)];
                            Con (SOME (Short «[]»)) []]]]])]);
           (Pcon (SOME (Short «Labasm»)) [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»],
            App Opapp [App Opapp [Var (Short «preslang_lab_asm_to_display»); Var (Short «v16»)]; Var (Short «v14»)])])) -/
def preslang_lab_line_to_display_v : v :=
  Closure (merge_env from_labProg_env_277 (merge_env from_labProg_env init_env)) (implode (lit "v16"))
    (Fun (implode (lit "v15"))
      (Mat (Ident («namespace».Short (implode (lit "v15"))))
        [(Pcon (some («namespace».Short (implode (lit "Label"))))
              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
              [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "label"))),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "String_1")))))
                      [App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "attach_name")))),
                                Ident («namespace».Short (implode (lit "v16")))],
                            Con (some («namespace».Short (implode (lit "Some"))))
                              [Ident («namespace».Short (implode (lit "v3")))]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "num_to_display")))),
                            Ident («namespace».Short (implode (lit "v2")))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]),
          (Pcon (some («namespace».Short (implode (lit "Asm"))))
              [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
            Mat (Ident («namespace».Short (implode (lit "v10"))))
              [(Pcon (some («namespace».Short (implode (lit "Asmi")))) [Pvar (implode (lit "v4"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                    [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "asm"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "preslang_asm_asm_to_display"))),
                              Ident («namespace».Short (implode (lit "v4")))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (Pcon (some («namespace».Short (implode (lit "Sharemem"))))
                    [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                    [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "share_mem"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "preslang_asm_memop_to_display"))),
                              Ident («namespace».Short (implode (lit "v7")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "num_to_display")))),
                                  Ident («namespace».Short (implode (lit "v6")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "preslang_asm_addr_to_display"))),
                                      Ident («namespace».Short (implode (lit "v5")))],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]])]),
          (Pcon (some («namespace».Short (implode (lit "Labasm"))))
              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
                Pvar (implode (lit "v11"))],
            App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "preslang_lab_asm_to_display"))),
                    Ident («namespace».Short (implode (lit "v16")))],
                Ident («namespace».Short (implode (lit "v14")))])]))

/- HOL4: from_labProg_env_278 = write «preslang_lab_line_to_display» preslang_lab_line_to_display_v from_labProg_env_277 -/
def from_labProg_env_278 : sem_env v :=
  write (implode (lit "preslang_lab_line_to_display")) preslang_lab_line_to_display_v from_labProg_env_277

/- HOL4: preslang_lab_fun_to_display_v =
  Closure (merge_env from_labProg_env_278 (merge_env from_labProg_env init_env)) «v4»
    (Fun «v5»
       (Mat (Var (Short «v5»))
          [(Pcon (SOME (Short «Section»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Long «explorerProg» (Short «List_1»)))
              [Con (SOME (Short «::»))
                 [Con (SOME (Long «explorerProg» (Short «String_1»)))
                    [App Opapp
                       [App Opapp [Var (Long «explorerProg» (Short «attach_name»)); Var (Short «v4»)];
                        Con (SOME (Short «Some»)) [Var (Short «v3»)]]];
                  App Opapp
                    [App Opapp
                       [Var (Long «List» (Short «map»));
                        App Opapp [Var (Short «preslang_lab_line_to_display»); Var (Short «v4»)]]; Var (Short «v2»)]]])])) -/
def preslang_lab_fun_to_display_v : v :=
  Closure (merge_env from_labProg_env_278 (merge_env from_labProg_env init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Mat (Ident («namespace».Short (implode (lit "v5"))))
        [(Pcon (some («namespace».Short (implode (lit "Section"))))
              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "List_1")))))
              [Con (some («namespace».Short (implode (lit "::"))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "String_1")))))
                      [App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "attach_name")))),
                                Ident («namespace».Short (implode (lit "v4")))],
                            Con (some («namespace».Short (implode (lit "Some"))))
                              [Ident («namespace».Short (implode (lit "v3")))]]],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "preslang_lab_line_to_display"))),
                                Ident («namespace».Short (implode (lit "v4")))]],
                        Ident («namespace».Short (implode (lit "v2")))]]])]))

/- HOL4: from_labProg_env_279 = write «preslang_lab_fun_to_display» preslang_lab_fun_to_display_v from_labProg_env_278 -/
def from_labProg_env_279 : sem_env v :=
  write (implode (lit "preslang_lab_fun_to_display")) preslang_lab_fun_to_display_v from_labProg_env_278

/- HOL4: (∀x_1_x1_1_ v.
     MONADIC_ENC64_STATE_EXN_64_TYPE (Fail x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (ExnStamp 14)) [v2_1] ∧ LIST_TYPE CHAR x_1_x1_1_ v2_1) ∧
  ∀v. MONADIC_ENC64_STATE_EXN_64_TYPE Subscript v ⇔ v = Conv (SOME (ExnStamp 3)) [] -/
def MONADIC_ENC64_STATE_EXN_64_TYPE : state_exn_64 → semanticPrimitives.v → Prop
  | state_exn_64.Fail x_1_x1_1_, v =>
    ∃ v2_1, v = Conv (some (ExnStamp 14)) [v2_1] ∧ LIST_TYPE CHAR x_1_x1_1_ v2_1
  | state_exn_64.Subscript, v => v = Conv (some (ExnStamp 3)) []

/- HOL4: ∀x_1_x1_1_ v.
    MONADIC_ENC64_IENC_STATE_64_TYPE (ienc_state_64 x_1_x1_1_) v ⇔
    ∃v1_1.
      v = Conv (SOME (TypeStamp «Recordtypeienc_state_64» 108 0)) [v1_1] ∧
      PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE ASM_ASM_TYPE (LIST_TYPE WORD8))) x_1_x1_1_ v1_1 -/
def MONADIC_ENC64_IENC_STATE_64_TYPE : ienc_state_64 → semanticPrimitives.v → Prop
  | { hash_tab_64 := x_1_x1_1_ }, v =>
    ∃ v1_1,
      v = Conv (some (TypeStamp (implode (lit "Recordtypeienc_state_64")) 108 0)) [v1_1] ∧
        PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE ASM_ASM_TYPE (LIST_TYPE WORD))) x_1_x1_1_ v1_1

/- HOL4: ∀x_1_x1_1_ v.
    MONADIC_ENC64_ENC_STATE_64_TYPE (enc_state_64 x_1_x1_1_) v ⇔
    ∃v1_1.
      v = Conv (SOME (TypeStamp «Recordtypeenc_state_64» 109 0)) [v1_1] ∧
      LIST_TYPE (LIST_TYPE (PAIR_TYPE ASM_ASM_TYPE (LIST_TYPE WORD8))) x_1_x1_1_ v1_1 -/
def MONADIC_ENC64_ENC_STATE_64_TYPE : enc_state_64 → semanticPrimitives.v → Prop
  | { hash_tab_64 := x_1_x1_1_ }, v =>
    ∃ v1_1,
      v = Conv (some (TypeStamp (implode (lit "Recordtypeenc_state_64")) 109 0)) [v1_1] ∧
        LIST_TYPE (LIST_TYPE (PAIR_TYPE ASM_ASM_TYPE (LIST_TYPE WORD))) x_1_x1_1_ v1_1

/- HOL4: ∀st1 v1 v2 v3.
    monadic_enc64_enc_sec_hash_64_ls_full_side st1 v1 v2 v3 ⇔
    monadic_enc64_enc_sec_hash_64_ls_side st1 v1 (LENGTH (v1 (Inst Skip))) v2 v3 -/
def monadic_enc64_enc_sec_hash_64_ls_full_side (st1 : enc_state_64) (v1 : asm → List (word (Fin 8))) (v2 : Nat) (v3 : List sec) : Prop :=
  monadic_enc64_enc_sec_hash_64_ls_side st1 v1 (LENGTH (v1 (Inst Skip))) v2 v3

/- HOL4: (∀a b x_1_x1_1_ v.
     ML_MONADBASE_EXC_TYPE a b (M_success x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «M_success» 101 0)) [v2_1] ∧ a x_1_x1_1_ v2_1) ∧
  ∀a b x_2_x2_1_ v.
    ML_MONADBASE_EXC_TYPE a b (M_failure x_2_x2_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «M_failure» 101 1)) [v1_1] ∧ b x_2_x2_1_ v1_1 -/
def ML_MONADBASE_EXC_TYPE {α β : Type} : (α → semanticPrimitives.v → Prop) → (β → semanticPrimitives.v → Prop) → exc α β → semanticPrimitives.v → Prop
  | a, b, M_success x_1_x1_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "M_success")) 101 0)) [v2_1] ∧ a x_1_x1_1_ v2_1
  | a, b, M_failure x_2_x2_1_, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "M_failure")) 101 1)) [v1_1] ∧ b x_2_x2_1_ v1_1

/- HOL4: (∀x_1_x1_1_ v.
     LABLANG_ASM_OR_SHMEM_TYPE (Asmi x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Asmi» 105 0)) [v2_1] ∧ ASM_ASM_TYPE x_1_x1_1_ v2_1) ∧
  ∀x_4_x2_1_ x_3_x2_2_ x_2_x2_3_ v.
    LABLANG_ASM_OR_SHMEM_TYPE (ShareMem x_4_x2_1_ x_3_x2_2_ x_2_x2_3_) v ⇔
    ∃v1_1 v1_2 v1_3.
      v = Conv (SOME (TypeStamp «Sharemem» 105 1)) [v1_1; v1_2; v1_3] ∧ ASM_MEMOP_TYPE x_4_x2_1_ v1_1 ∧
      NUM x_3_x2_2_ v1_2 ∧ ASM_ADDR_TYPE x_2_x2_3_ v1_3 -/
def LABLANG_ASM_OR_SHMEM_TYPE : asm_or_shmem → semanticPrimitives.v → Prop
  | Asmi x_1_x1_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "Asmi")) 105 0)) [v2_1] ∧ ASM_ASM_TYPE x_1_x1_1_ v2_1
  | ShareMem x_4_x2_1_ x_3_x2_2_ x_2_x2_3_, v =>
    ∃ v1_1 v1_2 v1_3,
      v = Conv (some (TypeStamp (implode (lit "Sharemem")) 105 1)) [v1_1, v1_2, v1_3] ∧
        ASM_MEMOP_TYPE x_4_x2_1_ v1_1 ∧ NUM x_3_x2_2_ v1_2 ∧ ASM_ADDR_TYPE x_2_x2_3_ v1_3

/- HOL4: ∀x_2_x1_1_ x_1_x1_2_ v.
    LABLANG_LAB_TYPE (Lab x_2_x1_1_ x_1_x1_2_) v ⇔
    ∃v1_1 v1_2. v = Conv (SOME (TypeStamp «Lab» 103 0)) [v1_1; v1_2] ∧ NUM x_2_x1_1_ v1_1 ∧ NUM x_1_x1_2_ v1_2 -/
def LABLANG_LAB_TYPE : lab → semanticPrimitives.v → Prop
  | Lab x_2_x1_1_ x_1_x1_2_, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Lab")) 103 0)) [v1_1, v1_2] ∧ NUM x_2_x1_1_ v1_1 ∧ NUM x_1_x1_2_ v1_2

/- HOL4: (∀x_1_x1_1_ v.
     LABLANG_ASM_WITH_LAB_TYPE (Jump x_1_x1_1_) v ⇔
     ∃v7_1. v = Conv (SOME (TypeStamp «Jump_2» 104 0)) [v7_1] ∧ LABLANG_LAB_TYPE x_1_x1_1_ v7_1) ∧
  (∀x_5_x2_1_ x_4_x2_2_ x_3_x2_3_ x_2_x2_4_ v.
     LABLANG_ASM_WITH_LAB_TYPE (JumpCmp x_5_x2_1_ x_4_x2_2_ x_3_x2_3_ x_2_x2_4_) v ⇔
     ∃v6_1 v6_2 v6_3 v6_4.
       v = Conv (SOME (TypeStamp «Jumpcmp_1» 104 1)) [v6_1; v6_2; v6_3; v6_4] ∧ ASM_CMP_TYPE x_5_x2_1_ v6_1 ∧
       NUM x_4_x2_2_ v6_2 ∧ ASM_REG_IMM_TYPE x_3_x2_3_ v6_3 ∧ LABLANG_LAB_TYPE x_2_x2_4_ v6_4) ∧
  (∀x_6_x3_1_ v.
     LABLANG_ASM_WITH_LAB_TYPE (Call x_6_x3_1_) v ⇔
     ∃v5_1. v = Conv (SOME (TypeStamp «Call_1» 104 2)) [v5_1] ∧ LABLANG_LAB_TYPE x_6_x3_1_ v5_1) ∧
  (∀x_8_x4_1_ x_7_x4_2_ v.
     LABLANG_ASM_WITH_LAB_TYPE (LocValue x_8_x4_1_ x_7_x4_2_) v ⇔
     ∃v4_1 v4_2.
       v = Conv (SOME (TypeStamp «Locvalue» 104 3)) [v4_1; v4_2] ∧ NUM x_8_x4_1_ v4_1 ∧ LABLANG_LAB_TYPE x_7_x4_2_ v4_2) ∧
  (∀x_9_x5_1_ v.
     LABLANG_ASM_WITH_LAB_TYPE (CallFFI x_9_x5_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Callffi» 104 4)) [v3_1] ∧ STRING_TYPE x_9_x5_1_ v3_1) ∧
  (∀v. LABLANG_ASM_WITH_LAB_TYPE Install v ⇔ v = Conv (SOME (TypeStamp «Install» 104 5)) []) ∧
  ∀v. LABLANG_ASM_WITH_LAB_TYPE Halt v ⇔ v = Conv (SOME (TypeStamp «Halt» 104 6)) [] -/
def LABLANG_ASM_WITH_LAB_TYPE : asm_with_lab → semanticPrimitives.v → Prop
  | Jump x_1_x1_1_, v =>
    ∃ v7_1, v = Conv (some (TypeStamp (implode (lit "Jump_2")) 104 0)) [v7_1] ∧ LABLANG_LAB_TYPE x_1_x1_1_ v7_1
  | JumpCmp x_5_x2_1_ x_4_x2_2_ x_3_x2_3_ x_2_x2_4_, v =>
    ∃ v6_1 v6_2 v6_3 v6_4,
      v = Conv (some (TypeStamp (implode (lit "Jumpcmp_1")) 104 1)) [v6_1, v6_2, v6_3, v6_4] ∧
        ASM_CMP_TYPE x_5_x2_1_ v6_1 ∧
          NUM x_4_x2_2_ v6_2 ∧ ASM_REG_IMM_TYPE x_3_x2_3_ v6_3 ∧ LABLANG_LAB_TYPE x_2_x2_4_ v6_4
  | Call x_6_x3_1_, v =>
    ∃ v5_1, v = Conv (some (TypeStamp (implode (lit "Call_1")) 104 2)) [v5_1] ∧ LABLANG_LAB_TYPE x_6_x3_1_ v5_1
  | LocValue x_8_x4_1_ x_7_x4_2_, v =>
    ∃ v4_1 v4_2,
      v = Conv (some (TypeStamp (implode (lit "Locvalue")) 104 3)) [v4_1, v4_2] ∧
        NUM x_8_x4_1_ v4_1 ∧ LABLANG_LAB_TYPE x_7_x4_2_ v4_2
  | CallFFI x_9_x5_1_, v =>
    ∃ v3_1, v = Conv (some (TypeStamp (implode (lit "Callffi")) 104 4)) [v3_1] ∧ STRING_TYPE x_9_x5_1_ v3_1
  | Install, v => v = Conv (some (TypeStamp (implode (lit "Install")) 104 5)) []
  | Halt, v => v = Conv (some (TypeStamp (implode (lit "Halt")) 104 6)) []

/- HOL4: (∀x_3_x1_1_ x_2_x1_2_ x_1_x1_3_ v.
     LABLANG_LINE_TYPE (Label x_3_x1_1_ x_2_x1_2_ x_1_x1_3_) v ⇔
     ∃v3_1 v3_2 v3_3.
       v = Conv (SOME (TypeStamp «Label» 106 0)) [v3_1; v3_2; v3_3] ∧ NUM x_3_x1_1_ v3_1 ∧ NUM x_2_x1_2_ v3_2 ∧
       NUM x_1_x1_3_ v3_3) ∧
  (∀x_6_x2_1_ x_5_x2_2_ x_4_x2_3_ v.
     LABLANG_LINE_TYPE (Asm x_6_x2_1_ x_5_x2_2_ x_4_x2_3_) v ⇔
     ∃v2_1 v2_2 v2_3.
       v = Conv (SOME (TypeStamp «Asm» 106 1)) [v2_1; v2_2; v2_3] ∧ LABLANG_ASM_OR_SHMEM_TYPE x_6_x2_1_ v2_1 ∧
       LIST_TYPE WORD8 x_5_x2_2_ v2_2 ∧ NUM x_4_x2_3_ v2_3) ∧
  ∀x_10_x3_1_ x_9_x3_2_ x_8_x3_3_ x_7_x3_4_ v.
    LABLANG_LINE_TYPE (LabAsm x_10_x3_1_ x_9_x3_2_ x_8_x3_3_ x_7_x3_4_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4.
      v = Conv (SOME (TypeStamp «Labasm» 106 2)) [v1_1; v1_2; v1_3; v1_4] ∧ LABLANG_ASM_WITH_LAB_TYPE x_10_x3_1_ v1_1 ∧
      INT x_9_x3_2_ v1_2 ∧ LIST_TYPE WORD8 x_8_x3_3_ v1_3 ∧ NUM x_7_x3_4_ v1_4 -/
def LABLANG_LINE_TYPE : line → semanticPrimitives.v → Prop
  | Label x_3_x1_1_ x_2_x1_2_ x_1_x1_3_, v =>
    ∃ v3_1 v3_2 v3_3,
      v = Conv (some (TypeStamp (implode (lit "Label")) 106 0)) [v3_1, v3_2, v3_3] ∧
        NUM x_3_x1_1_ v3_1 ∧ NUM x_2_x1_2_ v3_2 ∧ NUM x_1_x1_3_ v3_3
  | Asm x_6_x2_1_ x_5_x2_2_ x_4_x2_3_, v =>
    ∃ v2_1 v2_2 v2_3,
      v = Conv (some (TypeStamp (implode (lit "Asm")) 106 1)) [v2_1, v2_2, v2_3] ∧
        LABLANG_ASM_OR_SHMEM_TYPE x_6_x2_1_ v2_1 ∧ LIST_TYPE WORD x_5_x2_2_ v2_2 ∧ NUM x_4_x2_3_ v2_3
  | LabAsm x_10_x3_1_ x_9_x3_2_ x_8_x3_3_ x_7_x3_4_, v =>
    ∃ v1_1 v1_2 v1_3 v1_4,
      v = Conv (some (TypeStamp (implode (lit "Labasm")) 106 2)) [v1_1, v1_2, v1_3, v1_4] ∧
        LABLANG_ASM_WITH_LAB_TYPE x_10_x3_1_ v1_1 ∧
          INT x_9_x3_2_ v1_2 ∧ LIST_TYPE WORD x_8_x3_3_ v1_3 ∧ NUM x_7_x3_4_ v1_4

/- HOL4: ∀x_3_x1_1_ x_2_x1_2_ x_1_x1_3_ v.
    LABLANG_SEC_TYPE (Section x_3_x1_1_ x_2_x1_2_ x_1_x1_3_) v ⇔
    ∃v1_1 v1_2 v1_3.
      v = Conv (SOME (TypeStamp «Section» 107 0)) [v1_1; v1_2; v1_3] ∧ NUM x_3_x1_1_ v1_1 ∧
      LIST_TYPE LABLANG_LINE_TYPE x_2_x1_2_ v1_2 ∧ BACKEND_COMMON_METADATA_TYPE x_1_x1_3_ v1_3 -/
def LABLANG_SEC_TYPE : sec → semanticPrimitives.v → Prop
  | Section x_3_x1_1_ x_2_x1_2_ x_1_x1_3_, v =>
    ∃ v1_1 v1_2 v1_3,
      v = Conv (some (TypeStamp (implode (lit "Section")) 107 0)) [v1_1, v1_2, v1_3] ∧
        NUM x_3_x1_1_ v1_1 ∧ LIST_TYPE LABLANG_LINE_TYPE x_2_x1_2_ v1_2 ∧ BACKEND_COMMON_METADATA_TYPE x_1_x1_3_ v1_3

/- HOL4: from_labProg_env_280 = write_mod «from_labProg» from_labProg_env_279 from_labProg_env -/
def from_labProg_env_280 : sem_env v :=
  write_mod (implode (lit "from_labProg")) from_labProg_env_279 from_labProg_env

/- HOL4: ∀v3_enc_ v2_n_ v1_xs_.
    enc_secs_64_aux_side v3_enc_ v2_n_ v1_xs_ ⇔
    monadic_enc64_enc_sec_hash_64_ls_full_side (enc_state_64 (REPLICATE v2_n_ [])) v3_enc_ v2_n_ v1_xs_ -/
def enc_secs_64_aux_side (v3_enc_ : asm → List (word (Fin 8))) (v2_n_ : Nat) (v1_xs_ : List sec) : Prop :=
  monadic_enc64_enc_sec_hash_64_ls_full_side { hash_tab_64 := REPLICATE v2_n_ [] } v3_enc_ v2_n_ v1_xs_

end from_labProg
