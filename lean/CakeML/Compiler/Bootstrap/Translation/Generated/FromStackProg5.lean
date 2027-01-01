import CakeML.Compiler.Bootstrap.Translation.Generated.FromStackProg4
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

/- HOL4: stack_names_comp_v =
  Recclosure (merge_env from_stackProg_env_77 (merge_env from_labProg_env_280 init_env))
    [(«stack_names_comp»,«v81»,
      Fun «v82»
        (Mat (Var (Short «v82»))
           [(Pcon (SOME (Short «Skip_1»)) [],Con (SOME (Short «Skip_1»)) []);
            (Pcon (SOME (Short «Inst_1»)) [Pvar «v1»],
             Con (SOME (Short «Inst_1»))
               [App Opapp [App Opapp [Var (Short «stack_names_inst_find_name»); Var (Short «v81»)]; Var (Short «v1»)]]);
            (Pcon (SOME (Short «Get»)) [Pvar «v3»; Pvar «v2»],
             Con (SOME (Short «Get»)) [Var (Short «v3»); Var (Short «v2»)]);
            (Pcon (SOME (Short «Set»)) [Pvar «v5»; Pvar «v4»],
             Con (SOME (Short «Set»)) [Var (Short «v5»); Var (Short «v4»)]);
            (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»],
             Con (SOME (Short «Opcurrheap»)) [Var (Short «v8»); Var (Short «v7»); Var (Short «v6»)]);
            (Pcon (SOME (Short «Call_1»)) [Pvar «v23»; Pvar «v22»; Pvar «v21»],
             Con (SOME (Short «Call_1»))
               [Mat (Var (Short «v23»))
                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «Some»)) [Pvar «v15»],
                    Mat (Var (Short «v15»))
                      [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                        Mat (Var (Short «v13»))
                          [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                            Mat (Var (Short «v11»))
                              [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                                Con (SOME (Short «Some»))
                                  [Con NONE
                                     [App Opapp
                                        [App Opapp [Var (Short «stack_names_comp»); Var (Short «v81»)];
                                         Var (Short «v14»)];
                                      Con NONE
                                        [App Opapp
                                           [App Opapp [Var (Short «misc_tlookup»); Var (Short «v81»)];
                                            Var (Short «v12»)]; Con NONE [Var (Short «v10»); Var (Short «v9»)]]]])])])])];
                App Opapp [App Opapp [Var (Short «stack_names_dest_find_name»); Var (Short «v81»)]; Var (Short «v22»)];
                Mat (Var (Short «v21»))
                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «Some»)) [Pvar «v20»],
                    Mat (Var (Short «v20»))
                      [(Pcon NONE [Pvar «v19»; Pvar «v18»],
                        Mat (Var (Short «v18»))
                          [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                            Con (SOME (Short «Some»))
                              [Con NONE
                                 [App Opapp
                                    [App Opapp [Var (Short «stack_names_comp»); Var (Short «v81»)]; Var (Short «v19»)];
                                  Con NONE [Var (Short «v17»); Var (Short «v16»)]]])])])]]);
            (Pcon (SOME (Short «Seq»)) [Pvar «v25»; Pvar «v24»],
             Con (SOME (Short «Seq»))
               [App Opapp [App Opapp [Var (Short «stack_names_comp»); Var (Short «v81»)]; Var (Short «v25»)];
                App Opapp [App Opapp [Var (Short «stack_names_comp»); Var (Short «v81»)]; Var (Short «v24»)]]);
            (Pcon (SOME (Short «If»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»; Pvar «v26»],
             Con (SOME (Short «If»))
               [Var (Short «v30»);
                App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v81»)]; Var (Short «v29»)];
                App Opapp [App Opapp [Var (Short «stack_names_ri_find_name»); Var (Short «v81»)]; Var (Short «v28»)];
                App Opapp [App Opapp [Var (Short «stack_names_comp»); Var (Short «v81»)]; Var (Short «v27»)];
                App Opapp [App Opapp [Var (Short «stack_names_comp»); Var (Short «v81»)]; Var (Short «v26»)]]);
            (Pcon (SOME (Short «Loop»)) [Pvar «v31»],
             Con (SOME (Short «Loop»))
               [App Opapp [App Opapp [Var (Short «stack_names_comp»); Var (Short «v81»)]; Var (Short «v31»)]]);
            (Pcon (SOME (Short «Jumplower»)) [Pvar «v34»; Pvar «v33»; Pvar «v32»],
             Con (SOME (Short «Jumplower»))
               [App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v81»)]; Var (Short «v34»)];
                App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v81»)]; Var (Short «v33»)];
                Var (Short «v32»)]);
            (Pcon (SOME (Short «Alloc»)) [Pvar «v35»],Con (SOME (Short «Alloc»)) [Var (Short «v35»)]);
            (Pcon (SOME (Short «Storeconsts»)) [Pvar «v38»; Pvar «v37»; Pvar «v36»],
             Con (SOME (Short «Storeconsts»)) [Var (Short «v38»); Var (Short «v37»); Var (Short «v36»)]);
            (Pcon (SOME (Short «Raise»)) [Pvar «v39»],
             Con (SOME (Short «Raise»))
               [App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v81»)]; Var (Short «v39»)]]);
            (Pcon (SOME (Short «Return_1»)) [Pvar «v40»],
             Con (SOME (Short «Return_1»))
               [App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v81»)]; Var (Short «v40»)]]);
            (Pcon (SOME (Short «Break»)) [Pvar «v41»],Con (SOME (Short «Break»)) [Var (Short «v41»)]);
            (Pcon (SOME (Short «Continue»)) [Pvar «v42»],Con (SOME (Short «Continue»)) [Var (Short «v42»)]);
            (Pcon (SOME (Short «Ffi»)) [Pvar «v48»; Pvar «v47»; Pvar «v46»; Pvar «v45»; Pvar «v44»; Pvar «v43»],
             Con (SOME (Short «Ffi»))
               [Var (Short «v48»);
                App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v81»)]; Var (Short «v47»)];
                App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v81»)]; Var (Short «v46»)];
                App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v81»)]; Var (Short «v45»)];
                App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v81»)]; Var (Short «v44»)];
                App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v81»)]; Var (Short «v43»)]]);
            (Pcon (SOME (Short «Tick»)) [],Con (SOME (Short «Tick»)) []);
            (Pcon (SOME (Short «Locvalue»)) [Pvar «v51»; Pvar «v50»; Pvar «v49»],
             Con (SOME (Short «Locvalue»))
               [App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v81»)]; Var (Short «v51»)];
                Var (Short «v50»); Var (Short «v49»)]);
            (Pcon (SOME (Short «Install»)) [Pvar «v57»; Pvar «v56»; Pvar «v55»; Pvar «v54»; Pvar «v53»; Pvar «v52»],
             Con (SOME (Short «Install»))
               [App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v81»)]; Var (Short «v57»)];
                App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v81»)]; Var (Short «v56»)];
                App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v81»)]; Var (Short «v55»)];
                App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v81»)]; Var (Short «v54»)];
                App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v81»)]; Var (Short «v53»)];
                App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v81»)]; Var (Short «v52»)]]);
            (Pcon (SOME (Short «Shmemop»)) [Pvar «v62»; Pvar «v61»; Pvar «v60»],
             Mat (Var (Short «v60»))
               [(Pcon (SOME (Short «Addr»)) [Pvar «v59»; Pvar «v58»],
                 Con (SOME (Short «Shmemop»))
                   [Var (Short «v62»);
                    App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v81»)]; Var (Short «v61»)];
                    Con (SOME (Short «Addr»))
                      [App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v81»)]; Var (Short «v59»)];
                       Var (Short «v58»)]])]);
            (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v64»; Pvar «v63»],
             Con (SOME (Short «Databufferwrite»)) [Var (Short «v64»); Var (Short «v63»)]);
            (Pcon (SOME (Short «Rawcall»)) [Pvar «v65»],Con (SOME (Short «Rawcall»)) [Var (Short «v65»)]);
            (Pcon (SOME (Short «Stackalloc»)) [Pvar «v66»],Con (SOME (Short «Stackalloc»)) [Var (Short «v66»)]);
            (Pcon (SOME (Short «Stackfree»)) [Pvar «v67»],Con (SOME (Short «Stackfree»)) [Var (Short «v67»)]);
            (Pcon (SOME (Short «Stackstore»)) [Pvar «v69»; Pvar «v68»],
             Con (SOME (Short «Stackstore»)) [Var (Short «v69»); Var (Short «v68»)]);
            (Pcon (SOME (Short «Stackstoreany»)) [Pvar «v71»; Pvar «v70»],
             Con (SOME (Short «Stackstoreany»)) [Var (Short «v71»); Var (Short «v70»)]);
            (Pcon (SOME (Short «Stackload»)) [Pvar «v73»; Pvar «v72»],
             Con (SOME (Short «Stackload»)) [Var (Short «v73»); Var (Short «v72»)]);
            (Pcon (SOME (Short «Stackloadany»)) [Pvar «v75»; Pvar «v74»],
             Con (SOME (Short «Stackloadany»)) [Var (Short «v75»); Var (Short «v74»)]);
            (Pcon (SOME (Short «Stackgetsize»)) [Pvar «v76»],Con (SOME (Short «Stackgetsize»)) [Var (Short «v76»)]);
            (Pcon (SOME (Short «Stacksetsize»)) [Pvar «v77»],Con (SOME (Short «Stacksetsize»)) [Var (Short «v77»)]);
            (Pcon (SOME (Short «Bitmapload»)) [Pvar «v79»; Pvar «v78»],
             Con (SOME (Short «Bitmapload»)) [Var (Short «v79»); Var (Short «v78»)]);
            (Pcon (SOME (Short «Halt»)) [Pvar «v80»],
             Con (SOME (Short «Halt»))
               [App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v81»)]; Var (Short «v80»)]])]))]
    «stack_names_comp» -/
def stack_names_comp_v : v :=
  Recclosure (merge_env from_stackProg_env_77 (merge_env from_labProg_env_280 init_env))
    [(implode (lit "stack_names_comp"), implode (lit "v81"),
        Fun (implode (lit "v82"))
          (Mat (Ident («namespace».Short (implode (lit "v82"))))
            [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
                Con (some («namespace».Short (implode (lit "Skip_1")))) []),
              (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "Inst_1"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "stack_names_inst_find_name"))),
                            Ident («namespace».Short (implode (lit "v81")))],
                        Ident («namespace».Short (implode (lit "v1")))]]),
              (Pcon (some («namespace».Short (implode (lit "Get"))))
                  [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                Con (some («namespace».Short (implode (lit "Get"))))
                  [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2")))]),
              (Pcon (some («namespace».Short (implode (lit "Set"))))
                  [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                Con (some («namespace».Short (implode (lit "Set"))))
                  [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4")))]),
              (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                Con (some («namespace».Short (implode (lit "Opcurrheap"))))
                  [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                    Ident («namespace».Short (implode (lit "v6")))]),
              (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                  [Pvar (implode (lit "v23")), Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                Con (some («namespace».Short (implode (lit "Call_1"))))
                  [Mat (Ident («namespace».Short (implode (lit "v23"))))
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v15"))],
                          Mat (Ident («namespace».Short (implode (lit "v15"))))
                            [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                Mat (Ident («namespace».Short (implode (lit "v13"))))
                                  [(Pcon none [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                                      Mat (Ident («namespace».Short (implode (lit "v11"))))
                                        [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                            Con (some («namespace».Short (implode (lit "Some"))))
                                              [Con none
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "stack_names_comp"))),
                                                            Ident («namespace».Short (implode (lit "v81")))],
                                                        Ident («namespace».Short (implode (lit "v14")))],
                                                    Con none
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                                                Ident («namespace».Short (implode (lit "v81")))],
                                                            Ident («namespace».Short (implode (lit "v12")))],
                                                        Con none
                                                          [Ident («namespace».Short (implode (lit "v10"))),
                                                            Ident («namespace».Short (implode (lit "v9")))]]]])])])])],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "stack_names_dest_find_name"))),
                            Ident («namespace».Short (implode (lit "v81")))],
                        Ident («namespace».Short (implode (lit "v22")))],
                    Mat (Ident («namespace».Short (implode (lit "v21"))))
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v20"))],
                          Mat (Ident («namespace».Short (implode (lit "v20"))))
                            [(Pcon none [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                                Mat (Ident («namespace».Short (implode (lit "v18"))))
                                  [(Pcon none [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                      Con (some («namespace».Short (implode (lit "Some"))))
                                        [Con none
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "stack_names_comp"))),
                                                      Ident («namespace».Short (implode (lit "v81")))],
                                                  Ident («namespace».Short (implode (lit "v19")))],
                                              Con none
                                                [Ident («namespace».Short (implode (lit "v17"))),
                                                  Ident («namespace».Short (implode (lit "v16")))]]])])])]]),
              (Pcon (some («namespace».Short (implode (lit "Seq"))))
                  [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                Con (some («namespace».Short (implode (lit "Seq"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "stack_names_comp"))),
                            Ident («namespace».Short (implode (lit "v81")))],
                        Ident («namespace».Short (implode (lit "v25")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "stack_names_comp"))),
                            Ident («namespace».Short (implode (lit "v81")))],
                        Ident («namespace».Short (implode (lit "v24")))]]),
              (Pcon (some («namespace».Short (implode (lit "If"))))
                  [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28")),
                    Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                Con (some («namespace».Short (implode (lit "If"))))
                  [Ident («namespace».Short (implode (lit "v30"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                            Ident («namespace».Short (implode (lit "v81")))],
                        Ident («namespace».Short (implode (lit "v29")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "stack_names_ri_find_name"))),
                            Ident («namespace».Short (implode (lit "v81")))],
                        Ident («namespace».Short (implode (lit "v28")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "stack_names_comp"))),
                            Ident («namespace».Short (implode (lit "v81")))],
                        Ident («namespace».Short (implode (lit "v27")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "stack_names_comp"))),
                            Ident («namespace».Short (implode (lit "v81")))],
                        Ident («namespace».Short (implode (lit "v26")))]]),
              (Pcon (some («namespace».Short (implode (lit "Loop")))) [Pvar (implode (lit "v31"))],
                Con (some («namespace».Short (implode (lit "Loop"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "stack_names_comp"))),
                            Ident («namespace».Short (implode (lit "v81")))],
                        Ident («namespace».Short (implode (lit "v31")))]]),
              (Pcon (some («namespace».Short (implode (lit "Jumplower"))))
                  [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                Con (some («namespace».Short (implode (lit "Jumplower"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                            Ident («namespace».Short (implode (lit "v81")))],
                        Ident («namespace».Short (implode (lit "v34")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                            Ident («namespace».Short (implode (lit "v81")))],
                        Ident («namespace».Short (implode (lit "v33")))],
                    Ident («namespace».Short (implode (lit "v32")))]),
              (Pcon (some («namespace».Short (implode (lit "Alloc")))) [Pvar (implode (lit "v35"))],
                Con (some («namespace».Short (implode (lit "Alloc"))))
                  [Ident («namespace».Short (implode (lit "v35")))]),
              (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                  [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                Con (some («namespace».Short (implode (lit "Storeconsts"))))
                  [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37"))),
                    Ident («namespace».Short (implode (lit "v36")))]),
              (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v39"))],
                Con (some («namespace».Short (implode (lit "Raise"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                            Ident («namespace».Short (implode (lit "v81")))],
                        Ident («namespace».Short (implode (lit "v39")))]]),
              (Pcon (some («namespace».Short (implode (lit "Return_1")))) [Pvar (implode (lit "v40"))],
                Con (some («namespace».Short (implode (lit "Return_1"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                            Ident («namespace».Short (implode (lit "v81")))],
                        Ident («namespace».Short (implode (lit "v40")))]]),
              (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v41"))],
                Con (some («namespace».Short (implode (lit "Break"))))
                  [Ident («namespace».Short (implode (lit "v41")))]),
              (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v42"))],
                Con (some («namespace».Short (implode (lit "Continue"))))
                  [Ident («namespace».Short (implode (lit "v42")))]),
              (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                  [Pvar (implode (lit "v48")), Pvar (implode (lit "v47")), Pvar (implode (lit "v46")),
                    Pvar (implode (lit "v45")), Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
                Con (some («namespace».Short (implode (lit "Ffi"))))
                  [Ident («namespace».Short (implode (lit "v48"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                            Ident («namespace».Short (implode (lit "v81")))],
                        Ident («namespace».Short (implode (lit "v47")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                            Ident («namespace».Short (implode (lit "v81")))],
                        Ident («namespace».Short (implode (lit "v46")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                            Ident («namespace».Short (implode (lit "v81")))],
                        Ident («namespace».Short (implode (lit "v45")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                            Ident («namespace».Short (implode (lit "v81")))],
                        Ident («namespace».Short (implode (lit "v44")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                            Ident («namespace».Short (implode (lit "v81")))],
                        Ident («namespace».Short (implode (lit "v43")))]]),
              (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
                Con (some («namespace».Short (implode (lit "Tick")))) []),
              (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                  [Pvar (implode (lit "v51")), Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                Con (some («namespace».Short (implode (lit "Locvalue"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                            Ident («namespace».Short (implode (lit "v81")))],
                        Ident («namespace».Short (implode (lit "v51")))],
                    Ident («namespace».Short (implode (lit "v50"))), Ident («namespace».Short (implode (lit "v49")))]),
              (Pcon (some («namespace».Short (implode (lit "Install"))))
                  [Pvar (implode (lit "v57")), Pvar (implode (lit "v56")), Pvar (implode (lit "v55")),
                    Pvar (implode (lit "v54")), Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
                Con (some («namespace».Short (implode (lit "Install"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                            Ident («namespace».Short (implode (lit "v81")))],
                        Ident («namespace».Short (implode (lit "v57")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                            Ident («namespace».Short (implode (lit "v81")))],
                        Ident («namespace».Short (implode (lit "v56")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                            Ident («namespace».Short (implode (lit "v81")))],
                        Ident («namespace».Short (implode (lit "v55")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                            Ident («namespace».Short (implode (lit "v81")))],
                        Ident («namespace».Short (implode (lit "v54")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                            Ident («namespace».Short (implode (lit "v81")))],
                        Ident («namespace».Short (implode (lit "v53")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                            Ident («namespace».Short (implode (lit "v81")))],
                        Ident («namespace».Short (implode (lit "v52")))]]),
              (Pcon (some («namespace».Short (implode (lit "Shmemop"))))
                  [Pvar (implode (lit "v62")), Pvar (implode (lit "v61")), Pvar (implode (lit "v60"))],
                Mat (Ident («namespace».Short (implode (lit "v60"))))
                  [(Pcon (some («namespace».Short (implode (lit "Addr"))))
                        [Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                      Con (some («namespace».Short (implode (lit "Shmemop"))))
                        [Ident («namespace».Short (implode (lit "v62"))),
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v81")))],
                              Ident («namespace».Short (implode (lit "v61")))],
                          Con (some («namespace».Short (implode (lit "Addr"))))
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                      Ident («namespace».Short (implode (lit "v81")))],
                                  Ident («namespace».Short (implode (lit "v59")))],
                              Ident («namespace».Short (implode (lit "v58")))]])]),
              (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                  [Pvar (implode (lit "v64")), Pvar (implode (lit "v63"))],
                Con (some («namespace».Short (implode (lit "Databufferwrite"))))
                  [Ident («namespace».Short (implode (lit "v64"))), Ident («namespace».Short (implode (lit "v63")))]),
              (Pcon (some («namespace».Short (implode (lit "Rawcall")))) [Pvar (implode (lit "v65"))],
                Con (some («namespace».Short (implode (lit "Rawcall"))))
                  [Ident («namespace».Short (implode (lit "v65")))]),
              (Pcon (some («namespace».Short (implode (lit "Stackalloc")))) [Pvar (implode (lit "v66"))],
                Con (some («namespace».Short (implode (lit "Stackalloc"))))
                  [Ident («namespace».Short (implode (lit "v66")))]),
              (Pcon (some («namespace».Short (implode (lit "Stackfree")))) [Pvar (implode (lit "v67"))],
                Con (some («namespace».Short (implode (lit "Stackfree"))))
                  [Ident («namespace».Short (implode (lit "v67")))]),
              (Pcon (some («namespace».Short (implode (lit "Stackstore"))))
                  [Pvar (implode (lit "v69")), Pvar (implode (lit "v68"))],
                Con (some («namespace».Short (implode (lit "Stackstore"))))
                  [Ident («namespace».Short (implode (lit "v69"))), Ident («namespace».Short (implode (lit "v68")))]),
              (Pcon (some («namespace».Short (implode (lit "Stackstoreany"))))
                  [Pvar (implode (lit "v71")), Pvar (implode (lit "v70"))],
                Con (some («namespace».Short (implode (lit "Stackstoreany"))))
                  [Ident («namespace».Short (implode (lit "v71"))), Ident («namespace».Short (implode (lit "v70")))]),
              (Pcon (some («namespace».Short (implode (lit "Stackload"))))
                  [Pvar (implode (lit "v73")), Pvar (implode (lit "v72"))],
                Con (some («namespace».Short (implode (lit "Stackload"))))
                  [Ident («namespace».Short (implode (lit "v73"))), Ident («namespace».Short (implode (lit "v72")))]),
              (Pcon (some («namespace».Short (implode (lit "Stackloadany"))))
                  [Pvar (implode (lit "v75")), Pvar (implode (lit "v74"))],
                Con (some («namespace».Short (implode (lit "Stackloadany"))))
                  [Ident («namespace».Short (implode (lit "v75"))), Ident («namespace».Short (implode (lit "v74")))]),
              (Pcon (some («namespace».Short (implode (lit "Stackgetsize")))) [Pvar (implode (lit "v76"))],
                Con (some («namespace».Short (implode (lit "Stackgetsize"))))
                  [Ident («namespace».Short (implode (lit "v76")))]),
              (Pcon (some («namespace».Short (implode (lit "Stacksetsize")))) [Pvar (implode (lit "v77"))],
                Con (some («namespace».Short (implode (lit "Stacksetsize"))))
                  [Ident («namespace».Short (implode (lit "v77")))]),
              (Pcon (some («namespace».Short (implode (lit "Bitmapload"))))
                  [Pvar (implode (lit "v79")), Pvar (implode (lit "v78"))],
                Con (some («namespace».Short (implode (lit "Bitmapload"))))
                  [Ident («namespace».Short (implode (lit "v79"))), Ident («namespace».Short (implode (lit "v78")))]),
              (Pcon (some («namespace».Short (implode (lit "Halt")))) [Pvar (implode (lit "v80"))],
                Con (some («namespace».Short (implode (lit "Halt"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                            Ident («namespace».Short (implode (lit "v81")))],
                        Ident («namespace».Short (implode (lit "v80")))]])]))]
    (implode (lit "stack_names_comp"))

/- HOL4: from_stackProg_env_78 = write «stack_names_comp» stack_names_comp_v from_stackProg_env_77 -/
def from_stackProg_env_78 : sem_env v :=
  write (implode (lit "stack_names_comp")) stack_names_comp_v from_stackProg_env_77

/- HOL4: stack_names_prog_comp_v =
  Closure (merge_env from_stackProg_env_78 (merge_env from_labProg_env_280 init_env)) «v5»
    (Fun «v6»
       (Mat (Var (Short «v6»))
          [(Pcon NONE [Pvar «v4»; Pvar «v3»],
            Mat (Var (Short «v3»))
              [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                Con NONE
                  [Var (Short «v4»);
                   Con NONE
                     [App Opapp [App Opapp [Var (Short «stack_names_comp»); Var (Short «v5»)]; Var (Short «v2»)];
                      Var (Short «v1»)]])])])) -/
def stack_names_prog_comp_v : v :=
  Closure (merge_env from_stackProg_env_78 (merge_env from_labProg_env_280 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v6"))
      (Mat (Ident («namespace».Short (implode (lit "v6"))))
        [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
            Mat (Ident («namespace».Short (implode (lit "v3"))))
              [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v4"))),
                      Con none
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "stack_names_comp"))),
                                  Ident («namespace».Short (implode (lit "v5")))],
                              Ident («namespace».Short (implode (lit "v2")))],
                          Ident («namespace».Short (implode (lit "v1")))]])])]))

/- HOL4: from_stackProg_env_79 = write «stack_names_prog_comp» stack_names_prog_comp_v from_stackProg_env_78 -/
def from_stackProg_env_79 : sem_env v :=
  write (implode (lit "stack_names_prog_comp")) stack_names_prog_comp_v from_stackProg_env_78

/- HOL4: stack_names_compile_v =
  Closure (merge_env from_stackProg_env_79 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp
             [Var (Long «List» (Short «map»)); App Opapp [Var (Short «stack_names_prog_comp»); Var (Short «v1»)]];
           Var (Short «v2»)])) -/
def stack_names_compile_v : v :=
  Closure (merge_env from_stackProg_env_79 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (App Opapp
        [App Opapp
            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
              App Opapp
                [Ident («namespace».Short (implode (lit "stack_names_prog_comp"))),
                  Ident («namespace».Short (implode (lit "v1")))]],
          Ident («namespace».Short (implode (lit "v2")))]))

/- HOL4: from_stackProg_env_80 = write «stack_names_compile» stack_names_compile_v from_stackProg_env_79 -/
def from_stackProg_env_80 : sem_env v :=
  write (implode (lit "stack_names_compile")) stack_names_compile_v from_stackProg_env_79

/- HOL4: stack_to_lab_compile_jump_v =
  Closure (merge_env from_stackProg_env_80 (merge_env from_labProg_env_280 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Inl»)) [Pvar «v1»],
         Con (SOME (Long «from_labProg» (Short «Labasm»)))
           [Con (SOME (Long «from_labProg» (Short «Jump_2»)))
              [Con (SOME (Long «from_labProg» (Short «Lab»))) [Var (Short «v1»); Lit (IntLit 0)]]; Lit (IntLit 0);
            Con (SOME (Short «[]»)) []; Lit (IntLit 0)]);
        (Pcon (SOME (Short «Inr»)) [Pvar «v2»],
         Con (SOME (Long «from_labProg» (Short «Asm»)))
           [Con (SOME (Long «from_labProg» (Short «Asmi»))) [Con (SOME (Short «Jumpreg»)) [Var (Short «v2»)]];
            Con (SOME (Short «[]»)) []; Lit (IntLit 0)])]) -/
def stack_to_lab_compile_jump_v : v :=
  Closure (merge_env from_stackProg_env_80 (merge_env from_labProg_env_280 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Labasm")))))
            [Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Jump_2")))))
                [Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Lab")))))
                    [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))]],
              Lit (IntLit (int_of_num 0)), Con (some («namespace».Short (implode (lit "[]")))) [],
              Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v2"))],
          Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Asm")))))
            [Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Asmi")))))
                [Con (some («namespace».Short (implode (lit "Jumpreg"))))
                    [Ident («namespace».Short (implode (lit "v2")))]],
              Con (some («namespace».Short (implode (lit "[]")))) [], Lit (IntLit (int_of_num 0))])])

/- HOL4: from_stackProg_env_81 = write «stack_to_lab_compile_jump» stack_to_lab_compile_jump_v from_stackProg_env_80 -/
def from_stackProg_env_81 : sem_env v :=
  write (implode (lit "stack_to_lab_compile_jump")) stack_to_lab_compile_jump_v from_stackProg_env_80

/- HOL4: stack_to_lab_negate_v =
  Closure (merge_env from_stackProg_env_81 (merge_env from_labProg_env_280 init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Equal_1»)) [],Con (SOME (Short «Notequal»)) []);
        (Pcon (SOME (Short «Lower»)) [],Con (SOME (Short «Notlower»)) []);
        (Pcon (SOME (Short «Less_1»)) [],Con (SOME (Short «Notless»)) []);
        (Pcon (SOME (Short «Test»)) [],Con (SOME (Short «Nottest»)) []);
        (Pcon (SOME (Short «Notequal»)) [],Con (SOME (Short «Equal_1»)) []);
        (Pcon (SOME (Short «Notlower»)) [],Con (SOME (Short «Lower»)) []);
        (Pcon (SOME (Short «Notless»)) [],Con (SOME (Short «Less_1»)) []);
        (Pcon (SOME (Short «Nottest»)) [],Con (SOME (Short «Test»)) [])]) -/
def stack_to_lab_negate_v : v :=
  Closure (merge_env from_stackProg_env_81 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Short (implode (lit "Equal_1")))) [],
          Con (some («namespace».Short (implode (lit "Notequal")))) []),
        (Pcon (some («namespace».Short (implode (lit "Lower")))) [],
          Con (some («namespace».Short (implode (lit "Notlower")))) []),
        (Pcon (some («namespace».Short (implode (lit "Less_1")))) [],
          Con (some («namespace».Short (implode (lit "Notless")))) []),
        (Pcon (some («namespace».Short (implode (lit "Test")))) [],
          Con (some («namespace».Short (implode (lit "Nottest")))) []),
        (Pcon (some («namespace».Short (implode (lit "Notequal")))) [],
          Con (some («namespace».Short (implode (lit "Equal_1")))) []),
        (Pcon (some («namespace».Short (implode (lit "Notlower")))) [],
          Con (some («namespace».Short (implode (lit "Lower")))) []),
        (Pcon (some («namespace».Short (implode (lit "Notless")))) [],
          Con (some («namespace».Short (implode (lit "Less_1")))) []),
        (Pcon (some («namespace».Short (implode (lit "Nottest")))) [],
          Con (some («namespace».Short (implode (lit "Test")))) [])])

/- HOL4: from_stackProg_env_82 = write «stack_to_lab_negate» stack_to_lab_negate_v from_stackProg_env_81 -/
def from_stackProg_env_82 : sem_env v :=
  write (implode (lit "stack_to_lab_negate")) stack_to_lab_negate_v from_stackProg_env_81

/- HOL4: list_oel_v =
  Recclosure (merge_env from_stackProg_env_82 (merge_env from_labProg_env_280 init_env))
    [(«list_oel»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)])
               (Con (SOME (Short «Some»)) [Var (Short «v2»)])
               (App Opapp
                  [App Opapp
                     [Var (Short «list_oel»);
                      Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                        (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                           (Var (Short «k»)))]; Var (Short «v1»)]))]))] «list_oel» -/
def list_oel_v : v :=
  Recclosure (merge_env from_stackProg_env_82 (merge_env from_labProg_env_280 init_env))
    [(implode (lit "list_oel"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                ast.If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))])
                  (Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v2")))])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "list_oel"))),
                          Let (some (implode (lit "k")))
                            (App (Arith ast.Sub IntT)
                              [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])
                            (ast.If
                              (App (Test (Compare Lt) IntT)
                                [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                              (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                      Ident («namespace».Short (implode (lit "v1")))]))]))]
    (implode (lit "list_oel"))

/- HOL4: from_stackProg_env_83 = write «list_oel» list_oel_v from_stackProg_env_82 -/
def from_stackProg_env_83 : sem_env v := write (implode (lit "list_oel")) list_oel_v from_stackProg_env_82

/- HOL4: stack_to_lab_find_lab_v =
  Closure (merge_env from_stackProg_env_83 (merge_env from_labProg_env_280 init_env)) «v3»
    (Fun «v2»
       (Mat (App Opapp [App Opapp [Var (Short «list_oel»); Var (Short «v3»)]; Var (Short «v2»)])
          [(Pcon (SOME (Short «None»)) [],Lit (IntLit 0)); (Pcon (SOME (Short «Some»)) [Pvar «v1»],Var (Short «v1»))])) -/
def stack_to_lab_find_lab_v : v :=
  Closure (merge_env from_stackProg_env_83 (merge_env from_labProg_env_280 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (Mat
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "list_oel"))), Ident («namespace».Short (implode (lit "v3")))],
            Ident («namespace».Short (implode (lit "v2")))])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [], Lit (IntLit (int_of_num 0))),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
            Ident («namespace».Short (implode (lit "v1"))))]))

/- HOL4: from_stackProg_env_84 = write «stack_to_lab_find_lab» stack_to_lab_find_lab_v from_stackProg_env_83 -/
def from_stackProg_env_84 : sem_env v :=
  write (implode (lit "stack_to_lab_find_lab")) stack_to_lab_find_lab_v from_stackProg_env_83

/- HOL4: stack_to_lab_flatten_v =
  Recclosure (merge_env from_stackProg_env_84 (merge_env from_labProg_env_280 init_env))
    [(«stack_to_lab_flatten»,«v122»,
      Fun «v121»
        (Fun «v120»
           (Fun «v119»
              (Fun «v118»
                 (Fun «v117»
                    (Mat (Var (Short «v121»))
                       [(Pcon (SOME (Short «Skip_1»)) [],
                         Con NONE
                           [Con (SOME (Short «List»)) [Con (SOME (Short «[]»)) []];
                            Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v119»)]]);
                        (Pcon (SOME (Short «Inst_1»)) [Pvar «v1»],
                         Con NONE
                           [Con (SOME (Short «List»))
                              [Con (SOME (Short «::»))
                                 [Con (SOME (Long «from_labProg» (Short «Asm»)))
                                    [Con (SOME (Long «from_labProg» (Short «Asmi»)))
                                       [Con (SOME (Short «Inst»)) [Var (Short «v1»)]]; Con (SOME (Short «[]»)) [];
                                     Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]];
                            Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v119»)]]);
                        (Pcon (SOME (Short «Get»)) [Pvar «v3»; Pvar «v2»],
                         Con NONE
                           [Con (SOME (Short «List»)) [Con (SOME (Short «[]»)) []];
                            Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v119»)]]);
                        (Pcon (SOME (Short «Set»)) [Pvar «v5»; Pvar «v4»],
                         Con NONE
                           [Con (SOME (Short «List»)) [Con (SOME (Short «[]»)) []];
                            Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v119»)]]);
                        (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»],
                         Con NONE
                           [Con (SOME (Short «List»)) [Con (SOME (Short «[]»)) []];
                            Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v119»)]]);
                        (Pcon (SOME (Short «Call_1»)) [Pvar «v34»; Pvar «v33»; Pvar «v32»],
                         Mat (Var (Short «v34»))
                           [(Pcon (SOME (Short «None»)) [],
                             Con NONE
                               [Con (SOME (Short «List»))
                                  [Con (SOME (Short «::»))
                                     [App Opapp [Var (Short «stack_to_lab_compile_jump»); Var (Short «v33»)];
                                      Con (SOME (Short «[]»)) []]];
                                Con NONE
                                  [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v119»)]]);
                            (Pcon (SOME (Short «Some»)) [Pvar «v31»],
                             Mat (Var (Short «v31»))
                               [(Pcon NONE [Pvar «v30»; Pvar «v29»],
                                 Mat (Var (Short «v29»))
                                   [(Pcon NONE [Pvar «v28»; Pvar «v27»],
                                     Mat (Var (Short «v27»))
                                       [(Pcon NONE [Pvar «v26»; Pvar «v25»],
                                         Let (SOME «v24»)
                                           (App Opapp
                                              [App Opapp
                                                 [App Opapp
                                                    [App Opapp
                                                       [App Opapp
                                                          [App Opapp
                                                             [Var (Short «stack_to_lab_flatten»);
                                                              App (Test (Compare Lt) IntT)
                                                                [Lit (IntLit 0); Lit (IntLit 0)]]; Var (Short «v30»)];
                                                        Var (Short «v120»)]; Var (Short «v119»)]; Var (Short «v118»)];
                                               Var (Short «v117»)])
                                           (Mat (Var (Short «v24»))
                                              [(Pcon NONE [Pvar «v23»; Pvar «v22»],
                                                Mat (Var (Short «v22»))
                                                  [(Pcon NONE [Pvar «v21»; Pvar «v20»],
                                                    Let (SOME «v19»)
                                                      (Con (SOME (Short «Append»))
                                                         [Con (SOME (Short «List»))
                                                            [Con (SOME (Short «::»))
                                                               [Con (SOME (Long «from_labProg» (Short «Labasm»)))
                                                                  [Con (SOME (Long «from_labProg» (Short «Locvalue»)))
                                                                     [Var (Short «v28»);
                                                                      Con (SOME (Long «from_labProg» (Short «Lab»)))
                                                                        [Var (Short «v26»); Var (Short «v25»)]];
                                                                   Lit (IntLit 0); Con (SOME (Short «[]»)) [];
                                                                   Lit (IntLit 0)];
                                                                Con (SOME (Short «::»))
                                                                  [App Opapp
                                                                     [Var (Short «stack_to_lab_compile_jump»);
                                                                      Var (Short «v33»)];
                                                                   Con (SOME (Short «::»))
                                                                     [Con (SOME (Long «from_labProg» (Short «Label»)))
                                                                        [Var (Short «v26»); Var (Short «v25»);
                                                                         Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]]]];
                                                          Var (Short «v23»)])
                                                      (Mat (Var (Short «v32»))
                                                         [(Pcon (SOME (Short «None»)) [],
                                                           Con NONE
                                                             [Var (Short «v19»);
                                                              Con NONE [Var (Short «v21»); Var (Short «v20»)]]);
                                                          (Pcon (SOME (Short «Some»)) [Pvar «v18»],
                                                           Mat (Var (Short «v18»))
                                                             [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                                                               Mat (Var (Short «v16»))
                                                                 [(Pcon NONE [Pvar «v15»; Pvar «v14»],
                                                                   Let (SOME «v13»)
                                                                     (App Opapp
                                                                        [App Opapp
                                                                           [App Opapp
                                                                              [App Opapp
                                                                                 [App Opapp
                                                                                    [App Opapp
                                                                                       [Var
                                                                                          (Short «stack_to_lab_flatten»);
                                                                                        App (Test (Compare Lt) IntT)
                                                                                          [Lit (IntLit 0);
                                                                                           Lit (IntLit 0)]];
                                                                                     Var (Short «v17»)];
                                                                                  Var (Short «v120»)];
                                                                               Var (Short «v20»)]; Var (Short «v118»)];
                                                                         Var (Short «v117»)])
                                                                     (Mat (Var (Short «v13»))
                                                                        [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                                                                          Mat (Var (Short «v11»))
                                                                            [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                                                                              Con NONE
                                                                                [Con (SOME (Short «Append»))
                                                                                   [Var (Short «v19»);
                                                                                    Con (SOME (Short «Append»))
                                                                                      [Con (SOME (Short «Append»))
                                                                                         [Con (SOME (Short «List»))
                                                                                            [Con (SOME (Short «::»))
                                                                                               [Con
                                                                                                  (SOME
                                                                                                     (Long
                                                                                                        «from_labProg»
                                                                                                        (Short «Labasm»)))
                                                                                                  [Con
                                                                                                     (SOME
                                                                                                        (Long
                                                                                                           «from_labProg»
                                                                                                           (Short
                                                                                                              «Jump_2»)))
                                                                                                     [Con
                                                                                                        (SOME
                                                                                                           (Long
                                                                                                              «from_labProg»
                                                                                                              (Short
                                                                                                                 «Lab»)))
                                                                                                        [Var
                                                                                                           (Short «v120»);
                                                                                                         Var
                                                                                                           (Short «v9»)]];
                                                                                                   Lit (IntLit 0);
                                                                                                   Con
                                                                                                     (SOME (Short «[]»))
                                                                                                     []; Lit (IntLit 0)];
                                                                                                Con (SOME (Short «::»))
                                                                                                  [Con
                                                                                                     (SOME
                                                                                                        (Long
                                                                                                           «from_labProg»
                                                                                                           (Short
                                                                                                              «Label»)))
                                                                                                     [Var (Short «v15»);
                                                                                                      Var (Short «v14»);
                                                                                                      Lit (IntLit 0)];
                                                                                                   Con
                                                                                                     (SOME (Short «[]»))
                                                                                                     []]]];
                                                                                          Var (Short «v12»)];
                                                                                       Con (SOME (Short «List»))
                                                                                         [Con (SOME (Short «::»))
                                                                                            [Con
                                                                                               (SOME
                                                                                                  (Long «from_labProg»
                                                                                                     (Short «Label»)))
                                                                                               [Var (Short «v120»);
                                                                                                Var (Short «v9»);
                                                                                                Lit (IntLit 0)];
                                                                                             Con (SOME (Short «[]»)) []]]]];
                                                                                 Con NONE
                                                                                   [Log Andalso (Var (Short «v21»))
                                                                                      (Var (Short «v10»));
                                                                                    App (Arith Add IntT)
                                                                                      [Var (Short «v9»); Lit (IntLit 1)]]])])]))])])]))])]))])])])]);
                        (Pcon (SOME (Short «Seq»)) [Pvar «v46»; Pvar «v45»],
                         Let (SOME «v44»)
                           (App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [Var (Short «stack_to_lab_flatten»);
                                              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                                           Var (Short «v46»)]; Var (Short «v120»)]; Var (Short «v119»)];
                                  Var (Short «v118»)]; Var (Short «v117»)])
                           (Mat (Var (Short «v44»))
                              [(Pcon NONE [Pvar «v43»; Pvar «v42»],
                                Mat (Var (Short «v42»))
                                  [(Pcon NONE [Pvar «v41»; Pvar «v40»],
                                    Let (SOME «v39»)
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp
                                                     [App Opapp
                                                        [Var (Short «stack_to_lab_flatten»);
                                                         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                                                      Var (Short «v45»)]; Var (Short «v120»)]; Var (Short «v40»)];
                                             Var (Short «v118»)]; Var (Short «v117»)])
                                      (Mat (Var (Short «v39»))
                                         [(Pcon NONE [Pvar «v38»; Pvar «v37»],
                                           Mat (Var (Short «v37»))
                                             [(Pcon NONE [Pvar «v36»; Pvar «v35»],
                                               If (Var (Short «v122»))
                                                 (Con NONE
                                                    [Con (SOME (Short «Append»))
                                                       [Con (SOME (Short «Append»))
                                                          [Var (Short «v43»);
                                                           Con (SOME (Short «List»))
                                                             [Con (SOME (Short «::»))
                                                                [Con (SOME (Long «from_labProg» (Short «Label»)))
                                                                   [Var (Short «v120»); Lit (IntLit 1); Lit (IntLit 0)];
                                                                 Con (SOME (Short «[]»)) []]]]; Var (Short «v38»)];
                                                     Con NONE
                                                       [Log Orelse (Var (Short «v41»)) (Var (Short «v36»));
                                                        Var (Short «v35»)]])
                                                 (Con NONE
                                                    [Con (SOME (Short «Append»)) [Var (Short «v43»); Var (Short «v38»)];
                                                     Con NONE
                                                       [Log Orelse (Var (Short «v41»)) (Var (Short «v36»));
                                                        Var (Short «v35»)]]))])]))])]));
                        (Pcon (SOME (Short «If»)) [Pvar «v61»; Pvar «v60»; Pvar «v59»; Pvar «v58»; Pvar «v57»],
                         Let (SOME «v56»)
                           (App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [Var (Short «stack_to_lab_flatten»);
                                              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                                           Var (Short «v58»)]; Var (Short «v120»)]; Var (Short «v119»)];
                                  Var (Short «v118»)]; Var (Short «v117»)])
                           (Mat (Var (Short «v56»))
                              [(Pcon NONE [Pvar «v55»; Pvar «v54»],
                                Mat (Var (Short «v54»))
                                  [(Pcon NONE [Pvar «v53»; Pvar «v52»],
                                    Let (SOME «v51»)
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp
                                                     [App Opapp
                                                        [Var (Short «stack_to_lab_flatten»);
                                                         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                                                      Var (Short «v57»)]; Var (Short «v120»)]; Var (Short «v52»)];
                                             Var (Short «v118»)]; Var (Short «v117»)])
                                      (Mat (Var (Short «v51»))
                                         [(Pcon NONE [Pvar «v50»; Pvar «v49»],
                                           Mat (Var (Short «v49»))
                                             [(Pcon NONE [Pvar «v48»; Pvar «v47»],
                                               If
                                                 (Log Andalso
                                                    (App Equality [Var (Short «v58»); Con (SOME (Short «Skip_1»)) []])
                                                    (App Equality [Var (Short «v57»); Con (SOME (Short «Skip_1»)) []]))
                                                 (Con NONE
                                                    [Con (SOME (Short «List»)) [Con (SOME (Short «[]»)) []];
                                                     Con NONE
                                                       [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                                        Var (Short «v47»)]])
                                                 (If (App Equality [Var (Short «v58»); Con (SOME (Short «Skip_1»)) []])
                                                    (Con NONE
                                                       [Con (SOME (Short «Append»))
                                                          [Con (SOME (Short «Append»))
                                                             [Con (SOME (Short «List»))
                                                                [Con (SOME (Short «::»))
                                                                   [Con (SOME (Long «from_labProg» (Short «Labasm»)))
                                                                      [Con
                                                                         (SOME (Long «from_labProg» (Short «Jumpcmp_1»)))
                                                                         [Var (Short «v61»); Var (Short «v60»);
                                                                          Var (Short «v59»);
                                                                          Con (SOME (Long «from_labProg» (Short «Lab»)))
                                                                            [Var (Short «v120»); Var (Short «v47»)]];
                                                                       Lit (IntLit 0); Con (SOME (Short «[]»)) [];
                                                                       Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]];
                                                              Var (Short «v50»)];
                                                           Con (SOME (Short «List»))
                                                             [Con (SOME (Short «::»))
                                                                [Con (SOME (Long «from_labProg» (Short «Label»)))
                                                                   [Var (Short «v120»); Var (Short «v47»);
                                                                    Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]]];
                                                        Con NONE
                                                          [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                                           App (Arith Add IntT) [Var (Short «v47»); Lit (IntLit 1)]]])
                                                    (If
                                                       (App Equality [Var (Short «v57»); Con (SOME (Short «Skip_1»)) []])
                                                       (Con NONE
                                                          [Con (SOME (Short «Append»))
                                                             [Con (SOME (Short «Append»))
                                                                [Con (SOME (Short «List»))
                                                                   [Con (SOME (Short «::»))
                                                                      [Con (SOME (Long «from_labProg» (Short «Labasm»)))
                                                                         [Con
                                                                            (SOME
                                                                               (Long «from_labProg» (Short «Jumpcmp_1»)))
                                                                            [App Opapp
                                                                               [Var (Short «stack_to_lab_negate»);
                                                                                Var (Short «v61»)]; Var (Short «v60»);
                                                                             Var (Short «v59»);
                                                                             Con
                                                                               (SOME (Long «from_labProg» (Short «Lab»)))
                                                                               [Var (Short «v120»); Var (Short «v47»)]];
                                                                          Lit (IntLit 0); Con (SOME (Short «[]»)) [];
                                                                          Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]];
                                                                 Var (Short «v55»)];
                                                              Con (SOME (Short «List»))
                                                                [Con (SOME (Short «::»))
                                                                   [Con (SOME (Long «from_labProg» (Short «Label»)))
                                                                      [Var (Short «v120»); Var (Short «v47»);
                                                                       Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]]];
                                                           Con NONE
                                                             [App (Test (Compare Lt) IntT)
                                                                [Lit (IntLit 0); Lit (IntLit 0)];
                                                              App (Arith Add IntT) [Var (Short «v47»); Lit (IntLit 1)]]])
                                                       (If (Var (Short «v53»))
                                                          (Con NONE
                                                             [Con (SOME (Short «Append»))
                                                                [Con (SOME (Short «Append»))
                                                                   [Con (SOME (Short «Append»))
                                                                      [Con (SOME (Short «List»))
                                                                         [Con (SOME (Short «::»))
                                                                            [Con
                                                                               (SOME
                                                                                  (Long «from_labProg» (Short «Labasm»)))
                                                                               [Con
                                                                                  (SOME
                                                                                     (Long «from_labProg»
                                                                                        (Short «Jumpcmp_1»)))
                                                                                  [App Opapp
                                                                                     [Var (Short «stack_to_lab_negate»);
                                                                                      Var (Short «v61»)];
                                                                                   Var (Short «v60»); Var (Short «v59»);
                                                                                   Con
                                                                                     (SOME
                                                                                        (Long «from_labProg»
                                                                                           (Short «Lab»)))
                                                                                     [Var (Short «v120»);
                                                                                      Var (Short «v47»)]];
                                                                                Lit (IntLit 0);
                                                                                Con (SOME (Short «[]»)) [];
                                                                                Lit (IntLit 0)];
                                                                             Con (SOME (Short «[]»)) []]];
                                                                       Var (Short «v55»)];
                                                                    Con (SOME (Short «List»))
                                                                      [Con (SOME (Short «::»))
                                                                         [Con
                                                                            (SOME (Long «from_labProg» (Short «Label»)))
                                                                            [Var (Short «v120»); Var (Short «v47»);
                                                                             Lit (IntLit 0)];
                                                                          Con (SOME (Short «[]»)) []]]];
                                                                 Var (Short «v50»)];
                                                              Con NONE
                                                                [Var (Short «v48»);
                                                                 App (Arith Add IntT)
                                                                   [Var (Short «v47»); Lit (IntLit 1)]]])
                                                          (If (Var (Short «v48»))
                                                             (Con NONE
                                                                [Con (SOME (Short «Append»))
                                                                   [Con (SOME (Short «Append»))
                                                                      [Con (SOME (Short «Append»))
                                                                         [Con (SOME (Short «List»))
                                                                            [Con (SOME (Short «::»))
                                                                               [Con
                                                                                  (SOME
                                                                                     (Long «from_labProg»
                                                                                        (Short «Labasm»)))
                                                                                  [Con
                                                                                     (SOME
                                                                                        (Long «from_labProg»
                                                                                           (Short «Jumpcmp_1»)))
                                                                                     [Var (Short «v61»);
                                                                                      Var (Short «v60»);
                                                                                      Var (Short «v59»);
                                                                                      Con
                                                                                        (SOME
                                                                                           (Long «from_labProg»
                                                                                              (Short «Lab»)))
                                                                                        [Var (Short «v120»);
                                                                                         Var (Short «v47»)]];
                                                                                   Lit (IntLit 0);
                                                                                   Con (SOME (Short «[]»)) [];
                                                                                   Lit (IntLit 0)];
                                                                                Con (SOME (Short «[]»)) []]];
                                                                          Var (Short «v50»)];
                                                                       Con (SOME (Short «List»))
                                                                         [Con (SOME (Short «::»))
                                                                            [Con
                                                                               (SOME
                                                                                  (Long «from_labProg» (Short «Label»)))
                                                                               [Var (Short «v120»); Var (Short «v47»);
                                                                                Lit (IntLit 0)];
                                                                             Con (SOME (Short «[]»)) []]]];
                                                                    Var (Short «v55»)];
                                                                 Con NONE
                                                                   [Var (Short «v53»);
                                                                    App (Arith Add IntT)
                                                                      [Var (Short «v47»); Lit (IntLit 1)]]])
                                                             (Con NONE
                                                                [Con (SOME (Short «Append»))
                                                                   [Con (SOME (Short «Append»))
                                                                      [Con (SOME (Short «Append»))
                                                                         [Con (SOME (Short «Append»))
                                                                            [Con (SOME (Short «List»))
                                                                               [Con (SOME (Short «::»))
                                                                                  [Con
                                                                                     (SOME
                                                                                        (Long «from_labProg»
                                                                                           (Short «Labasm»)))
                                                                                     [Con
                                                                                        (SOME
                                                                                           (Long «from_labProg»
                                                                                              (Short «Jumpcmp_1»)))
                                                                                        [Var (Short «v61»);
                                                                                         Var (Short «v60»);
                                                                                         Var (Short «v59»);
                                                                                         Con
                                                                                           (SOME
                                                                                              (Long «from_labProg»
                                                                                                 (Short «Lab»)))
                                                                                           [Var (Short «v120»);
                                                                                            Var (Short «v47»)]];
                                                                                      Lit (IntLit 0);
                                                                                      Con (SOME (Short «[]»)) [];
                                                                                      Lit (IntLit 0)];
                                                                                   Con (SOME (Short «[]»)) []]];
                                                                             Var (Short «v50»)];
                                                                          Con (SOME (Short «List»))
                                                                            [Con (SOME (Short «::»))
                                                                               [Con
                                                                                  (SOME
                                                                                     (Long «from_labProg»
                                                                                        (Short «Labasm»)))
                                                                                  [Con
                                                                                     (SOME
                                                                                        (Long «from_labProg»
                                                                                           (Short «Jump_2»)))
                                                                                     [Con
                                                                                        (SOME
                                                                                           (Long «from_labProg»
                                                                                              (Short «Lab»)))
                                                                                        [Var (Short «v120»);
                                                                                         App (Arith Add IntT)
                                                                                           [Var (Short «v47»);
                                                                                            Lit (IntLit 1)]]];
                                                                                   Lit (IntLit 0);
                                                                                   Con (SOME (Short «[]»)) [];
                                                                                   Lit (IntLit 0)];
                                                                                Con (SOME (Short «::»))
                                                                                  [Con
                                                                                     (SOME
                                                                                        (Long «from_labProg»
                                                                                           (Short «Label»)))
                                                                                     [Var (Short «v120»);
                                                                                      Var (Short «v47»); Lit (IntLit 0)];
                                                                                   Con (SOME (Short «[]»)) []]]]];
                                                                       Var (Short «v55»)];
                                                                    Con (SOME (Short «List»))
                                                                      [Con (SOME (Short «::»))
                                                                         [Con
                                                                            (SOME (Long «from_labProg» (Short «Label»)))
                                                                            [Var (Short «v120»);
                                                                             App (Arith Add IntT)
                                                                               [Var (Short «v47»); Lit (IntLit 1)];
                                                                             Lit (IntLit 0)];
                                                                          Con (SOME (Short «[]»)) []]]];
                                                                 Con NONE
                                                                   [Log Andalso (Var (Short «v53»)) (Var (Short «v48»));
                                                                    App (Arith Add IntT)
                                                                      [Var (Short «v47»); Lit (IntLit 2)]]]))))))])]))])]));
                        (Pcon (SOME (Short «Loop»)) [Pvar «v69»],
                         Let (SOME «v68») (Var (Short «v119»))
                           (Let (SOME «v67») (App (Arith Add IntT) [Var (Short «v119»); Lit (IntLit 1)])
                              (Let (SOME «v66»)
                                 (App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [App Opapp
                                                [App Opapp
                                                   [Var (Short «stack_to_lab_flatten»);
                                                    App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                                                 Var (Short «v69»)]; Var (Short «v120»)];
                                           App (Arith Add IntT) [Var (Short «v119»); Lit (IntLit 2)]];
                                        Con (SOME (Short «::»)) [Var (Short «v68»); Var (Short «v118»)]];
                                     Con (SOME (Short «::»)) [Var (Short «v67»); Var (Short «v117»)]])
                                 (Mat (Var (Short «v66»))
                                    [(Pcon NONE [Pvar «v65»; Pvar «v64»],
                                      Mat (Var (Short «v64»))
                                        [(Pcon NONE [Pvar «v63»; Pvar «v62»],
                                          Con NONE
                                            [Con (SOME (Short «Append»))
                                               [Con (SOME (Short «Append»))
                                                  [Con (SOME (Short «List»))
                                                     [Con (SOME (Short «::»))
                                                        [Con (SOME (Long «from_labProg» (Short «Label»)))
                                                           [Var (Short «v120»); Var (Short «v68»); Lit (IntLit 0)];
                                                         Con (SOME (Short «[]»)) []]]; Var (Short «v65»)];
                                                Con (SOME (Short «List»))
                                                  [Con (SOME (Short «::»))
                                                     [Con (SOME (Long «from_labProg» (Short «Labasm»)))
                                                        [Con (SOME (Long «from_labProg» (Short «Jump_2»)))
                                                           [Con (SOME (Long «from_labProg» (Short «Lab»)))
                                                              [Var (Short «v120»); Var (Short «v68»)]]; Lit (IntLit 0);
                                                         Con (SOME (Short «[]»)) []; Lit (IntLit 0)];
                                                      Con (SOME (Short «::»))
                                                        [Con (SOME (Long «from_labProg» (Short «Label»)))
                                                           [Var (Short «v120»); Var (Short «v67»); Lit (IntLit 0)];
                                                         Con (SOME (Short «[]»)) []]]]];
                                             Con NONE
                                               [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                                Var (Short «v62»)]])])]))));
                        (Pcon (SOME (Short «Jumplower»)) [Pvar «v72»; Pvar «v71»; Pvar «v70»],
                         Con NONE
                           [Con (SOME (Short «List»))
                              [Con (SOME (Short «::»))
                                 [Con (SOME (Long «from_labProg» (Short «Labasm»)))
                                    [Con (SOME (Long «from_labProg» (Short «Jumpcmp_1»)))
                                       [Con (SOME (Short «Lower»)) []; Var (Short «v72»);
                                        Con (SOME (Short «Reg_1»)) [Var (Short «v71»)];
                                        Con (SOME (Long «from_labProg» (Short «Lab»)))
                                          [Var (Short «v70»); Lit (IntLit 0)]]; Lit (IntLit 0);
                                     Con (SOME (Short «[]»)) []; Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]];
                            Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v119»)]]);
                        (Pcon (SOME (Short «Alloc»)) [Pvar «v73»],
                         Con NONE
                           [Con (SOME (Short «List»)) [Con (SOME (Short «[]»)) []];
                            Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v119»)]]);
                        (Pcon (SOME (Short «Storeconsts»)) [Pvar «v76»; Pvar «v75»; Pvar «v74»],
                         Con NONE
                           [Con (SOME (Short «List»)) [Con (SOME (Short «[]»)) []];
                            Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v119»)]]);
                        (Pcon (SOME (Short «Raise»)) [Pvar «v77»],
                         Con NONE
                           [Con (SOME (Short «List»))
                              [Con (SOME (Short «::»))
                                 [Con (SOME (Long «from_labProg» (Short «Asm»)))
                                    [Con (SOME (Long «from_labProg» (Short «Asmi»)))
                                       [Con (SOME (Short «Jumpreg»)) [Var (Short «v77»)]]; Con (SOME (Short «[]»)) [];
                                     Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]];
                            Con NONE
                              [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v119»)]]);
                        (Pcon (SOME (Short «Return_1»)) [Pvar «v78»],
                         Con NONE
                           [Con (SOME (Short «List»))
                              [Con (SOME (Short «::»))
                                 [Con (SOME (Long «from_labProg» (Short «Asm»)))
                                    [Con (SOME (Long «from_labProg» (Short «Asmi»)))
                                       [Con (SOME (Short «Jumpreg»)) [Var (Short «v78»)]]; Con (SOME (Short «[]»)) [];
                                     Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]];
                            Con NONE
                              [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v119»)]]);
                        (Pcon (SOME (Short «Break»)) [Pvar «v79»],
                         Con NONE
                           [Con (SOME (Short «List»))
                              [Con (SOME (Short «::»))
                                 [Con (SOME (Long «from_labProg» (Short «Labasm»)))
                                    [Con (SOME (Long «from_labProg» (Short «Jump_2»)))
                                       [Con (SOME (Long «from_labProg» (Short «Lab»)))
                                          [Var (Short «v120»);
                                           App Opapp
                                             [App Opapp [Var (Short «stack_to_lab_find_lab»); Var (Short «v79»)];
                                              Var (Short «v117»)]]]; Lit (IntLit 0); Con (SOME (Short «[]»)) [];
                                     Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]];
                            Con NONE
                              [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v119»)]]);
                        (Pcon (SOME (Short «Continue»)) [Pvar «v80»],
                         Con NONE
                           [Con (SOME (Short «List»))
                              [Con (SOME (Short «::»))
                                 [Con (SOME (Long «from_labProg» (Short «Labasm»)))
                                    [Con (SOME (Long «from_labProg» (Short «Jump_2»)))
                                       [Con (SOME (Long «from_labProg» (Short «Lab»)))
                                          [Var (Short «v120»);
                                           App Opapp
                                             [App Opapp [Var (Short «stack_to_lab_find_lab»); Var (Short «v80»)];
                                              Var (Short «v118»)]]]; Lit (IntLit 0); Con (SOME (Short «[]»)) [];
                                     Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]];
                            Con NONE
                              [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v119»)]]);
                        (Pcon (SOME (Short «Ffi»))
                           [Pvar «v86»; Pvar «v85»; Pvar «v84»; Pvar «v83»; Pvar «v82»; Pvar «v81»],
                         Con NONE
                           [Con (SOME (Short «List»))
                              [Con (SOME (Short «::»))
                                 [Con (SOME (Long «from_labProg» (Short «Labasm»)))
                                    [Con (SOME (Long «from_labProg» (Short «Locvalue»)))
                                       [Var (Short «v81»);
                                        Con (SOME (Long «from_labProg» (Short «Lab»)))
                                          [Var (Short «v120»); Var (Short «v119»)]]; Lit (IntLit 0);
                                     Con (SOME (Short «[]»)) []; Lit (IntLit 0)];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «from_labProg» (Short «Labasm»)))
                                       [Con (SOME (Long «from_labProg» (Short «Callffi»))) [Var (Short «v86»)];
                                        Lit (IntLit 0); Con (SOME (Short «[]»)) []; Lit (IntLit 0)];
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Long «from_labProg» (Short «Label»)))
                                          [Var (Short «v120»); Var (Short «v119»); Lit (IntLit 0)];
                                        Con (SOME (Short «[]»)) []]]]];
                            Con NONE
                              [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                               App (Arith Add IntT) [Var (Short «v119»); Lit (IntLit 1)]]]);
                        (Pcon (SOME (Short «Tick»)) [],
                         Con NONE
                           [Con (SOME (Short «List»))
                              [Con (SOME (Short «::»))
                                 [Con (SOME (Long «from_labProg» (Short «Asm»)))
                                    [Con (SOME (Long «from_labProg» (Short «Asmi»)))
                                       [Con (SOME (Short «Inst»)) [Con (SOME (Short «Skip»)) []]];
                                     Con (SOME (Short «[]»)) []; Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]];
                            Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v119»)]]);
                        (Pcon (SOME (Short «Locvalue»)) [Pvar «v89»; Pvar «v88»; Pvar «v87»],
                         Con NONE
                           [Con (SOME (Short «List»))
                              [Con (SOME (Short «::»))
                                 [Con (SOME (Long «from_labProg» (Short «Labasm»)))
                                    [Con (SOME (Long «from_labProg» (Short «Locvalue»)))
                                       [Var (Short «v89»);
                                        Con (SOME (Long «from_labProg» (Short «Lab»)))
                                          [Var (Short «v88»); Var (Short «v87»)]]; Lit (IntLit 0);
                                     Con (SOME (Short «[]»)) []; Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]];
                            Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v119»)]]);
                        (Pcon (SOME (Short «Install»))
                           [Pvar «v95»; Pvar «v94»; Pvar «v93»; Pvar «v92»; Pvar «v91»; Pvar «v90»],
                         Con NONE
                           [Con (SOME (Short «List»))
                              [Con (SOME (Short «::»))
                                 [Con (SOME (Long «from_labProg» (Short «Labasm»)))
                                    [Con (SOME (Long «from_labProg» (Short «Locvalue»)))
                                       [Var (Short «v90»);
                                        Con (SOME (Long «from_labProg» (Short «Lab»)))
                                          [Var (Short «v120»); Var (Short «v119»)]]; Lit (IntLit 0);
                                     Con (SOME (Short «[]»)) []; Lit (IntLit 0)];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «from_labProg» (Short «Labasm»)))
                                       [Con (SOME (Long «from_labProg» (Short «Install»))) []; Lit (IntLit 0);
                                        Con (SOME (Short «[]»)) []; Lit (IntLit 0)];
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Long «from_labProg» (Short «Label»)))
                                          [Var (Short «v120»); Var (Short «v119»); Lit (IntLit 0)];
                                        Con (SOME (Short «[]»)) []]]]];
                            Con NONE
                              [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                               App (Arith Add IntT) [Var (Short «v119»); Lit (IntLit 1)]]]);
                        (Pcon (SOME (Short «Shmemop»)) [Pvar «v98»; Pvar «v97»; Pvar «v96»],
                         Con NONE
                           [Con (SOME (Short «List»))
                              [Con (SOME (Short «::»))
                                 [Con (SOME (Long «from_labProg» (Short «Asm»)))
                                    [Con (SOME (Long «from_labProg» (Short «Sharemem»)))
                                       [Var (Short «v98»); Var (Short «v97»); Var (Short «v96»)];
                                     Con (SOME (Short «[]»)) []; Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]];
                            Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v119»)]]);
                        (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v100»; Pvar «v99»],
                         Con NONE
                           [Con (SOME (Short «List»)) [Con (SOME (Short «[]»)) []];
                            Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v119»)]]);
                        (Pcon (SOME (Short «Rawcall»)) [Pvar «v101»],
                         Con NONE
                           [Con (SOME (Short «List»))
                              [Con (SOME (Short «::»))
                                 [Con (SOME (Long «from_labProg» (Short «Labasm»)))
                                    [Con (SOME (Long «from_labProg» (Short «Jump_2»)))
                                       [Con (SOME (Long «from_labProg» (Short «Lab»)))
                                          [Var (Short «v101»); Lit (IntLit 1)]]; Lit (IntLit 0);
                                     Con (SOME (Short «[]»)) []; Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]];
                            Con NONE
                              [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v119»)]]);
                        (Pcon (SOME (Short «Stackalloc»)) [Pvar «v102»],
                         Con NONE
                           [Con (SOME (Short «List»)) [Con (SOME (Short «[]»)) []];
                            Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v119»)]]);
                        (Pcon (SOME (Short «Stackfree»)) [Pvar «v103»],
                         Con NONE
                           [Con (SOME (Short «List»)) [Con (SOME (Short «[]»)) []];
                            Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v119»)]]);
                        (Pcon (SOME (Short «Stackstore»)) [Pvar «v105»; Pvar «v104»],
                         Con NONE
                           [Con (SOME (Short «List»)) [Con (SOME (Short «[]»)) []];
                            Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v119»)]]);
                        (Pcon (SOME (Short «Stackstoreany»)) [Pvar «v107»; Pvar «v106»],
                         Con NONE
                           [Con (SOME (Short «List»)) [Con (SOME (Short «[]»)) []];
                            Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v119»)]]);
                        (Pcon (SOME (Short «Stackload»)) [Pvar «v109»; Pvar «v108»],
                         Con NONE
                           [Con (SOME (Short «List»)) [Con (SOME (Short «[]»)) []];
                            Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v119»)]]);
                        (Pcon (SOME (Short «Stackloadany»)) [Pvar «v111»; Pvar «v110»],
                         Con NONE
                           [Con (SOME (Short «List»)) [Con (SOME (Short «[]»)) []];
                            Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v119»)]]);
                        (Pcon (SOME (Short «Stackgetsize»)) [Pvar «v112»],
                         Con NONE
                           [Con (SOME (Short «List»)) [Con (SOME (Short «[]»)) []];
                            Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v119»)]]);
                        (Pcon (SOME (Short «Stacksetsize»)) [Pvar «v113»],
                         Con NONE
                           [Con (SOME (Short «List»)) [Con (SOME (Short «[]»)) []];
                            Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v119»)]]);
                        (Pcon (SOME (Short «Bitmapload»)) [Pvar «v115»; Pvar «v114»],
                         Con NONE
                           [Con (SOME (Short «List»)) [Con (SOME (Short «[]»)) []];
                            Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v119»)]]);
                        (Pcon (SOME (Short «Halt»)) [Pvar «v116»],
                         Con NONE
                           [Con (SOME (Short «List»))
                              [Con (SOME (Short «::»))
                                 [Con (SOME (Long «from_labProg» (Short «Labasm»)))
                                    [Con (SOME (Long «from_labProg» (Short «Halt»))) []; Lit (IntLit 0);
                                     Con (SOME (Short «[]»)) []; Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]];
                            Con NONE
                              [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v119»)]])]))))))]
    «stack_to_lab_flatten» -/
def stack_to_lab_flatten_v : v :=
  Recclosure (merge_env from_stackProg_env_84 (merge_env from_labProg_env_280 init_env))
    [(implode (lit "stack_to_lab_flatten"), implode (lit "v122"),
        Fun (implode (lit "v121"))
          (Fun (implode (lit "v120"))
            (Fun (implode (lit "v119"))
              (Fun (implode (lit "v118"))
                (Fun (implode (lit "v117"))
                  (Mat (Ident («namespace».Short (implode (lit "v121"))))
                    [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
                        Con none
                          [Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con none
                              [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v119")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v1"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Asm")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Asmi")))))
                                          [Con (some («namespace».Short (implode (lit "Inst"))))
                                              [Ident («namespace».Short (implode (lit "v1")))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) [],
                                        Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            Con none
                              [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v119")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Get"))))
                          [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con none
                              [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v119")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Set"))))
                          [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con none
                              [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v119")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                          [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con none
                              [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v119")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                          [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                        Mat (Ident («namespace».Short (implode (lit "v34"))))
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Con none
                                [Con (some («namespace».Short (implode (lit "List"))))
                                    [Con (some («namespace».Short (implode (lit "::"))))
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "stack_to_lab_compile_jump"))),
                                              Ident («namespace».Short (implode (lit "v33")))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Con none
                                    [App (Test (Compare Leq) IntT)
                                        [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                      Ident («namespace».Short (implode (lit "v119")))]]),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v31"))],
                              Mat (Ident («namespace».Short (implode (lit "v31"))))
                                [(Pcon none [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                                    Mat (Ident («namespace».Short (implode (lit "v29"))))
                                      [(Pcon none [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                                          Mat (Ident («namespace».Short (implode (lit "v27"))))
                                            [(Pcon none [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                                                Let (some (implode (lit "v24")))
                                                  (App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "stack_to_lab_flatten"))),
                                                                          App (Test (Compare Lt) IntT)
                                                                            [Lit (IntLit (int_of_num 0)),
                                                                              Lit (IntLit (int_of_num 0))]],
                                                                      Ident («namespace».Short (implode (lit "v30")))],
                                                                  Ident («namespace».Short (implode (lit "v120")))],
                                                              Ident («namespace».Short (implode (lit "v119")))],
                                                          Ident («namespace».Short (implode (lit "v118")))],
                                                      Ident («namespace».Short (implode (lit "v117")))])
                                                  (Mat (Ident («namespace».Short (implode (lit "v24"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v22"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v21")),
                                                                  Pvar (implode (lit "v20"))],
                                                              Let (some (implode (lit "v19")))
                                                                (Con (some («namespace».Short (implode (lit "Append"))))
                                                                  [Con (some («namespace».Short (implode (lit "List"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "from_labProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Labasm")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "from_labProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Locvalue")))))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v28"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "from_labProg"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Lab")))))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v26"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v25")))]],
                                                                                Lit (IntLit (int_of_num 0)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  [],
                                                                                Lit (IntLit (int_of_num 0))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "stack_to_lab_compile_jump"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v33")))],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "from_labProg"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Label")))))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v26"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v25"))),
                                                                                        Lit (IntLit (int_of_num 0))],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      []]]]],
                                                                    Ident («namespace».Short (implode (lit "v23")))])
                                                                (Mat (Ident («namespace».Short (implode (lit "v32"))))
                                                                  [(Pcon
                                                                        (some
                                                                          («namespace».Short (implode (lit "None"))))
                                                                        [],
                                                                      Con none
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v19"))),
                                                                          Con none
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v21"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v20")))]]),
                                                                    (Pcon
                                                                        (some
                                                                          («namespace».Short (implode (lit "Some"))))
                                                                        [Pvar (implode (lit "v18"))],
                                                                      Mat
                                                                        (Ident
                                                                          («namespace».Short (implode (lit "v18"))))
                                                                        [(Pcon none
                                                                              [Pvar (implode (lit "v17")),
                                                                                Pvar (implode (lit "v16"))],
                                                                            Mat
                                                                              (Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v16"))))
                                                                              [(Pcon none
                                                                                    [Pvar (implode (lit "v15")),
                                                                                      Pvar (implode (lit "v14"))],
                                                                                  Let (some (implode (lit "v13")))
                                                                                    (App Opapp
                                                                                      [App Opapp
                                                                                          [App Opapp
                                                                                              [App Opapp
                                                                                                  [App Opapp
                                                                                                      [App Opapp
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "stack_to_lab_flatten"))),
                                                                                                            App
                                                                                                              (Test
                                                                                                                (Compare
                                                                                                                  Lt)
                                                                                                                IntT)
                                                                                                              [Lit
                                                                                                                  (IntLit
                                                                                                                    (int_of_num
                                                                                                                      0)),
                                                                                                                Lit
                                                                                                                  (IntLit
                                                                                                                    (int_of_num
                                                                                                                      0))]],
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v17")))],
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v120")))],
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v20")))],
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "v118")))],
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v117")))])
                                                                                    (Mat
                                                                                      (Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v13"))))
                                                                                      [(Pcon none
                                                                                            [Pvar (implode (lit "v12")),
                                                                                              Pvar
                                                                                                (implode (lit "v11"))],
                                                                                          Mat
                                                                                            (Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v11"))))
                                                                                            [(Pcon none
                                                                                                  [Pvar
                                                                                                      (implode
                                                                                                        (lit "v10")),
                                                                                                    Pvar
                                                                                                      (implode
                                                                                                        (lit "v9"))],
                                                                                                Con none
                                                                                                  [Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Append"))))
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v19"))),
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "Append"))))
                                                                                                          [Con
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "Append"))))
                                                                                                              [Con
                                                                                                                  (some
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "List"))))
                                                                                                                  [Con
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
                                                                                                                                  "from_labProg"))
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Labasm")))))
                                                                                                                          [Con
                                                                                                                              (some
                                                                                                                                («namespace».Long
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "from_labProg"))
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "Jump_2")))))
                                                                                                                              [Con
                                                                                                                                  (some
                                                                                                                                    («namespace».Long
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "from_labProg"))
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "Lab")))))
                                                                                                                                  [Ident
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "v120"))),
                                                                                                                                    Ident
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "v9")))]],
                                                                                                                            Lit
                                                                                                                              (IntLit
                                                                                                                                (int_of_num
                                                                                                                                  0)),
                                                                                                                            Con
                                                                                                                              (some
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "[]"))))
                                                                                                                              [],
                                                                                                                            Lit
                                                                                                                              (IntLit
                                                                                                                                (int_of_num
                                                                                                                                  0))],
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
                                                                                                                                      "from_labProg"))
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "Label")))))
                                                                                                                              [Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "v15"))),
                                                                                                                                Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "v14"))),
                                                                                                                                Lit
                                                                                                                                  (IntLit
                                                                                                                                    (int_of_num
                                                                                                                                      0))],
                                                                                                                            Con
                                                                                                                              (some
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "[]"))))
                                                                                                                              []]]],
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v12")))],
                                                                                                            Con
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "List"))))
                                                                                                              [Con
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
                                                                                                                              "from_labProg"))
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "Label")))))
                                                                                                                      [Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v120"))),
                                                                                                                        Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v9"))),
                                                                                                                        Lit
                                                                                                                          (IntLit
                                                                                                                            (int_of_num
                                                                                                                              0))],
                                                                                                                    Con
                                                                                                                      (some
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "[]"))))
                                                                                                                      []]]]],
                                                                                                    Con none
                                                                                                      [Log Andalso
                                                                                                          (Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v21"))))
                                                                                                          (Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v10")))),
                                                                                                        App
                                                                                                          (Arith ast.Add
                                                                                                            IntT)
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v9"))),
                                                                                                            Lit
                                                                                                              (IntLit
                                                                                                                (int_of_num
                                                                                                                  1))]]])])]))])])]))])]))])])])]),
                      (Pcon (some («namespace».Short (implode (lit "Seq"))))
                          [Pvar (implode (lit "v46")), Pvar (implode (lit "v45"))],
                        Let (some (implode (lit "v44")))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "stack_to_lab_flatten"))),
                                                  App (Test (Compare Lt) IntT)
                                                    [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                                              Ident («namespace».Short (implode (lit "v46")))],
                                          Ident («namespace».Short (implode (lit "v120")))],
                                      Ident («namespace».Short (implode (lit "v119")))],
                                  Ident («namespace».Short (implode (lit "v118")))],
                              Ident («namespace».Short (implode (lit "v117")))])
                          (Mat (Ident («namespace».Short (implode (lit "v44"))))
                            [(Pcon none [Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                                Mat (Ident («namespace».Short (implode (lit "v42"))))
                                  [(Pcon none [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                                      Let (some (implode (lit "v39")))
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "stack_to_lab_flatten"))),
                                                                App (Test (Compare Lt) IntT)
                                                                  [Lit (IntLit (int_of_num 0)),
                                                                    Lit (IntLit (int_of_num 0))]],
                                                            Ident («namespace».Short (implode (lit "v45")))],
                                                        Ident («namespace».Short (implode (lit "v120")))],
                                                    Ident («namespace».Short (implode (lit "v40")))],
                                                Ident («namespace».Short (implode (lit "v118")))],
                                            Ident («namespace».Short (implode (lit "v117")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v39"))))
                                          [(Pcon none [Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
                                              Mat (Ident («namespace».Short (implode (lit "v37"))))
                                                [(Pcon none [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                                                    ast.If (Ident («namespace».Short (implode (lit "v122"))))
                                                      (Con none
                                                        [Con (some («namespace».Short (implode (lit "Append"))))
                                                            [Con (some («namespace».Short (implode (lit "Append"))))
                                                                [Ident («namespace».Short (implode (lit "v43"))),
                                                                  Con (some («namespace».Short (implode (lit "List"))))
                                                                    [Con (some («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "from_labProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Label")))))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v120"))),
                                                                              Lit (IntLit (int_of_num 1)),
                                                                              Lit (IntLit (int_of_num 0))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]],
                                                              Ident («namespace».Short (implode (lit "v38")))],
                                                          Con none
                                                            [Log Orelse
                                                                (Ident («namespace».Short (implode (lit "v41"))))
                                                                (Ident («namespace».Short (implode (lit "v36")))),
                                                              Ident («namespace».Short (implode (lit "v35")))]])
                                                      (Con none
                                                        [Con (some («namespace».Short (implode (lit "Append"))))
                                                            [Ident («namespace».Short (implode (lit "v43"))),
                                                              Ident («namespace».Short (implode (lit "v38")))],
                                                          Con none
                                                            [Log Orelse
                                                                (Ident («namespace».Short (implode (lit "v41"))))
                                                                (Ident («namespace».Short (implode (lit "v36")))),
                                                              Ident
                                                                («namespace».Short (implode (lit "v35")))]]))])]))])])),
                      (Pcon (some («namespace».Short (implode (lit "If"))))
                          [Pvar (implode (lit "v61")), Pvar (implode (lit "v60")), Pvar (implode (lit "v59")),
                            Pvar (implode (lit "v58")), Pvar (implode (lit "v57"))],
                        Let (some (implode (lit "v56")))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "stack_to_lab_flatten"))),
                                                  App (Test (Compare Lt) IntT)
                                                    [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                                              Ident («namespace».Short (implode (lit "v58")))],
                                          Ident («namespace».Short (implode (lit "v120")))],
                                      Ident («namespace».Short (implode (lit "v119")))],
                                  Ident («namespace».Short (implode (lit "v118")))],
                              Ident («namespace».Short (implode (lit "v117")))])
                          (Mat (Ident («namespace».Short (implode (lit "v56"))))
                            [(Pcon none [Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
                                Mat (Ident («namespace».Short (implode (lit "v54"))))
                                  [(Pcon none [Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
                                      Let (some (implode (lit "v51")))
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "stack_to_lab_flatten"))),
                                                                App (Test (Compare Lt) IntT)
                                                                  [Lit (IntLit (int_of_num 0)),
                                                                    Lit (IntLit (int_of_num 0))]],
                                                            Ident («namespace».Short (implode (lit "v57")))],
                                                        Ident («namespace».Short (implode (lit "v120")))],
                                                    Ident («namespace».Short (implode (lit "v52")))],
                                                Ident («namespace».Short (implode (lit "v118")))],
                                            Ident («namespace».Short (implode (lit "v117")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v51"))))
                                          [(Pcon none [Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                                              Mat (Ident («namespace».Short (implode (lit "v49"))))
                                                [(Pcon none [Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
                                                    ast.If
                                                      (Log Andalso
                                                        (App Equality
                                                          [Ident («namespace».Short (implode (lit "v58"))),
                                                            Con (some («namespace».Short (implode (lit "Skip_1")))) []])
                                                        (App Equality
                                                          [Ident («namespace».Short (implode (lit "v57"))),
                                                            Con (some («namespace».Short (implode (lit "Skip_1"))))
                                                              []]))
                                                      (Con none
                                                        [Con (some («namespace».Short (implode (lit "List"))))
                                                            [Con (some («namespace».Short (implode (lit "[]")))) []],
                                                          Con none
                                                            [App (Test (Compare Lt) IntT)
                                                                [Lit (IntLit (int_of_num 0)),
                                                                  Lit (IntLit (int_of_num 0))],
                                                              Ident («namespace».Short (implode (lit "v47")))]])
                                                      (ast.If
                                                        (App Equality
                                                          [Ident («namespace».Short (implode (lit "v58"))),
                                                            Con (some («namespace».Short (implode (lit "Skip_1")))) []])
                                                        (Con none
                                                          [Con (some («namespace».Short (implode (lit "Append"))))
                                                              [Con (some («namespace».Short (implode (lit "Append"))))
                                                                  [Con (some («namespace».Short (implode (lit "List"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "from_labProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Labasm")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "from_labProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Jumpcmp_1")))))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v61"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v60"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v59"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "from_labProg"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Lab")))))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v120"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v47")))]],
                                                                                Lit (IntLit (int_of_num 0)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  [],
                                                                                Lit (IntLit (int_of_num 0))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]],
                                                                    Ident («namespace».Short (implode (lit "v50")))],
                                                                Con (some («namespace».Short (implode (lit "List"))))
                                                                  [Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "from_labProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Label")))))
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v120"))),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v47"))),
                                                                            Lit (IntLit (int_of_num 0))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]],
                                                            Con none
                                                              [App (Test (Compare Lt) IntT)
                                                                  [Lit (IntLit (int_of_num 0)),
                                                                    Lit (IntLit (int_of_num 0))],
                                                                App (Arith ast.Add IntT)
                                                                  [Ident («namespace».Short (implode (lit "v47"))),
                                                                    Lit (IntLit (int_of_num 1))]]])
                                                        (ast.If
                                                          (App Equality
                                                            [Ident («namespace».Short (implode (lit "v57"))),
                                                              Con (some («namespace».Short (implode (lit "Skip_1"))))
                                                                []])
                                                          (Con none
                                                            [Con (some («namespace».Short (implode (lit "Append"))))
                                                                [Con (some («namespace».Short (implode (lit "Append"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "List"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "from_labProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Labasm")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "from_labProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Jumpcmp_1")))))
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "stack_to_lab_negate"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v61")))],
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v60"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v59"))),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "from_labProg"))
                                                                                            («namespace».Short
                                                                                              (implode (lit "Lab")))))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v120"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v47")))]],
                                                                                  Lit (IntLit (int_of_num 0)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "[]"))))
                                                                                    [],
                                                                                  Lit (IntLit (int_of_num 0))],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
                                                                                []]],
                                                                      Ident («namespace».Short (implode (lit "v55")))],
                                                                  Con (some («namespace».Short (implode (lit "List"))))
                                                                    [Con (some («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "from_labProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Label")))))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v120"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v47"))),
                                                                              Lit (IntLit (int_of_num 0))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]],
                                                              Con none
                                                                [App (Test (Compare Lt) IntT)
                                                                    [Lit (IntLit (int_of_num 0)),
                                                                      Lit (IntLit (int_of_num 0))],
                                                                  App (Arith ast.Add IntT)
                                                                    [Ident («namespace».Short (implode (lit "v47"))),
                                                                      Lit (IntLit (int_of_num 1))]]])
                                                          (ast.If (Ident («namespace».Short (implode (lit "v53"))))
                                                            (Con none
                                                              [Con (some («namespace».Short (implode (lit "Append"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Short (implode (lit "Append"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "Append"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "List"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "from_labProg"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Labasm")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "from_labProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Jumpcmp_1")))))
                                                                                          [App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "stack_to_lab_negate"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v61")))],
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v60"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v59"))),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "from_labProg"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Lab")))))
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v120"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v47")))]],
                                                                                        Lit (IntLit (int_of_num 0)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          [],
                                                                                        Lit (IntLit (int_of_num 0))],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      []]],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v55")))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "List"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "from_labProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Label")))))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v120"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v47"))),
                                                                                    Lit (IntLit (int_of_num 0))],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []]]],
                                                                    Ident («namespace».Short (implode (lit "v50")))],
                                                                Con none
                                                                  [Ident («namespace».Short (implode (lit "v48"))),
                                                                    App (Arith ast.Add IntT)
                                                                      [Ident («namespace».Short (implode (lit "v47"))),
                                                                        Lit (IntLit (int_of_num 1))]]])
                                                            (ast.If (Ident («namespace».Short (implode (lit "v48"))))
                                                              (Con none
                                                                [Con (some («namespace».Short (implode (lit "Append"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Append"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Append"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "List"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "from_labProg"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Labasm")))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode
                                                                                                  (lit "from_labProg"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "Jumpcmp_1")))))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v61"))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v60"))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v59"))),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "from_labProg"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "Lab")))))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v120"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v47")))]],
                                                                                          Lit (IntLit (int_of_num 0)),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "[]"))))
                                                                                            [],
                                                                                          Lit (IntLit (int_of_num 0))],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "[]"))))
                                                                                        []]],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v50")))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "List"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "from_labProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Label")))))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v120"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v47"))),
                                                                                      Lit (IntLit (int_of_num 0))],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "[]"))))
                                                                                    []]]],
                                                                      Ident («namespace».Short (implode (lit "v55")))],
                                                                  Con none
                                                                    [Ident («namespace».Short (implode (lit "v53"))),
                                                                      App (Arith ast.Add IntT)
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v47"))),
                                                                          Lit (IntLit (int_of_num 1))]]])
                                                              (Con none
                                                                [Con (some («namespace».Short (implode (lit "Append"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Append"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Append"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Append"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "List"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode
                                                                                                  (lit "from_labProg"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Labasm")))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "from_labProg"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "Jumpcmp_1")))))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v61"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v60"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v59"))),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Long
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "from_labProg"))
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Lab")))))
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v120"))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v47")))]],
                                                                                              Lit
                                                                                                (IntLit (int_of_num 0)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "[]"))))
                                                                                                [],
                                                                                              Lit
                                                                                                (IntLit
                                                                                                  (int_of_num 0))],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "[]"))))
                                                                                            []]],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v50")))],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "List"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "from_labProg"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Labasm")))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode
                                                                                                  (lit "from_labProg"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Jump_2")))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "from_labProg"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "Lab")))))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v120"))),
                                                                                                  App
                                                                                                    (Arith ast.Add IntT)
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v47"))),
                                                                                                      Lit
                                                                                                        (IntLit
                                                                                                          (int_of_num
                                                                                                            1))]]],
                                                                                          Lit (IntLit (int_of_num 0)),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "[]"))))
                                                                                            [],
                                                                                          Lit (IntLit (int_of_num 0))],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode
                                                                                                  (lit "from_labProg"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Label")))))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v120"))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v47"))),
                                                                                              Lit
                                                                                                (IntLit
                                                                                                  (int_of_num 0))],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "[]"))))
                                                                                            []]]]],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v55")))],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "List"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "from_labProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Label")))))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v120"))),
                                                                                  App (Arith ast.Add IntT)
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v47"))),
                                                                                      Lit (IntLit (int_of_num 1))],
                                                                                  Lit (IntLit (int_of_num 0))],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
                                                                                []]]],
                                                                  Con none
                                                                    [Log Andalso
                                                                        (Ident
                                                                          («namespace».Short (implode (lit "v53"))))
                                                                        (Ident
                                                                          («namespace».Short (implode (lit "v48")))),
                                                                      App (Arith ast.Add IntT)
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v47"))),
                                                                          Lit
                                                                            (IntLit (int_of_num 2))]]]))))))])]))])])),
                      (Pcon (some («namespace».Short (implode (lit "Loop")))) [Pvar (implode (lit "v69"))],
                        Let (some (implode (lit "v68"))) (Ident («namespace».Short (implode (lit "v119"))))
                          (Let (some (implode (lit "v67")))
                            (App (Arith ast.Add IntT)
                              [Ident («namespace».Short (implode (lit "v119"))), Lit (IntLit (int_of_num 1))])
                            (Let (some (implode (lit "v66")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "stack_to_lab_flatten"))),
                                                      App (Test (Compare Lt) IntT)
                                                        [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                                                  Ident («namespace».Short (implode (lit "v69")))],
                                              Ident («namespace».Short (implode (lit "v120")))],
                                          App (Arith ast.Add IntT)
                                            [Ident («namespace».Short (implode (lit "v119"))),
                                              Lit (IntLit (int_of_num 2))]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v68"))),
                                          Ident («namespace».Short (implode (lit "v118")))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v67"))),
                                      Ident («namespace».Short (implode (lit "v117")))]])
                              (Mat (Ident («namespace».Short (implode (lit "v66"))))
                                [(Pcon none [Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                                    Mat (Ident («namespace».Short (implode (lit "v64"))))
                                      [(Pcon none [Pvar (implode (lit "v63")), Pvar (implode (lit "v62"))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "Append"))))
                                                [Con (some («namespace».Short (implode (lit "Append"))))
                                                    [Con (some («namespace».Short (implode (lit "List"))))
                                                        [Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short (implode (lit "Label")))))
                                                                [Ident («namespace».Short (implode (lit "v120"))),
                                                                  Ident («namespace».Short (implode (lit "v68"))),
                                                                  Lit (IntLit (int_of_num 0))],
                                                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                      Ident («namespace».Short (implode (lit "v65")))],
                                                  Con (some («namespace».Short (implode (lit "List"))))
                                                    [Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_labProg"))
                                                                («namespace».Short (implode (lit "Labasm")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short (implode (lit "Jump_2")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "from_labProg"))
                                                                        («namespace».Short (implode (lit "Lab")))))
                                                                    [Ident («namespace».Short (implode (lit "v120"))),
                                                                      Ident («namespace».Short (implode (lit "v68")))]],
                                                              Lit (IntLit (int_of_num 0)),
                                                              Con (some («namespace».Short (implode (lit "[]")))) [],
                                                              Lit (IntLit (int_of_num 0))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short (implode (lit "Label")))))
                                                                [Ident («namespace».Short (implode (lit "v120"))),
                                                                  Ident («namespace».Short (implode (lit "v67"))),
                                                                  Lit (IntLit (int_of_num 0))],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]]]],
                                              Con none
                                                [App (Test (Compare Lt) IntT)
                                                    [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                                  Ident («namespace».Short (implode (lit "v62")))]])])])))),
                      (Pcon (some («namespace».Short (implode (lit "Jumplower"))))
                          [Pvar (implode (lit "v72")), Pvar (implode (lit "v71")), Pvar (implode (lit "v70"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Labasm")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Jumpcmp_1")))))
                                          [Con (some («namespace».Short (implode (lit "Lower")))) [],
                                            Ident («namespace».Short (implode (lit "v72"))),
                                            Con (some («namespace».Short (implode (lit "Reg_1"))))
                                              [Ident («namespace».Short (implode (lit "v71")))],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Lab")))))
                                              [Ident («namespace».Short (implode (lit "v70"))),
                                                Lit (IntLit (int_of_num 0))]],
                                        Lit (IntLit (int_of_num 0)),
                                        Con (some («namespace».Short (implode (lit "[]")))) [],
                                        Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            Con none
                              [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v119")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Alloc")))) [Pvar (implode (lit "v73"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con none
                              [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v119")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                          [Pvar (implode (lit "v76")), Pvar (implode (lit "v75")), Pvar (implode (lit "v74"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con none
                              [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v119")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v77"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Asm")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Asmi")))))
                                          [Con (some («namespace».Short (implode (lit "Jumpreg"))))
                                              [Ident («namespace».Short (implode (lit "v77")))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) [],
                                        Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            Con none
                              [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v119")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Return_1")))) [Pvar (implode (lit "v78"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Asm")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Asmi")))))
                                          [Con (some («namespace».Short (implode (lit "Jumpreg"))))
                                              [Ident («namespace».Short (implode (lit "v78")))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) [],
                                        Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            Con none
                              [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v119")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v79"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Labasm")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Jump_2")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Lab")))))
                                              [Ident («namespace».Short (implode (lit "v120"))),
                                                App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "stack_to_lab_find_lab"))),
                                                        Ident («namespace».Short (implode (lit "v79")))],
                                                    Ident («namespace».Short (implode (lit "v117")))]]],
                                        Lit (IntLit (int_of_num 0)),
                                        Con (some («namespace».Short (implode (lit "[]")))) [],
                                        Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            Con none
                              [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v119")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v80"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Labasm")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Jump_2")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Lab")))))
                                              [Ident («namespace».Short (implode (lit "v120"))),
                                                App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "stack_to_lab_find_lab"))),
                                                        Ident («namespace».Short (implode (lit "v80")))],
                                                    Ident («namespace».Short (implode (lit "v118")))]]],
                                        Lit (IntLit (int_of_num 0)),
                                        Con (some («namespace».Short (implode (lit "[]")))) [],
                                        Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            Con none
                              [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v119")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                          [Pvar (implode (lit "v86")), Pvar (implode (lit "v85")), Pvar (implode (lit "v84")),
                            Pvar (implode (lit "v83")), Pvar (implode (lit "v82")), Pvar (implode (lit "v81"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Labasm")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Locvalue")))))
                                          [Ident («namespace».Short (implode (lit "v81"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Lab")))))
                                              [Ident («namespace».Short (implode (lit "v120"))),
                                                Ident («namespace».Short (implode (lit "v119")))]],
                                        Lit (IntLit (int_of_num 0)),
                                        Con (some («namespace».Short (implode (lit "[]")))) [],
                                        Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Labasm")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Callffi")))))
                                              [Ident («namespace».Short (implode (lit "v86")))],
                                            Lit (IntLit (int_of_num 0)),
                                            Con (some («namespace».Short (implode (lit "[]")))) [],
                                            Lit (IntLit (int_of_num 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Label")))))
                                              [Ident («namespace».Short (implode (lit "v120"))),
                                                Ident («namespace».Short (implode (lit "v119"))),
                                                Lit (IntLit (int_of_num 0))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                            Con none
                              [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                App (Arith ast.Add IntT)
                                  [Ident («namespace».Short (implode (lit "v119"))), Lit (IntLit (int_of_num 1))]]]),
                      (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
                        Con none
                          [Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Asm")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Asmi")))))
                                          [Con (some («namespace».Short (implode (lit "Inst"))))
                                              [Con (some («namespace».Short (implode (lit "Skip")))) []]],
                                        Con (some («namespace».Short (implode (lit "[]")))) [],
                                        Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            Con none
                              [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v119")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                          [Pvar (implode (lit "v89")), Pvar (implode (lit "v88")), Pvar (implode (lit "v87"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Labasm")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Locvalue")))))
                                          [Ident («namespace».Short (implode (lit "v89"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Lab")))))
                                              [Ident («namespace».Short (implode (lit "v88"))),
                                                Ident («namespace».Short (implode (lit "v87")))]],
                                        Lit (IntLit (int_of_num 0)),
                                        Con (some («namespace».Short (implode (lit "[]")))) [],
                                        Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            Con none
                              [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v119")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Install"))))
                          [Pvar (implode (lit "v95")), Pvar (implode (lit "v94")), Pvar (implode (lit "v93")),
                            Pvar (implode (lit "v92")), Pvar (implode (lit "v91")), Pvar (implode (lit "v90"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Labasm")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Locvalue")))))
                                          [Ident («namespace».Short (implode (lit "v90"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Lab")))))
                                              [Ident («namespace».Short (implode (lit "v120"))),
                                                Ident («namespace».Short (implode (lit "v119")))]],
                                        Lit (IntLit (int_of_num 0)),
                                        Con (some («namespace».Short (implode (lit "[]")))) [],
                                        Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Labasm")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Install")))))
                                              [],
                                            Lit (IntLit (int_of_num 0)),
                                            Con (some («namespace».Short (implode (lit "[]")))) [],
                                            Lit (IntLit (int_of_num 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Label")))))
                                              [Ident («namespace».Short (implode (lit "v120"))),
                                                Ident («namespace».Short (implode (lit "v119"))),
                                                Lit (IntLit (int_of_num 0))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                            Con none
                              [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                App (Arith ast.Add IntT)
                                  [Ident («namespace».Short (implode (lit "v119"))), Lit (IntLit (int_of_num 1))]]]),
                      (Pcon (some («namespace».Short (implode (lit "Shmemop"))))
                          [Pvar (implode (lit "v98")), Pvar (implode (lit "v97")), Pvar (implode (lit "v96"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Asm")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Sharemem")))))
                                          [Ident («namespace».Short (implode (lit "v98"))),
                                            Ident («namespace».Short (implode (lit "v97"))),
                                            Ident («namespace».Short (implode (lit "v96")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) [],
                                        Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            Con none
                              [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v119")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                          [Pvar (implode (lit "v100")), Pvar (implode (lit "v99"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con none
                              [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v119")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Rawcall")))) [Pvar (implode (lit "v101"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Labasm")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Jump_2")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Lab")))))
                                              [Ident («namespace».Short (implode (lit "v101"))),
                                                Lit (IntLit (int_of_num 1))]],
                                        Lit (IntLit (int_of_num 0)),
                                        Con (some («namespace».Short (implode (lit "[]")))) [],
                                        Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            Con none
                              [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v119")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Stackalloc")))) [Pvar (implode (lit "v102"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con none
                              [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v119")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Stackfree")))) [Pvar (implode (lit "v103"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con none
                              [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v119")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Stackstore"))))
                          [Pvar (implode (lit "v105")), Pvar (implode (lit "v104"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con none
                              [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v119")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Stackstoreany"))))
                          [Pvar (implode (lit "v107")), Pvar (implode (lit "v106"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con none
                              [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v119")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Stackload"))))
                          [Pvar (implode (lit "v109")), Pvar (implode (lit "v108"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con none
                              [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v119")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Stackloadany"))))
                          [Pvar (implode (lit "v111")), Pvar (implode (lit "v110"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con none
                              [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v119")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Stackgetsize")))) [Pvar (implode (lit "v112"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con none
                              [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v119")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Stacksetsize")))) [Pvar (implode (lit "v113"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con none
                              [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v119")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Bitmapload"))))
                          [Pvar (implode (lit "v115")), Pvar (implode (lit "v114"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con none
                              [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v119")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Halt")))) [Pvar (implode (lit "v116"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "List"))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Labasm")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Halt")))))
                                          [],
                                        Lit (IntLit (int_of_num 0)),
                                        Con (some («namespace».Short (implode (lit "[]")))) [],
                                        Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            Con none
                              [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v119")))]])]))))))]
    (implode (lit "stack_to_lab_flatten"))

/- HOL4: from_stackProg_env_85 = write «stack_to_lab_flatten» stack_to_lab_flatten_v from_stackProg_env_84 -/
def from_stackProg_env_85 : sem_env v :=
  write (implode (lit "stack_to_lab_flatten")) stack_to_lab_flatten_v from_stackProg_env_84

/- HOL4: stack_to_lab_is_seq_v =
  Closure (merge_env from_stackProg_env_85 (merge_env from_labProg_env_280 init_env)) «v67»
    (Mat (Var (Short «v67»))
       [(Pcon (SOME (Short «Skip_1»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Inst_1»)) [Pvar «v1»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Get»)) [Pvar «v3»; Pvar «v2»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Set»)) [Pvar «v5»; Pvar «v4»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Call_1»)) [Pvar «v11»; Pvar «v10»; Pvar «v9»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Seq»)) [Pvar «v13»; Pvar «v12»],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «If»)) [Pvar «v18»; Pvar «v17»; Pvar «v16»; Pvar «v15»; Pvar «v14»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Loop»)) [Pvar «v19»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Jumplower»)) [Pvar «v22»; Pvar «v21»; Pvar «v20»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Alloc»)) [Pvar «v23»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Storeconsts»)) [Pvar «v26»; Pvar «v25»; Pvar «v24»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Raise»)) [Pvar «v27»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Return_1»)) [Pvar «v28»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Break»)) [Pvar «v29»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Continue»)) [Pvar «v30»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Ffi»)) [Pvar «v36»; Pvar «v35»; Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Tick»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Locvalue»)) [Pvar «v39»; Pvar «v38»; Pvar «v37»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Install»)) [Pvar «v45»; Pvar «v44»; Pvar «v43»; Pvar «v42»; Pvar «v41»; Pvar «v40»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Shmemop»)) [Pvar «v48»; Pvar «v47»; Pvar «v46»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v50»; Pvar «v49»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Rawcall»)) [Pvar «v51»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Stackalloc»)) [Pvar «v52»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Stackfree»)) [Pvar «v53»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Stackstore»)) [Pvar «v55»; Pvar «v54»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Stackstoreany»)) [Pvar «v57»; Pvar «v56»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Stackload»)) [Pvar «v59»; Pvar «v58»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Stackloadany»)) [Pvar «v61»; Pvar «v60»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Stackgetsize»)) [Pvar «v62»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Stacksetsize»)) [Pvar «v63»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Bitmapload»)) [Pvar «v65»; Pvar «v64»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Halt»)) [Pvar «v66»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def stack_to_lab_is_seq_v : v :=
  Closure (merge_env from_stackProg_env_85 (merge_env from_labProg_env_280 init_env)) (implode (lit "v67"))
    (Mat (Ident («namespace».Short (implode (lit "v67"))))
      [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v1"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Get")))) [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Set")))) [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
            [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Call_1"))))
            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Seq")))) [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "If"))))
            [Pvar (implode (lit "v18")), Pvar (implode (lit "v17")), Pvar (implode (lit "v16")),
              Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Loop")))) [Pvar (implode (lit "v19"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Jumplower"))))
            [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Alloc")))) [Pvar (implode (lit "v23"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
            [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v27"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Return_1")))) [Pvar (implode (lit "v28"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v29"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v30"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Ffi"))))
            [Pvar (implode (lit "v36")), Pvar (implode (lit "v35")), Pvar (implode (lit "v34")),
              Pvar (implode (lit "v33")), Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
            [Pvar (implode (lit "v39")), Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Install"))))
            [Pvar (implode (lit "v45")), Pvar (implode (lit "v44")), Pvar (implode (lit "v43")),
              Pvar (implode (lit "v42")), Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Shmemop"))))
            [Pvar (implode (lit "v48")), Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
            [Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Rawcall")))) [Pvar (implode (lit "v51"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Stackalloc")))) [Pvar (implode (lit "v52"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Stackfree")))) [Pvar (implode (lit "v53"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Stackstore"))))
            [Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Stackstoreany"))))
            [Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Stackload"))))
            [Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Stackloadany"))))
            [Pvar (implode (lit "v61")), Pvar (implode (lit "v60"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Stackgetsize")))) [Pvar (implode (lit "v62"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Stacksetsize")))) [Pvar (implode (lit "v63"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Bitmapload"))))
            [Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Halt")))) [Pvar (implode (lit "v66"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])

/- HOL4: from_stackProg_env_86 = write «stack_to_lab_is_seq» stack_to_lab_is_seq_v from_stackProg_env_85 -/
def from_stackProg_env_86 : sem_env v :=
  write (implode (lit "stack_to_lab_is_seq")) stack_to_lab_is_seq_v from_stackProg_env_85

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def backend_common_word_num_stubs_v : v := (HOL.Aux.specPick fun x => NUM word_num_stubs x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_stackProg_env_86 (merge_env from_labProg_env_280 init_env))
          (App (Arith ast.Add IntT)
            [App (Arith ast.Add IntT)
                [Ident («namespace».Short (implode (lit "backend_common_stack_num_stubs"))),
                  Lit (IntLit (int_of_num 1))],
              Lit (IntLit (int_of_num 1))])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (App (Arith ast.Add IntT)
              [App (Arith ast.Add IntT)
                  [Ident («namespace».Short (implode (lit "backend_common_stack_num_stubs"))),
                    Lit (IntLit (int_of_num 1))],
                Lit (IntLit (int_of_num 1))]) →
          refs' = [])).val

/- HOL4: from_stackProg_env_87 =
  write «backend_common_word_num_stubs» backend_common_word_num_stubs_v from_stackProg_env_86 -/
def from_stackProg_env_87 : sem_env v :=
  write (implode (lit "backend_common_word_num_stubs")) backend_common_word_num_stubs_v from_stackProg_env_86

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def backend_common_data_num_stubs_v : v := (HOL.Aux.specPick fun x => NUM data_num_stubs x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_stackProg_env_87 (merge_env from_labProg_env_280 init_env))
          (App (Arith ast.Add IntT)
            [App (Arith ast.Add IntT)
                [Ident («namespace».Short (implode (lit "backend_common_word_num_stubs"))),
                  Lit (IntLit (int_of_num 38))],
              Lit (IntLit (int_of_num 23))])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (App (Arith ast.Add IntT)
              [App (Arith ast.Add IntT)
                  [Ident («namespace».Short (implode (lit "backend_common_word_num_stubs"))),
                    Lit (IntLit (int_of_num 38))],
                Lit (IntLit (int_of_num 23))]) →
          refs' = [])).val

/- HOL4: from_stackProg_env_88 =
  write «backend_common_data_num_stubs» backend_common_data_num_stubs_v from_stackProg_env_87 -/
def from_stackProg_env_88 : sem_env v :=
  write (implode (lit "backend_common_data_num_stubs")) backend_common_data_num_stubs_v from_stackProg_env_87

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def bvl_to_bvi_allocglobal_location_v : v := (HOL.Aux.specPick fun x => NUM AllocGlobal_location x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_stackProg_env_88 (merge_env from_labProg_env_280 init_env))
          (Ident («namespace».Short (implode (lit "backend_common_data_num_stubs"))))
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Ident («namespace».Short (implode (lit "backend_common_data_num_stubs")))) → refs' = [])).val

/- HOL4: from_stackProg_env_89 =
  write «bvl_to_bvi_allocglobal_location» bvl_to_bvi_allocglobal_location_v from_stackProg_env_88 -/
def from_stackProg_env_89 : sem_env v :=
  write (implode (lit "bvl_to_bvi_allocglobal_location")) bvl_to_bvi_allocglobal_location_v from_stackProg_env_88

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def bvl_to_bvi_initglobals_location_v : v := (HOL.Aux.specPick fun x => NUM InitGlobals_location x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_stackProg_env_89 (merge_env from_labProg_env_280 init_env))
          (App (Arith ast.Add IntT)
            [Ident («namespace».Short (implode (lit "bvl_to_bvi_allocglobal_location"))),
              Lit (IntLit (int_of_num 1))])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (App (Arith ast.Add IntT)
              [Ident («namespace».Short (implode (lit "bvl_to_bvi_allocglobal_location"))),
                Lit (IntLit (int_of_num 1))]) →
          refs' = [])).val

/- HOL4: from_stackProg_env_90 =
  write «bvl_to_bvi_initglobals_location» bvl_to_bvi_initglobals_location_v from_stackProg_env_89 -/
def from_stackProg_env_90 : sem_env v :=
  write (implode (lit "bvl_to_bvi_initglobals_location")) bvl_to_bvi_initglobals_location_v from_stackProg_env_89

/- HOL4: stack_to_lab_prog_to_section_v =
  Closure (merge_env from_stackProg_env_90 (merge_env from_labProg_env_280 init_env)) «v10»
    (Mat (Var (Short «v10»))
       [(Pcon NONE [Pvar «v9»; Pvar «v8»],
         Mat (Var (Short «v8»))
           [(Pcon NONE [Pvar «v7»; Pvar «v6»],
             Let (SOME «v5»)
               (App Opapp
                  [App Opapp
                     [App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «stack_to_lab_flatten»);
                                  App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]; Var (Short «v7»)];
                            Var (Short «v9»)];
                         App Opapp [App Opapp [Var (Short «stack_alloc_next_lab»); Var (Short «v7»)]; Lit (IntLit 2)]];
                      Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []])
               (Mat (Var (Short «v5»))
                  [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                    Mat (Var (Short «v3»))
                      [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                        Con (SOME (Long «from_labProg» (Short «Section»)))
                          [Var (Short «v9»);
                           App Opapp
                             [Var (Short «append»);
                              Con (SOME (Short «Append»))
                                [Var (Short «v4»);
                                 Con (SOME (Short «List»))
                                   [Con (SOME (Short «::»))
                                      [Con (SOME (Long «from_labProg» (Short «Label»)))
                                         [Var (Short «v9»);
                                          If (App Opapp [Var (Short «stack_to_lab_is_seq»); Var (Short «v7»)])
                                            (Var (Short «v1»)) (Lit (IntLit 1)); Lit (IntLit 0)];
                                       Con (SOME (Short «[]»)) []]]]]; Var (Short «v6»)])])]))])]) -/
def stack_to_lab_prog_to_section_v : v :=
  Closure (merge_env from_stackProg_env_90 (merge_env from_labProg_env_280 init_env)) (implode (lit "v10"))
    (Mat (Ident («namespace».Short (implode (lit "v10"))))
      [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
          Mat (Ident («namespace».Short (implode (lit "v8"))))
            [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                Let (some (implode (lit "v5")))
                  (App Opapp
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "stack_to_lab_flatten"))),
                                          App (Test (Compare Leq) IntT)
                                            [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                                      Ident («namespace».Short (implode (lit "v7")))],
                                  Ident («namespace».Short (implode (lit "v9")))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "stack_alloc_next_lab"))),
                                      Ident («namespace».Short (implode (lit "v7")))],
                                  Lit (IntLit (int_of_num 2))]],
                          Con (some («namespace».Short (implode (lit "[]")))) []],
                      Con (some («namespace».Short (implode (lit "[]")))) []])
                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "Section")))))
                                [Ident («namespace».Short (implode (lit "v9"))),
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "append"))),
                                      Con (some («namespace».Short (implode (lit "Append"))))
                                        [Ident («namespace».Short (implode (lit "v4"))),
                                          Con (some («namespace».Short (implode (lit "List"))))
                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_labProg"))
                                                        («namespace».Short (implode (lit "Label")))))
                                                    [Ident («namespace».Short (implode (lit "v9"))),
                                                      ast.If
                                                        (App Opapp
                                                          [Ident
                                                              («namespace».Short (implode (lit "stack_to_lab_is_seq"))),
                                                            Ident («namespace».Short (implode (lit "v7")))])
                                                        (Ident («namespace».Short (implode (lit "v1"))))
                                                        (Lit (IntLit (int_of_num 1))),
                                                      Lit (IntLit (int_of_num 0))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                  Ident («namespace».Short (implode (lit "v6")))])])]))])])

/- HOL4: from_stackProg_env_91 =
  write «stack_to_lab_prog_to_section» stack_to_lab_prog_to_section_v from_stackProg_env_90 -/
def from_stackProg_env_91 : sem_env v :=
  write (implode (lit "stack_to_lab_prog_to_section")) stack_to_lab_prog_to_section_v from_stackProg_env_90

/- HOL4: stack_to_lab_compile_v =
  Closure (merge_env from_stackProg_env_91 (merge_env from_labProg_env_280 init_env)) «v7»
    (Fun «v6»
       (Fun «v8»
          (Fun «v9»
             (Fun «v5»
                (Fun «v10»
                   (Fun «v11»
                      (Let (SOME «v4») (App Opapp [Var (Short «stack_rawcall_compile»); Var (Short «v11»)])
                         (Let (SOME «v3»)
                            (App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «stack_alloc_compile»); Var (Short «v7»)]; Var (Short «v8»)];
                                Var (Short «v4»)])
                            (Let (SOME «v2»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp
                                                 [App Opapp
                                                    [App Opapp [Var (Short «stack_remove_compile»); Var (Short «v7»)];
                                                     App Opapp
                                                       [Var
                                                          (Long «from_labProg»
                                                             (Short «stack_to_lab_recordtypeconfigseldefjump»));
                                                        Var (Short «v6»)]]; Var (Short «v10»)];
                                               App Opapp
                                                 [Var (Short «stack_to_lab_is_gen_gc»);
                                                  App Opapp
                                                    [Var
                                                       (Long «from_labProg»
                                                          (Short «data_to_word_recordtypeconfigseldefgc_kind»));
                                                     Var (Short «v8»)]]]; Var (Short «v9»)]; Var (Short «v5»)];
                                      Var (Short «bvl_to_bvi_initglobals_location»)]; Var (Short «v3»)])
                               (Let (SOME «v1»)
                                  (App Opapp
                                     [App Opapp
                                        [Var (Short «stack_names_compile»);
                                         App Opapp
                                           [Var
                                              (Long «from_labProg»
                                                 (Short «stack_to_lab_recordtypeconfigseldefreg_names»));
                                            Var (Short «v6»)]]; Var (Short «v2»)])
                                  (App Opapp
                                     [App Opapp
                                        [Var (Long «List» (Short «map»)); Var (Short «stack_to_lab_prog_to_section»)];
                                      Var (Short «v1»)]))))))))))) -/
def stack_to_lab_compile_v : v :=
  Closure (merge_env from_stackProg_env_91 (merge_env from_labProg_env_280 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v6"))
      (Fun (implode (lit "v8"))
        (Fun (implode (lit "v9"))
          (Fun (implode (lit "v5"))
            (Fun (implode (lit "v10"))
              (Fun (implode (lit "v11"))
                (Let (some (implode (lit "v4")))
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "stack_rawcall_compile"))),
                      Ident («namespace».Short (implode (lit "v11")))])
                  (Let (some (implode (lit "v3")))
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "stack_alloc_compile"))),
                                Ident («namespace».Short (implode (lit "v7")))],
                            Ident («namespace».Short (implode (lit "v8")))],
                        Ident («namespace».Short (implode (lit "v4")))])
                    (Let (some (implode (lit "v2")))
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "stack_remove_compile"))),
                                                      Ident («namespace».Short (implode (lit "v7")))],
                                                  App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short
                                                            (implode (lit "stack_to_lab_recordtypeconfigseldefjump")))),
                                                      Ident («namespace».Short (implode (lit "v6")))]],
                                              Ident («namespace».Short (implode (lit "v10")))],
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "stack_to_lab_is_gen_gc"))),
                                              App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short
                                                        (implode (lit "data_to_word_recordtypeconfigseldefgc_kind")))),
                                                  Ident («namespace».Short (implode (lit "v8")))]]],
                                      Ident («namespace».Short (implode (lit "v9")))],
                                  Ident («namespace».Short (implode (lit "v5")))],
                              Ident («namespace».Short (implode (lit "bvl_to_bvi_initglobals_location")))],
                          Ident («namespace».Short (implode (lit "v3")))])
                      (Let (some (implode (lit "v1")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "stack_names_compile"))),
                                App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short
                                          (implode (lit "stack_to_lab_recordtypeconfigseldefreg_names")))),
                                    Ident («namespace».Short (implode (lit "v6")))]],
                            Ident («namespace».Short (implode (lit "v2")))])
                        (App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                Ident («namespace».Short (implode (lit "stack_to_lab_prog_to_section")))],
                            Ident («namespace».Short (implode (lit "v1")))])))))))))))

/- HOL4: from_stackProg_env_92 = write «stack_to_lab_compile» stack_to_lab_compile_v from_stackProg_env_91 -/
def from_stackProg_env_92 : sem_env v :=
  write (implode (lit "stack_to_lab_compile")) stack_to_lab_compile_v from_stackProg_env_91

/- HOL4: stack_to_lab_compile_no_stubs_v =
  Closure (merge_env from_stackProg_env_92 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
             (Fun «v6»
                (Fun «v5»
                   (App Opapp
                      [App Opapp [Var (Long «List» (Short «map»)); Var (Short «stack_to_lab_prog_to_section»)];
                       App Opapp
                         [App Opapp [Var (Short «stack_names_compile»); Var (Short «v2»)];
                          App Opapp
                            [App Opapp
                               [Var (Long «List» (Short «map»));
                                App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «stack_remove_prog_comp»); Var (Short «v1»)];
                                         Var (Short «v3»)]; Var (Short «v4»)]; Var (Short «v6»)]];
                             App Opapp
                               [App Opapp [Var (Long «List» (Short «map»)); Var (Short «stack_alloc_prog_comp»)];
                                Var (Short «v5»)]]]])))))) -/
def stack_to_lab_compile_no_stubs_v : v :=
  Closure (merge_env from_stackProg_env_92 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
          (Fun (implode (lit "v6"))
            (Fun (implode (lit "v5"))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                      Ident («namespace».Short (implode (lit "stack_to_lab_prog_to_section")))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "stack_names_compile"))),
                          Ident («namespace».Short (implode (lit "v2")))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "stack_remove_prog_comp"))),
                                              Ident («namespace».Short (implode (lit "v1")))],
                                          Ident («namespace».Short (implode (lit "v3")))],
                                      Ident («namespace».Short (implode (lit "v4")))],
                                  Ident («namespace».Short (implode (lit "v6")))]],
                          App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                  Ident («namespace».Short (implode (lit "stack_alloc_prog_comp")))],
                              Ident («namespace».Short (implode (lit "v5")))]]]]))))))

/- HOL4: from_stackProg_env_93 =
  write «stack_to_lab_compile_no_stubs» stack_to_lab_compile_no_stubs_v from_stackProg_env_92 -/
def from_stackProg_env_93 : sem_env v :=
  write (implode (lit "stack_to_lab_compile_no_stubs")) stack_to_lab_compile_no_stubs_v from_stackProg_env_92

/- HOL4: backend_from_stack_v =
  Closure (merge_env from_stackProg_env_93 (merge_env from_labProg_env_280 init_env)) «v2»
    (Fun «v4»
       (Fun «v5»
          (Fun «v3»
             (Let (SOME «v1»)
                (App Opapp
                   [App Opapp
                      [App Opapp
                         [App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp
                                     [Var (Short «stack_to_lab_compile»);
                                      App Opapp
                                        [Var (Long «from_labProg» (Short «asm_arch_wordsize»));
                                         App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v2»)]]];
                                   App Opapp
                                     [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldefstack_conf»));
                                      Var (Short «v4»)]];
                                App Opapp
                                  [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldefdata_conf»));
                                   Var (Short «v4»)]];
                             Let (SOME «k»)
                               (App (Arith Sub IntT)
                                  [App (Arith Mul IntT)
                                     [Lit (IntLit 2);
                                      App Opapp
                                        [App Opapp
                                           [Var (Short «min»);
                                            App (Arith (Div RoundDown) IntT)
                                              [App Opapp
                                                 [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                                                  App Opapp
                                                    [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                     App Opapp
                                                       [Var (Long «from_labProg» (Short «asm_arch_wordsize»));
                                                        App Opapp
                                                          [Var (Short «recordtypeasm_configseldefisa»);
                                                           Var (Short «v2»)]]]];
                                               App Opapp
                                                 [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                                                  App Opapp
                                                    [Var (Short «data_to_word_shift_length»);
                                                     App Opapp
                                                       [Var
                                                          (Long «from_labProg»
                                                             (Short «backend_recordtypeconfigseldefdata_conf»));
                                                        Var (Short «v4»)]]]]];
                                         App (Arith (Div RoundDown) IntT)
                                           [App Opapp
                                              [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                                               App Opapp
                                                 [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                  App Opapp
                                                    [Var (Long «from_labProg» (Short «asm_arch_wordsize»));
                                                     App Opapp
                                                       [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v2»)]]]];
                                            App Opapp
                                              [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                                               App (Arith Add IntT)
                                                 [If
                                                    (App (Test Equal IntT)
                                                       [App Opapp
                                                          [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                           App Opapp
                                                             [Var (Long «from_labProg» (Short «asm_arch_wordsize»));
                                                              App Opapp
                                                                [Var (Short «recordtypeasm_configseldefisa»);
                                                                 Var (Short «v2»)]]]; Lit (IntLit 32)]) (Lit (IntLit 2))
                                                    (Lit (IntLit 3)); Lit (IntLit 1)]]]]]; Lit (IntLit 1)])
                               (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                  (Var (Short «k»)))];
                          Let (SOME «k»)
                            (App (Arith Sub IntT)
                               [App Opapp [Var (Short «recordtypeasm_configseldefreg_count»); Var (Short «v2»)];
                                App (Arith Add IntT)
                                  [App Opapp
                                     [Var (Long «List» (Short «length»));
                                      App Opapp [Var (Short «recordtypeasm_configseldefavoid_regs»); Var (Short «v2»)]];
                                   Lit (IntLit 3)]])
                            (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                               (Var (Short «k»)))];
                       App Opapp [Var (Short «recordtypeasm_configseldefaddr_offset»); Var (Short «v2»)]];
                    Var (Short «v5»)])
                (App Opapp
                   [App Opapp
                      [App Opapp
                         [App Opapp [Var (Long «from_labProg» (Short «backend_from_lab»)); Var (Short «v2»)];
                          Var (Short «v4»)]; Var (Short «v1»)]; Var (Short «v3»)]))))) -/
def backend_from_stack_v : v :=
  Closure (merge_env from_stackProg_env_93 (merge_env from_labProg_env_280 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v5"))
        (Fun (implode (lit "v3"))
          (Let (some (implode (lit "v1")))
            (App Opapp
              [App Opapp
                  [App Opapp
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "stack_to_lab_compile"))),
                                        App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short (implode (lit "asm_arch_wordsize")))),
                                            App Opapp
                                              [Ident
                                                  («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                                                Ident («namespace».Short (implode (lit "v2")))]]],
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_labProg"))
                                            («namespace».Short
                                              (implode (lit "backend_recordtypeconfigseldefstack_conf")))),
                                        Ident («namespace».Short (implode (lit "v4")))]],
                                App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "backend_recordtypeconfigseldefdata_conf")))),
                                    Ident («namespace».Short (implode (lit "v4")))]],
                            Let (some (implode (lit "k")))
                              (App (Arith ast.Sub IntT)
                                [App (Arith ast.Mul IntT)
                                    [Lit (IntLit (int_of_num 2)),
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "min"))),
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
                                                                    (implode (lit "asm_arch_wordsize")))),
                                                              App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "recordtypeasm_configseldefisa"))),
                                                                  Ident («namespace».Short (implode (lit "v2")))]]]],
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "exp"))),
                                                          Lit (IntLit (int_of_num 2))],
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "data_to_word_shift_length"))),
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_labProg"))
                                                                  («namespace».Short
                                                                    (implode
                                                                      (lit
                                                                        "backend_recordtypeconfigseldefdata_conf")))),
                                                              Ident («namespace».Short (implode (lit "v4")))]]]]],
                                          App (Arith (ast.Div RoundDown) IntT)
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "exp"))),
                                                      Lit (IntLit (int_of_num 2))],
                                                  App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short (implode (lit "asm_arch_width_bits")))),
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short (implode (lit "asm_arch_wordsize")))),
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "recordtypeasm_configseldefisa"))),
                                                              Ident («namespace».Short (implode (lit "v2")))]]]],
                                              App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "exp"))),
                                                      Lit (IntLit (int_of_num 2))],
                                                  App (Arith ast.Add IntT)
                                                    [ast.If
                                                        (App (Test ast.Equal IntT)
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode (lit "asm_arch_width_bits")))),
                                                                App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "from_labProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "asm_arch_wordsize")))),
                                                                    App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit "recordtypeasm_configseldefisa"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v2")))]]],
                                                            Lit (IntLit (int_of_num 32))])
                                                        (Lit (IntLit (int_of_num 2))) (Lit (IntLit (int_of_num 3))),
                                                      Lit (IntLit (int_of_num 1))]]]]],
                                  Lit (IntLit (int_of_num 1))])
                              (ast.If
                                (App (Test (Compare Lt) IntT)
                                  [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                        Let (some (implode (lit "k")))
                          (App (Arith ast.Sub IntT)
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefreg_count"))),
                                  Ident («namespace».Short (implode (lit "v2")))],
                              App (Arith ast.Add IntT)
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "length")))),
                                      App Opapp
                                        [Ident
                                            («namespace».Short (implode (lit "recordtypeasm_configseldefavoid_regs"))),
                                          Ident («namespace».Short (implode (lit "v2")))]],
                                  Lit (IntLit (int_of_num 3))]])
                          (ast.If
                            (App (Test (Compare Lt) IntT)
                              [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                            (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefaddr_offset"))),
                        Ident («namespace».Short (implode (lit "v2")))]],
                Ident («namespace».Short (implode (lit "v5")))])
            (App Opapp
              [App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "backend_from_lab")))),
                            Ident («namespace».Short (implode (lit "v2")))],
                        Ident («namespace».Short (implode (lit "v4")))],
                    Ident («namespace».Short (implode (lit "v1")))],
                Ident («namespace».Short (implode (lit "v3")))])))))

/- HOL4: from_stackProg_env_94 = write «backend_from_stack» backend_from_stack_v from_stackProg_env_93 -/
def from_stackProg_env_94 : sem_env v :=
  write (implode (lit "backend_from_stack")) backend_from_stack_v from_stackProg_env_93

/- HOL4: preslang_store_name_to_display_v =
  Closure (merge_env from_stackProg_env_94 (merge_env from_labProg_env_280 init_env)) «v2»
    (Mat (Var (Short «v2»))
       [(Pcon (SOME (Short «Nextfree»)) [],
         App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «NextFree»)]);
        (Pcon (SOME (Short «Endofheap»)) [],
         App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «EndOfHeap»)]);
        (Pcon (SOME (Short «Triggergc»)) [],
         App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «TriggerGC»)]);
        (Pcon (SOME (Short «Heaplength»)) [],
         App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «HeapLength»)]);
        (Pcon (SOME (Short «Progstart»)) [],
         App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «ProgStart»)]);
        (Pcon (SOME (Short «Bitmapbase»)) [],
         App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «BitmapBase»)]);
        (Pcon (SOME (Short «Currheap»)) [],
         App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «CurrHeap»)]);
        (Pcon (SOME (Short «Otherheap»)) [],
         App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «OtherHeap»)]);
        (Pcon (SOME (Short «Allocsize»)) [],
         App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «AllocSize»)]);
        (Pcon (SOME (Short «Globals»)) [],
         App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «Globals»)]);
        (Pcon (SOME (Short «Globreal»)) [],
         App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «GlobReal»)]);
        (Pcon (SOME (Short «Handler»)) [],
         App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «Handler»)]);
        (Pcon (SOME (Short «Genstart»)) [],
         App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «GenStart»)]);
        (Pcon (SOME (Short «Codebuffer»)) [],
         App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «CodeBuffer»)]);
        (Pcon (SOME (Short «Codebufferend»)) [],
         App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «CodeBufferEnd»)]);
        (Pcon (SOME (Short «Bitmapbuffer»)) [],
         App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «BitmapBuffer»)]);
        (Pcon (SOME (Short «Bitmapbufferend»)) [],
         App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «BitmapBufferEnd»)]);
        (Pcon (SOME (Short «Temp»)) [Pvar «v1»],
         App Opapp
           [App Opapp [Var (Long «from_labProg» (Short «preslang_item_with_word»)); Lit (StrLit «Temp»)];
            App (FromTo (WordT W8) IntT) [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v1»); Lit (Word8 3w)]]])]) -/
def preslang_store_name_to_display_v : v :=
  Closure (merge_env from_stackProg_env_94 (merge_env from_labProg_env_280 init_env)) (implode (lit "v2"))
    (Mat (Ident («namespace».Short (implode (lit "v2"))))
      [(Pcon (some («namespace».Short (implode (lit "Nextfree")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "NextFree")))]),
        (Pcon (some («namespace».Short (implode (lit "Endofheap")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "EndOfHeap")))]),
        (Pcon (some («namespace».Short (implode (lit "Triggergc")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "TriggerGC")))]),
        (Pcon (some («namespace».Short (implode (lit "Heaplength")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "HeapLength")))]),
        (Pcon (some («namespace».Short (implode (lit "Progstart")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "ProgStart")))]),
        (Pcon (some («namespace».Short (implode (lit "Bitmapbase")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "BitmapBase")))]),
        (Pcon (some («namespace».Short (implode (lit "Currheap")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "CurrHeap")))]),
        (Pcon (some («namespace».Short (implode (lit "Otherheap")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "OtherHeap")))]),
        (Pcon (some («namespace».Short (implode (lit "Allocsize")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "AllocSize")))]),
        (Pcon (some («namespace».Short (implode (lit "Globals")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "Globals")))]),
        (Pcon (some («namespace».Short (implode (lit "Globreal")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "GlobReal")))]),
        (Pcon (some («namespace».Short (implode (lit "Handler")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "Handler")))]),
        (Pcon (some («namespace».Short (implode (lit "Genstart")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "GenStart")))]),
        (Pcon (some («namespace».Short (implode (lit "Codebuffer")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "CodeBuffer")))]),
        (Pcon (some («namespace».Short (implode (lit "Codebufferend")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "CodeBufferEnd")))]),
        (Pcon (some («namespace».Short (implode (lit "Bitmapbuffer")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "BitmapBuffer")))]),
        (Pcon (some («namespace».Short (implode (lit "Bitmapbufferend")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "BitmapBufferEnd")))]),
        (Pcon (some («namespace».Short (implode (lit "Temp")))) [Pvar (implode (lit "v1"))],
          App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "preslang_item_with_word")))),
                  Lit (StrLit (implode (lit "Temp")))],
              App (FromTo (WordT W8) IntT)
                [App (Arith (Shift Lsr) (WordT W8))
                    [Ident («namespace».Short (implode (lit "v1"))), Lit (Word8 (n2w 3))]]])])

/- HOL4: from_stackProg_env_95 =
  write «preslang_store_name_to_display» preslang_store_name_to_display_v from_stackProg_env_94 -/
def from_stackProg_env_95 : sem_env v :=
  write (implode (lit "preslang_store_name_to_display")) preslang_store_name_to_display_v from_stackProg_env_94

/- HOL4: preslang_stack_seqs_v =
  Recclosure (merge_env from_stackProg_env_95 (merge_env from_labProg_env_280 init_env))
    [(«preslang_stack_seqs»,«v67»,
      Mat (Var (Short «v67»))
        [(Pcon (SOME (Short «Skip_1»)) [],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Inst_1»)) [Pvar «v1»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Get»)) [Pvar «v3»; Pvar «v2»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Set»)) [Pvar «v5»; Pvar «v4»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Call_1»)) [Pvar «v11»; Pvar «v10»; Pvar «v9»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Seq»)) [Pvar «v13»; Pvar «v12»],
          Con (SOME (Short «Append»))
            [App Opapp [Var (Short «preslang_stack_seqs»); Var (Short «v13»)];
             App Opapp [Var (Short «preslang_stack_seqs»); Var (Short «v12»)]]);
         (Pcon (SOME (Short «If»)) [Pvar «v18»; Pvar «v17»; Pvar «v16»; Pvar «v15»; Pvar «v14»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Loop»)) [Pvar «v19»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Jumplower»)) [Pvar «v22»; Pvar «v21»; Pvar «v20»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Alloc»)) [Pvar «v23»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Storeconsts»)) [Pvar «v26»; Pvar «v25»; Pvar «v24»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Raise»)) [Pvar «v27»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Return_1»)) [Pvar «v28»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Break»)) [Pvar «v29»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Continue»)) [Pvar «v30»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Ffi»)) [Pvar «v36»; Pvar «v35»; Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Tick»)) [],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Locvalue»)) [Pvar «v39»; Pvar «v38»; Pvar «v37»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Install»)) [Pvar «v45»; Pvar «v44»; Pvar «v43»; Pvar «v42»; Pvar «v41»; Pvar «v40»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Shmemop»)) [Pvar «v48»; Pvar «v47»; Pvar «v46»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v50»; Pvar «v49»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Rawcall»)) [Pvar «v51»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Stackalloc»)) [Pvar «v52»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Stackfree»)) [Pvar «v53»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Stackstore»)) [Pvar «v55»; Pvar «v54»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Stackstoreany»)) [Pvar «v57»; Pvar «v56»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Stackload»)) [Pvar «v59»; Pvar «v58»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Stackloadany»)) [Pvar «v61»; Pvar «v60»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Stackgetsize»)) [Pvar «v62»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Stacksetsize»)) [Pvar «v63»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Bitmapload»)) [Pvar «v65»; Pvar «v64»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Halt»)) [Pvar «v66»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v67»); Con (SOME (Short «[]»)) []]])])]
    «preslang_stack_seqs» -/
def preslang_stack_seqs_v : v :=
  Recclosure (merge_env from_stackProg_env_95 (merge_env from_labProg_env_280 init_env))
    [(implode (lit "preslang_stack_seqs"), implode (lit "v67"),
        Mat (Ident («namespace».Short (implode (lit "v67"))))
          [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Get"))))
                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Set"))))
                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Seq"))))
                [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
              Con (some («namespace».Short (implode (lit "Append"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "preslang_stack_seqs"))),
                      Ident («namespace».Short (implode (lit "v13")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "preslang_stack_seqs"))),
                      Ident («namespace».Short (implode (lit "v12")))]]),
            (Pcon (some («namespace».Short (implode (lit "If"))))
                [Pvar (implode (lit "v18")), Pvar (implode (lit "v17")), Pvar (implode (lit "v16")),
                  Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Loop")))) [Pvar (implode (lit "v19"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Jumplower"))))
                [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Alloc")))) [Pvar (implode (lit "v23"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v27"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Return_1")))) [Pvar (implode (lit "v28"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v29"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v30"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                [Pvar (implode (lit "v36")), Pvar (implode (lit "v35")), Pvar (implode (lit "v34")),
                  Pvar (implode (lit "v33")), Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                [Pvar (implode (lit "v39")), Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Install"))))
                [Pvar (implode (lit "v45")), Pvar (implode (lit "v44")), Pvar (implode (lit "v43")),
                  Pvar (implode (lit "v42")), Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Shmemop"))))
                [Pvar (implode (lit "v48")), Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                [Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Rawcall")))) [Pvar (implode (lit "v51"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Stackalloc")))) [Pvar (implode (lit "v52"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Stackfree")))) [Pvar (implode (lit "v53"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Stackstore"))))
                [Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Stackstoreany"))))
                [Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Stackload"))))
                [Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Stackloadany"))))
                [Pvar (implode (lit "v61")), Pvar (implode (lit "v60"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Stackgetsize")))) [Pvar (implode (lit "v62"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Stacksetsize")))) [Pvar (implode (lit "v63"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Bitmapload"))))
                [Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Halt")))) [Pvar (implode (lit "v66"))],
              Con (some («namespace».Short (implode (lit "List"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v67"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]])])]
    (implode (lit "preslang_stack_seqs"))

/- HOL4: from_stackProg_env_96 = write «preslang_stack_seqs» preslang_stack_seqs_v from_stackProg_env_95 -/
def from_stackProg_env_96 : sem_env v :=
  write (implode (lit "preslang_stack_seqs")) preslang_stack_seqs_v from_stackProg_env_95

/- HOL4: preslang_stack_prog_to_display_v =
  Recclosure (merge_env from_stackProg_env_96 (merge_env from_labProg_env_280 init_env))
    [(«preslang_stack_prog_to_display»,«v82»,
      Fun «v83»
        (Fun «v84»
           (If (App (Test Equal IntT) [Var (Short «v82»); Lit (IntLit 0)])
              (App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «...»)])
              (Mat (Var (Short «v84»))
                 [(Pcon (SOME (Short «Skip_1»)) [],
                   App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «skip»)]);
                  (Pcon (SOME (Short «Inst_1»)) [Pvar «v1»],
                   App Opapp [Var (Long «from_labProg» (Short «preslang_asm_inst_to_display»)); Var (Short «v1»)]);
                  (Pcon (SOME (Short «Get»)) [Pvar «v3»; Pvar «v2»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v3»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «<-»)];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Short «preslang_store_name_to_display»); Var (Short «v2»)];
                               Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Set»)) [Pvar «v5»; Pvar «v4»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [App Opapp [Var (Short «preslang_store_name_to_display»); Var (Short «v5»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «<-»)];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v4»)];
                               Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v7»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «:=»)];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «CurrHeap»)];
                               Con (SOME (Short «::»))
                                 [App Opapp
                                    [Var (Long «from_labProg» (Short «preslang_asm_binop_to_display»));
                                     Var (Short «v8»)];
                                  Con (SOME (Short «::»))
                                    [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v6»)];
                                     Con (SOME (Short «[]»)) []]]]]]]);
                  (Pcon (SOME (Short «Call_1»)) [Pvar «v25»; Pvar «v24»; Pvar «v23»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «call»);
                      Con (SOME (Short «::»))
                        [Mat (Var (Short «v25»))
                           [(Pcon (SOME (Short «None»)) [],
                             App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «tail»)]);
                            (Pcon (SOME (Short «Some»)) [Pvar «v15»],
                             Mat (Var (Short «v15»))
                               [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                                 Mat (Var (Short «v13»))
                                   [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                                     Mat (Var (Short «v11»))
                                       [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                                         Con (SOME (Long «explorerProg» (Short «Item»)))
                                           [Con (SOME (Short «None»)) []; Lit (StrLit «returning»);
                                            Con (SOME (Short «::»))
                                              [App Opapp
                                                 [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v12»)];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «explorerProg» (Short «String_1»)))
                                                    [App Opapp
                                                       [App Opapp
                                                          [Var (Long «explorerProg» (Short «attach_name»));
                                                           Var (Short «v83»)];
                                                        Con (SOME (Short «Some»)) [Var (Short «v10»)]]];
                                                  Con (SOME (Short «::»))
                                                    [App Opapp
                                                       [Var (Long «explorerProg» (Short «num_to_display»));
                                                        Var (Short «v9»)];
                                                     Con (SOME (Short «::»))
                                                       [App Opapp
                                                          [App Opapp
                                                             [App Opapp
                                                                [Var (Short «preslang_stack_prog_to_display»);
                                                                 Let (SOME «k»)
                                                                   (App (Arith Sub IntT)
                                                                      [Var (Short «v82»); Lit (IntLit 1)])
                                                                   (If
                                                                      (App (Test (Compare Lt) IntT)
                                                                         [Var (Short «k»); Lit (IntLit 0)])
                                                                      (Lit (IntLit 0)) (Var (Short «k»)))];
                                                              Var (Short «v83»)]; Var (Short «v14»)];
                                                        Con (SOME (Short «[]»)) []]]]]])])])])];
                         Con (SOME (Short «::»))
                           [Mat (Var (Short «v24»))
                              [(Pcon (SOME (Short «Inl»)) [Pvar «v16»],
                                Con (SOME (Long «explorerProg» (Short «Item»)))
                                  [Con (SOME (Short «None»)) []; Lit (StrLit «direct»);
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «String_1»)))
                                        [App Opapp
                                           [App Opapp
                                              [Var (Long «explorerProg» (Short «attach_name»)); Var (Short «v83»)];
                                            Con (SOME (Short «Some»)) [Var (Short «v16»)]]]; Con (SOME (Short «[]»)) []]]);
                               (Pcon (SOME (Short «Inr»)) [Pvar «v17»],
                                App Opapp
                                  [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «reg»)];
                                   Var (Short «v17»)])];
                            Con (SOME (Short «::»))
                              [Mat (Var (Short «v23»))
                                 [(Pcon (SOME (Short «None»)) [],
                                   App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «no_handler»)]);
                                  (Pcon (SOME (Short «Some»)) [Pvar «v22»],
                                   Mat (Var (Short «v22»))
                                     [(Pcon NONE [Pvar «v21»; Pvar «v20»],
                                       Mat (Var (Short «v20»))
                                         [(Pcon NONE [Pvar «v19»; Pvar «v18»],
                                           Con (SOME (Long «explorerProg» (Short «Item»)))
                                             [Con (SOME (Short «None»)) []; Lit (StrLit «handler»);
                                              Con (SOME (Short «::»))
                                                [Con (SOME (Long «explorerProg» (Short «String_1»)))
                                                   [App Opapp
                                                      [App Opapp
                                                         [Var (Long «explorerProg» (Short «attach_name»));
                                                          Var (Short «v83»)];
                                                       Con (SOME (Short «Some»)) [Var (Short «v19»)]]];
                                                 Con (SOME (Short «::»))
                                                   [App Opapp
                                                      [Var (Long «explorerProg» (Short «num_to_display»));
                                                       Var (Short «v18»)];
                                                    Con (SOME (Short «::»))
                                                      [App Opapp
                                                         [App Opapp
                                                            [App Opapp
                                                               [Var (Short «preslang_stack_prog_to_display»);
                                                                Let (SOME «k»)
                                                                  (App (Arith Sub IntT)
                                                                     [Var (Short «v82»); Lit (IntLit 1)])
                                                                  (If
                                                                     (App (Test (Compare Lt) IntT)
                                                                        [Var (Short «k»); Lit (IntLit 0)])
                                                                     (Lit (IntLit 0)) (Var (Short «k»)))];
                                                             Var (Short «v83»)]; Var (Short «v21»)];
                                                       Con (SOME (Short «[]»)) []]]]])])])]; Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Seq»)) [Pvar «v28»; Pvar «v27»],
                   Let (SOME «v26»)
                     (App Opapp
                        [Var (Short «append»);
                         Con (SOME (Short «Append»))
                           [App Opapp [Var (Short «preslang_stack_seqs»); Var (Short «v28»)];
                            App Opapp [Var (Short «preslang_stack_seqs»); Var (Short «v27»)]]])
                     (App Opapp
                        [App Opapp [Var (Long «explorerProg» (Short «separate_lines»)); Lit (StrLit «seq»)];
                         App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «preslang_stack_prog_to_display_list»);
                                  Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v82»); Lit (IntLit 1)])
                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                       (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v83»)]; Var (Short «v26»)]]));
                  (Pcon (SOME (Short «If»)) [Pvar «v33»; Pvar «v32»; Pvar «v31»; Pvar «v30»; Pvar «v29»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «if»);
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «Tuple»)))
                           [Con (SOME (Short «::»))
                              [App Opapp
                                 [Var (Long «from_labProg» (Short «preslang_asm_cmp_to_display»)); Var (Short «v33»)];
                               Con (SOME (Short «::»))
                                 [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v32»)];
                                  Con (SOME (Short «::»))
                                    [App Opapp
                                       [Var (Long «from_labProg» (Short «preslang_asm_reg_imm_to_display»));
                                        Var (Short «v31»)]; Con (SOME (Short «[]»)) []]]]];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [Var (Short «preslang_stack_prog_to_display»);
                                     Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v82»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v83»)]; Var (Short «v30»)];
                            Con (SOME (Short «::»))
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [Var (Short «preslang_stack_prog_to_display»);
                                        Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v82»); Lit (IntLit 1)])
                                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                             (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v83»)];
                                  Var (Short «v29»)]; Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Loop»)) [Pvar «v34»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «loop»);
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «preslang_stack_prog_to_display»);
                                  Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v82»); Lit (IntLit 1)])
                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                       (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v83»)]; Var (Short «v34»)];
                         Con (SOME (Short «[]»)) []]]);
                  (Pcon (SOME (Short «Jumplower»)) [Pvar «v37»; Pvar «v36»; Pvar «v35»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «jump_lower»)];
                      Con (SOME (Short «::»))
                        [Var (Short «v37»);
                         Con (SOME (Short «::»))
                           [Var (Short «v36»); Con (SOME (Short «::»)) [Var (Short «v35»); Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Alloc»)) [Pvar «v38»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «alloc»)];
                      Var (Short «v38»)]);
                  (Pcon (SOME (Short «Storeconsts»)) [Pvar «v41»; Pvar «v40»; Pvar «v39»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «store_consts»)];
                      Con (SOME (Short «::»))
                        [Var (Short «v41»); Con (SOME (Short «::»)) [Var (Short «v40»); Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «Raise»)) [Pvar «v42»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «raise»)];
                      Var (Short «v42»)]);
                  (Pcon (SOME (Short «Return_1»)) [Pvar «v43»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «return»)];
                      Var (Short «v43»)]);
                  (Pcon (SOME (Short «Break»)) [Pvar «v44»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «break»)];
                      Var (Short «v44»)]);
                  (Pcon (SOME (Short «Continue»)) [Pvar «v45»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «continue»)];
                      Var (Short «v45»)]);
                  (Pcon (SOME (Short «Ffi»)) [Pvar «v51»; Pvar «v50»; Pvar «v49»; Pvar «v48»; Pvar «v47»; Pvar «v46»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «ffi»);
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «String_1»))) [Var (Short «v51»)];
                         App Opapp
                           [App Opapp
                              [Var (Long «List» (Short «map»)); Var (Long «explorerProg» (Short «num_to_display»))];
                            Con (SOME (Short «::»))
                              [Var (Short «v50»);
                               Con (SOME (Short «::»))
                                 [Var (Short «v49»);
                                  Con (SOME (Short «::»))
                                    [Var (Short «v48»);
                                     Con (SOME (Short «::»))
                                       [Var (Short «v47»);
                                        Con (SOME (Short «::»)) [Var (Short «v46»); Con (SOME (Short «[]»)) []]]]]]]]]);
                  (Pcon (SOME (Short «Tick»)) [],
                   App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «tick»)]);
                  (Pcon (SOME (Short «Locvalue»)) [Pvar «v54»; Pvar «v53»; Pvar «v52»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «loc_value»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v54»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «String_1»)))
                              [App Opapp
                                 [App Opapp [Var (Long «explorerProg» (Short «attach_name»)); Var (Short «v83»)];
                                  Con (SOME (Short «Some»)) [Var (Short «v53»)]]];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v52»)];
                               Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Install»))
                     [Pvar «v60»; Pvar «v59»; Pvar «v58»; Pvar «v57»; Pvar «v56»; Pvar «v55»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «install»)];
                      Con (SOME (Short «::»))
                        [Var (Short «v60»);
                         Con (SOME (Short «::»))
                           [Var (Short «v59»);
                            Con (SOME (Short «::»))
                              [Var (Short «v58»);
                               Con (SOME (Short «::»))
                                 [Var (Short «v57»);
                                  Con (SOME (Short «::»))
                                    [Var (Short «v56»);
                                     Con (SOME (Short «::»)) [Var (Short «v55»); Con (SOME (Short «[]»)) []]]]]]]]);
                  (Pcon (SOME (Short «Shmemop»)) [Pvar «v63»; Pvar «v62»; Pvar «v61»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «sh_mem»);
                      Con (SOME (Short «::»))
                        [App Opapp
                           [Var (Long «from_labProg» (Short «preslang_asm_memop_to_display»)); Var (Short «v63»)];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v62»)];
                            Con (SOME (Short «::»))
                              [App Opapp
                                 [Var (Long «from_labProg» (Short «preslang_asm_addr_to_display»)); Var (Short «v61»)];
                               Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v65»; Pvar «v64»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «data_buffer_write»)];
                      Con (SOME (Short «::»))
                        [Var (Short «v65»); Con (SOME (Short «::»)) [Var (Short «v64»); Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «Rawcall»)) [Pvar «v66»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «raw_call»);
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «String_1»)))
                           [App Opapp
                              [App Opapp [Var (Long «explorerProg» (Short «attach_name»)); Var (Short «v83»)];
                               Con (SOME (Short «Some»)) [Var (Short «v66»)]]]; Con (SOME (Short «[]»)) []]]);
                  (Pcon (SOME (Short «Stackalloc»)) [Pvar «v67»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «stack_alloc»)];
                      Var (Short «v67»)]);
                  (Pcon (SOME (Short «Stackfree»)) [Pvar «v68»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «stack_free»)];
                      Var (Short «v68»)]);
                  (Pcon (SOME (Short «Stackstore»)) [Pvar «v70»; Pvar «v69»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «String_1»)))
                           [App Opapp
                              [App Opapp
                                 [Var (Long «String» (Short «strcat»));
                                  App Opapp
                                    [App Opapp
                                       [Var (Long «String» (Short «strcat»));
                                        App Opapp
                                          [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «stack[»)];
                                           App Opapp
                                             [Var (Long «explorerProg» (Short «num_to_hex_mlstring»));
                                              Var (Short «v70»)]]]; Lit (StrLit «] := »)]];
                               App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v69»)]]];
                         Con (SOME (Short «[]»)) []]]);
                  (Pcon (SOME (Short «Stackstoreany»)) [Pvar «v72»; Pvar «v71»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «String_1»)))
                           [App Opapp
                              [App Opapp
                                 [Var (Long «String» (Short «strcat»));
                                  App Opapp
                                    [App Opapp
                                       [Var (Long «String» (Short «strcat»));
                                        App Opapp
                                          [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «stack[var »)];
                                           App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v72»)]]];
                                     Lit (StrLit «] := »)]];
                               App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v71»)]]];
                         Con (SOME (Short «[]»)) []]]);
                  (Pcon (SOME (Short «Stackload»)) [Pvar «v74»; Pvar «v73»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «String_1»)))
                           [App Strcat
                              [Con (SOME (Short «::»))
                                 [App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v74»)];
                                  Con (SOME (Short «::»))
                                    [Lit (StrLit « := stack[»);
                                     Con (SOME (Short «::»))
                                       [App Opapp
                                          [Var (Long «explorerProg» (Short «num_to_hex_mlstring»)); Var (Short «v73»)];
                                        Con (SOME (Short «::»)) [Lit (StrLit «]»); Con (SOME (Short «[]»)) []]]]]]];
                         Con (SOME (Short «[]»)) []]]);
                  (Pcon (SOME (Short «Stackloadany»)) [Pvar «v76»; Pvar «v75»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «String_1»)))
                           [App Strcat
                              [Con (SOME (Short «::»))
                                 [App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v76»)];
                                  Con (SOME (Short «::»))
                                    [Lit (StrLit « := stack[var »);
                                     Con (SOME (Short «::»))
                                       [App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v75»)];
                                        Con (SOME (Short «::»)) [Lit (StrLit «]»); Con (SOME (Short «[]»)) []]]]]]];
                         Con (SOME (Short «[]»)) []]]);
                  (Pcon (SOME (Short «Stackgetsize»)) [Pvar «v77»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «stack_get_size»)];
                      Var (Short «v77»)]);
                  (Pcon (SOME (Short «Stacksetsize»)) [Pvar «v78»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «stack_set_size»)];
                      Var (Short «v78»)]);
                  (Pcon (SOME (Short «Bitmapload»)) [Pvar «v80»; Pvar «v79»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «String_1»)))
                           [App Strcat
                              [Con (SOME (Short «::»))
                                 [App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v80»)];
                                  Con (SOME (Short «::»))
                                    [Lit (StrLit « := bitmap[»);
                                     Con (SOME (Short «::»))
                                       [App Opapp
                                          [Var (Long «explorerProg» (Short «num_to_hex_mlstring»)); Var (Short «v79»)];
                                        Con (SOME (Short «::»)) [Lit (StrLit «]»); Con (SOME (Short «[]»)) []]]]]]];
                         Con (SOME (Short «[]»)) []]]);
                  (Pcon (SOME (Short «Halt»)) [Pvar «v81»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «halt»)];
                      Var (Short «v81»)])]))));
     («preslang_stack_prog_to_display_list»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)]) (Con (SOME (Short «[]»)) [])
                  (Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp
                           [App Opapp
                              [Var (Short «preslang_stack_prog_to_display»);
                               Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»)))]; Var (Short «v4»)]; Var (Short «v2»)];
                      App Opapp
                        [App Opapp
                           [App Opapp
                              [Var (Short «preslang_stack_prog_to_display_list»);
                               Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»)))]; Var (Short «v4»)]; Var (Short «v1»)]]))])))]
    «preslang_stack_prog_to_display» -/
def preslang_stack_prog_to_display_v : v :=
  Recclosure (merge_env from_stackProg_env_96 (merge_env from_labProg_env_280 init_env))
    [(implode (lit "preslang_stack_prog_to_display"), implode (lit "v82"),
        Fun (implode (lit "v83"))
          (Fun (implode (lit "v84"))
            (ast.If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v82"))), Lit (IntLit (int_of_num 0))])
              (App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
                  Lit (StrLit (implode (lit "...")))])
              (Mat (Ident («namespace».Short (implode (lit "v84"))))
                [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
                    App Opapp
                      [Ident
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "empty_item")))),
                        Lit (StrLit (implode (lit "skip")))]),
                  (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v1"))],
                    App Opapp
                      [Ident
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "preslang_asm_inst_to_display")))),
                        Ident («namespace».Short (implode (lit "v1")))]),
                  (Pcon (some («namespace».Short (implode (lit "Get"))))
                      [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v3")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "String_1")))))
                                  [Lit (StrLit (implode (lit "<-")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "preslang_store_name_to_display"))),
                                        Ident («namespace».Short (implode (lit "v2")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Set"))))
                      [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "preslang_store_name_to_display"))),
                                Ident («namespace».Short (implode (lit "v5")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "String_1")))))
                                  [Lit (StrLit (implode (lit "<-")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "num_to_display")))),
                                        Ident («namespace».Short (implode (lit "v4")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                      [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v7")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "String_1")))))
                                  [Lit (StrLit (implode (lit ":=")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "String_1")))))
                                      [Lit (StrLit (implode (lit "CurrHeap")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short (implode (lit "preslang_asm_binop_to_display")))),
                                            Ident («namespace».Short (implode (lit "v8")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "num_to_display")))),
                                                Ident («namespace».Short (implode (lit "v6")))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                      [Pvar (implode (lit "v25")), Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "call"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Mat (Ident («namespace».Short (implode (lit "v25"))))
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "empty_item")))),
                                      Lit (StrLit (implode (lit "tail")))]),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v15"))],
                                  Mat (Ident («namespace».Short (implode (lit "v15"))))
                                    [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                        Mat (Ident («namespace».Short (implode (lit "v13"))))
                                          [(Pcon none [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                                              Mat (Ident («namespace».Short (implode (lit "v11"))))
                                                [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Item")))))
                                                      [Con (some («namespace».Short (implode (lit "None")))) [],
                                                        Lit (StrLit (implode (lit "returning"))),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short
                                                                      (implode (lit "num_to_display")))),
                                                                Ident («namespace».Short (implode (lit "v12")))],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "String_1")))))
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "attach_name")))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v83")))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Some"))))
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v10")))]]],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "num_to_display")))),
                                                                        Ident («namespace».Short (implode (lit "v9")))],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "preslang_stack_prog_to_display"))),
                                                                                    Let (some (implode (lit "k")))
                                                                                      (App (Arith ast.Sub IntT)
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v82"))),
                                                                                          Lit (IntLit (int_of_num 1))])
                                                                                      (ast.If
                                                                                        (App (Test (Compare Lt) IntT)
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "k"))),
                                                                                            Lit
                                                                                              (IntLit (int_of_num 0))])
                                                                                        (Lit (IntLit (int_of_num 0)))
                                                                                        (Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "k")))))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v83")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v14")))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]]]])])])])],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Mat (Ident («namespace».Short (implode (lit "v24"))))
                                  [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v16"))],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Item")))))
                                        [Con (some («namespace».Short (implode (lit "None")))) [],
                                          Lit (StrLit (implode (lit "direct"))),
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
                                                          Ident («namespace».Short (implode (lit "v83")))],
                                                      Con (some («namespace».Short (implode (lit "Some"))))
                                                        [Ident («namespace».Short (implode (lit "v16")))]]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]),
                                    (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v17"))],
                                      App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "item_with_num")))),
                                              Lit (StrLit (implode (lit "reg")))],
                                          Ident («namespace».Short (implode (lit "v17")))])],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Mat (Ident («namespace».Short (implode (lit "v23"))))
                                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                          App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "empty_item")))),
                                              Lit (StrLit (implode (lit "no_handler")))]),
                                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                                            [Pvar (implode (lit "v22"))],
                                          Mat (Ident («namespace».Short (implode (lit "v22"))))
                                            [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                                                Mat (Ident («namespace».Short (implode (lit "v20"))))
                                                  [(Pcon none [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Item")))))
                                                        [Con (some («namespace».Short (implode (lit "None")))) [],
                                                          Lit (StrLit (implode (lit "handler"))),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "String_1")))))
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "attach_name")))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v83")))],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Some"))))
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v19")))]]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "num_to_display")))),
                                                                      Ident («namespace».Short (implode (lit "v18")))],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "preslang_stack_prog_to_display"))),
                                                                                  Let (some (implode (lit "k")))
                                                                                    (App (Arith ast.Sub IntT)
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v82"))),
                                                                                        Lit (IntLit (int_of_num 1))])
                                                                                    (ast.If
                                                                                      (App (Test (Compare Lt) IntT)
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "k"))),
                                                                                          Lit (IntLit (int_of_num 0))])
                                                                                      (Lit (IntLit (int_of_num 0)))
                                                                                      (Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "k")))))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v83")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v21")))],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]]]])])])],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Seq"))))
                      [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                    Let (some (implode (lit "v26")))
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "append"))),
                          Con (some («namespace».Short (implode (lit "Append"))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "preslang_stack_seqs"))),
                                  Ident («namespace».Short (implode (lit "v28")))],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "preslang_stack_seqs"))),
                                  Ident («namespace».Short (implode (lit "v27")))]]])
                      (App Opapp
                        [App Opapp
                            [Ident
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "separate_lines")))),
                              Lit (StrLit (implode (lit "seq")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "preslang_stack_prog_to_display_list"))),
                                      Let (some (implode (lit "k")))
                                        (App (Arith ast.Sub IntT)
                                          [Ident («namespace».Short (implode (lit "v82"))),
                                            Lit (IntLit (int_of_num 1))])
                                        (ast.If
                                          (App (Test (Compare Lt) IntT)
                                            [Ident («namespace».Short (implode (lit "k"))),
                                              Lit (IntLit (int_of_num 0))])
                                          (Lit (IntLit (int_of_num 0)))
                                          (Ident («namespace».Short (implode (lit "k")))))],
                                  Ident («namespace».Short (implode (lit "v83")))],
                              Ident («namespace».Short (implode (lit "v26")))]])),
                  (Pcon (some («namespace».Short (implode (lit "If"))))
                      [Pvar (implode (lit "v33")), Pvar (implode (lit "v32")), Pvar (implode (lit "v31")),
                        Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "if"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Tuple")))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_labProg"))
                                            («namespace».Short (implode (lit "preslang_asm_cmp_to_display")))),
                                        Ident («namespace».Short (implode (lit "v33")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "num_to_display")))),
                                            Ident («namespace».Short (implode (lit "v32")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short
                                                      (implode (lit "preslang_asm_reg_imm_to_display")))),
                                                Ident («namespace».Short (implode (lit "v31")))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "preslang_stack_prog_to_display"))),
                                            Let (some (implode (lit "k")))
                                              (App (Arith ast.Sub IntT)
                                                [Ident («namespace».Short (implode (lit "v82"))),
                                                  Lit (IntLit (int_of_num 1))])
                                              (ast.If
                                                (App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    Lit (IntLit (int_of_num 0))])
                                                (Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k")))))],
                                        Ident («namespace».Short (implode (lit "v83")))],
                                    Ident («namespace».Short (implode (lit "v30")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Short (implode (lit "preslang_stack_prog_to_display"))),
                                                Let (some (implode (lit "k")))
                                                  (App (Arith ast.Sub IntT)
                                                    [Ident («namespace».Short (implode (lit "v82"))),
                                                      Lit (IntLit (int_of_num 1))])
                                                  (ast.If
                                                    (App (Test (Compare Lt) IntT)
                                                      [Ident («namespace».Short (implode (lit "k"))),
                                                        Lit (IntLit (int_of_num 0))])
                                                    (Lit (IntLit (int_of_num 0)))
                                                    (Ident («namespace».Short (implode (lit "k")))))],
                                            Ident («namespace».Short (implode (lit "v83")))],
                                        Ident («namespace».Short (implode (lit "v29")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Loop")))) [Pvar (implode (lit "v34"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "loop"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "preslang_stack_prog_to_display"))),
                                        Let (some (implode (lit "k")))
                                          (App (Arith ast.Sub IntT)
                                            [Ident («namespace».Short (implode (lit "v82"))),
                                              Lit (IntLit (int_of_num 1))])
                                          (ast.If
                                            (App (Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (Lit (IntLit (int_of_num 0)))
                                            (Ident («namespace».Short (implode (lit "k")))))],
                                    Ident («namespace».Short (implode (lit "v83")))],
                                Ident («namespace».Short (implode (lit "v34")))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (Pcon (some («namespace».Short (implode (lit "Jumplower"))))
                      [Pvar (implode (lit "v37")), Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_nums")))),
                            Lit (StrLit (implode (lit "jump_lower")))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v37"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v36"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v35"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Alloc")))) [Pvar (implode (lit "v38"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_num")))),
                            Lit (StrLit (implode (lit "alloc")))],
                        Ident («namespace».Short (implode (lit "v38")))]),
                  (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                      [Pvar (implode (lit "v41")), Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_nums")))),
                            Lit (StrLit (implode (lit "store_consts")))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v41"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v42"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_num")))),
                            Lit (StrLit (implode (lit "raise")))],
                        Ident («namespace».Short (implode (lit "v42")))]),
                  (Pcon (some («namespace».Short (implode (lit "Return_1")))) [Pvar (implode (lit "v43"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_num")))),
                            Lit (StrLit (implode (lit "return")))],
                        Ident («namespace».Short (implode (lit "v43")))]),
                  (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v44"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_num")))),
                            Lit (StrLit (implode (lit "break")))],
                        Ident («namespace».Short (implode (lit "v44")))]),
                  (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v45"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_num")))),
                            Lit (StrLit (implode (lit "continue")))],
                        Ident («namespace».Short (implode (lit "v45")))]),
                  (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                      [Pvar (implode (lit "v51")), Pvar (implode (lit "v50")), Pvar (implode (lit "v49")),
                        Pvar (implode (lit "v48")), Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "ffi"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "String_1")))))
                              [Ident («namespace».Short (implode (lit "v51")))],
                            App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "map")))),
                                    Ident
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "num_to_display"))))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v50"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v49"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v48"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v47"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v46"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
                    App Opapp
                      [Ident
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "empty_item")))),
                        Lit (StrLit (implode (lit "tick")))]),
                  (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                      [Pvar (implode (lit "v54")), Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [],
                        Lit (StrLit (implode (lit "loc_value"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v54")))],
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
                                            Ident («namespace».Short (implode (lit "v83")))],
                                        Con (some («namespace».Short (implode (lit "Some"))))
                                          [Ident («namespace».Short (implode (lit "v53")))]]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "num_to_display")))),
                                        Ident («namespace».Short (implode (lit "v52")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Install"))))
                      [Pvar (implode (lit "v60")), Pvar (implode (lit "v59")), Pvar (implode (lit "v58")),
                        Pvar (implode (lit "v57")), Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_nums")))),
                            Lit (StrLit (implode (lit "install")))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v60"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v59"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v58"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v57"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v56"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v55"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Shmemop"))))
                      [Pvar (implode (lit "v63")), Pvar (implode (lit "v62")), Pvar (implode (lit "v61"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "sh_mem"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "preslang_asm_memop_to_display")))),
                                Ident («namespace».Short (implode (lit "v63")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "num_to_display")))),
                                    Ident («namespace».Short (implode (lit "v62")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_labProg"))
                                            («namespace».Short (implode (lit "preslang_asm_addr_to_display")))),
                                        Ident («namespace».Short (implode (lit "v61")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                      [Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_nums")))),
                            Lit (StrLit (implode (lit "data_buffer_write")))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v65"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v64"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (Pcon (some («namespace».Short (implode (lit "Rawcall")))) [Pvar (implode (lit "v66"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [],
                        Lit (StrLit (implode (lit "raw_call"))),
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
                                        Ident («namespace».Short (implode (lit "v83")))],
                                    Con (some («namespace».Short (implode (lit "Some"))))
                                      [Ident («namespace».Short (implode (lit "v66")))]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (Pcon (some («namespace».Short (implode (lit "Stackalloc")))) [Pvar (implode (lit "v67"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_num")))),
                            Lit (StrLit (implode (lit "stack_alloc")))],
                        Ident («namespace».Short (implode (lit "v67")))]),
                  (Pcon (some («namespace».Short (implode (lit "Stackfree")))) [Pvar (implode (lit "v68"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_num")))),
                            Lit (StrLit (implode (lit "stack_free")))],
                        Ident («namespace».Short (implode (lit "v68")))]),
                  (Pcon (some («namespace».Short (implode (lit "Stackstore"))))
                      [Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "String_1")))))
                              [App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "String"))
                                            («namespace».Short (implode (lit "strcat")))),
                                        App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "String"))
                                                    («namespace».Short (implode (lit "strcat")))),
                                                App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "String"))
                                                            («namespace».Short (implode (lit "strcat")))),
                                                        Lit (StrLit (implode (lit "stack[")))],
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "num_to_hex_mlstring")))),
                                                        Ident («namespace».Short (implode (lit "v70")))]]],
                                            Lit (StrLit (implode (lit "] := ")))]],
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "Int"))
                                            («namespace».Short (implode (lit "toString")))),
                                        Ident («namespace».Short (implode (lit "v69")))]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (Pcon (some («namespace».Short (implode (lit "Stackstoreany"))))
                      [Pvar (implode (lit "v72")), Pvar (implode (lit "v71"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "String_1")))))
                              [App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "String"))
                                            («namespace».Short (implode (lit "strcat")))),
                                        App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "String"))
                                                    («namespace».Short (implode (lit "strcat")))),
                                                App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "String"))
                                                            («namespace».Short (implode (lit "strcat")))),
                                                        Lit (StrLit (implode (lit "stack[var ")))],
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "Int"))
                                                            («namespace».Short (implode (lit "toString")))),
                                                        Ident («namespace».Short (implode (lit "v72")))]]],
                                            Lit (StrLit (implode (lit "] := ")))]],
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "Int"))
                                            («namespace».Short (implode (lit "toString")))),
                                        Ident («namespace».Short (implode (lit "v71")))]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (Pcon (some («namespace».Short (implode (lit "Stackload"))))
                      [Pvar (implode (lit "v74")), Pvar (implode (lit "v73"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "String_1")))))
                              [App Strcat
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "Int"))
                                                («namespace».Short (implode (lit "toString")))),
                                            Ident («namespace».Short (implode (lit "v74")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (StrLit (implode (lit " := stack["))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "num_to_hex_mlstring")))),
                                                    Ident («namespace».Short (implode (lit "v73")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (StrLit (implode (lit "]"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (Pcon (some («namespace».Short (implode (lit "Stackloadany"))))
                      [Pvar (implode (lit "v76")), Pvar (implode (lit "v75"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "String_1")))))
                              [App Strcat
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "Int"))
                                                («namespace».Short (implode (lit "toString")))),
                                            Ident («namespace».Short (implode (lit "v76")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (StrLit (implode (lit " := stack[var "))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "Int"))
                                                        («namespace».Short (implode (lit "toString")))),
                                                    Ident («namespace».Short (implode (lit "v75")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (StrLit (implode (lit "]"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (Pcon (some («namespace».Short (implode (lit "Stackgetsize")))) [Pvar (implode (lit "v77"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_num")))),
                            Lit (StrLit (implode (lit "stack_get_size")))],
                        Ident («namespace».Short (implode (lit "v77")))]),
                  (Pcon (some («namespace».Short (implode (lit "Stacksetsize")))) [Pvar (implode (lit "v78"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_num")))),
                            Lit (StrLit (implode (lit "stack_set_size")))],
                        Ident («namespace».Short (implode (lit "v78")))]),
                  (Pcon (some («namespace».Short (implode (lit "Bitmapload"))))
                      [Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "String_1")))))
                              [App Strcat
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "Int"))
                                                («namespace».Short (implode (lit "toString")))),
                                            Ident («namespace».Short (implode (lit "v80")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (StrLit (implode (lit " := bitmap["))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "num_to_hex_mlstring")))),
                                                    Ident («namespace».Short (implode (lit "v79")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (StrLit (implode (lit "]"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (Pcon (some («namespace».Short (implode (lit "Halt")))) [Pvar (implode (lit "v81"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_num")))),
                            Lit (StrLit (implode (lit "halt")))],
                        Ident («namespace».Short (implode (lit "v81")))])])))),
      (implode (lit "preslang_stack_prog_to_display_list"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  ast.If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))])
                    (Con (some («namespace».Short (implode (lit "[]")))) [])
                    (Con (some («namespace».Short (implode (lit "::"))))
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "preslang_stack_prog_to_display"))),
                                    Let (some (implode (lit "k")))
                                      (App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])
                                      (ast.If
                                        (App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                                Ident («namespace».Short (implode (lit "v4")))],
                            Ident («namespace».Short (implode (lit "v2")))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "preslang_stack_prog_to_display_list"))),
                                    Let (some (implode (lit "k")))
                                      (App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])
                                      (ast.If
                                        (App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                                Ident («namespace».Short (implode (lit "v4")))],
                            Ident («namespace».Short (implode (lit "v1")))]]))])))]
    (implode (lit "preslang_stack_prog_to_display"))

/- HOL4: preslang_stack_prog_to_display_list_v =
  Recclosure (merge_env from_stackProg_env_96 (merge_env from_labProg_env_280 init_env))
    [(«preslang_stack_prog_to_display»,«v82»,
      Fun «v83»
        (Fun «v84»
           (If (App (Test Equal IntT) [Var (Short «v82»); Lit (IntLit 0)])
              (App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «...»)])
              (Mat (Var (Short «v84»))
                 [(Pcon (SOME (Short «Skip_1»)) [],
                   App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «skip»)]);
                  (Pcon (SOME (Short «Inst_1»)) [Pvar «v1»],
                   App Opapp [Var (Long «from_labProg» (Short «preslang_asm_inst_to_display»)); Var (Short «v1»)]);
                  (Pcon (SOME (Short «Get»)) [Pvar «v3»; Pvar «v2»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v3»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «<-»)];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Short «preslang_store_name_to_display»); Var (Short «v2»)];
                               Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Set»)) [Pvar «v5»; Pvar «v4»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [App Opapp [Var (Short «preslang_store_name_to_display»); Var (Short «v5»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «<-»)];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v4»)];
                               Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v7»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «:=»)];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «CurrHeap»)];
                               Con (SOME (Short «::»))
                                 [App Opapp
                                    [Var (Long «from_labProg» (Short «preslang_asm_binop_to_display»));
                                     Var (Short «v8»)];
                                  Con (SOME (Short «::»))
                                    [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v6»)];
                                     Con (SOME (Short «[]»)) []]]]]]]);
                  (Pcon (SOME (Short «Call_1»)) [Pvar «v25»; Pvar «v24»; Pvar «v23»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «call»);
                      Con (SOME (Short «::»))
                        [Mat (Var (Short «v25»))
                           [(Pcon (SOME (Short «None»)) [],
                             App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «tail»)]);
                            (Pcon (SOME (Short «Some»)) [Pvar «v15»],
                             Mat (Var (Short «v15»))
                               [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                                 Mat (Var (Short «v13»))
                                   [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                                     Mat (Var (Short «v11»))
                                       [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                                         Con (SOME (Long «explorerProg» (Short «Item»)))
                                           [Con (SOME (Short «None»)) []; Lit (StrLit «returning»);
                                            Con (SOME (Short «::»))
                                              [App Opapp
                                                 [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v12»)];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «explorerProg» (Short «String_1»)))
                                                    [App Opapp
                                                       [App Opapp
                                                          [Var (Long «explorerProg» (Short «attach_name»));
                                                           Var (Short «v83»)];
                                                        Con (SOME (Short «Some»)) [Var (Short «v10»)]]];
                                                  Con (SOME (Short «::»))
                                                    [App Opapp
                                                       [Var (Long «explorerProg» (Short «num_to_display»));
                                                        Var (Short «v9»)];
                                                     Con (SOME (Short «::»))
                                                       [App Opapp
                                                          [App Opapp
                                                             [App Opapp
                                                                [Var (Short «preslang_stack_prog_to_display»);
                                                                 Let (SOME «k»)
                                                                   (App (Arith Sub IntT)
                                                                      [Var (Short «v82»); Lit (IntLit 1)])
                                                                   (If
                                                                      (App (Test (Compare Lt) IntT)
                                                                         [Var (Short «k»); Lit (IntLit 0)])
                                                                      (Lit (IntLit 0)) (Var (Short «k»)))];
                                                              Var (Short «v83»)]; Var (Short «v14»)];
                                                        Con (SOME (Short «[]»)) []]]]]])])])])];
                         Con (SOME (Short «::»))
                           [Mat (Var (Short «v24»))
                              [(Pcon (SOME (Short «Inl»)) [Pvar «v16»],
                                Con (SOME (Long «explorerProg» (Short «Item»)))
                                  [Con (SOME (Short «None»)) []; Lit (StrLit «direct»);
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «String_1»)))
                                        [App Opapp
                                           [App Opapp
                                              [Var (Long «explorerProg» (Short «attach_name»)); Var (Short «v83»)];
                                            Con (SOME (Short «Some»)) [Var (Short «v16»)]]]; Con (SOME (Short «[]»)) []]]);
                               (Pcon (SOME (Short «Inr»)) [Pvar «v17»],
                                App Opapp
                                  [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «reg»)];
                                   Var (Short «v17»)])];
                            Con (SOME (Short «::»))
                              [Mat (Var (Short «v23»))
                                 [(Pcon (SOME (Short «None»)) [],
                                   App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «no_handler»)]);
                                  (Pcon (SOME (Short «Some»)) [Pvar «v22»],
                                   Mat (Var (Short «v22»))
                                     [(Pcon NONE [Pvar «v21»; Pvar «v20»],
                                       Mat (Var (Short «v20»))
                                         [(Pcon NONE [Pvar «v19»; Pvar «v18»],
                                           Con (SOME (Long «explorerProg» (Short «Item»)))
                                             [Con (SOME (Short «None»)) []; Lit (StrLit «handler»);
                                              Con (SOME (Short «::»))
                                                [Con (SOME (Long «explorerProg» (Short «String_1»)))
                                                   [App Opapp
                                                      [App Opapp
                                                         [Var (Long «explorerProg» (Short «attach_name»));
                                                          Var (Short «v83»)];
                                                       Con (SOME (Short «Some»)) [Var (Short «v19»)]]];
                                                 Con (SOME (Short «::»))
                                                   [App Opapp
                                                      [Var (Long «explorerProg» (Short «num_to_display»));
                                                       Var (Short «v18»)];
                                                    Con (SOME (Short «::»))
                                                      [App Opapp
                                                         [App Opapp
                                                            [App Opapp
                                                               [Var (Short «preslang_stack_prog_to_display»);
                                                                Let (SOME «k»)
                                                                  (App (Arith Sub IntT)
                                                                     [Var (Short «v82»); Lit (IntLit 1)])
                                                                  (If
                                                                     (App (Test (Compare Lt) IntT)
                                                                        [Var (Short «k»); Lit (IntLit 0)])
                                                                     (Lit (IntLit 0)) (Var (Short «k»)))];
                                                             Var (Short «v83»)]; Var (Short «v21»)];
                                                       Con (SOME (Short «[]»)) []]]]])])])]; Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Seq»)) [Pvar «v28»; Pvar «v27»],
                   Let (SOME «v26»)
                     (App Opapp
                        [Var (Short «append»);
                         Con (SOME (Short «Append»))
                           [App Opapp [Var (Short «preslang_stack_seqs»); Var (Short «v28»)];
                            App Opapp [Var (Short «preslang_stack_seqs»); Var (Short «v27»)]]])
                     (App Opapp
                        [App Opapp [Var (Long «explorerProg» (Short «separate_lines»)); Lit (StrLit «seq»)];
                         App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «preslang_stack_prog_to_display_list»);
                                  Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v82»); Lit (IntLit 1)])
                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                       (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v83»)]; Var (Short «v26»)]]));
                  (Pcon (SOME (Short «If»)) [Pvar «v33»; Pvar «v32»; Pvar «v31»; Pvar «v30»; Pvar «v29»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «if»);
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «Tuple»)))
                           [Con (SOME (Short «::»))
                              [App Opapp
                                 [Var (Long «from_labProg» (Short «preslang_asm_cmp_to_display»)); Var (Short «v33»)];
                               Con (SOME (Short «::»))
                                 [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v32»)];
                                  Con (SOME (Short «::»))
                                    [App Opapp
                                       [Var (Long «from_labProg» (Short «preslang_asm_reg_imm_to_display»));
                                        Var (Short «v31»)]; Con (SOME (Short «[]»)) []]]]];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [Var (Short «preslang_stack_prog_to_display»);
                                     Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v82»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v83»)]; Var (Short «v30»)];
                            Con (SOME (Short «::»))
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [Var (Short «preslang_stack_prog_to_display»);
                                        Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v82»); Lit (IntLit 1)])
                                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                             (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v83»)];
                                  Var (Short «v29»)]; Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Loop»)) [Pvar «v34»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «loop»);
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «preslang_stack_prog_to_display»);
                                  Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v82»); Lit (IntLit 1)])
                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                       (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v83»)]; Var (Short «v34»)];
                         Con (SOME (Short «[]»)) []]]);
                  (Pcon (SOME (Short «Jumplower»)) [Pvar «v37»; Pvar «v36»; Pvar «v35»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «jump_lower»)];
                      Con (SOME (Short «::»))
                        [Var (Short «v37»);
                         Con (SOME (Short «::»))
                           [Var (Short «v36»); Con (SOME (Short «::»)) [Var (Short «v35»); Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Alloc»)) [Pvar «v38»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «alloc»)];
                      Var (Short «v38»)]);
                  (Pcon (SOME (Short «Storeconsts»)) [Pvar «v41»; Pvar «v40»; Pvar «v39»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «store_consts»)];
                      Con (SOME (Short «::»))
                        [Var (Short «v41»); Con (SOME (Short «::»)) [Var (Short «v40»); Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «Raise»)) [Pvar «v42»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «raise»)];
                      Var (Short «v42»)]);
                  (Pcon (SOME (Short «Return_1»)) [Pvar «v43»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «return»)];
                      Var (Short «v43»)]);
                  (Pcon (SOME (Short «Break»)) [Pvar «v44»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «break»)];
                      Var (Short «v44»)]);
                  (Pcon (SOME (Short «Continue»)) [Pvar «v45»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «continue»)];
                      Var (Short «v45»)]);
                  (Pcon (SOME (Short «Ffi»)) [Pvar «v51»; Pvar «v50»; Pvar «v49»; Pvar «v48»; Pvar «v47»; Pvar «v46»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «ffi»);
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «String_1»))) [Var (Short «v51»)];
                         App Opapp
                           [App Opapp
                              [Var (Long «List» (Short «map»)); Var (Long «explorerProg» (Short «num_to_display»))];
                            Con (SOME (Short «::»))
                              [Var (Short «v50»);
                               Con (SOME (Short «::»))
                                 [Var (Short «v49»);
                                  Con (SOME (Short «::»))
                                    [Var (Short «v48»);
                                     Con (SOME (Short «::»))
                                       [Var (Short «v47»);
                                        Con (SOME (Short «::»)) [Var (Short «v46»); Con (SOME (Short «[]»)) []]]]]]]]]);
                  (Pcon (SOME (Short «Tick»)) [],
                   App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «tick»)]);
                  (Pcon (SOME (Short «Locvalue»)) [Pvar «v54»; Pvar «v53»; Pvar «v52»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «loc_value»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v54»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «String_1»)))
                              [App Opapp
                                 [App Opapp [Var (Long «explorerProg» (Short «attach_name»)); Var (Short «v83»)];
                                  Con (SOME (Short «Some»)) [Var (Short «v53»)]]];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v52»)];
                               Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Install»))
                     [Pvar «v60»; Pvar «v59»; Pvar «v58»; Pvar «v57»; Pvar «v56»; Pvar «v55»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «install»)];
                      Con (SOME (Short «::»))
                        [Var (Short «v60»);
                         Con (SOME (Short «::»))
                           [Var (Short «v59»);
                            Con (SOME (Short «::»))
                              [Var (Short «v58»);
                               Con (SOME (Short «::»))
                                 [Var (Short «v57»);
                                  Con (SOME (Short «::»))
                                    [Var (Short «v56»);
                                     Con (SOME (Short «::»)) [Var (Short «v55»); Con (SOME (Short «[]»)) []]]]]]]]);
                  (Pcon (SOME (Short «Shmemop»)) [Pvar «v63»; Pvar «v62»; Pvar «v61»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «sh_mem»);
                      Con (SOME (Short «::»))
                        [App Opapp
                           [Var (Long «from_labProg» (Short «preslang_asm_memop_to_display»)); Var (Short «v63»)];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Long «explorerProg» (Short «num_to_display»)); Var (Short «v62»)];
                            Con (SOME (Short «::»))
                              [App Opapp
                                 [Var (Long «from_labProg» (Short «preslang_asm_addr_to_display»)); Var (Short «v61»)];
                               Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v65»; Pvar «v64»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_nums»)); Lit (StrLit «data_buffer_write»)];
                      Con (SOME (Short «::»))
                        [Var (Short «v65»); Con (SOME (Short «::»)) [Var (Short «v64»); Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «Rawcall»)) [Pvar «v66»],
                   Con (SOME (Long «explorerProg» (Short «Item»)))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «raw_call»);
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «String_1»)))
                           [App Opapp
                              [App Opapp [Var (Long «explorerProg» (Short «attach_name»)); Var (Short «v83»)];
                               Con (SOME (Short «Some»)) [Var (Short «v66»)]]]; Con (SOME (Short «[]»)) []]]);
                  (Pcon (SOME (Short «Stackalloc»)) [Pvar «v67»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «stack_alloc»)];
                      Var (Short «v67»)]);
                  (Pcon (SOME (Short «Stackfree»)) [Pvar «v68»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «stack_free»)];
                      Var (Short «v68»)]);
                  (Pcon (SOME (Short «Stackstore»)) [Pvar «v70»; Pvar «v69»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «String_1»)))
                           [App Opapp
                              [App Opapp
                                 [Var (Long «String» (Short «strcat»));
                                  App Opapp
                                    [App Opapp
                                       [Var (Long «String» (Short «strcat»));
                                        App Opapp
                                          [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «stack[»)];
                                           App Opapp
                                             [Var (Long «explorerProg» (Short «num_to_hex_mlstring»));
                                              Var (Short «v70»)]]]; Lit (StrLit «] := »)]];
                               App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v69»)]]];
                         Con (SOME (Short «[]»)) []]]);
                  (Pcon (SOME (Short «Stackstoreany»)) [Pvar «v72»; Pvar «v71»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «String_1»)))
                           [App Opapp
                              [App Opapp
                                 [Var (Long «String» (Short «strcat»));
                                  App Opapp
                                    [App Opapp
                                       [Var (Long «String» (Short «strcat»));
                                        App Opapp
                                          [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «stack[var »)];
                                           App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v72»)]]];
                                     Lit (StrLit «] := »)]];
                               App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v71»)]]];
                         Con (SOME (Short «[]»)) []]]);
                  (Pcon (SOME (Short «Stackload»)) [Pvar «v74»; Pvar «v73»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «String_1»)))
                           [App Strcat
                              [Con (SOME (Short «::»))
                                 [App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v74»)];
                                  Con (SOME (Short «::»))
                                    [Lit (StrLit « := stack[»);
                                     Con (SOME (Short «::»))
                                       [App Opapp
                                          [Var (Long «explorerProg» (Short «num_to_hex_mlstring»)); Var (Short «v73»)];
                                        Con (SOME (Short «::»)) [Lit (StrLit «]»); Con (SOME (Short «[]»)) []]]]]]];
                         Con (SOME (Short «[]»)) []]]);
                  (Pcon (SOME (Short «Stackloadany»)) [Pvar «v76»; Pvar «v75»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «String_1»)))
                           [App Strcat
                              [Con (SOME (Short «::»))
                                 [App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v76»)];
                                  Con (SOME (Short «::»))
                                    [Lit (StrLit « := stack[var »);
                                     Con (SOME (Short «::»))
                                       [App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v75»)];
                                        Con (SOME (Short «::»)) [Lit (StrLit «]»); Con (SOME (Short «[]»)) []]]]]]];
                         Con (SOME (Short «[]»)) []]]);
                  (Pcon (SOME (Short «Stackgetsize»)) [Pvar «v77»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «stack_get_size»)];
                      Var (Short «v77»)]);
                  (Pcon (SOME (Short «Stacksetsize»)) [Pvar «v78»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «stack_set_size»)];
                      Var (Short «v78»)]);
                  (Pcon (SOME (Short «Bitmapload»)) [Pvar «v80»; Pvar «v79»],
                   Con (SOME (Long «explorerProg» (Short «Tuple»)))
                     [Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «String_1»)))
                           [App Strcat
                              [Con (SOME (Short «::»))
                                 [App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v80»)];
                                  Con (SOME (Short «::»))
                                    [Lit (StrLit « := bitmap[»);
                                     Con (SOME (Short «::»))
                                       [App Opapp
                                          [Var (Long «explorerProg» (Short «num_to_hex_mlstring»)); Var (Short «v79»)];
                                        Con (SOME (Short «::»)) [Lit (StrLit «]»); Con (SOME (Short «[]»)) []]]]]]];
                         Con (SOME (Short «[]»)) []]]);
                  (Pcon (SOME (Short «Halt»)) [Pvar «v81»],
                   App Opapp
                     [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «halt»)];
                      Var (Short «v81»)])]))));
     («preslang_stack_prog_to_display_list»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)]) (Con (SOME (Short «[]»)) [])
                  (Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp
                           [App Opapp
                              [Var (Short «preslang_stack_prog_to_display»);
                               Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»)))]; Var (Short «v4»)]; Var (Short «v2»)];
                      App Opapp
                        [App Opapp
                           [App Opapp
                              [Var (Short «preslang_stack_prog_to_display_list»);
                               Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»)))]; Var (Short «v4»)]; Var (Short «v1»)]]))])))]
    «preslang_stack_prog_to_display_list» -/
def preslang_stack_prog_to_display_list_v : v :=
  Recclosure (merge_env from_stackProg_env_96 (merge_env from_labProg_env_280 init_env))
    [(implode (lit "preslang_stack_prog_to_display"), implode (lit "v82"),
        Fun (implode (lit "v83"))
          (Fun (implode (lit "v84"))
            (ast.If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v82"))), Lit (IntLit (int_of_num 0))])
              (App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
                  Lit (StrLit (implode (lit "...")))])
              (Mat (Ident («namespace».Short (implode (lit "v84"))))
                [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
                    App Opapp
                      [Ident
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "empty_item")))),
                        Lit (StrLit (implode (lit "skip")))]),
                  (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v1"))],
                    App Opapp
                      [Ident
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "preslang_asm_inst_to_display")))),
                        Ident («namespace».Short (implode (lit "v1")))]),
                  (Pcon (some («namespace».Short (implode (lit "Get"))))
                      [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v3")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "String_1")))))
                                  [Lit (StrLit (implode (lit "<-")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "preslang_store_name_to_display"))),
                                        Ident («namespace».Short (implode (lit "v2")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Set"))))
                      [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "preslang_store_name_to_display"))),
                                Ident («namespace».Short (implode (lit "v5")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "String_1")))))
                                  [Lit (StrLit (implode (lit "<-")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "num_to_display")))),
                                        Ident («namespace».Short (implode (lit "v4")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                      [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v7")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "String_1")))))
                                  [Lit (StrLit (implode (lit ":=")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "String_1")))))
                                      [Lit (StrLit (implode (lit "CurrHeap")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short (implode (lit "preslang_asm_binop_to_display")))),
                                            Ident («namespace».Short (implode (lit "v8")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "num_to_display")))),
                                                Ident («namespace».Short (implode (lit "v6")))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                      [Pvar (implode (lit "v25")), Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "call"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Mat (Ident («namespace».Short (implode (lit "v25"))))
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "empty_item")))),
                                      Lit (StrLit (implode (lit "tail")))]),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v15"))],
                                  Mat (Ident («namespace».Short (implode (lit "v15"))))
                                    [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                        Mat (Ident («namespace».Short (implode (lit "v13"))))
                                          [(Pcon none [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                                              Mat (Ident («namespace».Short (implode (lit "v11"))))
                                                [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Item")))))
                                                      [Con (some («namespace».Short (implode (lit "None")))) [],
                                                        Lit (StrLit (implode (lit "returning"))),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short
                                                                      (implode (lit "num_to_display")))),
                                                                Ident («namespace».Short (implode (lit "v12")))],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "String_1")))))
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "attach_name")))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v83")))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Some"))))
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v10")))]]],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "num_to_display")))),
                                                                        Ident («namespace».Short (implode (lit "v9")))],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "preslang_stack_prog_to_display"))),
                                                                                    Let (some (implode (lit "k")))
                                                                                      (App (Arith ast.Sub IntT)
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v82"))),
                                                                                          Lit (IntLit (int_of_num 1))])
                                                                                      (ast.If
                                                                                        (App (Test (Compare Lt) IntT)
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "k"))),
                                                                                            Lit
                                                                                              (IntLit (int_of_num 0))])
                                                                                        (Lit (IntLit (int_of_num 0)))
                                                                                        (Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "k")))))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v83")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v14")))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]]]])])])])],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Mat (Ident («namespace».Short (implode (lit "v24"))))
                                  [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v16"))],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Item")))))
                                        [Con (some («namespace».Short (implode (lit "None")))) [],
                                          Lit (StrLit (implode (lit "direct"))),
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
                                                          Ident («namespace».Short (implode (lit "v83")))],
                                                      Con (some («namespace».Short (implode (lit "Some"))))
                                                        [Ident («namespace».Short (implode (lit "v16")))]]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]),
                                    (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v17"))],
                                      App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "item_with_num")))),
                                              Lit (StrLit (implode (lit "reg")))],
                                          Ident («namespace».Short (implode (lit "v17")))])],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Mat (Ident («namespace».Short (implode (lit "v23"))))
                                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                          App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "empty_item")))),
                                              Lit (StrLit (implode (lit "no_handler")))]),
                                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                                            [Pvar (implode (lit "v22"))],
                                          Mat (Ident («namespace».Short (implode (lit "v22"))))
                                            [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                                                Mat (Ident («namespace».Short (implode (lit "v20"))))
                                                  [(Pcon none [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Item")))))
                                                        [Con (some («namespace».Short (implode (lit "None")))) [],
                                                          Lit (StrLit (implode (lit "handler"))),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "String_1")))))
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "attach_name")))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v83")))],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Some"))))
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v19")))]]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "num_to_display")))),
                                                                      Ident («namespace».Short (implode (lit "v18")))],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "preslang_stack_prog_to_display"))),
                                                                                  Let (some (implode (lit "k")))
                                                                                    (App (Arith ast.Sub IntT)
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v82"))),
                                                                                        Lit (IntLit (int_of_num 1))])
                                                                                    (ast.If
                                                                                      (App (Test (Compare Lt) IntT)
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "k"))),
                                                                                          Lit (IntLit (int_of_num 0))])
                                                                                      (Lit (IntLit (int_of_num 0)))
                                                                                      (Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "k")))))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v83")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v21")))],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]]]])])])],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Seq"))))
                      [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                    Let (some (implode (lit "v26")))
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "append"))),
                          Con (some («namespace».Short (implode (lit "Append"))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "preslang_stack_seqs"))),
                                  Ident («namespace».Short (implode (lit "v28")))],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "preslang_stack_seqs"))),
                                  Ident («namespace».Short (implode (lit "v27")))]]])
                      (App Opapp
                        [App Opapp
                            [Ident
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "separate_lines")))),
                              Lit (StrLit (implode (lit "seq")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "preslang_stack_prog_to_display_list"))),
                                      Let (some (implode (lit "k")))
                                        (App (Arith ast.Sub IntT)
                                          [Ident («namespace».Short (implode (lit "v82"))),
                                            Lit (IntLit (int_of_num 1))])
                                        (ast.If
                                          (App (Test (Compare Lt) IntT)
                                            [Ident («namespace».Short (implode (lit "k"))),
                                              Lit (IntLit (int_of_num 0))])
                                          (Lit (IntLit (int_of_num 0)))
                                          (Ident («namespace».Short (implode (lit "k")))))],
                                  Ident («namespace».Short (implode (lit "v83")))],
                              Ident («namespace».Short (implode (lit "v26")))]])),
                  (Pcon (some («namespace».Short (implode (lit "If"))))
                      [Pvar (implode (lit "v33")), Pvar (implode (lit "v32")), Pvar (implode (lit "v31")),
                        Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "if"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Tuple")))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_labProg"))
                                            («namespace».Short (implode (lit "preslang_asm_cmp_to_display")))),
                                        Ident («namespace».Short (implode (lit "v33")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "num_to_display")))),
                                            Ident («namespace».Short (implode (lit "v32")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short
                                                      (implode (lit "preslang_asm_reg_imm_to_display")))),
                                                Ident («namespace».Short (implode (lit "v31")))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "preslang_stack_prog_to_display"))),
                                            Let (some (implode (lit "k")))
                                              (App (Arith ast.Sub IntT)
                                                [Ident («namespace».Short (implode (lit "v82"))),
                                                  Lit (IntLit (int_of_num 1))])
                                              (ast.If
                                                (App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    Lit (IntLit (int_of_num 0))])
                                                (Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k")))))],
                                        Ident («namespace».Short (implode (lit "v83")))],
                                    Ident («namespace».Short (implode (lit "v30")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Short (implode (lit "preslang_stack_prog_to_display"))),
                                                Let (some (implode (lit "k")))
                                                  (App (Arith ast.Sub IntT)
                                                    [Ident («namespace».Short (implode (lit "v82"))),
                                                      Lit (IntLit (int_of_num 1))])
                                                  (ast.If
                                                    (App (Test (Compare Lt) IntT)
                                                      [Ident («namespace».Short (implode (lit "k"))),
                                                        Lit (IntLit (int_of_num 0))])
                                                    (Lit (IntLit (int_of_num 0)))
                                                    (Ident («namespace».Short (implode (lit "k")))))],
                                            Ident («namespace».Short (implode (lit "v83")))],
                                        Ident («namespace».Short (implode (lit "v29")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Loop")))) [Pvar (implode (lit "v34"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "loop"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "preslang_stack_prog_to_display"))),
                                        Let (some (implode (lit "k")))
                                          (App (Arith ast.Sub IntT)
                                            [Ident («namespace».Short (implode (lit "v82"))),
                                              Lit (IntLit (int_of_num 1))])
                                          (ast.If
                                            (App (Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (Lit (IntLit (int_of_num 0)))
                                            (Ident («namespace».Short (implode (lit "k")))))],
                                    Ident («namespace».Short (implode (lit "v83")))],
                                Ident («namespace».Short (implode (lit "v34")))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (Pcon (some («namespace».Short (implode (lit "Jumplower"))))
                      [Pvar (implode (lit "v37")), Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_nums")))),
                            Lit (StrLit (implode (lit "jump_lower")))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v37"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v36"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v35"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Alloc")))) [Pvar (implode (lit "v38"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_num")))),
                            Lit (StrLit (implode (lit "alloc")))],
                        Ident («namespace».Short (implode (lit "v38")))]),
                  (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                      [Pvar (implode (lit "v41")), Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_nums")))),
                            Lit (StrLit (implode (lit "store_consts")))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v41"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v42"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_num")))),
                            Lit (StrLit (implode (lit "raise")))],
                        Ident («namespace».Short (implode (lit "v42")))]),
                  (Pcon (some («namespace».Short (implode (lit "Return_1")))) [Pvar (implode (lit "v43"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_num")))),
                            Lit (StrLit (implode (lit "return")))],
                        Ident («namespace».Short (implode (lit "v43")))]),
                  (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v44"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_num")))),
                            Lit (StrLit (implode (lit "break")))],
                        Ident («namespace».Short (implode (lit "v44")))]),
                  (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v45"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_num")))),
                            Lit (StrLit (implode (lit "continue")))],
                        Ident («namespace».Short (implode (lit "v45")))]),
                  (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                      [Pvar (implode (lit "v51")), Pvar (implode (lit "v50")), Pvar (implode (lit "v49")),
                        Pvar (implode (lit "v48")), Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "ffi"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "String_1")))))
                              [Ident («namespace».Short (implode (lit "v51")))],
                            App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "map")))),
                                    Ident
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "num_to_display"))))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v50"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v49"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v48"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v47"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v46"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
                    App Opapp
                      [Ident
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "empty_item")))),
                        Lit (StrLit (implode (lit "tick")))]),
                  (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                      [Pvar (implode (lit "v54")), Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [],
                        Lit (StrLit (implode (lit "loc_value"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "num_to_display")))),
                                Ident («namespace».Short (implode (lit "v54")))],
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
                                            Ident («namespace».Short (implode (lit "v83")))],
                                        Con (some («namespace».Short (implode (lit "Some"))))
                                          [Ident («namespace».Short (implode (lit "v53")))]]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "num_to_display")))),
                                        Ident («namespace».Short (implode (lit "v52")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Install"))))
                      [Pvar (implode (lit "v60")), Pvar (implode (lit "v59")), Pvar (implode (lit "v58")),
                        Pvar (implode (lit "v57")), Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_nums")))),
                            Lit (StrLit (implode (lit "install")))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v60"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v59"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v58"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v57"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v56"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v55"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Shmemop"))))
                      [Pvar (implode (lit "v63")), Pvar (implode (lit "v62")), Pvar (implode (lit "v61"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "sh_mem"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "preslang_asm_memop_to_display")))),
                                Ident («namespace».Short (implode (lit "v63")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "num_to_display")))),
                                    Ident («namespace».Short (implode (lit "v62")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_labProg"))
                                            («namespace».Short (implode (lit "preslang_asm_addr_to_display")))),
                                        Ident («namespace».Short (implode (lit "v61")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                      [Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_nums")))),
                            Lit (StrLit (implode (lit "data_buffer_write")))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v65"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v64"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (Pcon (some («namespace».Short (implode (lit "Rawcall")))) [Pvar (implode (lit "v66"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [],
                        Lit (StrLit (implode (lit "raw_call"))),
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
                                        Ident («namespace».Short (implode (lit "v83")))],
                                    Con (some («namespace».Short (implode (lit "Some"))))
                                      [Ident («namespace».Short (implode (lit "v66")))]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (Pcon (some («namespace».Short (implode (lit "Stackalloc")))) [Pvar (implode (lit "v67"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_num")))),
                            Lit (StrLit (implode (lit "stack_alloc")))],
                        Ident («namespace».Short (implode (lit "v67")))]),
                  (Pcon (some («namespace».Short (implode (lit "Stackfree")))) [Pvar (implode (lit "v68"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_num")))),
                            Lit (StrLit (implode (lit "stack_free")))],
                        Ident («namespace».Short (implode (lit "v68")))]),
                  (Pcon (some («namespace».Short (implode (lit "Stackstore"))))
                      [Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "String_1")))))
                              [App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "String"))
                                            («namespace».Short (implode (lit "strcat")))),
                                        App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "String"))
                                                    («namespace».Short (implode (lit "strcat")))),
                                                App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "String"))
                                                            («namespace».Short (implode (lit "strcat")))),
                                                        Lit (StrLit (implode (lit "stack[")))],
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "num_to_hex_mlstring")))),
                                                        Ident («namespace».Short (implode (lit "v70")))]]],
                                            Lit (StrLit (implode (lit "] := ")))]],
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "Int"))
                                            («namespace».Short (implode (lit "toString")))),
                                        Ident («namespace».Short (implode (lit "v69")))]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (Pcon (some («namespace».Short (implode (lit "Stackstoreany"))))
                      [Pvar (implode (lit "v72")), Pvar (implode (lit "v71"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "String_1")))))
                              [App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "String"))
                                            («namespace».Short (implode (lit "strcat")))),
                                        App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "String"))
                                                    («namespace».Short (implode (lit "strcat")))),
                                                App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "String"))
                                                            («namespace».Short (implode (lit "strcat")))),
                                                        Lit (StrLit (implode (lit "stack[var ")))],
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "Int"))
                                                            («namespace».Short (implode (lit "toString")))),
                                                        Ident («namespace».Short (implode (lit "v72")))]]],
                                            Lit (StrLit (implode (lit "] := ")))]],
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "Int"))
                                            («namespace».Short (implode (lit "toString")))),
                                        Ident («namespace».Short (implode (lit "v71")))]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (Pcon (some («namespace».Short (implode (lit "Stackload"))))
                      [Pvar (implode (lit "v74")), Pvar (implode (lit "v73"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "String_1")))))
                              [App Strcat
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "Int"))
                                                («namespace».Short (implode (lit "toString")))),
                                            Ident («namespace».Short (implode (lit "v74")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (StrLit (implode (lit " := stack["))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "num_to_hex_mlstring")))),
                                                    Ident («namespace».Short (implode (lit "v73")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (StrLit (implode (lit "]"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (Pcon (some («namespace».Short (implode (lit "Stackloadany"))))
                      [Pvar (implode (lit "v76")), Pvar (implode (lit "v75"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "String_1")))))
                              [App Strcat
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "Int"))
                                                («namespace».Short (implode (lit "toString")))),
                                            Ident («namespace».Short (implode (lit "v76")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (StrLit (implode (lit " := stack[var "))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "Int"))
                                                        («namespace».Short (implode (lit "toString")))),
                                                    Ident («namespace».Short (implode (lit "v75")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (StrLit (implode (lit "]"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (Pcon (some («namespace».Short (implode (lit "Stackgetsize")))) [Pvar (implode (lit "v77"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_num")))),
                            Lit (StrLit (implode (lit "stack_get_size")))],
                        Ident («namespace».Short (implode (lit "v77")))]),
                  (Pcon (some («namespace».Short (implode (lit "Stacksetsize")))) [Pvar (implode (lit "v78"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_num")))),
                            Lit (StrLit (implode (lit "stack_set_size")))],
                        Ident («namespace».Short (implode (lit "v78")))]),
                  (Pcon (some («namespace».Short (implode (lit "Bitmapload"))))
                      [Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "String_1")))))
                              [App Strcat
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "Int"))
                                                («namespace».Short (implode (lit "toString")))),
                                            Ident («namespace».Short (implode (lit "v80")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (StrLit (implode (lit " := bitmap["))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "num_to_hex_mlstring")))),
                                                    Ident («namespace».Short (implode (lit "v79")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (StrLit (implode (lit "]"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (Pcon (some («namespace».Short (implode (lit "Halt")))) [Pvar (implode (lit "v81"))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "item_with_num")))),
                            Lit (StrLit (implode (lit "halt")))],
                        Ident («namespace».Short (implode (lit "v81")))])])))),
      (implode (lit "preslang_stack_prog_to_display_list"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  ast.If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))])
                    (Con (some («namespace».Short (implode (lit "[]")))) [])
                    (Con (some («namespace».Short (implode (lit "::"))))
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "preslang_stack_prog_to_display"))),
                                    Let (some (implode (lit "k")))
                                      (App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])
                                      (ast.If
                                        (App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                                Ident («namespace».Short (implode (lit "v4")))],
                            Ident («namespace».Short (implode (lit "v2")))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "preslang_stack_prog_to_display_list"))),
                                    Let (some (implode (lit "k")))
                                      (App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])
                                      (ast.If
                                        (App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                                Ident («namespace».Short (implode (lit "v4")))],
                            Ident («namespace».Short (implode (lit "v1")))]]))])))]
    (implode (lit "preslang_stack_prog_to_display_list"))

/- HOL4: from_stackProg_env_97 =
  write «preslang_stack_prog_to_display» preslang_stack_prog_to_display_v
    (write «preslang_stack_prog_to_display_list» preslang_stack_prog_to_display_list_v from_stackProg_env_96) -/
def from_stackProg_env_97 : sem_env v :=
  write (implode (lit "preslang_stack_prog_to_display")) preslang_stack_prog_to_display_v
    (write (implode (lit "preslang_stack_prog_to_display_list")) preslang_stack_prog_to_display_list_v
      from_stackProg_env_96)

/- HOL4: preslang_stack_fun_to_display_v =
  Closure (merge_env from_stackProg_env_97 (merge_env from_labProg_env_280 init_env)) «v5»
    (Fun «v6»
       (Mat (Var (Short «v6»))
          [(Pcon NONE [Pvar «v4»; Pvar «v3»],
            Mat (Var (Short «v3»))
              [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                Con (SOME (Long «explorerProg» (Short «Tuple»)))
                  [Con (SOME (Short «::»))
                     [Con (SOME (Long «explorerProg» (Short «String_1»))) [Lit (StrLit «func»)];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «String_1»)))
                           [App Opapp
                              [App Opapp [Var (Long «explorerProg» (Short «attach_name»)); Var (Short «v5»)];
                               Con (SOME (Short «Some»)) [Var (Short «v4»)]]];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «preslang_stack_prog_to_display»); Lit (IntLit 1000000000)];
                                  Var (Short «v5»)]; Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]])])])) -/
def preslang_stack_fun_to_display_v : v :=
  Closure (merge_env from_stackProg_env_97 (merge_env from_labProg_env_280 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v6"))
      (Mat (Ident («namespace».Short (implode (lit "v6"))))
        [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
            Mat (Ident («namespace».Short (implode (lit "v3"))))
              [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tuple")))))
                    [Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "String_1")))))
                            [Lit (StrLit (implode (lit "func")))],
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
                                          Ident («namespace».Short (implode (lit "v5")))],
                                      Con (some («namespace».Short (implode (lit "Some"))))
                                        [Ident («namespace».Short (implode (lit "v4")))]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "preslang_stack_prog_to_display"))),
                                              Lit (IntLit (int_of_num 1000000000))],
                                          Ident («namespace».Short (implode (lit "v5")))],
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]])])]))

/- HOL4: from_stackProg_env_98 =
  write «preslang_stack_fun_to_display» preslang_stack_fun_to_display_v from_stackProg_env_97 -/
def from_stackProg_env_98 : sem_env v :=
  write (implode (lit "preslang_stack_fun_to_display")) preslang_stack_fun_to_display_v from_stackProg_env_97

/- HOL4: (∀v. STACKLANG_PROG_TYPE Skip v ⇔ v = Conv (SOME (TypeStamp «Skip_1» 134 0)) []) ∧
  (∀x_1_x2_1_ v.
     STACKLANG_PROG_TYPE (Inst x_1_x2_1_) v ⇔
     ∃v32_1. v = Conv (SOME (TypeStamp «Inst_1» 134 1)) [v32_1] ∧ ASM_INST_TYPE x_1_x2_1_ v32_1) ∧
  (∀x_3_x3_1_ x_2_x3_2_ v.
     STACKLANG_PROG_TYPE (Get x_3_x3_1_ x_2_x3_2_) v ⇔
     ∃v31_1 v31_2.
       v = Conv (SOME (TypeStamp «Get» 134 2)) [v31_1; v31_2] ∧ NUM x_3_x3_1_ v31_1 ∧
       STACKLANG_STORE_NAME_TYPE x_2_x3_2_ v31_2) ∧
  (∀x_5_x4_1_ x_4_x4_2_ v.
     STACKLANG_PROG_TYPE (Set x_5_x4_1_ x_4_x4_2_) v ⇔
     ∃v30_1 v30_2.
       v = Conv (SOME (TypeStamp «Set» 134 3)) [v30_1; v30_2] ∧ STACKLANG_STORE_NAME_TYPE x_5_x4_1_ v30_1 ∧
       NUM x_4_x4_2_ v30_2) ∧
  (∀x_8_x5_1_ x_7_x5_2_ x_6_x5_3_ v.
     STACKLANG_PROG_TYPE (OpCurrHeap x_8_x5_1_ x_7_x5_2_ x_6_x5_3_) v ⇔
     ∃v29_1 v29_2 v29_3.
       v = Conv (SOME (TypeStamp «Opcurrheap» 134 4)) [v29_1; v29_2; v29_3] ∧ ASM_BINOP_TYPE x_8_x5_1_ v29_1 ∧
       NUM x_7_x5_2_ v29_2 ∧ NUM x_6_x5_3_ v29_3) ∧
  (∀x_9_x6_3_ x_11_x6_1_ x_10_x6_2_ v.
     STACKLANG_PROG_TYPE (Call x_11_x6_1_ x_10_x6_2_ x_9_x6_3_) v ⇔
     ∃v28_1 v28_2 v28_3.
       v = Conv (SOME (TypeStamp «Call_1» 134 5)) [v28_1; v28_2; v28_3] ∧
       OPTION_TYPE (PAIR_TYPE STACKLANG_PROG_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) x_11_x6_1_ v28_1 ∧
       SUM_TYPE NUM NUM x_10_x6_2_ v28_2 ∧
       OPTION_TYPE (PAIR_TYPE STACKLANG_PROG_TYPE (PAIR_TYPE NUM NUM)) x_9_x6_3_ v28_3) ∧
  (∀x_13_x7_1_ x_12_x7_2_ v.
     STACKLANG_PROG_TYPE (Seq x_13_x7_1_ x_12_x7_2_) v ⇔
     ∃v27_1 v27_2.
       v = Conv (SOME (TypeStamp «Seq» 134 6)) [v27_1; v27_2] ∧ STACKLANG_PROG_TYPE x_13_x7_1_ v27_1 ∧
       STACKLANG_PROG_TYPE x_12_x7_2_ v27_2) ∧
  (∀x_18_x8_1_ x_17_x8_2_ x_16_x8_3_ x_15_x8_4_ x_14_x8_5_ v.
     STACKLANG_PROG_TYPE (If x_18_x8_1_ x_17_x8_2_ x_16_x8_3_ x_15_x8_4_ x_14_x8_5_) v ⇔
     ∃v26_1 v26_2 v26_3 v26_4 v26_5.
       v = Conv (SOME (TypeStamp «If» 134 7)) [v26_1; v26_2; v26_3; v26_4; v26_5] ∧ ASM_CMP_TYPE x_18_x8_1_ v26_1 ∧
       NUM x_17_x8_2_ v26_2 ∧ ASM_REG_IMM_TYPE x_16_x8_3_ v26_3 ∧ STACKLANG_PROG_TYPE x_15_x8_4_ v26_4 ∧
       STACKLANG_PROG_TYPE x_14_x8_5_ v26_5) ∧
  (∀x_19_x9_1_ v.
     STACKLANG_PROG_TYPE (Loop x_19_x9_1_) v ⇔
     ∃v25_1. v = Conv (SOME (TypeStamp «Loop» 134 8)) [v25_1] ∧ STACKLANG_PROG_TYPE x_19_x9_1_ v25_1) ∧
  (∀x_22_x10_1_ x_21_x10_2_ x_20_x10_3_ v.
     STACKLANG_PROG_TYPE (JumpLower x_22_x10_1_ x_21_x10_2_ x_20_x10_3_) v ⇔
     ∃v24_1 v24_2 v24_3.
       v = Conv (SOME (TypeStamp «Jumplower» 134 9)) [v24_1; v24_2; v24_3] ∧ NUM x_22_x10_1_ v24_1 ∧
       NUM x_21_x10_2_ v24_2 ∧ NUM x_20_x10_3_ v24_3) ∧
  (∀x_23_x11_1_ v.
     STACKLANG_PROG_TYPE (Alloc x_23_x11_1_) v ⇔
     ∃v23_1. v = Conv (SOME (TypeStamp «Alloc» 134 10)) [v23_1] ∧ NUM x_23_x11_1_ v23_1) ∧
  (∀x_26_x12_1_ x_25_x12_2_ x_24_x12_3_ v.
     STACKLANG_PROG_TYPE (StoreConsts x_26_x12_1_ x_25_x12_2_ x_24_x12_3_) v ⇔
     ∃v22_1 v22_2 v22_3.
       v = Conv (SOME (TypeStamp «Storeconsts» 134 11)) [v22_1; v22_2; v22_3] ∧ NUM x_26_x12_1_ v22_1 ∧
       NUM x_25_x12_2_ v22_2 ∧ OPTION_TYPE NUM x_24_x12_3_ v22_3) ∧
  (∀x_27_x13_1_ v.
     STACKLANG_PROG_TYPE (Raise x_27_x13_1_) v ⇔
     ∃v21_1. v = Conv (SOME (TypeStamp «Raise» 134 12)) [v21_1] ∧ NUM x_27_x13_1_ v21_1) ∧
  (∀x_28_x14_1_ v.
     STACKLANG_PROG_TYPE (Return x_28_x14_1_) v ⇔
     ∃v20_1. v = Conv (SOME (TypeStamp «Return_1» 134 13)) [v20_1] ∧ NUM x_28_x14_1_ v20_1) ∧
  (∀x_29_x15_1_ v.
     STACKLANG_PROG_TYPE (Break x_29_x15_1_) v ⇔
     ∃v19_1. v = Conv (SOME (TypeStamp «Break» 134 14)) [v19_1] ∧ NUM x_29_x15_1_ v19_1) ∧
  (∀x_30_x16_1_ v.
     STACKLANG_PROG_TYPE (Continue x_30_x16_1_) v ⇔
     ∃v18_1. v = Conv (SOME (TypeStamp «Continue» 134 15)) [v18_1] ∧ NUM x_30_x16_1_ v18_1) ∧
  (∀x_36_x17_1_ x_35_x17_2_ x_34_x17_3_ x_33_x17_4_ x_32_x17_5_ x_31_x17_6_ v.
     STACKLANG_PROG_TYPE (FFI x_36_x17_1_ x_35_x17_2_ x_34_x17_3_ x_33_x17_4_ x_32_x17_5_ x_31_x17_6_) v ⇔
     ∃v17_1 v17_2 v17_3 v17_4 v17_5 v17_6.
       v = Conv (SOME (TypeStamp «Ffi» 134 16)) [v17_1; v17_2; v17_3; v17_4; v17_5; v17_6] ∧
       STRING_TYPE x_36_x17_1_ v17_1 ∧ NUM x_35_x17_2_ v17_2 ∧ NUM x_34_x17_3_ v17_3 ∧ NUM x_33_x17_4_ v17_4 ∧
       NUM x_32_x17_5_ v17_5 ∧ NUM x_31_x17_6_ v17_6) ∧
  (∀v. STACKLANG_PROG_TYPE Tick v ⇔ v = Conv (SOME (TypeStamp «Tick» 134 17)) []) ∧
  (∀x_39_x19_1_ x_38_x19_2_ x_37_x19_3_ v.
     STACKLANG_PROG_TYPE (LocValue x_39_x19_1_ x_38_x19_2_ x_37_x19_3_) v ⇔
     ∃v15_1 v15_2 v15_3.
       v = Conv (SOME (TypeStamp «Locvalue» 134 18)) [v15_1; v15_2; v15_3] ∧ NUM x_39_x19_1_ v15_1 ∧
       NUM x_38_x19_2_ v15_2 ∧ NUM x_37_x19_3_ v15_3) ∧
  (∀x_45_x20_1_ x_44_x20_2_ x_43_x20_3_ x_42_x20_4_ x_41_x20_5_ x_40_x20_6_ v.
     STACKLANG_PROG_TYPE (Install x_45_x20_1_ x_44_x20_2_ x_43_x20_3_ x_42_x20_4_ x_41_x20_5_ x_40_x20_6_) v ⇔
     ∃v14_1 v14_2 v14_3 v14_4 v14_5 v14_6.
       v = Conv (SOME (TypeStamp «Install» 134 19)) [v14_1; v14_2; v14_3; v14_4; v14_5; v14_6] ∧ NUM x_45_x20_1_ v14_1 ∧
       NUM x_44_x20_2_ v14_2 ∧ NUM x_43_x20_3_ v14_3 ∧ NUM x_42_x20_4_ v14_4 ∧ NUM x_41_x20_5_ v14_5 ∧
       NUM x_40_x20_6_ v14_6) ∧
  (∀x_48_x21_1_ x_47_x21_2_ x_46_x21_3_ v.
     STACKLANG_PROG_TYPE (ShMemOp x_48_x21_1_ x_47_x21_2_ x_46_x21_3_) v ⇔
     ∃v13_1 v13_2 v13_3.
       v = Conv (SOME (TypeStamp «Shmemop» 134 20)) [v13_1; v13_2; v13_3] ∧ ASM_MEMOP_TYPE x_48_x21_1_ v13_1 ∧
       NUM x_47_x21_2_ v13_2 ∧ ASM_ADDR_TYPE x_46_x21_3_ v13_3) ∧
  (∀x_50_x22_1_ x_49_x22_2_ v.
     STACKLANG_PROG_TYPE (DataBufferWrite x_50_x22_1_ x_49_x22_2_) v ⇔
     ∃v12_1 v12_2.
       v = Conv (SOME (TypeStamp «Databufferwrite» 134 21)) [v12_1; v12_2] ∧ NUM x_50_x22_1_ v12_1 ∧
       NUM x_49_x22_2_ v12_2) ∧
  (∀x_51_x23_1_ v.
     STACKLANG_PROG_TYPE (RawCall x_51_x23_1_) v ⇔
     ∃v11_1. v = Conv (SOME (TypeStamp «Rawcall» 134 22)) [v11_1] ∧ NUM x_51_x23_1_ v11_1) ∧
  (∀x_52_x24_1_ v.
     STACKLANG_PROG_TYPE (StackAlloc x_52_x24_1_) v ⇔
     ∃v10_1. v = Conv (SOME (TypeStamp «Stackalloc» 134 23)) [v10_1] ∧ NUM x_52_x24_1_ v10_1) ∧
  (∀x_53_x25_1_ v.
     STACKLANG_PROG_TYPE (StackFree x_53_x25_1_) v ⇔
     ∃v9_1. v = Conv (SOME (TypeStamp «Stackfree» 134 24)) [v9_1] ∧ NUM x_53_x25_1_ v9_1) ∧
  (∀x_55_x26_1_ x_54_x26_2_ v.
     STACKLANG_PROG_TYPE (StackStore x_55_x26_1_ x_54_x26_2_) v ⇔
     ∃v8_1 v8_2.
       v = Conv (SOME (TypeStamp «Stackstore» 134 25)) [v8_1; v8_2] ∧ NUM x_55_x26_1_ v8_1 ∧ NUM x_54_x26_2_ v8_2) ∧
  (∀x_57_x27_1_ x_56_x27_2_ v.
     STACKLANG_PROG_TYPE (StackStoreAny x_57_x27_1_ x_56_x27_2_) v ⇔
     ∃v7_1 v7_2.
       v = Conv (SOME (TypeStamp «Stackstoreany» 134 26)) [v7_1; v7_2] ∧ NUM x_57_x27_1_ v7_1 ∧ NUM x_56_x27_2_ v7_2) ∧
  (∀x_59_x28_1_ x_58_x28_2_ v.
     STACKLANG_PROG_TYPE (StackLoad x_59_x28_1_ x_58_x28_2_) v ⇔
     ∃v6_1 v6_2.
       v = Conv (SOME (TypeStamp «Stackload» 134 27)) [v6_1; v6_2] ∧ NUM x_59_x28_1_ v6_1 ∧ NUM x_58_x28_2_ v6_2) ∧
  (∀x_61_x29_1_ x_60_x29_2_ v.
     STACKLANG_PROG_TYPE (StackLoadAny x_61_x29_1_ x_60_x29_2_) v ⇔
     ∃v5_1 v5_2.
       v = Conv (SOME (TypeStamp «Stackloadany» 134 28)) [v5_1; v5_2] ∧ NUM x_61_x29_1_ v5_1 ∧ NUM x_60_x29_2_ v5_2) ∧
  (∀x_62_x30_1_ v.
     STACKLANG_PROG_TYPE (StackGetSize x_62_x30_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Stackgetsize» 134 29)) [v4_1] ∧ NUM x_62_x30_1_ v4_1) ∧
  (∀x_63_x31_1_ v.
     STACKLANG_PROG_TYPE (StackSetSize x_63_x31_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Stacksetsize» 134 30)) [v3_1] ∧ NUM x_63_x31_1_ v3_1) ∧
  (∀x_65_x32_1_ x_64_x32_2_ v.
     STACKLANG_PROG_TYPE (BitmapLoad x_65_x32_1_ x_64_x32_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Bitmapload» 134 31)) [v2_1; v2_2] ∧ NUM x_65_x32_1_ v2_1 ∧ NUM x_64_x32_2_ v2_2) ∧
  ∀x_66_x33_1_ v.
    STACKLANG_PROG_TYPE (Halt x_66_x33_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Halt» 134 32)) [v1_1] ∧ NUM x_66_x33_1_ v1_1 -/
def STACKLANG_PROG_TYPE : prog → semanticPrimitives.v → Prop
  | Skip, v => v = Conv (some (TypeStamp (implode (lit "Skip_1")) 134 0)) []
  | Inst x_1_x2_1_, v =>
    ∃ v32_1, v = Conv (some (TypeStamp (implode (lit "Inst_1")) 134 1)) [v32_1] ∧ ASM_INST_TYPE x_1_x2_1_ v32_1
  | Get x_3_x3_1_ x_2_x3_2_, v =>
    ∃ v31_1 v31_2,
      v = Conv (some (TypeStamp (implode (lit "Get")) 134 2)) [v31_1, v31_2] ∧
        NUM x_3_x3_1_ v31_1 ∧ STACKLANG_STORE_NAME_TYPE x_2_x3_2_ v31_2
  | Set x_5_x4_1_ x_4_x4_2_, v =>
    ∃ v30_1 v30_2,
      v = Conv (some (TypeStamp (implode (lit "Set")) 134 3)) [v30_1, v30_2] ∧
        STACKLANG_STORE_NAME_TYPE x_5_x4_1_ v30_1 ∧ NUM x_4_x4_2_ v30_2
  | OpCurrHeap x_8_x5_1_ x_7_x5_2_ x_6_x5_3_, v =>
    ∃ v29_1 v29_2 v29_3,
      v = Conv (some (TypeStamp (implode (lit "Opcurrheap")) 134 4)) [v29_1, v29_2, v29_3] ∧
        ASM_BINOP_TYPE x_8_x5_1_ v29_1 ∧ NUM x_7_x5_2_ v29_2 ∧ NUM x_6_x5_3_ v29_3
  | Call x_11_x6_1_ x_10_x6_2_ x_9_x6_3_, v =>
    ∃ v28_1 v28_2 v28_3,
      v = Conv (some (TypeStamp (implode (lit "Call_1")) 134 5)) [v28_1, v28_2, v28_3] ∧
        OPTION_TYPE (PAIR_TYPE STACKLANG_PROG_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) x_11_x6_1_ v28_1 ∧
          SUM_TYPE NUM NUM x_10_x6_2_ v28_2 ∧
            OPTION_TYPE (PAIR_TYPE STACKLANG_PROG_TYPE (PAIR_TYPE NUM NUM)) x_9_x6_3_ v28_3
  | stackLang.Seq x_13_x7_1_ x_12_x7_2_, v =>
    ∃ v27_1 v27_2,
      v = Conv (some (TypeStamp (implode (lit "Seq")) 134 6)) [v27_1, v27_2] ∧
        STACKLANG_PROG_TYPE x_13_x7_1_ v27_1 ∧ STACKLANG_PROG_TYPE x_12_x7_2_ v27_2
  | stackLang.If x_18_x8_1_ x_17_x8_2_ x_16_x8_3_ x_15_x8_4_ x_14_x8_5_, v =>
    ∃ v26_1 v26_2 v26_3 v26_4 v26_5,
      v = Conv (some (TypeStamp (implode (lit "If")) 134 7)) [v26_1, v26_2, v26_3, v26_4, v26_5] ∧
        ASM_CMP_TYPE x_18_x8_1_ v26_1 ∧
          NUM x_17_x8_2_ v26_2 ∧
            ASM_REG_IMM_TYPE x_16_x8_3_ v26_3 ∧
              STACKLANG_PROG_TYPE x_15_x8_4_ v26_4 ∧ STACKLANG_PROG_TYPE x_14_x8_5_ v26_5
  | Loop x_19_x9_1_, v =>
    ∃ v25_1, v = Conv (some (TypeStamp (implode (lit "Loop")) 134 8)) [v25_1] ∧ STACKLANG_PROG_TYPE x_19_x9_1_ v25_1
  | JumpLower x_22_x10_1_ x_21_x10_2_ x_20_x10_3_, v =>
    ∃ v24_1 v24_2 v24_3,
      v = Conv (some (TypeStamp (implode (lit "Jumplower")) 134 9)) [v24_1, v24_2, v24_3] ∧
        NUM x_22_x10_1_ v24_1 ∧ NUM x_21_x10_2_ v24_2 ∧ NUM x_20_x10_3_ v24_3
  | Alloc x_23_x11_1_, v =>
    ∃ v23_1, v = Conv (some (TypeStamp (implode (lit "Alloc")) 134 10)) [v23_1] ∧ NUM x_23_x11_1_ v23_1
  | StoreConsts x_26_x12_1_ x_25_x12_2_ x_24_x12_3_, v =>
    ∃ v22_1 v22_2 v22_3,
      v = Conv (some (TypeStamp (implode (lit "Storeconsts")) 134 11)) [v22_1, v22_2, v22_3] ∧
        NUM x_26_x12_1_ v22_1 ∧ NUM x_25_x12_2_ v22_2 ∧ OPTION_TYPE NUM x_24_x12_3_ v22_3
  | Raise x_27_x13_1_, v =>
    ∃ v21_1, v = Conv (some (TypeStamp (implode (lit "Raise")) 134 12)) [v21_1] ∧ NUM x_27_x13_1_ v21_1
  | Return x_28_x14_1_, v =>
    ∃ v20_1, v = Conv (some (TypeStamp (implode (lit "Return_1")) 134 13)) [v20_1] ∧ NUM x_28_x14_1_ v20_1
  | Break x_29_x15_1_, v =>
    ∃ v19_1, v = Conv (some (TypeStamp (implode (lit "Break")) 134 14)) [v19_1] ∧ NUM x_29_x15_1_ v19_1
  | Continue x_30_x16_1_, v =>
    ∃ v18_1, v = Conv (some (TypeStamp (implode (lit "Continue")) 134 15)) [v18_1] ∧ NUM x_30_x16_1_ v18_1
  | FFI x_36_x17_1_ x_35_x17_2_ x_34_x17_3_ x_33_x17_4_ x_32_x17_5_ x_31_x17_6_, v =>
    ∃ v17_1 v17_2 v17_3 v17_4 v17_5 v17_6,
      v = Conv (some (TypeStamp (implode (lit "Ffi")) 134 16)) [v17_1, v17_2, v17_3, v17_4, v17_5, v17_6] ∧
        STRING_TYPE x_36_x17_1_ v17_1 ∧
          NUM x_35_x17_2_ v17_2 ∧
            NUM x_34_x17_3_ v17_3 ∧ NUM x_33_x17_4_ v17_4 ∧ NUM x_32_x17_5_ v17_5 ∧ NUM x_31_x17_6_ v17_6
  | Tick, v => v = Conv (some (TypeStamp (implode (lit "Tick")) 134 17)) []
  | LocValue x_39_x19_1_ x_38_x19_2_ x_37_x19_3_, v =>
    ∃ v15_1 v15_2 v15_3,
      v = Conv (some (TypeStamp (implode (lit "Locvalue")) 134 18)) [v15_1, v15_2, v15_3] ∧
        NUM x_39_x19_1_ v15_1 ∧ NUM x_38_x19_2_ v15_2 ∧ NUM x_37_x19_3_ v15_3
  | Install x_45_x20_1_ x_44_x20_2_ x_43_x20_3_ x_42_x20_4_ x_41_x20_5_ x_40_x20_6_, v =>
    ∃ v14_1 v14_2 v14_3 v14_4 v14_5 v14_6,
      v = Conv (some (TypeStamp (implode (lit "Install")) 134 19)) [v14_1, v14_2, v14_3, v14_4, v14_5, v14_6] ∧
        NUM x_45_x20_1_ v14_1 ∧
          NUM x_44_x20_2_ v14_2 ∧
            NUM x_43_x20_3_ v14_3 ∧ NUM x_42_x20_4_ v14_4 ∧ NUM x_41_x20_5_ v14_5 ∧ NUM x_40_x20_6_ v14_6
  | ShMemOp x_48_x21_1_ x_47_x21_2_ x_46_x21_3_, v =>
    ∃ v13_1 v13_2 v13_3,
      v = Conv (some (TypeStamp (implode (lit "Shmemop")) 134 20)) [v13_1, v13_2, v13_3] ∧
        ASM_MEMOP_TYPE x_48_x21_1_ v13_1 ∧ NUM x_47_x21_2_ v13_2 ∧ ASM_ADDR_TYPE x_46_x21_3_ v13_3
  | DataBufferWrite x_50_x22_1_ x_49_x22_2_, v =>
    ∃ v12_1 v12_2,
      v = Conv (some (TypeStamp (implode (lit "Databufferwrite")) 134 21)) [v12_1, v12_2] ∧
        NUM x_50_x22_1_ v12_1 ∧ NUM x_49_x22_2_ v12_2
  | RawCall x_51_x23_1_, v =>
    ∃ v11_1, v = Conv (some (TypeStamp (implode (lit "Rawcall")) 134 22)) [v11_1] ∧ NUM x_51_x23_1_ v11_1
  | StackAlloc x_52_x24_1_, v =>
    ∃ v10_1, v = Conv (some (TypeStamp (implode (lit "Stackalloc")) 134 23)) [v10_1] ∧ NUM x_52_x24_1_ v10_1
  | StackFree x_53_x25_1_, v =>
    ∃ v9_1, v = Conv (some (TypeStamp (implode (lit "Stackfree")) 134 24)) [v9_1] ∧ NUM x_53_x25_1_ v9_1
  | StackStore x_55_x26_1_ x_54_x26_2_, v =>
    ∃ v8_1 v8_2,
      v = Conv (some (TypeStamp (implode (lit "Stackstore")) 134 25)) [v8_1, v8_2] ∧
        NUM x_55_x26_1_ v8_1 ∧ NUM x_54_x26_2_ v8_2
  | StackStoreAny x_57_x27_1_ x_56_x27_2_, v =>
    ∃ v7_1 v7_2,
      v = Conv (some (TypeStamp (implode (lit "Stackstoreany")) 134 26)) [v7_1, v7_2] ∧
        NUM x_57_x27_1_ v7_1 ∧ NUM x_56_x27_2_ v7_2
  | StackLoad x_59_x28_1_ x_58_x28_2_, v =>
    ∃ v6_1 v6_2,
      v = Conv (some (TypeStamp (implode (lit "Stackload")) 134 27)) [v6_1, v6_2] ∧
        NUM x_59_x28_1_ v6_1 ∧ NUM x_58_x28_2_ v6_2
  | StackLoadAny x_61_x29_1_ x_60_x29_2_, v =>
    ∃ v5_1 v5_2,
      v = Conv (some (TypeStamp (implode (lit "Stackloadany")) 134 28)) [v5_1, v5_2] ∧
        NUM x_61_x29_1_ v5_1 ∧ NUM x_60_x29_2_ v5_2
  | StackGetSize x_62_x30_1_, v =>
    ∃ v4_1, v = Conv (some (TypeStamp (implode (lit "Stackgetsize")) 134 29)) [v4_1] ∧ NUM x_62_x30_1_ v4_1
  | StackSetSize x_63_x31_1_, v =>
    ∃ v3_1, v = Conv (some (TypeStamp (implode (lit "Stacksetsize")) 134 30)) [v3_1] ∧ NUM x_63_x31_1_ v3_1
  | BitmapLoad x_65_x32_1_ x_64_x32_2_, v =>
    ∃ v2_1 v2_2,
      v = Conv (some (TypeStamp (implode (lit "Bitmapload")) 134 31)) [v2_1, v2_2] ∧
        NUM x_65_x32_1_ v2_1 ∧ NUM x_64_x32_2_ v2_2
  | Halt x_66_x33_1_, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "Halt")) 134 32)) [v1_1] ∧ NUM x_66_x33_1_ v1_1

/- HOL4: from_stackProg_env_99 = write_mod «from_stackProg» from_stackProg_env_98 from_labProg_env_280 -/
def from_stackProg_env_99 : sem_env v :=
  write_mod (implode (lit "from_stackProg")) from_stackProg_env_98 from_labProg_env_280

end from_stackProg
