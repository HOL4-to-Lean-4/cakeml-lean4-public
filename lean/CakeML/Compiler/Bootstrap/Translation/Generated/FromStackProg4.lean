import CakeML.Compiler.Bootstrap.Translation.Generated.FromStackProg3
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

/- HOL4: from_stackProg_env_38 = write «stack_alloc_word_gc_code» stack_alloc_word_gc_code_v from_stackProg_env_37 -/
def from_stackProg_env_38 : sem_env v :=
  write (implode (lit "stack_alloc_word_gc_code")) stack_alloc_word_gc_code_v from_stackProg_env_37

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def backend_common_stack_num_stubs_v : v := (HOL.Aux.specPick fun x => NUM stack_num_stubs x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_stackProg_env_38 (merge_env from_labProg_env_280 init_env))
          (Lit (IntLit (int_of_num 5))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 5))) → refs' = [])).val

/- HOL4: from_stackProg_env_39 =
  write «backend_common_stack_num_stubs» backend_common_stack_num_stubs_v from_stackProg_env_38 -/
def from_stackProg_env_39 : sem_env v :=
  write (implode (lit "backend_common_stack_num_stubs")) backend_common_stack_num_stubs_v from_stackProg_env_38

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def stacklang_gc_stub_location_v : v := (HOL.Aux.specPick fun x => NUM gc_stub_location x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_stackProg_env_39 (merge_env from_labProg_env_280 init_env))
          (Let (some (implode (lit "k")))
            (App (Arith ast.Sub IntT)
              [Ident («namespace».Short (implode (lit "backend_common_stack_num_stubs"))),
                Lit (IntLit (int_of_num 1))])
            (ast.If
              (App (Test (Compare Lt) IntT)
                [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
              (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Let (some (implode (lit "k")))
              (App (Arith ast.Sub IntT)
                [Ident («namespace».Short (implode (lit "backend_common_stack_num_stubs"))),
                  Lit (IntLit (int_of_num 1))])
              (ast.If
                (App (Test (Compare Lt) IntT)
                  [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))) →
          refs' = [])).val

/- HOL4: from_stackProg_env_40 = write «stacklang_gc_stub_location» stacklang_gc_stub_location_v from_stackProg_env_39 -/
def from_stackProg_env_40 : sem_env v :=
  write (implode (lit "stacklang_gc_stub_location")) stacklang_gc_stub_location_v from_stackProg_env_39

/- HOL4: stack_alloc_stubs_v =
  Closure (merge_env from_stackProg_env_40 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «::»))
          [Con NONE
             [Var (Short «stacklang_gc_stub_location»);
              Con NONE
                [Con (SOME (Short «Seq»))
                   [App Opapp [App Opapp [Var (Short «stack_alloc_word_gc_code»); Var (Short «v1»)]; Var (Short «v2»)];
                    Con (SOME (Short «Return_1»)) [Lit (IntLit 0)]];
                 Con (SOME (Long «explorerProg» (Short «Metadata»)))
                   [Lit (StrLit «_GC»);
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Stub»))) []; Con (SOME (Short «[]»)) []]]]];
           Con (SOME (Short «[]»)) []])) -/
def stack_alloc_stubs_v : v :=
  Closure (merge_env from_stackProg_env_40 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "::"))))
        [Con none
            [Ident («namespace».Short (implode (lit "stacklang_gc_stub_location"))),
              Con none
                [Con (some («namespace».Short (implode (lit "Seq"))))
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "stack_alloc_word_gc_code"))),
                              Ident («namespace».Short (implode (lit "v1")))],
                          Ident («namespace».Short (implode (lit "v2")))],
                      Con (some («namespace».Short (implode (lit "Return_1")))) [Lit (IntLit (int_of_num 0))]],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Metadata")))))
                    [Lit (StrLit (implode (lit "_GC"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Stub")))))
                            [],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]],
          Con (some («namespace».Short (implode (lit "[]")))) []]))

/- HOL4: from_stackProg_env_41 = write «stack_alloc_stubs» stack_alloc_stubs_v from_stackProg_env_40 -/
def from_stackProg_env_41 : sem_env v :=
  write (implode (lit "stack_alloc_stubs")) stack_alloc_stubs_v from_stackProg_env_40

/- HOL4: stack_alloc_comp_v =
  Recclosure (merge_env from_stackProg_env_41 (merge_env from_labProg_env_280 init_env))
    [(«stack_alloc_comp»,«v102»,
      Fun «v101»
        (Fun «v103»
           (Mat (Var (Short «v103»))
              [(Pcon (SOME (Short «Skip_1»)) [],Con NONE [Var (Short «v103»); Var (Short «v101»)]);
               (Pcon (SOME (Short «Inst_1»)) [Pvar «v1»],Con NONE [Var (Short «v103»); Var (Short «v101»)]);
               (Pcon (SOME (Short «Get»)) [Pvar «v3»; Pvar «v2»],Con NONE [Var (Short «v103»); Var (Short «v101»)]);
               (Pcon (SOME (Short «Set»)) [Pvar «v5»; Pvar «v4»],Con NONE [Var (Short «v103»); Var (Short «v101»)]);
               (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»],
                Con NONE [Var (Short «v103»); Var (Short «v101»)]);
               (Pcon (SOME (Short «Call_1»)) [Pvar «v29»; Pvar «v28»; Pvar «v27»],
                Mat (Var (Short «v29»))
                  [(Pcon (SOME (Short «None»)) [],
                    Con NONE
                      [Con (SOME (Short «Call_1»))
                         [Con (SOME (Short «None»)) []; Var (Short «v28»); Con (SOME (Short «None»)) []];
                       Var (Short «v101»)]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v26»],
                    Mat (Var (Short «v26»))
                      [(Pcon NONE [Pvar «v25»; Pvar «v24»],
                        Mat (Var (Short «v24»))
                          [(Pcon NONE [Pvar «v23»; Pvar «v22»],
                            Mat (Var (Short «v22»))
                              [(Pcon NONE [Pvar «v21»; Pvar «v20»],
                                Let (SOME «v19»)
                                  (App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «stack_alloc_comp»); Var (Short «v102»)];
                                         Var (Short «v101»)]; Var (Short «v25»)])
                                  (Mat (Var (Short «v19»))
                                     [(Pcon NONE [Pvar «v18»; Pvar «v17»],
                                       Mat (Var (Short «v27»))
                                         [(Pcon (SOME (Short «None»)) [],
                                           Con NONE
                                             [Con (SOME (Short «Call_1»))
                                                [Con (SOME (Short «Some»))
                                                   [Con NONE
                                                      [Var (Short «v18»);
                                                       Con NONE
                                                         [Var (Short «v23»);
                                                          Con NONE [Var (Short «v21»); Var (Short «v20»)]]]];
                                                 Var (Short «v28»); Con (SOME (Short «None»)) []]; Var (Short «v17»)]);
                                          (Pcon (SOME (Short «Some»)) [Pvar «v16»],
                                           Mat (Var (Short «v16»))
                                             [(Pcon NONE [Pvar «v15»; Pvar «v14»],
                                               Mat (Var (Short «v14»))
                                                 [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                                                   Let (SOME «v11»)
                                                     (App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [Var (Short «stack_alloc_comp»); Var (Short «v102»)];
                                                            Var (Short «v17»)]; Var (Short «v15»)])
                                                     (Mat (Var (Short «v11»))
                                                        [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                                                          Con NONE
                                                            [Con (SOME (Short «Call_1»))
                                                               [Con (SOME (Short «Some»))
                                                                  [Con NONE
                                                                     [Var (Short «v18»);
                                                                      Con NONE
                                                                        [Var (Short «v23»);
                                                                         Con NONE [Var (Short «v21»); Var (Short «v20»)]]]];
                                                                Var (Short «v28»);
                                                                Con (SOME (Short «Some»))
                                                                  [Con NONE
                                                                     [Var (Short «v10»);
                                                                      Con NONE [Var (Short «v13»); Var (Short «v12»)]]]];
                                                             Var (Short «v9»)])]))])])])]))])])])]);
               (Pcon (SOME (Short «Seq»)) [Pvar «v37»; Pvar «v36»],
                Let (SOME «v35»)
                  (App Opapp
                     [App Opapp [App Opapp [Var (Short «stack_alloc_comp»); Var (Short «v102»)]; Var (Short «v101»)];
                      Var (Short «v37»)])
                  (Mat (Var (Short «v35»))
                     [(Pcon NONE [Pvar «v34»; Pvar «v33»],
                       Let (SOME «v32»)
                         (App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «stack_alloc_comp»); Var (Short «v102»)]; Var (Short «v33»)];
                             Var (Short «v36»)])
                         (Mat (Var (Short «v32»))
                            [(Pcon NONE [Pvar «v31»; Pvar «v30»],
                              Con NONE
                                [Con (SOME (Short «Seq»)) [Var (Short «v34»); Var (Short «v31»)]; Var (Short «v30»)])]))]));
               (Pcon (SOME (Short «If»)) [Pvar «v48»; Pvar «v47»; Pvar «v46»; Pvar «v45»; Pvar «v44»],
                Let (SOME «v43»)
                  (App Opapp
                     [App Opapp [App Opapp [Var (Short «stack_alloc_comp»); Var (Short «v102»)]; Var (Short «v101»)];
                      Var (Short «v45»)])
                  (Mat (Var (Short «v43»))
                     [(Pcon NONE [Pvar «v42»; Pvar «v41»],
                       Let (SOME «v40»)
                         (App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «stack_alloc_comp»); Var (Short «v102»)]; Var (Short «v41»)];
                             Var (Short «v44»)])
                         (Mat (Var (Short «v40»))
                            [(Pcon NONE [Pvar «v39»; Pvar «v38»],
                              Con NONE
                                [Con (SOME (Short «If»))
                                   [Var (Short «v48»); Var (Short «v47»); Var (Short «v46»); Var (Short «v42»);
                                    Var (Short «v39»)]; Var (Short «v38»)])]))]));
               (Pcon (SOME (Short «Loop»)) [Pvar «v52»],
                Let (SOME «v51»)
                  (App Opapp
                     [App Opapp [App Opapp [Var (Short «stack_alloc_comp»); Var (Short «v102»)]; Var (Short «v101»)];
                      Var (Short «v52»)])
                  (Mat (Var (Short «v51»))
                     [(Pcon NONE [Pvar «v50»; Pvar «v49»],
                       Con NONE [Con (SOME (Short «Loop»)) [Var (Short «v50»)]; Var (Short «v49»)])]));
               (Pcon (SOME (Short «Jumplower»)) [Pvar «v55»; Pvar «v54»; Pvar «v53»],
                Con NONE [Var (Short «v103»); Var (Short «v101»)]);
               (Pcon (SOME (Short «Alloc»)) [Pvar «v56»],
                Con NONE
                  [Con (SOME (Short «Call_1»))
                     [Con (SOME (Short «Some»))
                        [Con NONE
                           [Con (SOME (Short «Skip_1»)) [];
                            Con NONE [Lit (IntLit 0); Con NONE [Var (Short «v102»); Var (Short «v101»)]]]];
                      Con (SOME (Short «Inl»)) [Var (Short «stacklang_gc_stub_location»)]; Con (SOME (Short «None»)) []];
                   App (Arith Add IntT) [Var (Short «v101»); Lit (IntLit 1)]]);
               (Pcon (SOME (Short «Storeconsts»)) [Pvar «v60»; Pvar «v59»; Pvar «v58»],
                Mat (Var (Short «v58»))
                  [(Pcon (SOME (Short «None»)) [],Con NONE [Var (Short «v103»); Var (Short «v101»)]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v57»],
                    Con NONE
                      [Con (SOME (Short «Call_1»))
                         [Con (SOME (Short «Some»))
                            [Con NONE
                               [Con (SOME (Short «Skip_1»)) [];
                                Con NONE [Lit (IntLit 0); Con NONE [Var (Short «v102»); Var (Short «v101»)]]]];
                          Con (SOME (Short «Inl»)) [Var (Short «v57»)]; Con (SOME (Short «None»)) []];
                       App (Arith Add IntT) [Var (Short «v101»); Lit (IntLit 1)]])]);
               (Pcon (SOME (Short «Raise»)) [Pvar «v61»],Con NONE [Var (Short «v103»); Var (Short «v101»)]);
               (Pcon (SOME (Short «Return_1»)) [Pvar «v62»],Con NONE [Var (Short «v103»); Var (Short «v101»)]);
               (Pcon (SOME (Short «Break»)) [Pvar «v63»],Con NONE [Var (Short «v103»); Var (Short «v101»)]);
               (Pcon (SOME (Short «Continue»)) [Pvar «v64»],Con NONE [Var (Short «v103»); Var (Short «v101»)]);
               (Pcon (SOME (Short «Ffi»)) [Pvar «v70»; Pvar «v69»; Pvar «v68»; Pvar «v67»; Pvar «v66»; Pvar «v65»],
                Con NONE [Var (Short «v103»); Var (Short «v101»)]);
               (Pcon (SOME (Short «Tick»)) [],Con NONE [Var (Short «v103»); Var (Short «v101»)]);
               (Pcon (SOME (Short «Locvalue»)) [Pvar «v73»; Pvar «v72»; Pvar «v71»],
                Con NONE [Var (Short «v103»); Var (Short «v101»)]);
               (Pcon (SOME (Short «Install»)) [Pvar «v79»; Pvar «v78»; Pvar «v77»; Pvar «v76»; Pvar «v75»; Pvar «v74»],
                Con NONE [Var (Short «v103»); Var (Short «v101»)]);
               (Pcon (SOME (Short «Shmemop»)) [Pvar «v82»; Pvar «v81»; Pvar «v80»],
                Con NONE [Var (Short «v103»); Var (Short «v101»)]);
               (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v84»; Pvar «v83»],
                Con NONE [Var (Short «v103»); Var (Short «v101»)]);
               (Pcon (SOME (Short «Rawcall»)) [Pvar «v85»],Con NONE [Var (Short «v103»); Var (Short «v101»)]);
               (Pcon (SOME (Short «Stackalloc»)) [Pvar «v86»],Con NONE [Var (Short «v103»); Var (Short «v101»)]);
               (Pcon (SOME (Short «Stackfree»)) [Pvar «v87»],Con NONE [Var (Short «v103»); Var (Short «v101»)]);
               (Pcon (SOME (Short «Stackstore»)) [Pvar «v89»; Pvar «v88»],
                Con NONE [Var (Short «v103»); Var (Short «v101»)]);
               (Pcon (SOME (Short «Stackstoreany»)) [Pvar «v91»; Pvar «v90»],
                Con NONE [Var (Short «v103»); Var (Short «v101»)]);
               (Pcon (SOME (Short «Stackload»)) [Pvar «v93»; Pvar «v92»],
                Con NONE [Var (Short «v103»); Var (Short «v101»)]);
               (Pcon (SOME (Short «Stackloadany»)) [Pvar «v95»; Pvar «v94»],
                Con NONE [Var (Short «v103»); Var (Short «v101»)]);
               (Pcon (SOME (Short «Stackgetsize»)) [Pvar «v96»],Con NONE [Var (Short «v103»); Var (Short «v101»)]);
               (Pcon (SOME (Short «Stacksetsize»)) [Pvar «v97»],Con NONE [Var (Short «v103»); Var (Short «v101»)]);
               (Pcon (SOME (Short «Bitmapload»)) [Pvar «v99»; Pvar «v98»],
                Con NONE [Var (Short «v103»); Var (Short «v101»)]);
               (Pcon (SOME (Short «Halt»)) [Pvar «v100»],Con NONE [Var (Short «v103»); Var (Short «v101»)])])))]
    «stack_alloc_comp» -/
def stack_alloc_comp_v : v :=
  Recclosure (merge_env from_stackProg_env_41 (merge_env from_labProg_env_280 init_env))
    [(implode (lit "stack_alloc_comp"), implode (lit "v102"),
        Fun (implode (lit "v101"))
          (Fun (implode (lit "v103"))
            (Mat (Ident («namespace».Short (implode (lit "v103"))))
              [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
                  Con none
                    [Ident («namespace».Short (implode (lit "v103"))),
                      Ident («namespace».Short (implode (lit "v101")))]),
                (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v1"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v103"))),
                      Ident («namespace».Short (implode (lit "v101")))]),
                (Pcon (some («namespace».Short (implode (lit "Get"))))
                    [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v103"))),
                      Ident («namespace».Short (implode (lit "v101")))]),
                (Pcon (some («namespace».Short (implode (lit "Set"))))
                    [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v103"))),
                      Ident («namespace».Short (implode (lit "v101")))]),
                (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                    [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v103"))),
                      Ident («namespace».Short (implode (lit "v101")))]),
                (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                    [Pvar (implode (lit "v29")), Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                  Mat (Ident («namespace».Short (implode (lit "v29"))))
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con none
                          [Con (some («namespace».Short (implode (lit "Call_1"))))
                              [Con (some («namespace».Short (implode (lit "None")))) [],
                                Ident («namespace».Short (implode (lit "v28"))),
                                Con (some («namespace».Short (implode (lit "None")))) []],
                            Ident («namespace».Short (implode (lit "v101")))]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v26"))],
                        Mat (Ident («namespace».Short (implode (lit "v26"))))
                          [(Pcon none [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                              Mat (Ident («namespace».Short (implode (lit "v24"))))
                                [(Pcon none [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                                    Mat (Ident («namespace».Short (implode (lit "v22"))))
                                      [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                                          Let (some (implode (lit "v19")))
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "stack_alloc_comp"))),
                                                        Ident («namespace».Short (implode (lit "v102")))],
                                                    Ident («namespace».Short (implode (lit "v101")))],
                                                Ident («namespace».Short (implode (lit "v25")))])
                                            (Mat (Ident («namespace».Short (implode (lit "v19"))))
                                              [(Pcon none [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v27"))))
                                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                        Con none
                                                          [Con (some («namespace».Short (implode (lit "Call_1"))))
                                                              [Con (some («namespace».Short (implode (lit "Some"))))
                                                                  [Con none
                                                                      [Ident («namespace».Short (implode (lit "v18"))),
                                                                        Con none
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v23"))),
                                                                            Con none
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v21"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v20")))]]]],
                                                                Ident («namespace».Short (implode (lit "v28"))),
                                                                Con (some («namespace».Short (implode (lit "None"))))
                                                                  []],
                                                            Ident («namespace».Short (implode (lit "v17")))]),
                                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                          [Pvar (implode (lit "v16"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v16"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v15")),
                                                                  Pvar (implode (lit "v14"))],
                                                              Mat (Ident («namespace».Short (implode (lit "v14"))))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v13")),
                                                                        Pvar (implode (lit "v12"))],
                                                                    Let (some (implode (lit "v11")))
                                                                      (App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit "stack_alloc_comp"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v102")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v17")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v15")))])
                                                                      (Mat
                                                                        (Ident
                                                                          («namespace».Short (implode (lit "v11"))))
                                                                        [(Pcon none
                                                                              [Pvar (implode (lit "v10")),
                                                                                Pvar (implode (lit "v9"))],
                                                                            Con none
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Call_1"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "Some"))))
                                                                                      [Con none
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v18"))),
                                                                                            Con none
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v23"))),
                                                                                                Con none
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v21"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v20")))]]]],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v28"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "Some"))))
                                                                                      [Con none
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v10"))),
                                                                                            Con none
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v13"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v12")))]]]],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "v9")))])]))])])])]))])])])]),
                (Pcon (some («namespace».Short (implode (lit "Seq"))))
                    [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                  Let (some (implode (lit "v35")))
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "stack_alloc_comp"))),
                                Ident («namespace».Short (implode (lit "v102")))],
                            Ident («namespace».Short (implode (lit "v101")))],
                        Ident («namespace».Short (implode (lit "v37")))])
                    (Mat (Ident («namespace».Short (implode (lit "v35"))))
                      [(Pcon none [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                          Let (some (implode (lit "v32")))
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "stack_alloc_comp"))),
                                        Ident («namespace».Short (implode (lit "v102")))],
                                    Ident («namespace».Short (implode (lit "v33")))],
                                Ident («namespace».Short (implode (lit "v36")))])
                            (Mat (Ident («namespace».Short (implode (lit "v32"))))
                              [(Pcon none [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "Seq"))))
                                        [Ident («namespace».Short (implode (lit "v34"))),
                                          Ident («namespace».Short (implode (lit "v31")))],
                                      Ident («namespace».Short (implode (lit "v30")))])]))])),
                (Pcon (some («namespace».Short (implode (lit "If"))))
                    [Pvar (implode (lit "v48")), Pvar (implode (lit "v47")), Pvar (implode (lit "v46")),
                      Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                  Let (some (implode (lit "v43")))
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "stack_alloc_comp"))),
                                Ident («namespace».Short (implode (lit "v102")))],
                            Ident («namespace».Short (implode (lit "v101")))],
                        Ident («namespace».Short (implode (lit "v45")))])
                    (Mat (Ident («namespace».Short (implode (lit "v43"))))
                      [(Pcon none [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                          Let (some (implode (lit "v40")))
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "stack_alloc_comp"))),
                                        Ident («namespace».Short (implode (lit "v102")))],
                                    Ident («namespace».Short (implode (lit "v41")))],
                                Ident («namespace».Short (implode (lit "v44")))])
                            (Mat (Ident («namespace».Short (implode (lit "v40"))))
                              [(Pcon none [Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "If"))))
                                        [Ident («namespace».Short (implode (lit "v48"))),
                                          Ident («namespace».Short (implode (lit "v47"))),
                                          Ident («namespace».Short (implode (lit "v46"))),
                                          Ident («namespace».Short (implode (lit "v42"))),
                                          Ident («namespace».Short (implode (lit "v39")))],
                                      Ident («namespace».Short (implode (lit "v38")))])]))])),
                (Pcon (some («namespace».Short (implode (lit "Loop")))) [Pvar (implode (lit "v52"))],
                  Let (some (implode (lit "v51")))
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "stack_alloc_comp"))),
                                Ident («namespace».Short (implode (lit "v102")))],
                            Ident («namespace».Short (implode (lit "v101")))],
                        Ident («namespace».Short (implode (lit "v52")))])
                    (Mat (Ident («namespace».Short (implode (lit "v51"))))
                      [(Pcon none [Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "Loop"))))
                                [Ident («namespace».Short (implode (lit "v50")))],
                              Ident («namespace».Short (implode (lit "v49")))])])),
                (Pcon (some («namespace».Short (implode (lit "Jumplower"))))
                    [Pvar (implode (lit "v55")), Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v103"))),
                      Ident («namespace».Short (implode (lit "v101")))]),
                (Pcon (some («namespace».Short (implode (lit "Alloc")))) [Pvar (implode (lit "v56"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Call_1"))))
                        [Con (some («namespace».Short (implode (lit "Some"))))
                            [Con none
                                [Con (some («namespace».Short (implode (lit "Skip_1")))) [],
                                  Con none
                                    [Lit (IntLit (int_of_num 0)),
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v102"))),
                                          Ident («namespace».Short (implode (lit "v101")))]]]],
                          Con (some («namespace».Short (implode (lit "Inl"))))
                            [Ident («namespace».Short (implode (lit "stacklang_gc_stub_location")))],
                          Con (some («namespace».Short (implode (lit "None")))) []],
                      App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v101"))), Lit (IntLit (int_of_num 1))]]),
                (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                    [Pvar (implode (lit "v60")), Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                  Mat (Ident («namespace».Short (implode (lit "v58"))))
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con none
                          [Ident («namespace».Short (implode (lit "v103"))),
                            Ident («namespace».Short (implode (lit "v101")))]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v57"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "Call_1"))))
                              [Con (some («namespace».Short (implode (lit "Some"))))
                                  [Con none
                                      [Con (some («namespace».Short (implode (lit "Skip_1")))) [],
                                        Con none
                                          [Lit (IntLit (int_of_num 0)),
                                            Con none
                                              [Ident («namespace».Short (implode (lit "v102"))),
                                                Ident («namespace».Short (implode (lit "v101")))]]]],
                                Con (some («namespace».Short (implode (lit "Inl"))))
                                  [Ident («namespace».Short (implode (lit "v57")))],
                                Con (some («namespace».Short (implode (lit "None")))) []],
                            App (Arith ast.Add IntT)
                              [Ident («namespace».Short (implode (lit "v101"))), Lit (IntLit (int_of_num 1))]])]),
                (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v61"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v103"))),
                      Ident («namespace».Short (implode (lit "v101")))]),
                (Pcon (some («namespace».Short (implode (lit "Return_1")))) [Pvar (implode (lit "v62"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v103"))),
                      Ident («namespace».Short (implode (lit "v101")))]),
                (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v63"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v103"))),
                      Ident («namespace».Short (implode (lit "v101")))]),
                (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v64"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v103"))),
                      Ident («namespace».Short (implode (lit "v101")))]),
                (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                    [Pvar (implode (lit "v70")), Pvar (implode (lit "v69")), Pvar (implode (lit "v68")),
                      Pvar (implode (lit "v67")), Pvar (implode (lit "v66")), Pvar (implode (lit "v65"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v103"))),
                      Ident («namespace».Short (implode (lit "v101")))]),
                (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
                  Con none
                    [Ident («namespace».Short (implode (lit "v103"))),
                      Ident («namespace».Short (implode (lit "v101")))]),
                (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                    [Pvar (implode (lit "v73")), Pvar (implode (lit "v72")), Pvar (implode (lit "v71"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v103"))),
                      Ident («namespace».Short (implode (lit "v101")))]),
                (Pcon (some («namespace».Short (implode (lit "Install"))))
                    [Pvar (implode (lit "v79")), Pvar (implode (lit "v78")), Pvar (implode (lit "v77")),
                      Pvar (implode (lit "v76")), Pvar (implode (lit "v75")), Pvar (implode (lit "v74"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v103"))),
                      Ident («namespace».Short (implode (lit "v101")))]),
                (Pcon (some («namespace».Short (implode (lit "Shmemop"))))
                    [Pvar (implode (lit "v82")), Pvar (implode (lit "v81")), Pvar (implode (lit "v80"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v103"))),
                      Ident («namespace».Short (implode (lit "v101")))]),
                (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                    [Pvar (implode (lit "v84")), Pvar (implode (lit "v83"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v103"))),
                      Ident («namespace».Short (implode (lit "v101")))]),
                (Pcon (some («namespace».Short (implode (lit "Rawcall")))) [Pvar (implode (lit "v85"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v103"))),
                      Ident («namespace».Short (implode (lit "v101")))]),
                (Pcon (some («namespace».Short (implode (lit "Stackalloc")))) [Pvar (implode (lit "v86"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v103"))),
                      Ident («namespace».Short (implode (lit "v101")))]),
                (Pcon (some («namespace».Short (implode (lit "Stackfree")))) [Pvar (implode (lit "v87"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v103"))),
                      Ident («namespace».Short (implode (lit "v101")))]),
                (Pcon (some («namespace».Short (implode (lit "Stackstore"))))
                    [Pvar (implode (lit "v89")), Pvar (implode (lit "v88"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v103"))),
                      Ident («namespace».Short (implode (lit "v101")))]),
                (Pcon (some («namespace».Short (implode (lit "Stackstoreany"))))
                    [Pvar (implode (lit "v91")), Pvar (implode (lit "v90"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v103"))),
                      Ident («namespace».Short (implode (lit "v101")))]),
                (Pcon (some («namespace».Short (implode (lit "Stackload"))))
                    [Pvar (implode (lit "v93")), Pvar (implode (lit "v92"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v103"))),
                      Ident («namespace».Short (implode (lit "v101")))]),
                (Pcon (some («namespace».Short (implode (lit "Stackloadany"))))
                    [Pvar (implode (lit "v95")), Pvar (implode (lit "v94"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v103"))),
                      Ident («namespace».Short (implode (lit "v101")))]),
                (Pcon (some («namespace».Short (implode (lit "Stackgetsize")))) [Pvar (implode (lit "v96"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v103"))),
                      Ident («namespace».Short (implode (lit "v101")))]),
                (Pcon (some («namespace».Short (implode (lit "Stacksetsize")))) [Pvar (implode (lit "v97"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v103"))),
                      Ident («namespace».Short (implode (lit "v101")))]),
                (Pcon (some («namespace».Short (implode (lit "Bitmapload"))))
                    [Pvar (implode (lit "v99")), Pvar (implode (lit "v98"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v103"))),
                      Ident («namespace».Short (implode (lit "v101")))]),
                (Pcon (some («namespace».Short (implode (lit "Halt")))) [Pvar (implode (lit "v100"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v103"))),
                      Ident («namespace».Short (implode (lit "v101")))])])))]
    (implode (lit "stack_alloc_comp"))

/- HOL4: from_stackProg_env_42 = write «stack_alloc_comp» stack_alloc_comp_v from_stackProg_env_41 -/
def from_stackProg_env_42 : sem_env v :=
  write (implode (lit "stack_alloc_comp")) stack_alloc_comp_v from_stackProg_env_41

/- HOL4: stack_alloc_next_lab_v =
  Recclosure (merge_env from_stackProg_env_42 (merge_env from_labProg_env_280 init_env))
    [(«stack_alloc_next_lab»,«v140»,
      Fun «v139»
        (Mat (Var (Short «v140»))
           [(Pcon (SOME (Short «Seq»)) [Pvar «v8»; Pvar «v7»],
             App Opapp
               [App Opapp [Var (Short «stack_alloc_next_lab»); Var (Short «v8»)];
                App Opapp [App Opapp [Var (Short «stack_alloc_next_lab»); Var (Short «v7»)]; Var (Short «v139»)]]);
            (Pcon (SOME (Short «If»)) [Pvar «v35»; Pvar «v33»; Pvar «v31»; Pvar «v29»; Pvar «v28»],
             App Opapp
               [App Opapp [Var (Short «stack_alloc_next_lab»); Var (Short «v29»)];
                App Opapp [App Opapp [Var (Short «stack_alloc_next_lab»); Var (Short «v28»)]; Var (Short «v139»)]]);
            (Pcon (SOME (Short «Loop»)) [Pvar «v39»],
             App Opapp [App Opapp [Var (Short «stack_alloc_next_lab»); Var (Short «v39»)]; Var (Short «v139»)]);
            (Pcon (SOME (Short «Call_1»)) [Pcon (SOME (Short «None»)) []; Pvar «v42»; Pcon (SOME (Short «None»)) []],
             Var (Short «v139»));
            (Pcon (SOME (Short «Call_1»))
               [Pcon (SOME (Short «None»)) []; Pvar «v62»;
                Pcon (SOME (Short «Some»)) [Pcon NONE [Pvar «v60»; Pcon NONE [Pvar «v58»; Pvar «v57»]]]],
             App Opapp
               [App Opapp [Var (Short «max»); Var (Short «v139»)];
                App (Arith Add IntT) [Var (Short «v57»); Lit (IntLit 2)]]);
            (Pcon (SOME (Short «Call_1»))
               [Pcon (SOME (Short «Some»))
                  [Pcon NONE [Pvar «v89»; Pcon NONE [Pvar «v87»; Pcon NONE [Pvar «v85»; Pvar «v83»]]]]; Pvar «v82»;
                Pcon (SOME (Short «None»)) []],
             App Opapp
               [App Opapp [Var (Short «stack_alloc_next_lab»); Var (Short «v89»)];
                App Opapp
                  [App Opapp [Var (Short «max»); Var (Short «v139»)];
                   App (Arith Add IntT) [Var (Short «v83»); Lit (IntLit 2)]]]);
            (Pcon (SOME (Short «Call_1»))
               [Pcon (SOME (Short «Some»))
                  [Pcon NONE [Pvar «v134»; Pcon NONE [Pvar «v132»; Pcon NONE [Pvar «v130»; Pvar «v128»]]]]; Pvar «v126»;
                Pcon (SOME (Short «Some»)) [Pcon NONE [Pvar «v124»; Pcon NONE [Pvar «v122»; Pvar «v121»]]]],
             App Opapp
               [App Opapp [Var (Short «stack_alloc_next_lab»); Var (Short «v134»)];
                App Opapp
                  [App Opapp [Var (Short «stack_alloc_next_lab»); Var (Short «v124»)];
                   App Opapp
                     [App Opapp
                        [Var (Short «max»);
                         App (Arith Add IntT)
                           [App Opapp [App Opapp [Var (Short «max»); Var (Short «v128»)]; Var (Short «v121»)];
                            Lit (IntLit 2)]]; Var (Short «v139»)]]]); (Pvar «v138»,Var (Short «v139»))]))]
    «stack_alloc_next_lab» -/
def stack_alloc_next_lab_v : v :=
  Recclosure (merge_env from_stackProg_env_42 (merge_env from_labProg_env_280 init_env))
    [(implode (lit "stack_alloc_next_lab"), implode (lit "v140"),
        Fun (implode (lit "v139"))
          (Mat (Ident («namespace».Short (implode (lit "v140"))))
            [(Pcon (some («namespace».Short (implode (lit "Seq"))))
                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "stack_alloc_next_lab"))),
                        Ident («namespace».Short (implode (lit "v8")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "stack_alloc_next_lab"))),
                            Ident («namespace».Short (implode (lit "v7")))],
                        Ident («namespace».Short (implode (lit "v139")))]]),
              (Pcon (some («namespace».Short (implode (lit "If"))))
                  [Pvar (implode (lit "v35")), Pvar (implode (lit "v33")), Pvar (implode (lit "v31")),
                    Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "stack_alloc_next_lab"))),
                        Ident («namespace».Short (implode (lit "v29")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "stack_alloc_next_lab"))),
                            Ident («namespace».Short (implode (lit "v28")))],
                        Ident («namespace».Short (implode (lit "v139")))]]),
              (Pcon (some («namespace».Short (implode (lit "Loop")))) [Pvar (implode (lit "v39"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "stack_alloc_next_lab"))),
                        Ident («namespace».Short (implode (lit "v39")))],
                    Ident («namespace».Short (implode (lit "v139")))]),
              (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                  [Pcon (some («namespace».Short (implode (lit "None")))) [], Pvar (implode (lit "v42")),
                    Pcon (some («namespace».Short (implode (lit "None")))) []],
                Ident («namespace».Short (implode (lit "v139")))),
              (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                  [Pcon (some («namespace».Short (implode (lit "None")))) [], Pvar (implode (lit "v62")),
                    Pcon (some («namespace».Short (implode (lit "Some"))))
                      [Pcon none
                          [Pvar (implode (lit "v60")),
                            Pcon none [Pvar (implode (lit "v58")), Pvar (implode (lit "v57"))]]]],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "max"))),
                        Ident («namespace».Short (implode (lit "v139")))],
                    App (Arith ast.Add IntT)
                      [Ident («namespace».Short (implode (lit "v57"))), Lit (IntLit (int_of_num 2))]]),
              (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                  [Pcon (some («namespace».Short (implode (lit "Some"))))
                      [Pcon none
                          [Pvar (implode (lit "v89")),
                            Pcon none
                              [Pvar (implode (lit "v87")),
                                Pcon none [Pvar (implode (lit "v85")), Pvar (implode (lit "v83"))]]]],
                    Pvar (implode (lit "v82")), Pcon (some («namespace».Short (implode (lit "None")))) []],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "stack_alloc_next_lab"))),
                        Ident («namespace».Short (implode (lit "v89")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "max"))),
                            Ident («namespace».Short (implode (lit "v139")))],
                        App (Arith ast.Add IntT)
                          [Ident («namespace».Short (implode (lit "v83"))), Lit (IntLit (int_of_num 2))]]]),
              (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                  [Pcon (some («namespace».Short (implode (lit "Some"))))
                      [Pcon none
                          [Pvar (implode (lit "v134")),
                            Pcon none
                              [Pvar (implode (lit "v132")),
                                Pcon none [Pvar (implode (lit "v130")), Pvar (implode (lit "v128"))]]]],
                    Pvar (implode (lit "v126")),
                    Pcon (some («namespace».Short (implode (lit "Some"))))
                      [Pcon none
                          [Pvar (implode (lit "v124")),
                            Pcon none [Pvar (implode (lit "v122")), Pvar (implode (lit "v121"))]]]],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "stack_alloc_next_lab"))),
                        Ident («namespace».Short (implode (lit "v134")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "stack_alloc_next_lab"))),
                            Ident («namespace».Short (implode (lit "v124")))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "max"))),
                                App (Arith ast.Add IntT)
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "max"))),
                                            Ident («namespace».Short (implode (lit "v128")))],
                                        Ident («namespace».Short (implode (lit "v121")))],
                                    Lit (IntLit (int_of_num 2))]],
                            Ident («namespace».Short (implode (lit "v139")))]]]),
              (Pvar (implode (lit "v138")), Ident («namespace».Short (implode (lit "v139"))))]))]
    (implode (lit "stack_alloc_next_lab"))

/- HOL4: from_stackProg_env_43 = write «stack_alloc_next_lab» stack_alloc_next_lab_v from_stackProg_env_42 -/
def from_stackProg_env_43 : sem_env v :=
  write (implode (lit "stack_alloc_next_lab")) stack_alloc_next_lab_v from_stackProg_env_42

/- HOL4: stack_alloc_prog_comp_v =
  Closure (merge_env from_stackProg_env_43 (merge_env from_labProg_env_280 init_env)) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon NONE [Pvar «v4»; Pvar «v3»],
         Mat (Var (Short «v3»))
           [(Pcon NONE [Pvar «v2»; Pvar «v1»],
             Con NONE
               [Var (Short «v4»);
                Con NONE
                  [App Opapp
                     [Var (Short «fst»);
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «stack_alloc_comp»); Var (Short «v4»)];
                            App Opapp [App Opapp [Var (Short «stack_alloc_next_lab»); Var (Short «v2»)]; Lit (IntLit 2)]];
                         Var (Short «v2»)]]; Var (Short «v1»)]])])]) -/
def stack_alloc_prog_comp_v : v :=
  Closure (merge_env from_stackProg_env_43 (merge_env from_labProg_env_280 init_env)) (implode (lit "v5"))
    (Mat (Ident («namespace».Short (implode (lit "v5"))))
      [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
          Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con none
                  [Ident («namespace».Short (implode (lit "v4"))),
                    Con none
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "fst"))),
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "stack_alloc_comp"))),
                                        Ident («namespace».Short (implode (lit "v4")))],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "stack_alloc_next_lab"))),
                                            Ident («namespace».Short (implode (lit "v2")))],
                                        Lit (IntLit (int_of_num 2))]],
                                Ident («namespace».Short (implode (lit "v2")))]],
                        Ident («namespace».Short (implode (lit "v1")))]])])])

/- HOL4: from_stackProg_env_44 = write «stack_alloc_prog_comp» stack_alloc_prog_comp_v from_stackProg_env_43 -/
def from_stackProg_env_44 : sem_env v :=
  write (implode (lit "stack_alloc_prog_comp")) stack_alloc_prog_comp_v from_stackProg_env_43

/- HOL4: stack_alloc_compile_v =
  Closure (merge_env from_stackProg_env_44 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (App ListAppend
             [App Opapp [App Opapp [Var (Short «stack_alloc_stubs»); Var (Short «v1»)]; Var (Short «v2»)];
              App Opapp
                [App Opapp [Var (Long «List» (Short «map»)); Var (Short «stack_alloc_prog_comp»)]; Var (Short «v3»)]]))) -/
def stack_alloc_compile_v : v :=
  Closure (merge_env from_stackProg_env_44 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (App ListAppend
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "stack_alloc_stubs"))),
                    Ident («namespace».Short (implode (lit "v1")))],
                Ident («namespace».Short (implode (lit "v2")))],
            App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                    Ident («namespace».Short (implode (lit "stack_alloc_prog_comp")))],
                Ident («namespace».Short (implode (lit "v3")))]])))

/- HOL4: from_stackProg_env_45 = write «stack_alloc_compile» stack_alloc_compile_v from_stackProg_env_44 -/
def from_stackProg_env_45 : sem_env v :=
  write (implode (lit "stack_alloc_compile")) stack_alloc_compile_v from_stackProg_env_44

/- HOL4: stack_remove_copy_each_v =
  Closure (merge_env from_stackProg_env_45 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «Loop»))
             [Con (SOME (Short «If»))
                [Con (SOME (Short «Notequal»)) []; Lit (IntLit 1); Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)];
                 App Opapp
                   [Var (Short «stacklang_list_seq»);
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Inst_1»))
                         [Con (SOME (Short «Mem»))
                            [Con (SOME (Short «Load»)) []; Var (Short «v2»);
                             Con (SOME (Short «Addr»)) [Var (Short «v3»); Lit (IntLit 0)]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Inst_1»))
                            [Con (SOME (Short «Arith»))
                               [Con (SOME (Short «Binop»))
                                  [Con (SOME (Short «Add»)) []; Var (Short «v3»); Var (Short «v3»);
                                   Con (SOME (Short «Imm_1»))
                                     [App Opapp [Var (Long «from_labProg» (Short «asm_arch_bytes»)); Var (Short «v1»)]]]]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «If»))
                               [Con (SOME (Short «Test»)) []; Lit (IntLit 1);
                                Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)]; Con (SOME (Short «Skip_1»)) [];
                                Con (SOME (Short «Inst_1»))
                                  [Con (SOME (Short «Arith»))
                                     [Con (SOME (Short «Binop»))
                                        [Con (SOME (Short «Add»)) []; Var (Short «v2»); Var (Short «v2»);
                                         Con (SOME (Short «Reg_1»)) [Lit (IntLit 3)]]]]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Inst_1»))
                                  [Con (SOME (Short «Arith»))
                                     [Con (SOME (Short «Shift_1»))
                                        [Con (SOME (Long «Ast» (Short «Lsr»))) []; Lit (IntLit 1); Lit (IntLit 1);
                                         Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)]]]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Short «Inst_1»))
                                     [Con (SOME (Short «Mem»))
                                        [Con (SOME (Short «Store»)) []; Var (Short «v2»);
                                         Con (SOME (Short «Addr»)) [Lit (IntLit 2); Lit (IntLit 0)]]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Short «Inst_1»))
                                        [Con (SOME (Short «Arith»))
                                           [Con (SOME (Short «Binop»))
                                              [Con (SOME (Short «Add»)) []; Lit (IntLit 2); Lit (IntLit 2);
                                               Con (SOME (Short «Imm_1»))
                                                 [App Opapp
                                                    [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                     Var (Short «v1»)]]]]]; Con (SOME (Short «[]»)) []]]]]]]];
                 Con (SOME (Short «Break»)) [Lit (IntLit 0)]]]))) -/
def stack_remove_copy_each_v : v :=
  Closure (merge_env from_stackProg_env_45 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "Loop"))))
          [Con (some («namespace».Short (implode (lit "If"))))
              [Con (some («namespace».Short (implode (lit "Notequal")))) [], Lit (IntLit (int_of_num 1)),
                Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 1))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Short (implode (lit "Inst_1"))))
                          [Con (some («namespace».Short (implode (lit "Mem"))))
                              [Con (some («namespace».Short (implode (lit "Load")))) [],
                                Ident («namespace».Short (implode (lit "v2"))),
                                Con (some («namespace».Short (implode (lit "Addr"))))
                                  [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con (some («namespace».Short (implode (lit "Inst_1"))))
                              [Con (some («namespace».Short (implode (lit "Arith"))))
                                  [Con (some («namespace».Short (implode (lit "Binop"))))
                                      [Con (some («namespace».Short (implode (lit "Add")))) [],
                                        Ident («namespace».Short (implode (lit "v3"))),
                                        Ident («namespace».Short (implode (lit "v3"))),
                                        Con (some («namespace».Short (implode (lit "Imm_1"))))
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short (implode (lit "asm_arch_bytes")))),
                                                Ident («namespace».Short (implode (lit "v1")))]]]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con (some («namespace».Short (implode (lit "If"))))
                                  [Con (some («namespace».Short (implode (lit "Test")))) [],
                                    Lit (IntLit (int_of_num 1)),
                                    Con (some («namespace».Short (implode (lit "Imm_1"))))
                                      [Lit (IntLit (int_of_num 1))],
                                    Con (some («namespace».Short (implode (lit "Skip_1")))) [],
                                    Con (some («namespace».Short (implode (lit "Inst_1"))))
                                      [Con (some («namespace».Short (implode (lit "Arith"))))
                                          [Con (some («namespace».Short (implode (lit "Binop"))))
                                              [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                Ident («namespace».Short (implode (lit "v2"))),
                                                Ident («namespace».Short (implode (lit "v2"))),
                                                Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                  [Lit (IntLit (int_of_num 3))]]]]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                      [Con (some («namespace».Short (implode (lit "Arith"))))
                                          [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Lsr")))))
                                                  [],
                                                Lit (IntLit (int_of_num 1)), Lit (IntLit (int_of_num 1)),
                                                Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                  [Lit (IntLit (int_of_num 1))]]]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                          [Con (some («namespace».Short (implode (lit "Mem"))))
                                              [Con (some («namespace».Short (implode (lit "Store")))) [],
                                                Ident («namespace».Short (implode (lit "v2"))),
                                                Con (some («namespace».Short (implode (lit "Addr"))))
                                                  [Lit (IntLit (int_of_num 2)), Lit (IntLit (int_of_num 0))]]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                              [Con (some («namespace».Short (implode (lit "Arith"))))
                                                  [Con (some («namespace».Short (implode (lit "Binop"))))
                                                      [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                        Lit (IntLit (int_of_num 2)), Lit (IntLit (int_of_num 2)),
                                                        Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode (lit "asm_arch_bytes")))),
                                                                Ident («namespace».Short (implode (lit "v1")))]]]]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]],
                Con (some («namespace».Short (implode (lit "Break")))) [Lit (IntLit (int_of_num 0))]]])))

/- HOL4: from_stackProg_env_46 = write «stack_remove_copy_each» stack_remove_copy_each_v from_stackProg_env_45 -/
def from_stackProg_env_46 : sem_env v :=
  write (implode (lit "stack_remove_copy_each")) stack_remove_copy_each_v from_stackProg_env_45

/- HOL4: stack_remove_copy_loop_v =
  Closure (merge_env from_stackProg_env_46 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (App Opapp
             [Var (Short «stacklang_list_seq»);
              Con (SOME (Short «::»))
                [Con (SOME (Short «Inst_1»))
                   [Con (SOME (Short «Mem»))
                      [Con (SOME (Short «Load»)) []; Lit (IntLit 1);
                       Con (SOME (Short «Addr»)) [Var (Short «v3»); Lit (IntLit 0)]]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «Inst_1»))
                      [Con (SOME (Short «Arith»))
                         [Con (SOME (Short «Binop»))
                            [Con (SOME (Short «Add»)) []; Var (Short «v3»); Var (Short «v3»);
                             Con (SOME (Short «Imm_1»))
                               [App Opapp [Var (Long «from_labProg» (Short «asm_arch_bytes»)); Var (Short «v1»)]]]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Loop»))
                         [Con (SOME (Short «If»))
                            [Con (SOME (Short «Less_1»)) []; Lit (IntLit 1);
                             Con (SOME (Short «Imm_1»)) [Lit (IntLit 0)];
                             App Opapp
                               [Var (Short «stacklang_list_seq»);
                                Con (SOME (Short «::»))
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «stack_remove_copy_each»); Var (Short «v1»)];
                                         Var (Short «v2»)]; Var (Short «v3»)];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Short «Inst_1»))
                                        [Con (SOME (Short «Mem»))
                                           [Con (SOME (Short «Load»)) []; Lit (IntLit 1);
                                            Con (SOME (Short «Addr»)) [Var (Short «v3»); Lit (IntLit 0)]]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Short «Inst_1»))
                                           [Con (SOME (Short «Arith»))
                                              [Con (SOME (Short «Binop»))
                                                 [Con (SOME (Short «Add»)) []; Var (Short «v3»); Var (Short «v3»);
                                                  Con (SOME (Short «Imm_1»))
                                                    [App Opapp
                                                       [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                        Var (Short «v1»)]]]]]; Con (SOME (Short «[]»)) []]]]];
                             Con (SOME (Short «Break»)) [Lit (IntLit 0)]]];
                       Con (SOME (Short «::»))
                         [App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «stack_remove_copy_each»); Var (Short «v1»)]; Var (Short «v2»)];
                             Var (Short «v3»)]; Con (SOME (Short «[]»)) []]]]]]))) -/
def stack_remove_copy_loop_v : v :=
  Closure (merge_env from_stackProg_env_46 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (App Opapp
          [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
            Con (some («namespace».Short (implode (lit "::"))))
              [Con (some («namespace».Short (implode (lit "Inst_1"))))
                  [Con (some («namespace».Short (implode (lit "Mem"))))
                      [Con (some («namespace».Short (implode (lit "Load")))) [], Lit (IntLit (int_of_num 1)),
                        Con (some («namespace».Short (implode (lit "Addr"))))
                          [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))]]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con (some («namespace».Short (implode (lit "Inst_1"))))
                      [Con (some («namespace».Short (implode (lit "Arith"))))
                          [Con (some («namespace».Short (implode (lit "Binop"))))
                              [Con (some («namespace».Short (implode (lit "Add")))) [],
                                Ident («namespace».Short (implode (lit "v3"))),
                                Ident («namespace».Short (implode (lit "v3"))),
                                Con (some («namespace».Short (implode (lit "Imm_1"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_labProg"))
                                            («namespace».Short (implode (lit "asm_arch_bytes")))),
                                        Ident («namespace».Short (implode (lit "v1")))]]]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Short (implode (lit "Loop"))))
                          [Con (some («namespace».Short (implode (lit "If"))))
                              [Con (some («namespace».Short (implode (lit "Less_1")))) [], Lit (IntLit (int_of_num 1)),
                                Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 0))],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "stack_remove_copy_each"))),
                                                    Ident («namespace».Short (implode (lit "v1")))],
                                                Ident («namespace».Short (implode (lit "v2")))],
                                            Ident («namespace».Short (implode (lit "v3")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                              [Con (some («namespace».Short (implode (lit "Mem"))))
                                                  [Con (some («namespace».Short (implode (lit "Load")))) [],
                                                    Lit (IntLit (int_of_num 1)),
                                                    Con (some («namespace».Short (implode (lit "Addr"))))
                                                      [Ident («namespace».Short (implode (lit "v3"))),
                                                        Lit (IntLit (int_of_num 0))]]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                  [Con (some («namespace».Short (implode (lit "Arith"))))
                                                      [Con (some («namespace».Short (implode (lit "Binop"))))
                                                          [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                            Ident («namespace».Short (implode (lit "v3"))),
                                                            Ident («namespace».Short (implode (lit "v3"))),
                                                            Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "from_labProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "asm_arch_bytes")))),
                                                                    Ident («namespace».Short (implode (lit "v1")))]]]]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "Break")))) [Lit (IntLit (int_of_num 0))]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "stack_remove_copy_each"))),
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    Ident («namespace».Short (implode (lit "v2")))],
                                Ident («namespace».Short (implode (lit "v3")))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]])))

/- HOL4: from_stackProg_env_47 = write «stack_remove_copy_loop» stack_remove_copy_loop_v from_stackProg_env_46 -/
def from_stackProg_env_47 : sem_env v :=
  write (implode (lit "stack_remove_copy_loop")) stack_remove_copy_loop_v from_stackProg_env_46

/- HOL4: stack_remove_word_offset_v =
  Closure (merge_env from_stackProg_env_47 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (App (Arith Mul IntT)
          [App Opapp [Var (Long «from_labProg» (Short «asm_arch_bytes»)); Var (Short «v1»)]; Var (Short «v2»)])) -/
def stack_remove_word_offset_v : v :=
  Closure (merge_env from_stackProg_env_47 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (App (Arith ast.Mul IntT)
        [App Opapp
            [Ident
                («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "asm_arch_bytes")))),
              Ident («namespace».Short (implode (lit "v1")))],
          Ident («namespace».Short (implode (lit "v2")))]))

/- HOL4: from_stackProg_env_48 = write «stack_remove_word_offset» stack_remove_word_offset_v from_stackProg_env_47 -/
def from_stackProg_env_48 : sem_env v :=
  write (implode (lit "stack_remove_word_offset")) stack_remove_word_offset_v from_stackProg_env_47

/- HOL4: list_index_find_v =
  Recclosure (merge_env from_stackProg_env_48 (merge_env from_labProg_env_280 init_env))
    [(«list_index_find»,«v4»,
      Fun «v3»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                If (App Opapp [Var (Short «v3»); Var (Short «v2»)])
                  (Con (SOME (Short «Some»)) [Con NONE [Var (Short «v4»); Var (Short «v2»)]])
                  (App Opapp
                     [App Opapp
                        [App Opapp
                           [Var (Short «list_index_find»); App (Arith Add IntT) [Var (Short «v4»); Lit (IntLit 1)]];
                         Var (Short «v3»)]; Var (Short «v1»)]))])))] «list_index_find» -/
def list_index_find_v : v :=
  Recclosure (merge_env from_stackProg_env_48 (merge_env from_labProg_env_280 init_env))
    [(implode (lit "list_index_find"), implode (lit "v4"),
        Fun (implode (lit "v3"))
          (Fun (implode (lit "v5"))
            (Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  ast.If
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2")))])
                    (Con (some («namespace».Short (implode (lit "Some"))))
                      [Con none
                          [Ident («namespace».Short (implode (lit "v4"))),
                            Ident («namespace».Short (implode (lit "v2")))]])
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "list_index_find"))),
                                App (Arith ast.Add IntT)
                                  [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 1))]],
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v1")))]))])))]
    (implode (lit "list_index_find"))

/- HOL4: from_stackProg_env_49 = write «list_index_find» list_index_find_v from_stackProg_env_48 -/
def from_stackProg_env_49 : sem_env v :=
  write (implode (lit "list_index_find")) list_index_find_v from_stackProg_env_48

/- HOL4: (∀v. STACKLANG_STORE_NAME_TYPE NextFree v ⇔ v = Conv (SOME (TypeStamp «Nextfree» 133 0)) []) ∧
  (∀v. STACKLANG_STORE_NAME_TYPE EndOfHeap v ⇔ v = Conv (SOME (TypeStamp «Endofheap» 133 1)) []) ∧
  (∀v. STACKLANG_STORE_NAME_TYPE TriggerGC v ⇔ v = Conv (SOME (TypeStamp «Triggergc» 133 2)) []) ∧
  (∀v. STACKLANG_STORE_NAME_TYPE HeapLength v ⇔ v = Conv (SOME (TypeStamp «Heaplength» 133 3)) []) ∧
  (∀v. STACKLANG_STORE_NAME_TYPE ProgStart v ⇔ v = Conv (SOME (TypeStamp «Progstart» 133 4)) []) ∧
  (∀v. STACKLANG_STORE_NAME_TYPE BitmapBase v ⇔ v = Conv (SOME (TypeStamp «Bitmapbase» 133 5)) []) ∧
  (∀v. STACKLANG_STORE_NAME_TYPE CurrHeap v ⇔ v = Conv (SOME (TypeStamp «Currheap» 133 6)) []) ∧
  (∀v. STACKLANG_STORE_NAME_TYPE OtherHeap v ⇔ v = Conv (SOME (TypeStamp «Otherheap» 133 7)) []) ∧
  (∀v. STACKLANG_STORE_NAME_TYPE AllocSize v ⇔ v = Conv (SOME (TypeStamp «Allocsize» 133 8)) []) ∧
  (∀v. STACKLANG_STORE_NAME_TYPE Globals v ⇔ v = Conv (SOME (TypeStamp «Globals» 133 9)) []) ∧
  (∀v. STACKLANG_STORE_NAME_TYPE GlobReal v ⇔ v = Conv (SOME (TypeStamp «Globreal» 133 10)) []) ∧
  (∀v. STACKLANG_STORE_NAME_TYPE Handler v ⇔ v = Conv (SOME (TypeStamp «Handler» 133 11)) []) ∧
  (∀v. STACKLANG_STORE_NAME_TYPE GenStart v ⇔ v = Conv (SOME (TypeStamp «Genstart» 133 12)) []) ∧
  (∀v. STACKLANG_STORE_NAME_TYPE CodeBuffer v ⇔ v = Conv (SOME (TypeStamp «Codebuffer» 133 13)) []) ∧
  (∀v. STACKLANG_STORE_NAME_TYPE CodeBufferEnd v ⇔ v = Conv (SOME (TypeStamp «Codebufferend» 133 14)) []) ∧
  (∀v. STACKLANG_STORE_NAME_TYPE BitmapBuffer v ⇔ v = Conv (SOME (TypeStamp «Bitmapbuffer» 133 15)) []) ∧
  (∀v. STACKLANG_STORE_NAME_TYPE BitmapBufferEnd v ⇔ v = Conv (SOME (TypeStamp «Bitmapbufferend» 133 16)) []) ∧
  ∀x_1_x18_1_ v.
    STACKLANG_STORE_NAME_TYPE (Temp x_1_x18_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Temp» 133 17)) [v1_1] ∧ WORD x_1_x18_1_ v1_1 -/
def STACKLANG_STORE_NAME_TYPE : store_name → semanticPrimitives.v → Prop
  | NextFree, v => v = Conv (some (TypeStamp (implode (lit "Nextfree")) 133 0)) []
  | EndOfHeap, v => v = Conv (some (TypeStamp (implode (lit "Endofheap")) 133 1)) []
  | TriggerGC, v => v = Conv (some (TypeStamp (implode (lit "Triggergc")) 133 2)) []
  | HeapLength, v => v = Conv (some (TypeStamp (implode (lit "Heaplength")) 133 3)) []
  | ProgStart, v => v = Conv (some (TypeStamp (implode (lit "Progstart")) 133 4)) []
  | BitmapBase, v => v = Conv (some (TypeStamp (implode (lit "Bitmapbase")) 133 5)) []
  | CurrHeap, v => v = Conv (some (TypeStamp (implode (lit "Currheap")) 133 6)) []
  | OtherHeap, v => v = Conv (some (TypeStamp (implode (lit "Otherheap")) 133 7)) []
  | AllocSize, v => v = Conv (some (TypeStamp (implode (lit "Allocsize")) 133 8)) []
  | Globals, v => v = Conv (some (TypeStamp (implode (lit "Globals")) 133 9)) []
  | GlobReal, v => v = Conv (some (TypeStamp (implode (lit "Globreal")) 133 10)) []
  | Handler, v => v = Conv (some (TypeStamp (implode (lit "Handler")) 133 11)) []
  | GenStart, v => v = Conv (some (TypeStamp (implode (lit "Genstart")) 133 12)) []
  | CodeBuffer, v => v = Conv (some (TypeStamp (implode (lit "Codebuffer")) 133 13)) []
  | CodeBufferEnd, v => v = Conv (some (TypeStamp (implode (lit "Codebufferend")) 133 14)) []
  | BitmapBuffer, v => v = Conv (some (TypeStamp (implode (lit "Bitmapbuffer")) 133 15)) []
  | BitmapBufferEnd, v => v = Conv (some (TypeStamp (implode (lit "Bitmapbufferend")) 133 16)) []
  | Temp x_1_x18_1_, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "Temp")) 133 17)) [v1_1] ∧ WORD x_1_x18_1_ v1_1

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def stack_remove_store_list_v : v := (HOL.Aux.specPick fun x => LIST_TYPE STACKLANG_STORE_NAME_TYPE store_list x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_stackProg_env_49 (merge_env from_labProg_env_280 init_env))
          (Con (some («namespace».Short (implode (lit "::"))))
            [Con (some («namespace».Short (implode (lit "Nextfree")))) [],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Short (implode (lit "Endofheap")))) [],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Heaplength")))) [],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Otherheap")))) [],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con (some («namespace».Short (implode (lit "Triggergc")))) [],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con (some («namespace».Short (implode (lit "Allocsize")))) [],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "Handler")))) [],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con (some («namespace».Short (implode (lit "Globals")))) [],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con (some («namespace».Short (implode (lit "Globreal")))) [],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con (some («namespace».Short (implode (lit "Progstart")))) [],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con (some («namespace».Short (implode (lit "Bitmapbase")))) [],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con (some («namespace».Short (implode (lit "Genstart")))) [],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Short (implode (lit "Codebuffer"))))
                                                                [],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Short
                                                                        (implode (lit "Codebufferend"))))
                                                                    [],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short
                                                                            (implode (lit "Bitmapbuffer"))))
                                                                        [],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Bitmapbufferend"))))
                                                                            [],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Temp"))))
                                                                                [Lit (Word8 (n2w 0))],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Temp"))))
                                                                                    [Lit (Word8 (n2w 8))],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "Temp"))))
                                                                                        [Lit (Word8 (n2w 16))],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Temp"))))
                                                                                            [Lit (Word8 (n2w 24))],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Temp"))))
                                                                                                [Lit
                                                                                                    (Word8 (n2w 32))],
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
                                                                                                            "Temp"))))
                                                                                                    [Lit
                                                                                                        (Word8
                                                                                                          (n2w 40))],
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
                                                                                                                "Temp"))))
                                                                                                        [Lit
                                                                                                            (Word8
                                                                                                              (n2w
                                                                                                                48))],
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
                                                                                                                    "Temp"))))
                                                                                                            [Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    56))],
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
                                                                                                                        "Temp"))))
                                                                                                                [Lit
                                                                                                                    (Word8
                                                                                                                      (n2w
                                                                                                                        64))],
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
                                                                                                                            "Temp"))))
                                                                                                                    [Lit
                                                                                                                        (Word8
                                                                                                                          (n2w
                                                                                                                            72))],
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
                                                                                                                                "Temp"))))
                                                                                                                        [Lit
                                                                                                                            (Word8
                                                                                                                              (n2w
                                                                                                                                80))],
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
                                                                                                                                    "Temp"))))
                                                                                                                            [Lit
                                                                                                                                (Word8
                                                                                                                                  (n2w
                                                                                                                                    88))],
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
                                                                                                                                        "Temp"))))
                                                                                                                                [Lit
                                                                                                                                    (Word8
                                                                                                                                      (n2w
                                                                                                                                        96))],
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
                                                                                                                                            "Temp"))))
                                                                                                                                    [Lit
                                                                                                                                        (Word8
                                                                                                                                          (n2w
                                                                                                                                            104))],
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
                                                                                                                                                "Temp"))))
                                                                                                                                        [Lit
                                                                                                                                            (Word8
                                                                                                                                              (n2w
                                                                                                                                                112))],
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
                                                                                                                                                    "Temp"))))
                                                                                                                                            [Lit
                                                                                                                                                (Word8
                                                                                                                                                  (n2w
                                                                                                                                                    120))],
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
                                                                                                                                                        "Temp"))))
                                                                                                                                                [Lit
                                                                                                                                                    (Word8
                                                                                                                                                      (n2w
                                                                                                                                                        128))],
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
                                                                                                                                                            "Temp"))))
                                                                                                                                                    [Lit
                                                                                                                                                        (Word8
                                                                                                                                                          (n2w
                                                                                                                                                            136))],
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
                                                                                                                                                                "Temp"))))
                                                                                                                                                        [Lit
                                                                                                                                                            (Word8
                                                                                                                                                              (n2w
                                                                                                                                                                144))],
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
                                                                                                                                                                    "Temp"))))
                                                                                                                                                            [Lit
                                                                                                                                                                (Word8
                                                                                                                                                                  (n2w
                                                                                                                                                                    152))],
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
                                                                                                                                                                        "Temp"))))
                                                                                                                                                                [Lit
                                                                                                                                                                    (Word8
                                                                                                                                                                      (n2w
                                                                                                                                                                        160))],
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
                                                                                                                                                                            "Temp"))))
                                                                                                                                                                    [Lit
                                                                                                                                                                        (Word8
                                                                                                                                                                          (n2w
                                                                                                                                                                            168))],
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
                                                                                                                                                                                "Temp"))))
                                                                                                                                                                        [Lit
                                                                                                                                                                            (Word8
                                                                                                                                                                              (n2w
                                                                                                                                                                                176))],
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
                                                                                                                                                                                    "Temp"))))
                                                                                                                                                                            [Lit
                                                                                                                                                                                (Word8
                                                                                                                                                                                  (n2w
                                                                                                                                                                                    184))],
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
                                                                                                                                                                                        "Temp"))))
                                                                                                                                                                                [Lit
                                                                                                                                                                                    (Word8
                                                                                                                                                                                      (n2w
                                                                                                                                                                                        192))],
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
                                                                                                                                                                                            "Temp"))))
                                                                                                                                                                                    [Lit
                                                                                                                                                                                        (Word8
                                                                                                                                                                                          (n2w
                                                                                                                                                                                            200))],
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
                                                                                                                                                                                                "Temp"))))
                                                                                                                                                                                        [Lit
                                                                                                                                                                                            (Word8
                                                                                                                                                                                              (n2w
                                                                                                                                                                                                208))],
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
                                                                                                                                                                                                    "Temp"))))
                                                                                                                                                                                            [Lit
                                                                                                                                                                                                (Word8
                                                                                                                                                                                                  (n2w
                                                                                                                                                                                                    216))],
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
                                                                                                                                                                                                        "Temp"))))
                                                                                                                                                                                                [Lit
                                                                                                                                                                                                    (Word8
                                                                                                                                                                                                      (n2w
                                                                                                                                                                                                        224))],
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
                                                                                                                                                                                                            "Temp"))))
                                                                                                                                                                                                    [Lit
                                                                                                                                                                                                        (Word8
                                                                                                                                                                                                          (n2w
                                                                                                                                                                                                            232))],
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
                                                                                                                                                                                                                "Temp"))))
                                                                                                                                                                                                        [Lit
                                                                                                                                                                                                            (Word8
                                                                                                                                                                                                              (n2w
                                                                                                                                                                                                                240))],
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
                                                                                                                                                                                                                    "Temp"))))
                                                                                                                                                                                                            [Lit
                                                                                                                                                                                                                (Word8
                                                                                                                                                                                                                  (n2w
                                                                                                                                                                                                                    248))],
                                                                                                                                                                                                          Con
                                                                                                                                                                                                            (some
                                                                                                                                                                                                              («namespace».Short
                                                                                                                                                                                                                (implode
                                                                                                                                                                                                                  (lit
                                                                                                                                                                                                                    "[]"))))
                                                                                                                                                                                                            []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Short (implode (lit "::"))))
              [Con (some («namespace».Short (implode (lit "Nextfree")))) [],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con (some («namespace».Short (implode (lit "Endofheap")))) [],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Short (implode (lit "Heaplength")))) [],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con (some («namespace».Short (implode (lit "Otherheap")))) [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con (some («namespace».Short (implode (lit "Triggergc")))) [],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con (some («namespace».Short (implode (lit "Allocsize")))) [],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con (some («namespace».Short (implode (lit "Handler")))) [],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con (some («namespace».Short (implode (lit "Globals")))) [],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con (some («namespace».Short (implode (lit "Globreal")))) [],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con (some («namespace».Short (implode (lit "Progstart")))) [],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con (some («namespace».Short (implode (lit "Bitmapbase")))) [],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con (some («namespace».Short (implode (lit "Genstart"))))
                                                              [],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Short (implode (lit "Codebuffer"))))
                                                                  [],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Short
                                                                          (implode (lit "Codebufferend"))))
                                                                      [],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "Bitmapbuffer"))))
                                                                          [],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Bitmapbufferend"))))
                                                                              [],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Temp"))))
                                                                                  [Lit (Word8 (n2w 0))],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "Temp"))))
                                                                                      [Lit (Word8 (n2w 8))],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "Temp"))))
                                                                                          [Lit (Word8 (n2w 16))],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Temp"))))
                                                                                              [Lit (Word8 (n2w 24))],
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
                                                                                                          "Temp"))))
                                                                                                  [Lit
                                                                                                      (Word8
                                                                                                        (n2w 32))],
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
                                                                                                              "Temp"))))
                                                                                                      [Lit
                                                                                                          (Word8
                                                                                                            (n2w
                                                                                                              40))],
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
                                                                                                                  "Temp"))))
                                                                                                          [Lit
                                                                                                              (Word8
                                                                                                                (n2w
                                                                                                                  48))],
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
                                                                                                                      "Temp"))))
                                                                                                              [Lit
                                                                                                                  (Word8
                                                                                                                    (n2w
                                                                                                                      56))],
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
                                                                                                                          "Temp"))))
                                                                                                                  [Lit
                                                                                                                      (Word8
                                                                                                                        (n2w
                                                                                                                          64))],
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
                                                                                                                              "Temp"))))
                                                                                                                      [Lit
                                                                                                                          (Word8
                                                                                                                            (n2w
                                                                                                                              72))],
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
                                                                                                                                  "Temp"))))
                                                                                                                          [Lit
                                                                                                                              (Word8
                                                                                                                                (n2w
                                                                                                                                  80))],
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
                                                                                                                                      "Temp"))))
                                                                                                                              [Lit
                                                                                                                                  (Word8
                                                                                                                                    (n2w
                                                                                                                                      88))],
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
                                                                                                                                          "Temp"))))
                                                                                                                                  [Lit
                                                                                                                                      (Word8
                                                                                                                                        (n2w
                                                                                                                                          96))],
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
                                                                                                                                              "Temp"))))
                                                                                                                                      [Lit
                                                                                                                                          (Word8
                                                                                                                                            (n2w
                                                                                                                                              104))],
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
                                                                                                                                                  "Temp"))))
                                                                                                                                          [Lit
                                                                                                                                              (Word8
                                                                                                                                                (n2w
                                                                                                                                                  112))],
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
                                                                                                                                                      "Temp"))))
                                                                                                                                              [Lit
                                                                                                                                                  (Word8
                                                                                                                                                    (n2w
                                                                                                                                                      120))],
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
                                                                                                                                                          "Temp"))))
                                                                                                                                                  [Lit
                                                                                                                                                      (Word8
                                                                                                                                                        (n2w
                                                                                                                                                          128))],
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
                                                                                                                                                              "Temp"))))
                                                                                                                                                      [Lit
                                                                                                                                                          (Word8
                                                                                                                                                            (n2w
                                                                                                                                                              136))],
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
                                                                                                                                                                  "Temp"))))
                                                                                                                                                          [Lit
                                                                                                                                                              (Word8
                                                                                                                                                                (n2w
                                                                                                                                                                  144))],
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
                                                                                                                                                                      "Temp"))))
                                                                                                                                                              [Lit
                                                                                                                                                                  (Word8
                                                                                                                                                                    (n2w
                                                                                                                                                                      152))],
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
                                                                                                                                                                          "Temp"))))
                                                                                                                                                                  [Lit
                                                                                                                                                                      (Word8
                                                                                                                                                                        (n2w
                                                                                                                                                                          160))],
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
                                                                                                                                                                              "Temp"))))
                                                                                                                                                                      [Lit
                                                                                                                                                                          (Word8
                                                                                                                                                                            (n2w
                                                                                                                                                                              168))],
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
                                                                                                                                                                                  "Temp"))))
                                                                                                                                                                          [Lit
                                                                                                                                                                              (Word8
                                                                                                                                                                                (n2w
                                                                                                                                                                                  176))],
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
                                                                                                                                                                                      "Temp"))))
                                                                                                                                                                              [Lit
                                                                                                                                                                                  (Word8
                                                                                                                                                                                    (n2w
                                                                                                                                                                                      184))],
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
                                                                                                                                                                                          "Temp"))))
                                                                                                                                                                                  [Lit
                                                                                                                                                                                      (Word8
                                                                                                                                                                                        (n2w
                                                                                                                                                                                          192))],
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
                                                                                                                                                                                              "Temp"))))
                                                                                                                                                                                      [Lit
                                                                                                                                                                                          (Word8
                                                                                                                                                                                            (n2w
                                                                                                                                                                                              200))],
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
                                                                                                                                                                                                  "Temp"))))
                                                                                                                                                                                          [Lit
                                                                                                                                                                                              (Word8
                                                                                                                                                                                                (n2w
                                                                                                                                                                                                  208))],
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
                                                                                                                                                                                                      "Temp"))))
                                                                                                                                                                                              [Lit
                                                                                                                                                                                                  (Word8
                                                                                                                                                                                                    (n2w
                                                                                                                                                                                                      216))],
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
                                                                                                                                                                                                          "Temp"))))
                                                                                                                                                                                                  [Lit
                                                                                                                                                                                                      (Word8
                                                                                                                                                                                                        (n2w
                                                                                                                                                                                                          224))],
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
                                                                                                                                                                                                              "Temp"))))
                                                                                                                                                                                                      [Lit
                                                                                                                                                                                                          (Word8
                                                                                                                                                                                                            (n2w
                                                                                                                                                                                                              232))],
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
                                                                                                                                                                                                                  "Temp"))))
                                                                                                                                                                                                          [Lit
                                                                                                                                                                                                              (Word8
                                                                                                                                                                                                                (n2w
                                                                                                                                                                                                                  240))],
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
                                                                                                                                                                                                                      "Temp"))))
                                                                                                                                                                                                              [Lit
                                                                                                                                                                                                                  (Word8
                                                                                                                                                                                                                    (n2w
                                                                                                                                                                                                                      248))],
                                                                                                                                                                                                            Con
                                                                                                                                                                                                              (some
                                                                                                                                                                                                                («namespace».Short
                                                                                                                                                                                                                  (implode
                                                                                                                                                                                                                    (lit
                                                                                                                                                                                                                      "[]"))))
                                                                                                                                                                                                              []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]) →
          refs' = [])).val

/- HOL4: from_stackProg_env_50 = write «stack_remove_store_list» stack_remove_store_list_v from_stackProg_env_49 -/
def from_stackProg_env_50 : sem_env v :=
  write (implode (lit "stack_remove_store_list")) stack_remove_store_list_v from_stackProg_env_49

/- HOL4: stack_remove_store_pos_v =
  Closure (merge_env from_stackProg_env_50 (merge_env from_labProg_env_280 init_env)) «v5»
    (Mat
       (App Opapp
          [App Opapp
             [App Opapp [Var (Short «list_index_find»); Lit (IntLit 0)];
              Fun «v1» (App Equality [Var (Short «v1»); Var (Short «v5»)])]; Var (Short «stack_remove_store_list»)])
       [(Pcon (SOME (Short «None»)) [],Lit (IntLit 0));
        (Pcon (SOME (Short «Some»)) [Pvar «v4»],
         Mat (Var (Short «v4»))
           [(Pcon NONE [Pvar «v3»; Pvar «v2»],App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)])])]) -/
def stack_remove_store_pos_v : v :=
  Closure (merge_env from_stackProg_env_50 (merge_env from_labProg_env_280 init_env)) (implode (lit "v5"))
    (Mat
      (App Opapp
        [App Opapp
            [App Opapp [Ident («namespace».Short (implode (lit "list_index_find"))), Lit (IntLit (int_of_num 0))],
              Fun (implode (lit "v1"))
                (App Equality
                  [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v5")))])],
          Ident («namespace».Short (implode (lit "stack_remove_store_list")))])
      [(Pcon (some («namespace».Short (implode (lit "None")))) [], Lit (IntLit (int_of_num 0))),
        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v4"))],
          Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                App (Arith ast.Add IntT)
                  [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])])])

/- HOL4: from_stackProg_env_51 = write «stack_remove_store_pos» stack_remove_store_pos_v from_stackProg_env_50 -/
def from_stackProg_env_51 : sem_env v :=
  write (implode (lit "stack_remove_store_pos")) stack_remove_store_pos_v from_stackProg_env_50

/- HOL4: stack_remove_store_offset_v =
  Closure (merge_env from_stackProg_env_51 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (App (Arith Sub IntT)
          [Lit (IntLit 0);
           App Opapp
             [App Opapp [Var (Short «stack_remove_word_offset»); Var (Short «v1»)];
              App Opapp [Var (Short «stack_remove_store_pos»); Var (Short «v2»)]]])) -/
def stack_remove_store_offset_v : v :=
  Closure (merge_env from_stackProg_env_51 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (App (Arith ast.Sub IntT)
        [Lit (IntLit (int_of_num 0)),
          App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "stack_remove_word_offset"))),
                  Ident («namespace».Short (implode (lit "v1")))],
              App Opapp
                [Ident («namespace».Short (implode (lit "stack_remove_store_pos"))),
                  Ident («namespace».Short (implode (lit "v2")))]]]))

/- HOL4: from_stackProg_env_52 = write «stack_remove_store_offset» stack_remove_store_offset_v from_stackProg_env_51 -/
def from_stackProg_env_52 : sem_env v :=
  write (implode (lit "stack_remove_store_offset")) stack_remove_store_offset_v from_stackProg_env_51

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def stack_remove_max_stack_alloc_v : v := (HOL.Aux.specPick fun x => NUM max_stack_alloc x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_stackProg_env_52 (merge_env from_labProg_env_280 init_env))
          (Lit (IntLit (int_of_num 255))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 255))) → refs' = [])).val

/- HOL4: from_stackProg_env_53 =
  write «stack_remove_max_stack_alloc» stack_remove_max_stack_alloc_v from_stackProg_env_52 -/
def from_stackProg_env_53 : sem_env v :=
  write (implode (lit "stack_remove_max_stack_alloc")) stack_remove_max_stack_alloc_v from_stackProg_env_52

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def stack_remove_stack_err_lab_v : v := (HOL.Aux.specPick fun x => NUM stack_err_lab x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_stackProg_env_53 (merge_env from_labProg_env_280 init_env))
          (Lit (IntLit (int_of_num 2))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 2))) → refs' = [])).val

/- HOL4: from_stackProg_env_54 = write «stack_remove_stack_err_lab» stack_remove_stack_err_lab_v from_stackProg_env_53 -/
def from_stackProg_env_54 : sem_env v :=
  write (implode (lit "stack_remove_stack_err_lab")) stack_remove_stack_err_lab_v from_stackProg_env_53

/- HOL4: stack_remove_halt_inst_v =
  Closure (merge_env from_stackProg_env_54 (merge_env from_labProg_env_280 init_env)) «v1»
    (Con (SOME (Short «Seq»))
       [Con (SOME (Short «Inst_1»)) [Con (SOME (Short «Const_1»)) [Lit (IntLit 1); Var (Short «v1»)]];
        Con (SOME (Short «Halt»)) [Lit (IntLit 1)]]) -/
def stack_remove_halt_inst_v : v :=
  Closure (merge_env from_stackProg_env_54 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Short (implode (lit "Seq"))))
      [Con (some («namespace».Short (implode (lit "Inst_1"))))
          [Con (some («namespace».Short (implode (lit "Const_1"))))
              [Lit (IntLit (int_of_num 1)), Ident («namespace».Short (implode (lit "v1")))]],
        Con (some («namespace».Short (implode (lit "Halt")))) [Lit (IntLit (int_of_num 1))]])

/- HOL4: from_stackProg_env_55 = write «stack_remove_halt_inst» stack_remove_halt_inst_v from_stackProg_env_54 -/
def from_stackProg_env_55 : sem_env v :=
  write (implode (lit "stack_remove_halt_inst")) stack_remove_halt_inst_v from_stackProg_env_54

/- HOL4: stack_remove_single_stack_alloc_v =
  Closure (merge_env from_stackProg_env_55 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
             (If (Var (Short «v2»))
                (Con (SOME (Short «Seq»))
                   [Con (SOME (Short «Inst_1»))
                      [Con (SOME (Short «Arith»))
                         [Con (SOME (Short «Binop»))
                            [Con (SOME (Short «Sub»)) []; Var (Short «v3»); Var (Short «v3»);
                             Con (SOME (Short «Imm_1»))
                               [App Opapp
                                  [App Opapp [Var (Short «stack_remove_word_offset»); Var (Short «v1»)];
                                   Var (Short «v4»)]]]]];
                    Con (SOME (Short «Jumplower»))
                      [Var (Short «v3»); App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)];
                       Var (Short «stack_remove_stack_err_lab»)]])
                (Con (SOME (Short «Seq»))
                   [Con (SOME (Short «Inst_1»))
                      [Con (SOME (Short «Arith»))
                         [Con (SOME (Short «Binop»))
                            [Con (SOME (Short «Sub»)) []; Var (Short «v3»); Var (Short «v3»);
                             Con (SOME (Short «Imm_1»))
                               [App Opapp
                                  [App Opapp [Var (Short «stack_remove_word_offset»); Var (Short «v1»)];
                                   Var (Short «v4»)]]]]];
                    Con (SOME (Short «If»))
                      [Con (SOME (Short «Lower»)) []; Var (Short «v3»);
                       Con (SOME (Short «Reg_1»)) [App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]];
                       App Opapp [Var (Short «stack_remove_halt_inst»); Lit (IntLit 2)]; Con (SOME (Short «Skip_1»)) []]]))))) -/
def stack_remove_single_stack_alloc_v : v :=
  Closure (merge_env from_stackProg_env_55 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
          (ast.If (Ident («namespace».Short (implode (lit "v2"))))
            (Con (some («namespace».Short (implode (lit "Seq"))))
              [Con (some («namespace».Short (implode (lit "Inst_1"))))
                  [Con (some («namespace».Short (implode (lit "Arith"))))
                      [Con (some («namespace».Short (implode (lit "Binop"))))
                          [Con (some («namespace».Short (implode (lit "Sub")))) [],
                            Ident («namespace».Short (implode (lit "v3"))),
                            Ident («namespace».Short (implode (lit "v3"))),
                            Con (some («namespace».Short (implode (lit "Imm_1"))))
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "stack_remove_word_offset"))),
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    Ident («namespace».Short (implode (lit "v4")))]]]]],
                Con (some («namespace».Short (implode (lit "Jumplower"))))
                  [Ident («namespace».Short (implode (lit "v3"))),
                    App (Arith ast.Add IntT)
                      [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))],
                    Ident («namespace».Short (implode (lit "stack_remove_stack_err_lab")))]])
            (Con (some («namespace».Short (implode (lit "Seq"))))
              [Con (some («namespace».Short (implode (lit "Inst_1"))))
                  [Con (some («namespace».Short (implode (lit "Arith"))))
                      [Con (some («namespace».Short (implode (lit "Binop"))))
                          [Con (some («namespace».Short (implode (lit "Sub")))) [],
                            Ident («namespace».Short (implode (lit "v3"))),
                            Ident («namespace».Short (implode (lit "v3"))),
                            Con (some («namespace».Short (implode (lit "Imm_1"))))
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "stack_remove_word_offset"))),
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    Ident («namespace».Short (implode (lit "v4")))]]]]],
                Con (some («namespace».Short (implode (lit "If"))))
                  [Con (some («namespace».Short (implode (lit "Lower")))) [],
                    Ident («namespace».Short (implode (lit "v3"))),
                    Con (some («namespace».Short (implode (lit "Reg_1"))))
                      [App (Arith ast.Add IntT)
                          [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))]],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "stack_remove_halt_inst"))), Lit (IntLit (int_of_num 2))],
                    Con (some («namespace».Short (implode (lit "Skip_1")))) []]])))))

/- HOL4: from_stackProg_env_56 =
  write «stack_remove_single_stack_alloc» stack_remove_single_stack_alloc_v from_stackProg_env_55 -/
def from_stackProg_env_56 : sem_env v :=
  write (implode (lit "stack_remove_single_stack_alloc")) stack_remove_single_stack_alloc_v from_stackProg_env_55

/- HOL4: stack_remove_stack_alloc_v =
  Recclosure (merge_env from_stackProg_env_56 (merge_env from_labProg_env_280 init_env))
    [(«stack_remove_stack_alloc»,«v1»,
      Fun «v2»
        (Fun «v3»
           (Fun «v4»
              (If (App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit 0)]) (Con (SOME (Short «Skip_1»)) [])
                 (If (App (Test (Compare Leq) IntT) [Var (Short «v4»); Var (Short «stack_remove_max_stack_alloc»)])
                    (App Opapp
                       [App Opapp
                          [App Opapp
                             [App Opapp [Var (Short «stack_remove_single_stack_alloc»); Var (Short «v1»)];
                              Var (Short «v2»)]; Var (Short «v3»)]; Var (Short «v4»)])
                    (Con (SOME (Short «Seq»))
                       [App Opapp
                          [App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «stack_remove_single_stack_alloc»); Var (Short «v1»)];
                                 Var (Short «v2»)]; Var (Short «v3»)]; Var (Short «stack_remove_max_stack_alloc»)];
                        App Opapp
                          [App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «stack_remove_stack_alloc»); Var (Short «v1»)]; Var (Short «v2»)];
                              Var (Short «v3»)];
                           Let (SOME «k»)
                             (App (Arith Sub IntT) [Var (Short «v4»); Var (Short «stack_remove_max_stack_alloc»)])
                             (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                (Var (Short «k»)))]]))))))] «stack_remove_stack_alloc» -/
def stack_remove_stack_alloc_v : v :=
  Recclosure (merge_env from_stackProg_env_56 (merge_env from_labProg_env_280 init_env))
    [(implode (lit "stack_remove_stack_alloc"), implode (lit "v1"),
        Fun (implode (lit "v2"))
          (Fun (implode (lit "v3"))
            (Fun (implode (lit "v4"))
              (ast.If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 0))])
                (Con (some («namespace».Short (implode (lit "Skip_1")))) [])
                (ast.If
                  (App (Test (Compare Leq) IntT)
                    [Ident («namespace».Short (implode (lit "v4"))),
                      Ident («namespace».Short (implode (lit "stack_remove_max_stack_alloc")))])
                  (App Opapp
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "stack_remove_single_stack_alloc"))),
                                  Ident («namespace».Short (implode (lit "v1")))],
                              Ident («namespace».Short (implode (lit "v2")))],
                          Ident («namespace».Short (implode (lit "v3")))],
                      Ident («namespace».Short (implode (lit "v4")))])
                  (Con (some («namespace».Short (implode (lit "Seq"))))
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "stack_remove_single_stack_alloc"))),
                                      Ident («namespace».Short (implode (lit "v1")))],
                                  Ident («namespace».Short (implode (lit "v2")))],
                              Ident («namespace».Short (implode (lit "v3")))],
                          Ident («namespace».Short (implode (lit "stack_remove_max_stack_alloc")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "stack_remove_stack_alloc"))),
                                      Ident («namespace».Short (implode (lit "v1")))],
                                  Ident («namespace».Short (implode (lit "v2")))],
                              Ident («namespace».Short (implode (lit "v3")))],
                          Let (some (implode (lit "k")))
                            (App (Arith ast.Sub IntT)
                              [Ident («namespace».Short (implode (lit "v4"))),
                                Ident («namespace».Short (implode (lit "stack_remove_max_stack_alloc")))])
                            (ast.If
                              (App (Test (Compare Lt) IntT)
                                [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                              (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]]))))))]
    (implode (lit "stack_remove_stack_alloc"))

/- HOL4: from_stackProg_env_57 = write «stack_remove_stack_alloc» stack_remove_stack_alloc_v from_stackProg_env_56 -/
def from_stackProg_env_57 : sem_env v :=
  write (implode (lit "stack_remove_stack_alloc")) stack_remove_stack_alloc_v from_stackProg_env_56

/- HOL4: stack_remove_single_stack_free_v =
  Closure (merge_env from_stackProg_env_57 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «Inst_1»))
             [Con (SOME (Short «Arith»))
                [Con (SOME (Short «Binop»))
                   [Con (SOME (Short «Add»)) []; Var (Short «v2»); Var (Short «v2»);
                    Con (SOME (Short «Imm_1»))
                      [App Opapp
                         [App Opapp [Var (Short «stack_remove_word_offset»); Var (Short «v1»)]; Var (Short «v3»)]]]]]))) -/
def stack_remove_single_stack_free_v : v :=
  Closure (merge_env from_stackProg_env_57 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "Inst_1"))))
          [Con (some («namespace».Short (implode (lit "Arith"))))
              [Con (some («namespace».Short (implode (lit "Binop"))))
                  [Con (some («namespace».Short (implode (lit "Add")))) [],
                    Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v2"))),
                    Con (some («namespace».Short (implode (lit "Imm_1"))))
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "stack_remove_word_offset"))),
                                Ident («namespace».Short (implode (lit "v1")))],
                            Ident («namespace».Short (implode (lit "v3")))]]]]])))

/- HOL4: from_stackProg_env_58 =
  write «stack_remove_single_stack_free» stack_remove_single_stack_free_v from_stackProg_env_57 -/
def from_stackProg_env_58 : sem_env v :=
  write (implode (lit "stack_remove_single_stack_free")) stack_remove_single_stack_free_v from_stackProg_env_57

/- HOL4: stack_remove_stack_free_v =
  Recclosure (merge_env from_stackProg_env_58 (merge_env from_labProg_env_280 init_env))
    [(«stack_remove_stack_free»,«v1»,
      Fun «v2»
        (Fun «v3»
           (If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)]) (Con (SOME (Short «Skip_1»)) [])
              (If (App (Test (Compare Leq) IntT) [Var (Short «v3»); Var (Short «stack_remove_max_stack_alloc»)])
                 (App Opapp
                    [App Opapp
                       [App Opapp [Var (Short «stack_remove_single_stack_free»); Var (Short «v1»)]; Var (Short «v2»)];
                     Var (Short «v3»)])
                 (Con (SOME (Short «Seq»))
                    [App Opapp
                       [App Opapp
                          [App Opapp [Var (Short «stack_remove_single_stack_free»); Var (Short «v1»)]; Var (Short «v2»)];
                        Var (Short «stack_remove_max_stack_alloc»)];
                     App Opapp
                       [App Opapp
                          [App Opapp [Var (Short «stack_remove_stack_free»); Var (Short «v1»)]; Var (Short «v2»)];
                        Let (SOME «k»)
                          (App (Arith Sub IntT) [Var (Short «v3»); Var (Short «stack_remove_max_stack_alloc»)])
                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                             (Var (Short «k»)))]])))))] «stack_remove_stack_free» -/
def stack_remove_stack_free_v : v :=
  Recclosure (merge_env from_stackProg_env_58 (merge_env from_labProg_env_280 init_env))
    [(implode (lit "stack_remove_stack_free"), implode (lit "v1"),
        Fun (implode (lit "v2"))
          (Fun (implode (lit "v3"))
            (ast.If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))])
              (Con (some («namespace».Short (implode (lit "Skip_1")))) [])
              (ast.If
                (App (Test (Compare Leq) IntT)
                  [Ident («namespace».Short (implode (lit "v3"))),
                    Ident («namespace».Short (implode (lit "stack_remove_max_stack_alloc")))])
                (App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "stack_remove_single_stack_free"))),
                            Ident («namespace».Short (implode (lit "v1")))],
                        Ident («namespace».Short (implode (lit "v2")))],
                    Ident («namespace».Short (implode (lit "v3")))])
                (Con (some («namespace».Short (implode (lit "Seq"))))
                  [App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "stack_remove_single_stack_free"))),
                                Ident («namespace».Short (implode (lit "v1")))],
                            Ident («namespace».Short (implode (lit "v2")))],
                        Ident («namespace».Short (implode (lit "stack_remove_max_stack_alloc")))],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "stack_remove_stack_free"))),
                                Ident («namespace».Short (implode (lit "v1")))],
                            Ident («namespace».Short (implode (lit "v2")))],
                        Let (some (implode (lit "k")))
                          (App (Arith ast.Sub IntT)
                            [Ident («namespace».Short (implode (lit "v3"))),
                              Ident («namespace».Short (implode (lit "stack_remove_max_stack_alloc")))])
                          (ast.If
                            (App (Test (Compare Lt) IntT)
                              [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                            (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]])))))]
    (implode (lit "stack_remove_stack_free"))

/- HOL4: from_stackProg_env_59 = write «stack_remove_stack_free» stack_remove_stack_free_v from_stackProg_env_58 -/
def from_stackProg_env_59 : sem_env v :=
  write (implode (lit "stack_remove_stack_free")) stack_remove_stack_free_v from_stackProg_env_58

/- HOL4: stack_remove_upshift_v =
  Recclosure (merge_env from_stackProg_env_59 (merge_env from_labProg_env_280 init_env))
    [(«stack_remove_upshift»,«v1»,
      Fun «v3»
        (Fun «v2»
           (If (App (Test (Compare Leq) IntT) [Var (Short «v2»); Var (Short «stack_remove_max_stack_alloc»)])
              (Con (SOME (Short «Inst_1»))
                 [Con (SOME (Short «Arith»))
                    [Con (SOME (Short «Binop»))
                       [Con (SOME (Short «Add»)) []; Var (Short «v3»); Var (Short «v3»);
                        Con (SOME (Short «Imm_1»))
                          [App Opapp
                             [App Opapp [Var (Short «stack_remove_word_offset»); Var (Short «v1»)]; Var (Short «v2»)]]]]])
              (Con (SOME (Short «Seq»))
                 [Con (SOME (Short «Inst_1»))
                    [Con (SOME (Short «Arith»))
                       [Con (SOME (Short «Binop»))
                          [Con (SOME (Short «Add»)) []; Var (Short «v3»); Var (Short «v3»);
                           Con (SOME (Short «Imm_1»))
                             [App Opapp
                                [App Opapp [Var (Short «stack_remove_word_offset»); Var (Short «v1»)];
                                 Var (Short «stack_remove_max_stack_alloc»)]]]]];
                  App Opapp
                    [App Opapp [App Opapp [Var (Short «stack_remove_upshift»); Var (Short «v1»)]; Var (Short «v3»)];
                     Let (SOME «k»)
                       (App (Arith Sub IntT) [Var (Short «v2»); Var (Short «stack_remove_max_stack_alloc»)])
                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                          (Var (Short «k»)))]]))))] «stack_remove_upshift» -/
def stack_remove_upshift_v : v :=
  Recclosure (merge_env from_stackProg_env_59 (merge_env from_labProg_env_280 init_env))
    [(implode (lit "stack_remove_upshift"), implode (lit "v1"),
        Fun (implode (lit "v3"))
          (Fun (implode (lit "v2"))
            (ast.If
              (App (Test (Compare Leq) IntT)
                [Ident («namespace».Short (implode (lit "v2"))),
                  Ident («namespace».Short (implode (lit "stack_remove_max_stack_alloc")))])
              (Con (some («namespace».Short (implode (lit "Inst_1"))))
                [Con (some («namespace».Short (implode (lit "Arith"))))
                    [Con (some («namespace».Short (implode (lit "Binop"))))
                        [Con (some («namespace».Short (implode (lit "Add")))) [],
                          Ident («namespace».Short (implode (lit "v3"))),
                          Ident («namespace».Short (implode (lit "v3"))),
                          Con (some («namespace».Short (implode (lit "Imm_1"))))
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "stack_remove_word_offset"))),
                                      Ident («namespace».Short (implode (lit "v1")))],
                                  Ident («namespace».Short (implode (lit "v2")))]]]]])
              (Con (some («namespace».Short (implode (lit "Seq"))))
                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                    [Con (some («namespace».Short (implode (lit "Arith"))))
                        [Con (some («namespace».Short (implode (lit "Binop"))))
                            [Con (some («namespace».Short (implode (lit "Add")))) [],
                              Ident («namespace».Short (implode (lit "v3"))),
                              Ident («namespace».Short (implode (lit "v3"))),
                              Con (some («namespace».Short (implode (lit "Imm_1"))))
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "stack_remove_word_offset"))),
                                          Ident («namespace».Short (implode (lit "v1")))],
                                      Ident («namespace».Short (implode (lit "stack_remove_max_stack_alloc")))]]]]],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "stack_remove_upshift"))),
                              Ident («namespace».Short (implode (lit "v1")))],
                          Ident («namespace».Short (implode (lit "v3")))],
                      Let (some (implode (lit "k")))
                        (App (Arith ast.Sub IntT)
                          [Ident («namespace».Short (implode (lit "v2"))),
                            Ident («namespace».Short (implode (lit "stack_remove_max_stack_alloc")))])
                        (ast.If
                          (App (Test (Compare Lt) IntT)
                            [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                          (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]]))))]
    (implode (lit "stack_remove_upshift"))

/- HOL4: from_stackProg_env_60 = write «stack_remove_upshift» stack_remove_upshift_v from_stackProg_env_59 -/
def from_stackProg_env_60 : sem_env v :=
  write (implode (lit "stack_remove_upshift")) stack_remove_upshift_v from_stackProg_env_59

/- HOL4: stack_remove_downshift_v =
  Recclosure (merge_env from_stackProg_env_60 (merge_env from_labProg_env_280 init_env))
    [(«stack_remove_downshift»,«v1»,
      Fun «v3»
        (Fun «v2»
           (If (App (Test (Compare Leq) IntT) [Var (Short «v2»); Var (Short «stack_remove_max_stack_alloc»)])
              (Con (SOME (Short «Inst_1»))
                 [Con (SOME (Short «Arith»))
                    [Con (SOME (Short «Binop»))
                       [Con (SOME (Short «Sub»)) []; Var (Short «v3»); Var (Short «v3»);
                        Con (SOME (Short «Imm_1»))
                          [App Opapp
                             [App Opapp [Var (Short «stack_remove_word_offset»); Var (Short «v1»)]; Var (Short «v2»)]]]]])
              (Con (SOME (Short «Seq»))
                 [Con (SOME (Short «Inst_1»))
                    [Con (SOME (Short «Arith»))
                       [Con (SOME (Short «Binop»))
                          [Con (SOME (Short «Sub»)) []; Var (Short «v3»); Var (Short «v3»);
                           Con (SOME (Short «Imm_1»))
                             [App Opapp
                                [App Opapp [Var (Short «stack_remove_word_offset»); Var (Short «v1»)];
                                 Var (Short «stack_remove_max_stack_alloc»)]]]]];
                  App Opapp
                    [App Opapp [App Opapp [Var (Short «stack_remove_downshift»); Var (Short «v1»)]; Var (Short «v3»)];
                     Let (SOME «k»)
                       (App (Arith Sub IntT) [Var (Short «v2»); Var (Short «stack_remove_max_stack_alloc»)])
                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                          (Var (Short «k»)))]]))))] «stack_remove_downshift» -/
def stack_remove_downshift_v : v :=
  Recclosure (merge_env from_stackProg_env_60 (merge_env from_labProg_env_280 init_env))
    [(implode (lit "stack_remove_downshift"), implode (lit "v1"),
        Fun (implode (lit "v3"))
          (Fun (implode (lit "v2"))
            (ast.If
              (App (Test (Compare Leq) IntT)
                [Ident («namespace».Short (implode (lit "v2"))),
                  Ident («namespace».Short (implode (lit "stack_remove_max_stack_alloc")))])
              (Con (some («namespace».Short (implode (lit "Inst_1"))))
                [Con (some («namespace».Short (implode (lit "Arith"))))
                    [Con (some («namespace».Short (implode (lit "Binop"))))
                        [Con (some («namespace».Short (implode (lit "Sub")))) [],
                          Ident («namespace».Short (implode (lit "v3"))),
                          Ident («namespace».Short (implode (lit "v3"))),
                          Con (some («namespace».Short (implode (lit "Imm_1"))))
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "stack_remove_word_offset"))),
                                      Ident («namespace».Short (implode (lit "v1")))],
                                  Ident («namespace».Short (implode (lit "v2")))]]]]])
              (Con (some («namespace».Short (implode (lit "Seq"))))
                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                    [Con (some («namespace».Short (implode (lit "Arith"))))
                        [Con (some («namespace».Short (implode (lit "Binop"))))
                            [Con (some («namespace».Short (implode (lit "Sub")))) [],
                              Ident («namespace».Short (implode (lit "v3"))),
                              Ident («namespace».Short (implode (lit "v3"))),
                              Con (some («namespace».Short (implode (lit "Imm_1"))))
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "stack_remove_word_offset"))),
                                          Ident («namespace».Short (implode (lit "v1")))],
                                      Ident («namespace».Short (implode (lit "stack_remove_max_stack_alloc")))]]]]],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "stack_remove_downshift"))),
                              Ident («namespace».Short (implode (lit "v1")))],
                          Ident («namespace».Short (implode (lit "v3")))],
                      Let (some (implode (lit "k")))
                        (App (Arith ast.Sub IntT)
                          [Ident («namespace».Short (implode (lit "v2"))),
                            Ident («namespace».Short (implode (lit "stack_remove_max_stack_alloc")))])
                        (ast.If
                          (App (Test (Compare Lt) IntT)
                            [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                          (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]]))))]
    (implode (lit "stack_remove_downshift"))

/- HOL4: from_stackProg_env_61 = write «stack_remove_downshift» stack_remove_downshift_v from_stackProg_env_60 -/
def from_stackProg_env_61 : sem_env v :=
  write (implode (lit "stack_remove_downshift")) stack_remove_downshift_v from_stackProg_env_60

/- HOL4: stack_remove_stack_store_v =
  Closure (merge_env from_stackProg_env_61 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (Fun «v4»
          (Fun «v3»
             (Con (SOME (Short «Seq»))
                [App Opapp
                   [App Opapp [App Opapp [Var (Short «stack_remove_upshift»); Var (Short «v1»)]; Var (Short «v2»)];
                    Var (Short «v3»)];
                 Con (SOME (Short «Seq»))
                   [Con (SOME (Short «Inst_1»))
                      [Con (SOME (Short «Mem»))
                         [Con (SOME (Short «Store»)) []; Var (Short «v4»);
                          Con (SOME (Short «Addr»)) [Var (Short «v2»); Lit (IntLit 0)]]];
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «stack_remove_downshift»); Var (Short «v1»)]; Var (Short «v2»)];
                       Var (Short «v3»)]]])))) -/
def stack_remove_stack_store_v : v :=
  Closure (merge_env from_stackProg_env_61 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v4"))
        (Fun (implode (lit "v3"))
          (Con (some («namespace».Short (implode (lit "Seq"))))
            [App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "stack_remove_upshift"))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      Ident («namespace».Short (implode (lit "v2")))],
                  Ident («namespace».Short (implode (lit "v3")))],
              Con (some («namespace».Short (implode (lit "Seq"))))
                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                    [Con (some («namespace».Short (implode (lit "Mem"))))
                        [Con (some («namespace».Short (implode (lit "Store")))) [],
                          Ident («namespace».Short (implode (lit "v4"))),
                          Con (some («namespace».Short (implode (lit "Addr"))))
                            [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))]]],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "stack_remove_downshift"))),
                              Ident («namespace».Short (implode (lit "v1")))],
                          Ident («namespace».Short (implode (lit "v2")))],
                      Ident («namespace».Short (implode (lit "v3")))]]]))))

/- HOL4: from_stackProg_env_62 = write «stack_remove_stack_store» stack_remove_stack_store_v from_stackProg_env_61 -/
def from_stackProg_env_62 : sem_env v :=
  write (implode (lit "stack_remove_stack_store")) stack_remove_stack_store_v from_stackProg_env_61

/- HOL4: stack_remove_stack_load_v =
  Closure (merge_env from_stackProg_env_62 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v3»
       (Fun «v2»
          (Con (SOME (Short «Seq»))
             [App Opapp
                [App Opapp [App Opapp [Var (Short «stack_remove_upshift»); Var (Short «v1»)]; Var (Short «v3»)];
                 Var (Short «v2»)];
              Con (SOME (Short «Inst_1»))
                [Con (SOME (Short «Mem»))
                   [Con (SOME (Short «Load»)) []; Var (Short «v3»);
                    Con (SOME (Short «Addr»)) [Var (Short «v3»); Lit (IntLit 0)]]]]))) -/
def stack_remove_stack_load_v : v :=
  Closure (merge_env from_stackProg_env_62 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v2"))
        (Con (some («namespace».Short (implode (lit "Seq"))))
          [App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "stack_remove_upshift"))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v2")))],
            Con (some («namespace».Short (implode (lit "Inst_1"))))
              [Con (some («namespace».Short (implode (lit "Mem"))))
                  [Con (some («namespace».Short (implode (lit "Load")))) [],
                    Ident («namespace».Short (implode (lit "v3"))),
                    Con (some («namespace».Short (implode (lit "Addr"))))
                      [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))]]]])))

/- HOL4: from_stackProg_env_63 = write «stack_remove_stack_load» stack_remove_stack_load_v from_stackProg_env_62 -/
def from_stackProg_env_63 : sem_env v :=
  write (implode (lit "stack_remove_stack_load")) stack_remove_stack_load_v from_stackProg_env_62

/- HOL4: stack_remove_comp_v =
  Recclosure (merge_env from_stackProg_env_63 (merge_env from_labProg_env_280 init_env))
    [(«stack_remove_comp»,«v81»,
      Fun «v82»
        (Fun «v84»
           (Fun «v83»
              (Fun «v85»
                 (Mat (Var (Short «v85»))
                    [(Pcon (SOME (Short «Skip_1»)) [],Con (SOME (Short «Skip_1»)) []);
                     (Pcon (SOME (Short «Inst_1»)) [Pvar «v1»],Con (SOME (Short «Inst_1»)) [Var (Short «v1»)]);
                     (Pcon (SOME (Short «Get»)) [Pvar «v3»; Pvar «v2»],
                      If (App Equality [Var (Short «v2»); Con (SOME (Short «Currheap»)) []])
                        (Con (SOME (Short «Inst_1»))
                           [Con (SOME (Short «Arith»))
                              [Con (SOME (Short «Binop»))
                                 [Con (SOME (Short «Or»)) []; Var (Short «v3»);
                                  App (Arith Add IntT) [Var (Short «v83»); Lit (IntLit 2)];
                                  Con (SOME (Short «Reg_1»)) [App (Arith Add IntT) [Var (Short «v83»); Lit (IntLit 2)]]]]])
                        (Con (SOME (Short «Inst_1»))
                           [Con (SOME (Short «Mem»))
                              [Con (SOME (Short «Load»)) []; Var (Short «v3»);
                               Con (SOME (Short «Addr»))
                                 [App (Arith Add IntT) [Var (Short «v83»); Lit (IntLit 1)];
                                  App Opapp
                                    [App Opapp [Var (Short «stack_remove_store_offset»); Var (Short «v81»)];
                                     Var (Short «v2»)]]]]));
                     (Pcon (SOME (Short «Set»)) [Pvar «v5»; Pvar «v4»],
                      If (App Equality [Var (Short «v5»); Con (SOME (Short «Currheap»)) []])
                        (Con (SOME (Short «Inst_1»))
                           [Con (SOME (Short «Arith»))
                              [Con (SOME (Short «Binop»))
                                 [Con (SOME (Short «Or»)) []; App (Arith Add IntT) [Var (Short «v83»); Lit (IntLit 2)];
                                  Var (Short «v4»); Con (SOME (Short «Reg_1»)) [Var (Short «v4»)]]]])
                        (Con (SOME (Short «Inst_1»))
                           [Con (SOME (Short «Mem»))
                              [Con (SOME (Short «Store»)) []; Var (Short «v4»);
                               Con (SOME (Short «Addr»))
                                 [App (Arith Add IntT) [Var (Short «v83»); Lit (IntLit 1)];
                                  App Opapp
                                    [App Opapp [Var (Short «stack_remove_store_offset»); Var (Short «v81»)];
                                     Var (Short «v5»)]]]]));
                     (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»],
                      Con (SOME (Short «Inst_1»))
                        [Con (SOME (Short «Arith»))
                           [Con (SOME (Short «Binop»))
                              [Var (Short «v8»); Var (Short «v7»); Var (Short «v6»);
                               Con (SOME (Short «Reg_1»)) [App (Arith Add IntT) [Var (Short «v83»); Lit (IntLit 2)]]]]]);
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
                                                 [App Opapp
                                                    [App Opapp
                                                       [App Opapp
                                                          [App Opapp
                                                             [Var (Short «stack_remove_comp»); Var (Short «v81»)];
                                                           Var (Short «v82»)]; Var (Short «v84»)]; Var (Short «v83»)];
                                                  Var (Short «v14»)];
                                               Con NONE
                                                 [Var (Short «v12»); Con NONE [Var (Short «v10»); Var (Short «v9»)]]]])])])])];
                         Var (Short «v22»);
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
                                             [App Opapp
                                                [App Opapp
                                                   [App Opapp
                                                      [App Opapp [Var (Short «stack_remove_comp»); Var (Short «v81»)];
                                                       Var (Short «v82»)]; Var (Short «v84»)]; Var (Short «v83»)];
                                              Var (Short «v19»)]; Con NONE [Var (Short «v17»); Var (Short «v16»)]]])])])]]);
                     (Pcon (SOME (Short «Seq»)) [Pvar «v25»; Pvar «v24»],
                      Con (SOME (Short «Seq»))
                        [App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «stack_remove_comp»); Var (Short «v81»)]; Var (Short «v82»)];
                                  Var (Short «v84»)]; Var (Short «v83»)]; Var (Short «v25»)];
                         App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «stack_remove_comp»); Var (Short «v81»)]; Var (Short «v82»)];
                                  Var (Short «v84»)]; Var (Short «v83»)]; Var (Short «v24»)]]);
                     (Pcon (SOME (Short «If»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»; Pvar «v26»],
                      Con (SOME (Short «If»))
                        [Var (Short «v30»); Var (Short «v29»); Var (Short «v28»);
                         App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «stack_remove_comp»); Var (Short «v81»)]; Var (Short «v82»)];
                                  Var (Short «v84»)]; Var (Short «v83»)]; Var (Short «v27»)];
                         App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «stack_remove_comp»); Var (Short «v81»)]; Var (Short «v82»)];
                                  Var (Short «v84»)]; Var (Short «v83»)]; Var (Short «v26»)]]);
                     (Pcon (SOME (Short «Loop»)) [Pvar «v31»],
                      Con (SOME (Short «Loop»))
                        [App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «stack_remove_comp»); Var (Short «v81»)]; Var (Short «v82»)];
                                  Var (Short «v84»)]; Var (Short «v83»)]; Var (Short «v31»)]]);
                     (Pcon (SOME (Short «Jumplower»)) [Pvar «v34»; Pvar «v33»; Pvar «v32»],
                      Con (SOME (Short «Jumplower»)) [Var (Short «v34»); Var (Short «v33»); Var (Short «v32»)]);
                     (Pcon (SOME (Short «Alloc»)) [Pvar «v35»],Con (SOME (Short «Alloc»)) [Var (Short «v35»)]);
                     (Pcon (SOME (Short «Storeconsts»)) [Pvar «v38»; Pvar «v37»; Pvar «v36»],
                      App Opapp
                        [Var (Short «stacklang_list_seq»);
                         Con (SOME (Short «::»))
                           [Con (SOME (Short «Inst_1»))
                              [Con (SOME (Short «Mem»))
                                 [Con (SOME (Short «Load»)) []; Var (Short «v37»);
                                  Con (SOME (Short «Addr»))
                                    [App (Arith Add IntT) [Var (Short «v83»); Lit (IntLit 1)];
                                     App Opapp
                                       [App Opapp [Var (Short «stack_remove_store_offset»); Var (Short «v81»)];
                                        Con (SOME (Short «Bitmapbase»)) []]]]];
                            Con (SOME (Short «::»))
                              [Con (SOME (Short «Inst_1»))
                                 [Con (SOME (Short «Arith»))
                                    [Con (SOME (Short «Binop»))
                                       [Con (SOME (Short «Add»)) []; Var (Short «v37»); Var (Short «v37»);
                                        Con (SOME (Short «Reg_1»)) [Lit (IntLit 1)]]]];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Short «Inst_1»))
                                    [Con (SOME (Short «Arith»))
                                       [Con (SOME (Short «Shift_1»))
                                          [Con (SOME (Long «Ast» (Short «Lsl»))) []; Var (Short «v37»);
                                           Var (Short «v37»);
                                           Con (SOME (Short «Imm_1»))
                                             [App Opapp
                                                [Var (Long «from_labProg» (Short «asm_arch_shift»)); Var (Short «v81»)]]]]];
                                  Con (SOME (Short «::»))
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «stack_remove_copy_loop»); Var (Short «v81»)];
                                           Var (Short «v38»)]; Var (Short «v37»)];
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Short «Inst_1»))
                                          [Con (SOME (Short «Arith»))
                                             [Con (SOME (Short «Binop»))
                                                [Con (SOME (Short «Or»)) []; Var (Short «v38»); Lit (IntLit 1);
                                                 Con (SOME (Short «Reg_1»)) [Lit (IntLit 1)]]]];
                                        Con (SOME (Short «::»))
                                          [Con (SOME (Short «Inst_1»))
                                             [Con (SOME (Short «Arith»))
                                                [Con (SOME (Short «Binop»))
                                                   [Con (SOME (Short «Or»)) []; Var (Short «v37»); Lit (IntLit 1);
                                                    Con (SOME (Short «Reg_1»)) [Lit (IntLit 1)]]]];
                                           Con (SOME (Short «[]»)) []]]]]]]]);
                     (Pcon (SOME (Short «Raise»)) [Pvar «v39»],Con (SOME (Short «Raise»)) [Var (Short «v39»)]);
                     (Pcon (SOME (Short «Return_1»)) [Pvar «v40»],Con (SOME (Short «Return_1»)) [Var (Short «v40»)]);
                     (Pcon (SOME (Short «Break»)) [Pvar «v41»],Con (SOME (Short «Break»)) [Var (Short «v41»)]);
                     (Pcon (SOME (Short «Continue»)) [Pvar «v42»],Con (SOME (Short «Continue»)) [Var (Short «v42»)]);
                     (Pcon (SOME (Short «Ffi»)) [Pvar «v48»; Pvar «v47»; Pvar «v46»; Pvar «v45»; Pvar «v44»; Pvar «v43»],
                      Con (SOME (Short «Ffi»))
                        [Var (Short «v48»); Var (Short «v47»); Var (Short «v46»); Var (Short «v45»); Var (Short «v44»);
                         Var (Short «v43»)]); (Pcon (SOME (Short «Tick»)) [],Con (SOME (Short «Tick»)) []);
                     (Pcon (SOME (Short «Locvalue»)) [Pvar «v51»; Pvar «v50»; Pvar «v49»],
                      Con (SOME (Short «Locvalue»)) [Var (Short «v51»); Var (Short «v50»); Var (Short «v49»)]);
                     (Pcon (SOME (Short «Install»))
                        [Pvar «v57»; Pvar «v56»; Pvar «v55»; Pvar «v54»; Pvar «v53»; Pvar «v52»],
                      Con (SOME (Short «Install»))
                        [Var (Short «v57»); Var (Short «v56»); Var (Short «v55»); Var (Short «v54»); Var (Short «v53»);
                         Var (Short «v52»)]);
                     (Pcon (SOME (Short «Shmemop»)) [Pvar «v60»; Pvar «v59»; Pvar «v58»],
                      Con (SOME (Short «Shmemop»)) [Var (Short «v60»); Var (Short «v59»); Var (Short «v58»)]);
                     (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v62»; Pvar «v61»],
                      Con (SOME (Short «Inst_1»))
                        [Con (SOME (Short «Mem»))
                           [Con (SOME (Short «Store»)) []; Var (Short «v61»);
                            Con (SOME (Short «Addr»)) [Var (Short «v62»); Lit (IntLit 0)]]]);
                     (Pcon (SOME (Short «Rawcall»)) [Pvar «v63»],Con (SOME (Short «Rawcall»)) [Var (Short «v63»)]);
                     (Pcon (SOME (Short «Stackalloc»)) [Pvar «v64»],
                      App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «stack_remove_stack_alloc»); Var (Short «v81»)]; Var (Short «v82»)];
                            Var (Short «v83»)]; Var (Short «v64»)]);
                     (Pcon (SOME (Short «Stackfree»)) [Pvar «v65»],
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «stack_remove_stack_free»); Var (Short «v81»)]; Var (Short «v83»)];
                         Var (Short «v65»)]);
                     (Pcon (SOME (Short «Stackstore»)) [Pvar «v68»; Pvar «v67»],
                      Let (SOME «v66»)
                        (App Opapp
                           [App Opapp [Var (Short «stack_remove_word_offset»); Var (Short «v81»)]; Var (Short «v67»)])
                        (If
                           (App Opapp
                              [App Opapp [Var (Long «from_labProg» (Short «asm_int_offset_ok»)); Var (Short «v84»)];
                               Var (Short «v66»)])
                           (Con (SOME (Short «Inst_1»))
                              [Con (SOME (Short «Mem»))
                                 [Con (SOME (Short «Store»)) []; Var (Short «v68»);
                                  Con (SOME (Short «Addr»)) [Var (Short «v83»); Var (Short «v66»)]]])
                           (App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «stack_remove_stack_store»); Var (Short «v81»)];
                                     Var (Short «v83»)]; Var (Short «v68»)]; Var (Short «v67»)])));
                     (Pcon (SOME (Short «Stackstoreany»)) [Pvar «v70»; Pvar «v69»],
                      Con (SOME (Short «Seq»))
                        [Con (SOME (Short «Inst_1»))
                           [Con (SOME (Short «Arith»))
                              [Con (SOME (Short «Binop»))
                                 [Con (SOME (Short «Add»)) []; Var (Short «v83»); Var (Short «v83»);
                                  Con (SOME (Short «Reg_1»)) [Var (Short «v69»)]]]];
                         Con (SOME (Short «Seq»))
                           [Con (SOME (Short «Inst_1»))
                              [Con (SOME (Short «Mem»))
                                 [Con (SOME (Short «Store»)) []; Var (Short «v70»);
                                  Con (SOME (Short «Addr»)) [Var (Short «v83»); Lit (IntLit 0)]]];
                            Con (SOME (Short «Inst_1»))
                              [Con (SOME (Short «Arith»))
                                 [Con (SOME (Short «Binop»))
                                    [Con (SOME (Short «Sub»)) []; Var (Short «v83»); Var (Short «v83»);
                                     Con (SOME (Short «Reg_1»)) [Var (Short «v69»)]]]]]]);
                     (Pcon (SOME (Short «Stackload»)) [Pvar «v73»; Pvar «v72»],
                      Let (SOME «v71»)
                        (App Opapp
                           [App Opapp [Var (Short «stack_remove_word_offset»); Var (Short «v81»)]; Var (Short «v72»)])
                        (If
                           (App Opapp
                              [App Opapp [Var (Long «from_labProg» (Short «asm_int_offset_ok»)); Var (Short «v84»)];
                               Var (Short «v71»)])
                           (Con (SOME (Short «Inst_1»))
                              [Con (SOME (Short «Mem»))
                                 [Con (SOME (Short «Load»)) []; Var (Short «v73»);
                                  Con (SOME (Short «Addr»)) [Var (Short «v83»); Var (Short «v71»)]]])
                           (Con (SOME (Short «Seq»))
                              [Con (SOME (Short «Inst_1»))
                                 [Con (SOME (Short «Arith»))
                                    [Con (SOME (Short «Binop»))
                                       [Con (SOME (Short «Or»)) []; Var (Short «v73»); Var (Short «v83»);
                                        Con (SOME (Short «Reg_1»)) [Var (Short «v83»)]]]];
                               App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «stack_remove_stack_load»); Var (Short «v81»)];
                                     Var (Short «v73»)]; Var (Short «v72»)]])));
                     (Pcon (SOME (Short «Stackloadany»)) [Pvar «v75»; Pvar «v74»],
                      Con (SOME (Short «Seq»))
                        [Con (SOME (Short «Seq»))
                           [Con (SOME (Short «Inst_1»))
                              [Con (SOME (Short «Arith»))
                                 [Con (SOME (Short «Binop»))
                                    [Con (SOME (Short «Or»)) []; Var (Short «v75»); Var (Short «v74»);
                                     Con (SOME (Short «Reg_1»)) [Var (Short «v74»)]]]];
                            Con (SOME (Short «Inst_1»))
                              [Con (SOME (Short «Arith»))
                                 [Con (SOME (Short «Binop»))
                                    [Con (SOME (Short «Add»)) []; Var (Short «v75»); Var (Short «v75»);
                                     Con (SOME (Short «Reg_1»)) [Var (Short «v83»)]]]]];
                         Con (SOME (Short «Inst_1»))
                           [Con (SOME (Short «Mem»))
                              [Con (SOME (Short «Load»)) []; Var (Short «v75»);
                               Con (SOME (Short «Addr»)) [Var (Short «v75»); Lit (IntLit 0)]]]]);
                     (Pcon (SOME (Short «Stackgetsize»)) [Pvar «v76»],
                      Con (SOME (Short «Seq»))
                        [Con (SOME (Short «Seq»))
                           [Con (SOME (Short «Inst_1»))
                              [Con (SOME (Short «Arith»))
                                 [Con (SOME (Short «Binop»))
                                    [Con (SOME (Short «Or»)) []; Var (Short «v76»); Var (Short «v83»);
                                     Con (SOME (Short «Reg_1»)) [Var (Short «v83»)]]]];
                            Con (SOME (Short «Inst_1»))
                              [Con (SOME (Short «Arith»))
                                 [Con (SOME (Short «Binop»))
                                    [Con (SOME (Short «Sub»)) []; Var (Short «v76»); Var (Short «v76»);
                                     Con (SOME (Short «Reg_1»))
                                       [App (Arith Add IntT) [Var (Short «v83»); Lit (IntLit 1)]]]]]];
                         Con (SOME (Short «Inst_1»))
                           [Con (SOME (Short «Arith»))
                              [Con (SOME (Short «Shift_1»))
                                 [Con (SOME (Long «Ast» (Short «Lsr»))) []; Var (Short «v76»); Var (Short «v76»);
                                  Con (SOME (Short «Imm_1»))
                                    [App Opapp [Var (Long «from_labProg» (Short «asm_arch_shift»)); Var (Short «v81»)]]]]]]);
                     (Pcon (SOME (Short «Stacksetsize»)) [Pvar «v77»],
                      Con (SOME (Short «Seq»))
                        [Con (SOME (Short «Inst_1»))
                           [Con (SOME (Short «Arith»))
                              [Con (SOME (Short «Shift_1»))
                                 [Con (SOME (Long «Ast» (Short «Lsl»))) []; Var (Short «v77»); Var (Short «v77»);
                                  Con (SOME (Short «Imm_1»))
                                    [App Opapp [Var (Long «from_labProg» (Short «asm_arch_shift»)); Var (Short «v81»)]]]]];
                         Con (SOME (Short «Seq»))
                           [Con (SOME (Short «Inst_1»))
                              [Con (SOME (Short «Arith»))
                                 [Con (SOME (Short «Binop»))
                                    [Con (SOME (Short «Or»)) []; Var (Short «v83»);
                                     App (Arith Add IntT) [Var (Short «v83»); Lit (IntLit 1)];
                                     Con (SOME (Short «Reg_1»))
                                       [App (Arith Add IntT) [Var (Short «v83»); Lit (IntLit 1)]]]]];
                            Con (SOME (Short «Inst_1»))
                              [Con (SOME (Short «Arith»))
                                 [Con (SOME (Short «Binop»))
                                    [Con (SOME (Short «Add»)) []; Var (Short «v83»); Var (Short «v83»);
                                     Con (SOME (Short «Reg_1»)) [Var (Short «v77»)]]]]]]);
                     (Pcon (SOME (Short «Bitmapload»)) [Pvar «v79»; Pvar «v78»],
                      App Opapp
                        [Var (Short «stacklang_list_seq»);
                         Con (SOME (Short «::»))
                           [Con (SOME (Short «Inst_1»))
                              [Con (SOME (Short «Mem»))
                                 [Con (SOME (Short «Load»)) []; Var (Short «v79»);
                                  Con (SOME (Short «Addr»))
                                    [App (Arith Add IntT) [Var (Short «v83»); Lit (IntLit 1)];
                                     App Opapp
                                       [App Opapp [Var (Short «stack_remove_store_offset»); Var (Short «v81»)];
                                        Con (SOME (Short «Bitmapbase»)) []]]]];
                            Con (SOME (Short «::»))
                              [Con (SOME (Short «Inst_1»))
                                 [Con (SOME (Short «Arith»))
                                    [Con (SOME (Short «Binop»))
                                       [Con (SOME (Short «Add»)) []; Var (Short «v79»); Var (Short «v79»);
                                        Con (SOME (Short «Reg_1»)) [Var (Short «v78»)]]]];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Short «Inst_1»))
                                    [Con (SOME (Short «Arith»))
                                       [Con (SOME (Short «Shift_1»))
                                          [Con (SOME (Long «Ast» (Short «Lsl»))) []; Var (Short «v79»);
                                           Var (Short «v79»);
                                           Con (SOME (Short «Imm_1»))
                                             [App Opapp
                                                [Var (Long «from_labProg» (Short «asm_arch_shift»)); Var (Short «v81»)]]]]];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Short «Inst_1»))
                                       [Con (SOME (Short «Mem»))
                                          [Con (SOME (Short «Load»)) []; Var (Short «v79»);
                                           Con (SOME (Short «Addr»)) [Var (Short «v79»); Lit (IntLit 0)]]];
                                     Con (SOME (Short «[]»)) []]]]]]);
                     (Pcon (SOME (Short «Halt»)) [Pvar «v80»],Con (SOME (Short «Halt»)) [Var (Short «v80»)])])))))]
    «stack_remove_comp» -/
def stack_remove_comp_v : v :=
  Recclosure (merge_env from_stackProg_env_63 (merge_env from_labProg_env_280 init_env))
    [(implode (lit "stack_remove_comp"), implode (lit "v81"),
        Fun (implode (lit "v82"))
          (Fun (implode (lit "v84"))
            (Fun (implode (lit "v83"))
              (Fun (implode (lit "v85"))
                (Mat (Ident («namespace».Short (implode (lit "v85"))))
                  [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
                      Con (some («namespace».Short (implode (lit "Skip_1")))) []),
                    (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v1"))],
                      Con (some («namespace».Short (implode (lit "Inst_1"))))
                        [Ident («namespace».Short (implode (lit "v1")))]),
                    (Pcon (some («namespace».Short (implode (lit "Get"))))
                        [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                      ast.If
                        (App Equality
                          [Ident («namespace».Short (implode (lit "v2"))),
                            Con (some («namespace».Short (implode (lit "Currheap")))) []])
                        (Con (some («namespace».Short (implode (lit "Inst_1"))))
                          [Con (some («namespace».Short (implode (lit "Arith"))))
                              [Con (some («namespace».Short (implode (lit "Binop"))))
                                  [Con (some («namespace».Short (implode (lit "Or")))) [],
                                    Ident («namespace».Short (implode (lit "v3"))),
                                    App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v83"))), Lit (IntLit (int_of_num 2))],
                                    Con (some («namespace».Short (implode (lit "Reg_1"))))
                                      [App (Arith ast.Add IntT)
                                          [Ident («namespace».Short (implode (lit "v83"))),
                                            Lit (IntLit (int_of_num 2))]]]]])
                        (Con (some («namespace».Short (implode (lit "Inst_1"))))
                          [Con (some («namespace».Short (implode (lit "Mem"))))
                              [Con (some («namespace».Short (implode (lit "Load")))) [],
                                Ident («namespace».Short (implode (lit "v3"))),
                                Con (some («namespace».Short (implode (lit "Addr"))))
                                  [App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v83"))), Lit (IntLit (int_of_num 1))],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "stack_remove_store_offset"))),
                                            Ident («namespace».Short (implode (lit "v81")))],
                                        Ident («namespace».Short (implode (lit "v2")))]]]])),
                    (Pcon (some («namespace».Short (implode (lit "Set"))))
                        [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                      ast.If
                        (App Equality
                          [Ident («namespace».Short (implode (lit "v5"))),
                            Con (some («namespace».Short (implode (lit "Currheap")))) []])
                        (Con (some («namespace».Short (implode (lit "Inst_1"))))
                          [Con (some («namespace».Short (implode (lit "Arith"))))
                              [Con (some («namespace».Short (implode (lit "Binop"))))
                                  [Con (some («namespace».Short (implode (lit "Or")))) [],
                                    App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v83"))), Lit (IntLit (int_of_num 2))],
                                    Ident («namespace».Short (implode (lit "v4"))),
                                    Con (some («namespace».Short (implode (lit "Reg_1"))))
                                      [Ident («namespace».Short (implode (lit "v4")))]]]])
                        (Con (some («namespace».Short (implode (lit "Inst_1"))))
                          [Con (some («namespace».Short (implode (lit "Mem"))))
                              [Con (some («namespace».Short (implode (lit "Store")))) [],
                                Ident («namespace».Short (implode (lit "v4"))),
                                Con (some («namespace».Short (implode (lit "Addr"))))
                                  [App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v83"))), Lit (IntLit (int_of_num 1))],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "stack_remove_store_offset"))),
                                            Ident («namespace».Short (implode (lit "v81")))],
                                        Ident («namespace».Short (implode (lit "v5")))]]]])),
                    (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                        [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                      Con (some («namespace».Short (implode (lit "Inst_1"))))
                        [Con (some («namespace».Short (implode (lit "Arith"))))
                            [Con (some («namespace».Short (implode (lit "Binop"))))
                                [Ident («namespace».Short (implode (lit "v8"))),
                                  Ident («namespace».Short (implode (lit "v7"))),
                                  Ident («namespace».Short (implode (lit "v6"))),
                                  Con (some («namespace».Short (implode (lit "Reg_1"))))
                                    [App (Arith ast.Add IntT)
                                        [Ident («namespace».Short (implode (lit "v83"))),
                                          Lit (IntLit (int_of_num 2))]]]]]),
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
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "stack_remove_comp"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v81")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v82")))],
                                                                      Ident («namespace».Short (implode (lit "v84")))],
                                                                  Ident («namespace».Short (implode (lit "v83")))],
                                                              Ident («namespace».Short (implode (lit "v14")))],
                                                          Con none
                                                            [Ident («namespace».Short (implode (lit "v12"))),
                                                              Con none
                                                                [Ident («namespace».Short (implode (lit "v10"))),
                                                                  Ident
                                                                    («namespace».Short
                                                                      (implode (lit "v9")))]]]])])])])],
                          Ident («namespace».Short (implode (lit "v22"))),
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
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "stack_remove_comp"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v81")))],
                                                                    Ident («namespace».Short (implode (lit "v82")))],
                                                                Ident («namespace».Short (implode (lit "v84")))],
                                                            Ident («namespace».Short (implode (lit "v83")))],
                                                        Ident («namespace».Short (implode (lit "v19")))],
                                                    Con none
                                                      [Ident («namespace».Short (implode (lit "v17"))),
                                                        Ident («namespace».Short (implode (lit "v16")))]]])])])]]),
                    (Pcon (some («namespace».Short (implode (lit "Seq"))))
                        [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                      Con (some («namespace».Short (implode (lit "Seq"))))
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "stack_remove_comp"))),
                                              Ident («namespace».Short (implode (lit "v81")))],
                                          Ident («namespace».Short (implode (lit "v82")))],
                                      Ident («namespace».Short (implode (lit "v84")))],
                                  Ident («namespace».Short (implode (lit "v83")))],
                              Ident («namespace».Short (implode (lit "v25")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "stack_remove_comp"))),
                                              Ident («namespace».Short (implode (lit "v81")))],
                                          Ident («namespace».Short (implode (lit "v82")))],
                                      Ident («namespace».Short (implode (lit "v84")))],
                                  Ident («namespace».Short (implode (lit "v83")))],
                              Ident («namespace».Short (implode (lit "v24")))]]),
                    (Pcon (some («namespace».Short (implode (lit "If"))))
                        [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28")),
                          Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                      Con (some («namespace».Short (implode (lit "If"))))
                        [Ident («namespace».Short (implode (lit "v30"))),
                          Ident («namespace».Short (implode (lit "v29"))),
                          Ident («namespace».Short (implode (lit "v28"))),
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "stack_remove_comp"))),
                                              Ident («namespace».Short (implode (lit "v81")))],
                                          Ident («namespace».Short (implode (lit "v82")))],
                                      Ident («namespace».Short (implode (lit "v84")))],
                                  Ident («namespace».Short (implode (lit "v83")))],
                              Ident («namespace».Short (implode (lit "v27")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "stack_remove_comp"))),
                                              Ident («namespace».Short (implode (lit "v81")))],
                                          Ident («namespace».Short (implode (lit "v82")))],
                                      Ident («namespace».Short (implode (lit "v84")))],
                                  Ident («namespace».Short (implode (lit "v83")))],
                              Ident («namespace».Short (implode (lit "v26")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Loop")))) [Pvar (implode (lit "v31"))],
                      Con (some («namespace».Short (implode (lit "Loop"))))
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "stack_remove_comp"))),
                                              Ident («namespace».Short (implode (lit "v81")))],
                                          Ident («namespace».Short (implode (lit "v82")))],
                                      Ident («namespace».Short (implode (lit "v84")))],
                                  Ident («namespace».Short (implode (lit "v83")))],
                              Ident («namespace».Short (implode (lit "v31")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Jumplower"))))
                        [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                      Con (some («namespace».Short (implode (lit "Jumplower"))))
                        [Ident («namespace».Short (implode (lit "v34"))),
                          Ident («namespace».Short (implode (lit "v33"))),
                          Ident («namespace».Short (implode (lit "v32")))]),
                    (Pcon (some («namespace».Short (implode (lit "Alloc")))) [Pvar (implode (lit "v35"))],
                      Con (some («namespace».Short (implode (lit "Alloc"))))
                        [Ident («namespace».Short (implode (lit "v35")))]),
                    (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                        [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Mem"))))
                                    [Con (some («namespace».Short (implode (lit "Load")))) [],
                                      Ident («namespace».Short (implode (lit "v37"))),
                                      Con (some («namespace».Short (implode (lit "Addr"))))
                                        [App (Arith ast.Add IntT)
                                            [Ident («namespace».Short (implode (lit "v83"))),
                                              Lit (IntLit (int_of_num 1))],
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "stack_remove_store_offset"))),
                                                  Ident («namespace».Short (implode (lit "v81")))],
                                              Con (some («namespace».Short (implode (lit "Bitmapbase")))) []]]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                    [Con (some («namespace».Short (implode (lit "Arith"))))
                                        [Con (some («namespace».Short (implode (lit "Binop"))))
                                            [Con (some («namespace».Short (implode (lit "Add")))) [],
                                              Ident («namespace».Short (implode (lit "v37"))),
                                              Ident («namespace».Short (implode (lit "v37"))),
                                              Con (some («namespace».Short (implode (lit "Reg_1"))))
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
                                                  Ident («namespace».Short (implode (lit "v37"))),
                                                  Ident («namespace».Short (implode (lit "v37"))),
                                                  Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short (implode (lit "asm_arch_shift")))),
                                                          Ident («namespace».Short (implode (lit "v81")))]]]]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "stack_remove_copy_loop"))),
                                                      Ident («namespace».Short (implode (lit "v81")))],
                                                  Ident («namespace».Short (implode (lit "v38")))],
                                              Ident («namespace».Short (implode (lit "v37")))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                                    [Con (some («namespace».Short (implode (lit "Binop"))))
                                                        [Con (some («namespace».Short (implode (lit "Or")))) [],
                                                          Ident («namespace».Short (implode (lit "v38"))),
                                                          Lit (IntLit (int_of_num 1)),
                                                          Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                            [Lit (IntLit (int_of_num 1))]]]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                    [Con (some («namespace».Short (implode (lit "Arith"))))
                                                        [Con (some («namespace».Short (implode (lit "Binop"))))
                                                            [Con (some («namespace».Short (implode (lit "Or")))) [],
                                                              Ident («namespace».Short (implode (lit "v37"))),
                                                              Lit (IntLit (int_of_num 1)),
                                                              Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                                [Lit (IntLit (int_of_num 1))]]]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v39"))],
                      Con (some («namespace».Short (implode (lit "Raise"))))
                        [Ident («namespace».Short (implode (lit "v39")))]),
                    (Pcon (some («namespace».Short (implode (lit "Return_1")))) [Pvar (implode (lit "v40"))],
                      Con (some («namespace».Short (implode (lit "Return_1"))))
                        [Ident («namespace».Short (implode (lit "v40")))]),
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
                          Ident («namespace».Short (implode (lit "v47"))),
                          Ident («namespace».Short (implode (lit "v46"))),
                          Ident («namespace».Short (implode (lit "v45"))),
                          Ident («namespace».Short (implode (lit "v44"))),
                          Ident («namespace».Short (implode (lit "v43")))]),
                    (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
                      Con (some («namespace».Short (implode (lit "Tick")))) []),
                    (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                        [Pvar (implode (lit "v51")), Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                      Con (some («namespace».Short (implode (lit "Locvalue"))))
                        [Ident («namespace».Short (implode (lit "v51"))),
                          Ident («namespace».Short (implode (lit "v50"))),
                          Ident («namespace».Short (implode (lit "v49")))]),
                    (Pcon (some («namespace».Short (implode (lit "Install"))))
                        [Pvar (implode (lit "v57")), Pvar (implode (lit "v56")), Pvar (implode (lit "v55")),
                          Pvar (implode (lit "v54")), Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
                      Con (some («namespace».Short (implode (lit "Install"))))
                        [Ident («namespace».Short (implode (lit "v57"))),
                          Ident («namespace».Short (implode (lit "v56"))),
                          Ident («namespace».Short (implode (lit "v55"))),
                          Ident («namespace».Short (implode (lit "v54"))),
                          Ident («namespace».Short (implode (lit "v53"))),
                          Ident («namespace».Short (implode (lit "v52")))]),
                    (Pcon (some («namespace».Short (implode (lit "Shmemop"))))
                        [Pvar (implode (lit "v60")), Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                      Con (some («namespace».Short (implode (lit "Shmemop"))))
                        [Ident («namespace».Short (implode (lit "v60"))),
                          Ident («namespace».Short (implode (lit "v59"))),
                          Ident («namespace».Short (implode (lit "v58")))]),
                    (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                        [Pvar (implode (lit "v62")), Pvar (implode (lit "v61"))],
                      Con (some («namespace».Short (implode (lit "Inst_1"))))
                        [Con (some («namespace».Short (implode (lit "Mem"))))
                            [Con (some («namespace».Short (implode (lit "Store")))) [],
                              Ident («namespace».Short (implode (lit "v61"))),
                              Con (some («namespace».Short (implode (lit "Addr"))))
                                [Ident («namespace».Short (implode (lit "v62"))), Lit (IntLit (int_of_num 0))]]]),
                    (Pcon (some («namespace».Short (implode (lit "Rawcall")))) [Pvar (implode (lit "v63"))],
                      Con (some («namespace».Short (implode (lit "Rawcall"))))
                        [Ident («namespace».Short (implode (lit "v63")))]),
                    (Pcon (some («namespace».Short (implode (lit "Stackalloc")))) [Pvar (implode (lit "v64"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "stack_remove_stack_alloc"))),
                                      Ident («namespace».Short (implode (lit "v81")))],
                                  Ident («namespace».Short (implode (lit "v82")))],
                              Ident («namespace».Short (implode (lit "v83")))],
                          Ident («namespace».Short (implode (lit "v64")))]),
                    (Pcon (some («namespace».Short (implode (lit "Stackfree")))) [Pvar (implode (lit "v65"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "stack_remove_stack_free"))),
                                  Ident («namespace».Short (implode (lit "v81")))],
                              Ident («namespace».Short (implode (lit "v83")))],
                          Ident («namespace».Short (implode (lit "v65")))]),
                    (Pcon (some («namespace».Short (implode (lit "Stackstore"))))
                        [Pvar (implode (lit "v68")), Pvar (implode (lit "v67"))],
                      Let (some (implode (lit "v66")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "stack_remove_word_offset"))),
                                Ident («namespace».Short (implode (lit "v81")))],
                            Ident («namespace».Short (implode (lit "v67")))])
                        (ast.If
                          (App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "from_labProg"))
                                      («namespace».Short (implode (lit "asm_int_offset_ok")))),
                                  Ident («namespace».Short (implode (lit "v84")))],
                              Ident («namespace».Short (implode (lit "v66")))])
                          (Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Mem"))))
                                [Con (some («namespace».Short (implode (lit "Store")))) [],
                                  Ident («namespace».Short (implode (lit "v68"))),
                                  Con (some («namespace».Short (implode (lit "Addr"))))
                                    [Ident («namespace».Short (implode (lit "v83"))),
                                      Ident («namespace».Short (implode (lit "v66")))]]])
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "stack_remove_stack_store"))),
                                          Ident («namespace».Short (implode (lit "v81")))],
                                      Ident («namespace».Short (implode (lit "v83")))],
                                  Ident («namespace».Short (implode (lit "v68")))],
                              Ident («namespace».Short (implode (lit "v67")))]))),
                    (Pcon (some («namespace».Short (implode (lit "Stackstoreany"))))
                        [Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
                      Con (some («namespace».Short (implode (lit "Seq"))))
                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                [Con (some («namespace».Short (implode (lit "Binop"))))
                                    [Con (some («namespace».Short (implode (lit "Add")))) [],
                                      Ident («namespace».Short (implode (lit "v83"))),
                                      Ident («namespace».Short (implode (lit "v83"))),
                                      Con (some («namespace».Short (implode (lit "Reg_1"))))
                                        [Ident («namespace».Short (implode (lit "v69")))]]]],
                          Con (some («namespace».Short (implode (lit "Seq"))))
                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Mem"))))
                                    [Con (some («namespace».Short (implode (lit "Store")))) [],
                                      Ident («namespace».Short (implode (lit "v70"))),
                                      Con (some («namespace».Short (implode (lit "Addr"))))
                                        [Ident («namespace».Short (implode (lit "v83"))),
                                          Lit (IntLit (int_of_num 0))]]],
                              Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Binop"))))
                                        [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                          Ident («namespace».Short (implode (lit "v83"))),
                                          Ident («namespace».Short (implode (lit "v83"))),
                                          Con (some («namespace».Short (implode (lit "Reg_1"))))
                                            [Ident («namespace».Short (implode (lit "v69")))]]]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Stackload"))))
                        [Pvar (implode (lit "v73")), Pvar (implode (lit "v72"))],
                      Let (some (implode (lit "v71")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "stack_remove_word_offset"))),
                                Ident («namespace».Short (implode (lit "v81")))],
                            Ident («namespace».Short (implode (lit "v72")))])
                        (ast.If
                          (App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "from_labProg"))
                                      («namespace».Short (implode (lit "asm_int_offset_ok")))),
                                  Ident («namespace».Short (implode (lit "v84")))],
                              Ident («namespace».Short (implode (lit "v71")))])
                          (Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Mem"))))
                                [Con (some («namespace».Short (implode (lit "Load")))) [],
                                  Ident («namespace».Short (implode (lit "v73"))),
                                  Con (some («namespace».Short (implode (lit "Addr"))))
                                    [Ident («namespace».Short (implode (lit "v83"))),
                                      Ident («namespace».Short (implode (lit "v71")))]]])
                          (Con (some («namespace».Short (implode (lit "Seq"))))
                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Binop"))))
                                        [Con (some («namespace».Short (implode (lit "Or")))) [],
                                          Ident («namespace».Short (implode (lit "v73"))),
                                          Ident («namespace».Short (implode (lit "v83"))),
                                          Con (some («namespace».Short (implode (lit "Reg_1"))))
                                            [Ident («namespace».Short (implode (lit "v83")))]]]],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "stack_remove_stack_load"))),
                                          Ident («namespace».Short (implode (lit "v81")))],
                                      Ident («namespace».Short (implode (lit "v73")))],
                                  Ident («namespace».Short (implode (lit "v72")))]]))),
                    (Pcon (some («namespace».Short (implode (lit "Stackloadany"))))
                        [Pvar (implode (lit "v75")), Pvar (implode (lit "v74"))],
                      Con (some («namespace».Short (implode (lit "Seq"))))
                        [Con (some («namespace».Short (implode (lit "Seq"))))
                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Binop"))))
                                        [Con (some («namespace».Short (implode (lit "Or")))) [],
                                          Ident («namespace».Short (implode (lit "v75"))),
                                          Ident («namespace».Short (implode (lit "v74"))),
                                          Con (some («namespace».Short (implode (lit "Reg_1"))))
                                            [Ident («namespace».Short (implode (lit "v74")))]]]],
                              Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Binop"))))
                                        [Con (some («namespace».Short (implode (lit "Add")))) [],
                                          Ident («namespace».Short (implode (lit "v75"))),
                                          Ident («namespace».Short (implode (lit "v75"))),
                                          Con (some («namespace».Short (implode (lit "Reg_1"))))
                                            [Ident («namespace».Short (implode (lit "v83")))]]]]],
                          Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Mem"))))
                                [Con (some («namespace».Short (implode (lit "Load")))) [],
                                  Ident («namespace».Short (implode (lit "v75"))),
                                  Con (some («namespace».Short (implode (lit "Addr"))))
                                    [Ident («namespace».Short (implode (lit "v75"))), Lit (IntLit (int_of_num 0))]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Stackgetsize")))) [Pvar (implode (lit "v76"))],
                      Con (some («namespace».Short (implode (lit "Seq"))))
                        [Con (some («namespace».Short (implode (lit "Seq"))))
                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Binop"))))
                                        [Con (some («namespace».Short (implode (lit "Or")))) [],
                                          Ident («namespace».Short (implode (lit "v76"))),
                                          Ident («namespace».Short (implode (lit "v83"))),
                                          Con (some («namespace».Short (implode (lit "Reg_1"))))
                                            [Ident («namespace».Short (implode (lit "v83")))]]]],
                              Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Binop"))))
                                        [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                          Ident («namespace».Short (implode (lit "v76"))),
                                          Ident («namespace».Short (implode (lit "v76"))),
                                          Con (some («namespace».Short (implode (lit "Reg_1"))))
                                            [App (Arith ast.Add IntT)
                                                [Ident («namespace».Short (implode (lit "v83"))),
                                                  Lit (IntLit (int_of_num 1))]]]]]],
                          Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Lsr")))))
                                        [],
                                      Ident («namespace».Short (implode (lit "v76"))),
                                      Ident («namespace».Short (implode (lit "v76"))),
                                      Con (some («namespace».Short (implode (lit "Imm_1"))))
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "asm_arch_shift")))),
                                              Ident («namespace».Short (implode (lit "v81")))]]]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Stacksetsize")))) [Pvar (implode (lit "v77"))],
                      Con (some («namespace».Short (implode (lit "Seq"))))
                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Lsl")))))
                                        [],
                                      Ident («namespace».Short (implode (lit "v77"))),
                                      Ident («namespace».Short (implode (lit "v77"))),
                                      Con (some («namespace».Short (implode (lit "Imm_1"))))
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "asm_arch_shift")))),
                                              Ident («namespace».Short (implode (lit "v81")))]]]]],
                          Con (some («namespace».Short (implode (lit "Seq"))))
                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Binop"))))
                                        [Con (some («namespace».Short (implode (lit "Or")))) [],
                                          Ident («namespace».Short (implode (lit "v83"))),
                                          App (Arith ast.Add IntT)
                                            [Ident («namespace».Short (implode (lit "v83"))),
                                              Lit (IntLit (int_of_num 1))],
                                          Con (some («namespace».Short (implode (lit "Reg_1"))))
                                            [App (Arith ast.Add IntT)
                                                [Ident («namespace».Short (implode (lit "v83"))),
                                                  Lit (IntLit (int_of_num 1))]]]]],
                              Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Binop"))))
                                        [Con (some («namespace».Short (implode (lit "Add")))) [],
                                          Ident («namespace».Short (implode (lit "v83"))),
                                          Ident («namespace».Short (implode (lit "v83"))),
                                          Con (some («namespace».Short (implode (lit "Reg_1"))))
                                            [Ident («namespace».Short (implode (lit "v77")))]]]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Bitmapload"))))
                        [Pvar (implode (lit "v79")), Pvar (implode (lit "v78"))],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Mem"))))
                                    [Con (some («namespace».Short (implode (lit "Load")))) [],
                                      Ident («namespace».Short (implode (lit "v79"))),
                                      Con (some («namespace».Short (implode (lit "Addr"))))
                                        [App (Arith ast.Add IntT)
                                            [Ident («namespace».Short (implode (lit "v83"))),
                                              Lit (IntLit (int_of_num 1))],
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "stack_remove_store_offset"))),
                                                  Ident («namespace».Short (implode (lit "v81")))],
                                              Con (some («namespace».Short (implode (lit "Bitmapbase")))) []]]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                    [Con (some («namespace».Short (implode (lit "Arith"))))
                                        [Con (some («namespace».Short (implode (lit "Binop"))))
                                            [Con (some («namespace».Short (implode (lit "Add")))) [],
                                              Ident («namespace».Short (implode (lit "v79"))),
                                              Ident («namespace».Short (implode (lit "v79"))),
                                              Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                [Ident («namespace».Short (implode (lit "v78")))]]]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                        [Con (some («namespace».Short (implode (lit "Arith"))))
                                            [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Lsl")))))
                                                    [],
                                                  Ident («namespace».Short (implode (lit "v79"))),
                                                  Ident («namespace».Short (implode (lit "v79"))),
                                                  Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short (implode (lit "asm_arch_shift")))),
                                                          Ident («namespace».Short (implode (lit "v81")))]]]]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                            [Con (some («namespace».Short (implode (lit "Mem"))))
                                                [Con (some («namespace».Short (implode (lit "Load")))) [],
                                                  Ident («namespace».Short (implode (lit "v79"))),
                                                  Con (some («namespace».Short (implode (lit "Addr"))))
                                                    [Ident («namespace».Short (implode (lit "v79"))),
                                                      Lit (IntLit (int_of_num 0))]]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Halt")))) [Pvar (implode (lit "v80"))],
                      Con (some («namespace».Short (implode (lit "Halt"))))
                        [Ident («namespace».Short (implode (lit "v80")))])])))))]
    (implode (lit "stack_remove_comp"))

/- HOL4: from_stackProg_env_64 = write «stack_remove_comp» stack_remove_comp_v from_stackProg_env_63 -/
def from_stackProg_env_64 : sem_env v :=
  write (implode (lit "stack_remove_comp")) stack_remove_comp_v from_stackProg_env_63

/- HOL4: stack_remove_prog_comp_v =
  Closure (merge_env from_stackProg_env_64 (merge_env from_labProg_env_280 init_env)) «v5»
    (Fun «v6»
       (Fun «v8»
          (Fun «v7»
             (Fun «v9»
                (Mat (Var (Short «v9»))
                   [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                     Mat (Var (Short «v3»))
                       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                         Con NONE
                           [Var (Short «v4»);
                            Con NONE
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «stack_remove_comp»); Var (Short «v5»)];
                                           Var (Short «v6»)]; Var (Short «v8»)]; Var (Short «v7»)]; Var (Short «v2»)];
                               Var (Short «v1»)]])])]))))) -/
def stack_remove_prog_comp_v : v :=
  Closure (merge_env from_stackProg_env_64 (merge_env from_labProg_env_280 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v6"))
      (Fun (implode (lit "v8"))
        (Fun (implode (lit "v7"))
          (Fun (implode (lit "v9"))
            (Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Mat (Ident («namespace».Short (implode (lit "v3"))))
                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        Con none
                          [Ident («namespace».Short (implode (lit "v4"))),
                            Con none
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "stack_remove_comp"))),
                                                    Ident («namespace».Short (implode (lit "v5")))],
                                                Ident («namespace».Short (implode (lit "v6")))],
                                            Ident («namespace».Short (implode (lit "v8")))],
                                        Ident («namespace».Short (implode (lit "v7")))],
                                    Ident («namespace».Short (implode (lit "v2")))],
                                Ident («namespace».Short (implode (lit "v1")))]])])])))))

/- HOL4: from_stackProg_env_65 = write «stack_remove_prog_comp» stack_remove_prog_comp_v from_stackProg_env_64 -/
def from_stackProg_env_65 : sem_env v :=
  write (implode (lit "stack_remove_prog_comp")) stack_remove_prog_comp_v from_stackProg_env_64

/- HOL4: stack_remove_store_list_code_v =
  Recclosure (merge_env from_stackProg_env_65 (merge_env from_labProg_env_280 init_env))
    [(«stack_remove_store_list_code»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Fun «v8»
              (Mat (Var (Short «v8»))
                 [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Skip_1»)) []);
                  (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                   Mat (Var (Short «v4»))
                     [(Pcon (SOME (Short «Inl»)) [Pvar «v1»],
                       Con (SOME (Short «Seq»))
                         [App Opapp
                            [Var (Short «stacklang_list_seq»);
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Inst_1»))
                                  [Con (SOME (Short «Const_1»)) [Var (Short «v7»); Var (Short «v1»)]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Short «Inst_1»))
                                     [Con (SOME (Short «Mem»))
                                        [Con (SOME (Short «Store»)) []; Var (Short «v7»);
                                         Con (SOME (Short «Addr»)) [Var (Short «v6»); Lit (IntLit 0)]]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Short «Inst_1»))
                                        [Con (SOME (Short «Arith»))
                                           [Con (SOME (Short «Binop»))
                                              [Con (SOME (Short «Add»)) []; Var (Short «v6»); Var (Short «v6»);
                                               Con (SOME (Short «Imm_1»))
                                                 [App Opapp
                                                    [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                     Var (Short «v5»)]]]]]; Con (SOME (Short «[]»)) []]]]];
                          App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «stack_remove_store_list_code»); Var (Short «v5»)];
                                   Var (Short «v6»)]; Var (Short «v7»)]; Var (Short «v3»)]]);
                      (Pcon (SOME (Short «Inr»)) [Pvar «v2»],
                       Con (SOME (Short «Seq»))
                         [App Opapp
                            [Var (Short «stacklang_list_seq»);
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Inst_1»))
                                  [Con (SOME (Short «Mem»))
                                     [Con (SOME (Short «Store»)) []; Var (Short «v2»);
                                      Con (SOME (Short «Addr»)) [Var (Short «v6»); Lit (IntLit 0)]]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Short «Inst_1»))
                                     [Con (SOME (Short «Arith»))
                                        [Con (SOME (Short «Binop»))
                                           [Con (SOME (Short «Add»)) []; Var (Short «v6»); Var (Short «v6»);
                                            Con (SOME (Short «Imm_1»))
                                              [App Opapp
                                                 [Var (Long «from_labProg» (Short «asm_arch_bytes»)); Var (Short «v5»)]]]]];
                                   Con (SOME (Short «[]»)) []]]];
                          App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «stack_remove_store_list_code»); Var (Short «v5»)];
                                   Var (Short «v6»)]; Var (Short «v7»)]; Var (Short «v3»)]])])]))))]
    «stack_remove_store_list_code» -/
def stack_remove_store_list_code_v : v :=
  Recclosure (merge_env from_stackProg_env_65 (merge_env from_labProg_env_280 init_env))
    [(implode (lit "stack_remove_store_list_code"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Fun (implode (lit "v7"))
            (Fun (implode (lit "v8"))
              (Mat (Ident («namespace».Short (implode (lit "v8"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con (some («namespace».Short (implode (lit "Skip_1")))) []),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                    Mat (Ident («namespace».Short (implode (lit "v4"))))
                      [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v1"))],
                          Con (some («namespace».Short (implode (lit "Seq"))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                        [Con (some («namespace».Short (implode (lit "Const_1"))))
                                            [Ident («namespace».Short (implode (lit "v7"))),
                                              Ident («namespace».Short (implode (lit "v1")))]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                            [Con (some («namespace».Short (implode (lit "Mem"))))
                                                [Con (some («namespace».Short (implode (lit "Store")))) [],
                                                  Ident («namespace».Short (implode (lit "v7"))),
                                                  Con (some («namespace».Short (implode (lit "Addr"))))
                                                    [Ident («namespace».Short (implode (lit "v6"))),
                                                      Lit (IntLit (int_of_num 0))]]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                                    [Con (some («namespace».Short (implode (lit "Binop"))))
                                                        [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                          Ident («namespace».Short (implode (lit "v6"))),
                                                          Ident («namespace».Short (implode (lit "v6"))),
                                                          Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "from_labProg"))
                                                                      («namespace».Short
                                                                        (implode (lit "asm_arch_bytes")))),
                                                                  Ident («namespace».Short (implode (lit "v5")))]]]]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "stack_remove_store_list_code"))),
                                              Ident («namespace».Short (implode (lit "v5")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v7")))],
                                  Ident («namespace».Short (implode (lit "v3")))]]),
                        (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v2"))],
                          Con (some («namespace».Short (implode (lit "Seq"))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                        [Con (some («namespace».Short (implode (lit "Mem"))))
                                            [Con (some («namespace».Short (implode (lit "Store")))) [],
                                              Ident («namespace».Short (implode (lit "v2"))),
                                              Con (some («namespace».Short (implode (lit "Addr"))))
                                                [Ident («namespace».Short (implode (lit "v6"))),
                                                  Lit (IntLit (int_of_num 0))]]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                                [Con (some («namespace».Short (implode (lit "Binop"))))
                                                    [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                      Ident («namespace».Short (implode (lit "v6"))),
                                                      Ident («namespace».Short (implode (lit "v6"))),
                                                      Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_labProg"))
                                                                  («namespace».Short (implode (lit "asm_arch_bytes")))),
                                                              Ident («namespace».Short (implode (lit "v5")))]]]]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "stack_remove_store_list_code"))),
                                              Ident («namespace».Short (implode (lit "v5")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v7")))],
                                  Ident («namespace».Short (implode (lit "v3")))]])])]))))]
    (implode (lit "stack_remove_store_list_code"))

/- HOL4: from_stackProg_env_66 =
  write «stack_remove_store_list_code» stack_remove_store_list_code_v from_stackProg_env_65 -/
def from_stackProg_env_66 : sem_env v :=
  write (implode (lit "stack_remove_store_list_code")) stack_remove_store_list_code_v from_stackProg_env_65

/- HOL4: stack_remove_init_memory_v =
  Closure (merge_env from_stackProg_env_66 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (App Opapp
             [Var (Short «stacklang_list_seq»);
              Con (SOME (Short «::»))
                [Con (SOME (Short «Inst_1»))
                   [Con (SOME (Short «Const_1»))
                      [Lit (IntLit 0); App Opapp [Var (Long «from_labProg» (Short «asm_arch_bytes»)); Var (Short «v1»)]]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «Inst_1»))
                      [Con (SOME (Short «Arith»))
                         [Con (SOME (Short «Binop»))
                            [Con (SOME (Short «Sub»)) []; Var (Short «v2»); Var (Short «v2»);
                             Con (SOME (Short «Reg_1»)) [Lit (IntLit 0)]]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Inst_1»)) [Con (SOME (Short «Const_1»)) [Lit (IntLit 0); Lit (IntLit 0)]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Inst_1»))
                            [Con (SOME (Short «Mem»))
                               [Con (SOME (Short «Store»)) []; Lit (IntLit 0);
                                Con (SOME (Short «Addr»)) [Var (Short «v2»); Lit (IntLit 0)]]];
                          Con (SOME (Short «::»))
                            [App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp [Var (Short «stack_remove_store_list_code»); Var (Short «v1»)];
                                      App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 1)]]; Lit (IntLit 0)];
                                Var (Short «v3»)]; Con (SOME (Short «[]»)) []]]]]]]))) -/
def stack_remove_init_memory_v : v :=
  Closure (merge_env from_stackProg_env_66 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (App Opapp
          [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
            Con (some («namespace».Short (implode (lit "::"))))
              [Con (some («namespace».Short (implode (lit "Inst_1"))))
                  [Con (some («namespace».Short (implode (lit "Const_1"))))
                      [Lit (IntLit (int_of_num 0)),
                        App Opapp
                          [Ident
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "asm_arch_bytes")))),
                            Ident («namespace».Short (implode (lit "v1")))]]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con (some («namespace».Short (implode (lit "Inst_1"))))
                      [Con (some («namespace».Short (implode (lit "Arith"))))
                          [Con (some («namespace».Short (implode (lit "Binop"))))
                              [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                Ident («namespace».Short (implode (lit "v2"))),
                                Ident («namespace».Short (implode (lit "v2"))),
                                Con (some («namespace».Short (implode (lit "Reg_1")))) [Lit (IntLit (int_of_num 0))]]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Short (implode (lit "Inst_1"))))
                          [Con (some («namespace».Short (implode (lit "Const_1"))))
                              [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con (some («namespace».Short (implode (lit "Inst_1"))))
                              [Con (some («namespace».Short (implode (lit "Mem"))))
                                  [Con (some («namespace».Short (implode (lit "Store")))) [],
                                    Lit (IntLit (int_of_num 0)),
                                    Con (some («namespace».Short (implode (lit "Addr"))))
                                      [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "stack_remove_store_list_code"))),
                                                Ident («namespace».Short (implode (lit "v1")))],
                                            App (Arith ast.Add IntT)
                                              [Ident («namespace».Short (implode (lit "v2"))),
                                                Lit (IntLit (int_of_num 1))]],
                                        Lit (IntLit (int_of_num 0))],
                                    Ident («namespace».Short (implode (lit "v3")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]]])))

/- HOL4: from_stackProg_env_67 = write «stack_remove_init_memory» stack_remove_init_memory_v from_stackProg_env_66 -/
def from_stackProg_env_67 : sem_env v :=
  write (implode (lit "stack_remove_init_memory")) stack_remove_init_memory_v from_stackProg_env_66

/- HOL4: list_foldl_v =
  Recclosure (merge_env from_stackProg_env_67 (merge_env from_labProg_env_280 init_env))
    [(«list_foldl»,«v4»,
      Fun «v3»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «list_foldl»); Var (Short «v4»)];
                      App Opapp [App Opapp [Var (Short «v4»); Var (Short «v3»)]; Var (Short «v2»)]]; Var (Short «v1»)])])))]
    «list_foldl» -/
def list_foldl_v : v :=
  Recclosure (merge_env from_stackProg_env_67 (merge_env from_labProg_env_280 init_env))
    [(implode (lit "list_foldl"), implode (lit "v4"),
        Fun (implode (lit "v3"))
          (Fun (implode (lit "v5"))
            (Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Ident («namespace».Short (implode (lit "v3")))),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "list_foldl"))),
                              Ident («namespace».Short (implode (lit "v4")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "v4"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v2")))]],
                      Ident («namespace».Short (implode (lit "v1")))])])))]
    (implode (lit "list_foldl"))

/- HOL4: from_stackProg_env_68 = write «list_foldl» list_foldl_v from_stackProg_env_67 -/
def from_stackProg_env_68 : sem_env v := write (implode (lit "list_foldl")) list_foldl_v from_stackProg_env_67

/- HOL4: misc_update_list_v =
  Closure (merge_env from_stackProg_env_68 (merge_env from_labProg_env_280 init_env)) «v4_x_»
    (App Opapp
       [App Opapp
          [Var (Short «list_foldl»);
           App Opapp
             [Var (Short «flip»);
              Fun «v3»
                (Mat (Var (Short «v3»))
                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                     App Opapp [App Opapp [Var (Short «update»); Var (Short «v2»)]; Var (Short «v1»)])])]];
        Var (Short «v4_x_»)]) -/
def misc_update_list_v : v :=
  Closure (merge_env from_stackProg_env_68 (merge_env from_labProg_env_280 init_env)) (implode (lit "v4_x_"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Short (implode (lit "list_foldl"))),
            App Opapp
              [Ident («namespace».Short (implode (lit "flip"))),
                Fun (implode (lit "v3"))
                  (Mat (Ident («namespace».Short (implode (lit "v3"))))
                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "update"))),
                                Ident («namespace».Short (implode (lit "v2")))],
                            Ident («namespace».Short (implode (lit "v1")))])])]],
        Ident («namespace».Short (implode (lit "v4_x_")))])

/- HOL4: from_stackProg_env_69 = write «misc_update_list» misc_update_list_v from_stackProg_env_68 -/
def from_stackProg_env_69 : sem_env v :=
  write (implode (lit "misc_update_list")) misc_update_list_v from_stackProg_env_68

/- HOL4: stack_remove_store_init_v =
  Closure (merge_env from_stackProg_env_69 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp
             [Var (Short «misc_update_list»);
              App Opapp [Var (Short «const»); Con (SOME (Short «Inl»)) [Lit (IntLit 0)]]];
           Con (SOME (Short «::»))
             [Con NONE
                [Con (SOME (Short «Currheap»)) [];
                 Con (SOME (Short «Inr»)) [App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 2)]]];
              Con (SOME (Short «::»))
                [Con NONE
                   [Con (SOME (Short «Globreal»)) [];
                    Con (SOME (Short «Inr»)) [App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 2)]]];
                 Con (SOME (Short «::»))
                   [Con NONE
                      [Con (SOME (Short «Nextfree»)) [];
                       Con (SOME (Short «Inr»)) [App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 2)]]];
                    Con (SOME (Short «::»))
                      [Con NONE
                         [Con (SOME (Short «Triggergc»)) [];
                          Con (SOME (Short «Inr»))
                            [If (Var (Short «v1»)) (App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 2)])
                               (Lit (IntLit 2))]];
                       Con (SOME (Short «::»))
                         [Con NONE [Con (SOME (Short «Endofheap»)) []; Con (SOME (Short «Inr»)) [Lit (IntLit 2)]];
                          Con (SOME (Short «::»))
                            [Con NONE [Con (SOME (Short «Heaplength»)) []; Con (SOME (Short «Inr»)) [Lit (IntLit 5)]];
                             Con (SOME (Short «::»))
                               [Con NONE [Con (SOME (Short «Otherheap»)) []; Con (SOME (Short «Inr»)) [Lit (IntLit 2)]];
                                Con (SOME (Short «::»))
                                  [Con NONE
                                     [Con (SOME (Short «Bitmapbase»)) []; Con (SOME (Short «Inr»)) [Lit (IntLit 3)]];
                                   Con (SOME (Short «::»))
                                     [Con NONE
                                        [Con (SOME (Short «Bitmapbuffer»)) [];
                                         Con (SOME (Short «Inr»)) [Lit (IntLit 4)]];
                                      Con (SOME (Short «::»))
                                        [Con NONE
                                           [Con (SOME (Short «Bitmapbufferend»)) [];
                                            Con (SOME (Short «Inr»)) [Lit (IntLit 6)]];
                                         Con (SOME (Short «::»))
                                           [Con NONE
                                              [Con (SOME (Short «Codebuffer»)) [];
                                               Con (SOME (Short «Inr»)) [Lit (IntLit 7)]];
                                            Con (SOME (Short «::»))
                                              [Con NONE
                                                 [Con (SOME (Short «Codebufferend»)) [];
                                                  Con (SOME (Short «Inr»)) [Lit (IntLit 1)]];
                                               Con (SOME (Short «[]»)) []]]]]]]]]]]]]])) -/
def stack_remove_store_init_v : v :=
  Closure (merge_env from_stackProg_env_69 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "misc_update_list"))),
              App Opapp
                [Ident («namespace».Short (implode (lit "const"))),
                  Con (some («namespace».Short (implode (lit "Inl")))) [Lit (IntLit (int_of_num 0))]]],
          Con (some («namespace».Short (implode (lit "::"))))
            [Con none
                [Con (some («namespace».Short (implode (lit "Currheap")))) [],
                  Con (some («namespace».Short (implode (lit "Inr"))))
                    [App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 2))]]],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con none
                    [Con (some («namespace».Short (implode (lit "Globreal")))) [],
                      Con (some («namespace».Short (implode (lit "Inr"))))
                        [App (Arith ast.Add IntT)
                            [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 2))]]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con none
                        [Con (some («namespace».Short (implode (lit "Nextfree")))) [],
                          Con (some («namespace».Short (implode (lit "Inr"))))
                            [App (Arith ast.Add IntT)
                                [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 2))]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con none
                            [Con (some («namespace».Short (implode (lit "Triggergc")))) [],
                              Con (some («namespace».Short (implode (lit "Inr"))))
                                [ast.If (Ident («namespace».Short (implode (lit "v1"))))
                                    (App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 2))])
                                    (Lit (IntLit (int_of_num 2)))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con none
                                [Con (some («namespace».Short (implode (lit "Endofheap")))) [],
                                  Con (some («namespace».Short (implode (lit "Inr")))) [Lit (IntLit (int_of_num 2))]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con none
                                    [Con (some («namespace».Short (implode (lit "Heaplength")))) [],
                                      Con (some («namespace».Short (implode (lit "Inr"))))
                                        [Lit (IntLit (int_of_num 5))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con none
                                        [Con (some («namespace».Short (implode (lit "Otherheap")))) [],
                                          Con (some («namespace».Short (implode (lit "Inr"))))
                                            [Lit (IntLit (int_of_num 2))]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con none
                                            [Con (some («namespace».Short (implode (lit "Bitmapbase")))) [],
                                              Con (some («namespace».Short (implode (lit "Inr"))))
                                                [Lit (IntLit (int_of_num 3))]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con none
                                                [Con (some («namespace».Short (implode (lit "Bitmapbuffer")))) [],
                                                  Con (some («namespace».Short (implode (lit "Inr"))))
                                                    [Lit (IntLit (int_of_num 4))]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con none
                                                    [Con (some («namespace».Short (implode (lit "Bitmapbufferend"))))
                                                        [],
                                                      Con (some («namespace».Short (implode (lit "Inr"))))
                                                        [Lit (IntLit (int_of_num 6))]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con none
                                                        [Con (some («namespace».Short (implode (lit "Codebuffer")))) [],
                                                          Con (some («namespace».Short (implode (lit "Inr"))))
                                                            [Lit (IntLit (int_of_num 7))]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con none
                                                            [Con
                                                                (some
                                                                  («namespace».Short (implode (lit "Codebufferend"))))
                                                                [],
                                                              Con (some («namespace».Short (implode (lit "Inr"))))
                                                                [Lit (IntLit (int_of_num 1))]],
                                                          Con (some («namespace».Short (implode (lit "[]"))))
                                                            []]]]]]]]]]]]]]))

/- HOL4: from_stackProg_env_70 = write «stack_remove_store_init» stack_remove_store_init_v from_stackProg_env_69 -/
def from_stackProg_env_70 : sem_env v :=
  write (implode (lit "stack_remove_store_init")) stack_remove_store_init_v from_stackProg_env_69

/- HOL4: stack_remove_init_code_v =
  Closure (merge_env from_stackProg_env_70 (merge_env from_labProg_env_280 init_env)) «v2»
    (Fun «v3»
       (Fun «v5»
          (Fun «v4»
             (Let (SOME «v1»)
                (If
                   (App (Test (Compare Lt) IntT)
                      [App (Arith Mul IntT)
                         [Var (Short «v5»);
                          App Opapp [Var (Long «from_labProg» (Short «asm_arch_bytes»)); Var (Short «v2»)]];
                       App Opapp
                         [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                          App Opapp [Var (Long «from_labProg» (Short «asm_arch_width_bits»)); Var (Short «v2»)]]])
                   (App (Arith Mul IntT)
                      [Var (Short «v5»);
                       App Opapp [Var (Long «from_labProg» (Short «asm_arch_bytes»)); Var (Short «v2»)]])
                   (Lit (IntLit (-1))))
                (App Opapp
                   [Var (Short «stacklang_list_seq»);
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Inst_1»))
                         [Con (SOME (Short «Arith»))
                            [Con (SOME (Short «Binop»))
                               [Con (SOME (Short «Or»)) []; Lit (IntLit 0); Lit (IntLit 4);
                                Con (SOME (Short «Reg_1»)) [Lit (IntLit 4)]]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Inst_1»))
                            [Con (SOME (Short «Arith»))
                               [Con (SOME (Short «Binop»))
                                  [Con (SOME (Short «Sub»)) []; Lit (IntLit 0); Lit (IntLit 0);
                                   Con (SOME (Short «Reg_1»)) [Lit (IntLit 2)]]]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Inst_1»))
                               [Con (SOME (Short «Arith»))
                                  [Con (SOME (Short «Shift_1»))
                                     [Con (SOME (Long «Ast» (Short «Lsr»))) []; Lit (IntLit 0); Lit (IntLit 0);
                                      Con (SOME (Short «Imm_1»))
                                        [App (Arith Add IntT)
                                           [Lit (IntLit 1);
                                            App Opapp
                                              [Var (Long «from_labProg» (Short «asm_arch_shift»)); Var (Short «v2»)]]]]]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Inst_1»))
                                  [Con (SOME (Short «Arith»))
                                     [Con (SOME (Short «Shift_1»))
                                        [Con (SOME (Long «Ast» (Short «Lsl»))) []; Lit (IntLit 0); Lit (IntLit 0);
                                         Con (SOME (Short «Imm_1»))
                                           [App Opapp
                                              [Var (Long «from_labProg» (Short «asm_arch_shift»)); Var (Short «v2»)]]]]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Short «Inst_1»))
                                     [Con (SOME (Short «Arith»))
                                        [Con (SOME (Short «Binop»))
                                           [Con (SOME (Short «Add»)) []; Lit (IntLit 0); Lit (IntLit 0);
                                            Con (SOME (Short «Reg_1»)) [Lit (IntLit 2)]]]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Short «Inst_1»))
                                        [Con (SOME (Short «Const_1»))
                                           [Lit (IntLit 5);
                                            App (Arith Mul IntT)
                                              [Var (Short «stack_remove_max_stack_alloc»);
                                               App Opapp
                                                 [Var (Long «from_labProg» (Short «asm_arch_bytes»)); Var (Short «v2»)]]]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Short «Inst_1»))
                                           [Con (SOME (Short «Arith»))
                                              [Con (SOME (Short «Binop»))
                                                 [Con (SOME (Short «Add»)) []; Lit (IntLit 2); Lit (IntLit 2);
                                                  Con (SOME (Short «Reg_1»)) [Lit (IntLit 5)]]]];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Short «Inst_1»))
                                              [Con (SOME (Short «Arith»))
                                                 [Con (SOME (Short «Binop»))
                                                    [Con (SOME (Short «Sub»)) []; Lit (IntLit 4); Lit (IntLit 4);
                                                     Con (SOME (Short «Reg_1»)) [Lit (IntLit 5)]]]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Short «If»))
                                                 [Con (SOME (Short «Lower»)) []; Lit (IntLit 3);
                                                  Con (SOME (Short «Reg_1»)) [Lit (IntLit 2)];
                                                  Con (SOME (Short «Inst_1»))
                                                    [Con (SOME (Short «Arith»))
                                                       [Con (SOME (Short «Binop»))
                                                          [Con (SOME (Short «Or»)) []; Lit (IntLit 3); Lit (IntLit 0);
                                                           Con (SOME (Short «Reg_1»)) [Lit (IntLit 0)]]]];
                                                  Con (SOME (Short «If»))
                                                    [Con (SOME (Short «Lower»)) []; Lit (IntLit 4);
                                                     Con (SOME (Short «Reg_1»)) [Lit (IntLit 3)];
                                                     Con (SOME (Short «Inst_1»))
                                                       [Con (SOME (Short «Arith»))
                                                          [Con (SOME (Short «Binop»))
                                                             [Con (SOME (Short «Or»)) []; Lit (IntLit 3);
                                                              Lit (IntLit 0);
                                                              Con (SOME (Short «Reg_1»)) [Lit (IntLit 0)]]]];
                                                     Con (SOME (Short «Skip_1»)) []]];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Short «Inst_1»))
                                                    [Con (SOME (Short «Const_1»))
                                                       [Lit (IntLit 0);
                                                        App (Arith Mul IntT)
                                                          [Var (Short «stack_remove_max_stack_alloc»);
                                                           App Opapp
                                                             [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                              Var (Short «v2»)]]]];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Short «Inst_1»))
                                                       [Con (SOME (Short «Arith»))
                                                          [Con (SOME (Short «Binop»))
                                                             [Con (SOME (Short «Sub»)) []; Lit (IntLit 2);
                                                              Lit (IntLit 2);
                                                              Con (SOME (Short «Reg_1»)) [Lit (IntLit 0)]]]];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Short «Inst_1»))
                                                          [Con (SOME (Short «Arith»))
                                                             [Con (SOME (Short «Binop»))
                                                                [Con (SOME (Short «Add»)) []; Lit (IntLit 4);
                                                                 Lit (IntLit 4);
                                                                 Con (SOME (Short «Reg_1»)) [Lit (IntLit 0)]]]];
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Short «Inst_1»))
                                                             [Con (SOME (Short «Arith»))
                                                                [Con (SOME (Short «Binop»))
                                                                   [Con (SOME (Short «Or»)) []; Lit (IntLit 0);
                                                                    Lit (IntLit 3);
                                                                    Con (SOME (Short «Reg_1»)) [Lit (IntLit 3)]]]];
                                                           Con (SOME (Short «::»))
                                                             [Con (SOME (Short «Inst_1»))
                                                                [Con (SOME (Short «Arith»))
                                                                   [Con (SOME (Short «Binop»))
                                                                      [Con (SOME (Short «Sub»)) []; Lit (IntLit 0);
                                                                       Lit (IntLit 0);
                                                                       Con (SOME (Short «Reg_1»)) [Lit (IntLit 2)]]]];
                                                              Con (SOME (Short «::»))
                                                                [Con (SOME (Short «Inst_1»))
                                                                   [Con (SOME (Short «Const_1»))
                                                                      [Lit (IntLit 5); Var (Short «v1»)]];
                                                                 Con (SOME (Short «::»))
                                                                   [Con (SOME (Short «If»))
                                                                      [Con (SOME (Short «Lower»)) []; Lit (IntLit 5);
                                                                       Con (SOME (Short «Reg_1»)) [Lit (IntLit 0)];
                                                                       Con (SOME (Short «Seq»))
                                                                         [Con (SOME (Short «Inst_1»))
                                                                            [Con (SOME (Short «Arith»))
                                                                               [Con (SOME (Short «Binop»))
                                                                                  [Con (SOME (Short «Or»)) [];
                                                                                   Lit (IntLit 3); Lit (IntLit 2);
                                                                                   Con (SOME (Short «Reg_1»))
                                                                                     [Lit (IntLit 2)]]]];
                                                                          Con (SOME (Short «Inst_1»))
                                                                            [Con (SOME (Short «Arith»))
                                                                               [Con (SOME (Short «Binop»))
                                                                                  [Con (SOME (Short «Add»)) [];
                                                                                   Lit (IntLit 3); Lit (IntLit 3);
                                                                                   Con (SOME (Short «Reg_1»))
                                                                                     [Lit (IntLit 5)]]]]];
                                                                       Con (SOME (Short «Skip_1»)) []];
                                                                    Con (SOME (Short «::»))
                                                                      [Con (SOME (Short «Inst_1»))
                                                                         [Con (SOME (Short «Arith»))
                                                                            [Con (SOME (Short «Binop»))
                                                                               [Con (SOME (Short «Sub»)) [];
                                                                                Lit (IntLit 3); Lit (IntLit 3);
                                                                                Con (SOME (Short «Reg_1»))
                                                                                  [Lit (IntLit 2)]]]];
                                                                       Con (SOME (Short «::»))
                                                                         [Con (SOME (Short «Inst_1»))
                                                                            [Con (SOME (Short «Arith»))
                                                                               [Con (SOME (Short «Shift_1»))
                                                                                  [Con (SOME (Long «Ast» (Short «Lsr»)))
                                                                                     []; Lit (IntLit 3); Lit (IntLit 3);
                                                                                   Con (SOME (Short «Imm_1»))
                                                                                     [App (Arith Add IntT)
                                                                                        [App Opapp
                                                                                           [Var
                                                                                              (Long «from_labProg»
                                                                                                 (Short «asm_arch_shift»));
                                                                                            Var (Short «v2»)];
                                                                                         Lit (IntLit 1)]]]]];
                                                                          Con (SOME (Short «::»))
                                                                            [Con (SOME (Short «Inst_1»))
                                                                               [Con (SOME (Short «Arith»))
                                                                                  [Con (SOME (Short «Shift_1»))
                                                                                     [Con
                                                                                        (SOME (Long «Ast» (Short «Lsl»)))
                                                                                        []; Lit (IntLit 3);
                                                                                      Lit (IntLit 3);
                                                                                      Con (SOME (Short «Imm_1»))
                                                                                        [App (Arith Add IntT)
                                                                                           [App Opapp
                                                                                              [Var
                                                                                                 (Long «from_labProg»
                                                                                                    (Short
                                                                                                       «asm_arch_shift»));
                                                                                               Var (Short «v2»)];
                                                                                            Lit (IntLit 1)]]]]];
                                                                             Con (SOME (Short «::»))
                                                                               [Con (SOME (Short «Inst_1»))
                                                                                  [Con (SOME (Short «Arith»))
                                                                                     [Con (SOME (Short «Binop»))
                                                                                        [Con (SOME (Short «Add»)) [];
                                                                                         Lit (IntLit 3); Lit (IntLit 3);
                                                                                         Con (SOME (Short «Reg_1»))
                                                                                           [Lit (IntLit 2)]]]];
                                                                                Con (SOME (Short «::»))
                                                                                  [Con (SOME (Short «Inst_1»))
                                                                                     [Con (SOME (Short «Arith»))
                                                                                        [Con (SOME (Short «Binop»))
                                                                                           [Con (SOME (Short «Or»)) [];
                                                                                            Lit (IntLit 5);
                                                                                            Lit (IntLit 3);
                                                                                            Con (SOME (Short «Reg_1»))
                                                                                              [Lit (IntLit 3)]]]];
                                                                                   Con (SOME (Short «::»))
                                                                                     [Con (SOME (Short «Inst_1»))
                                                                                        [Con (SOME (Short «Arith»))
                                                                                           [Con (SOME (Short «Binop»))
                                                                                              [Con (SOME (Short «Sub»))
                                                                                                 []; Lit (IntLit 5);
                                                                                               Lit (IntLit 5);
                                                                                               Con
                                                                                                 (SOME (Short «Reg_1»))
                                                                                                 [Lit (IntLit 2)]]]];
                                                                                      Con (SOME (Short «::»))
                                                                                        [Con (SOME (Short «Inst_1»))
                                                                                           [Con (SOME (Short «Arith»))
                                                                                              [Con
                                                                                                 (SOME (Short «Shift_1»))
                                                                                                 [Con
                                                                                                    (SOME
                                                                                                       (Long «Ast»
                                                                                                          (Short «Lsr»)))
                                                                                                    []; Lit (IntLit 5);
                                                                                                  Lit (IntLit 5);
                                                                                                  Con
                                                                                                    (SOME
                                                                                                       (Short «Imm_1»))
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
                                                                                                          (Short «Or»))
                                                                                                       [];
                                                                                                     App
                                                                                                       (Arith Add IntT)
                                                                                                       [Var (Short «v4»);
                                                                                                        Lit (IntLit 2)];
                                                                                                     Lit (IntLit 2);
                                                                                                     Con
                                                                                                       (SOME
                                                                                                          (Short «Reg_1»))
                                                                                                       [Lit (IntLit 2)]]]];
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
                                                                                                             (Short
                                                                                                                «Add»))
                                                                                                          [];
                                                                                                        Lit (IntLit 2);
                                                                                                        Lit (IntLit 2);
                                                                                                        Con
                                                                                                          (SOME
                                                                                                             (Short
                                                                                                                «Reg_1»))
                                                                                                          [Lit
                                                                                                             (IntLit 5)]]]];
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
                                                                                                           Var
                                                                                                             (Short «v4»);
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
                                                                                                              App
                                                                                                                (Arith
                                                                                                                   Add
                                                                                                                   IntT)
                                                                                                                [Var
                                                                                                                   (Short
                                                                                                                      «v4»);
                                                                                                                 Lit
                                                                                                                   (IntLit
                                                                                                                      1)];
                                                                                                              Lit
                                                                                                                (IntLit
                                                                                                                   3);
                                                                                                              Con
                                                                                                                (SOME
                                                                                                                   (Short
                                                                                                                      «Reg_1»))
                                                                                                                [Lit
                                                                                                                   (IntLit
                                                                                                                      3)]]]];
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
                                                                                                                   «Mem»))
                                                                                                             [Con
                                                                                                                (SOME
                                                                                                                   (Short
                                                                                                                      «Load»))
                                                                                                                [];
                                                                                                              Lit
                                                                                                                (IntLit
                                                                                                                   3);
                                                                                                              Con
                                                                                                                (SOME
                                                                                                                   (Short
                                                                                                                      «Addr»))
                                                                                                                [App
                                                                                                                   (Arith
                                                                                                                      Add
                                                                                                                      IntT)
                                                                                                                   [Var
                                                                                                                      (Short
                                                                                                                         «v4»);
                                                                                                                    Lit
                                                                                                                      (IntLit
                                                                                                                         2)];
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
                                                                                                                         «Shift_1»))
                                                                                                                   [Con
                                                                                                                      (SOME
                                                                                                                         (Long
                                                                                                                            «Ast»
                                                                                                                            (Short
                                                                                                                               «Lsr»)))
                                                                                                                      [];
                                                                                                                    Lit
                                                                                                                      (IntLit
                                                                                                                         3);
                                                                                                                    Lit
                                                                                                                      (IntLit
                                                                                                                         3);
                                                                                                                    Con
                                                                                                                      (SOME
                                                                                                                         (Short
                                                                                                                            «Imm_1»))
                                                                                                                      [App
                                                                                                                         Opapp
                                                                                                                         [Var
                                                                                                                            (Long
                                                                                                                               «from_labProg»
                                                                                                                               (Short
                                                                                                                                  «asm_arch_shift»));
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
                                                                                                                            0);
                                                                                                                       App
                                                                                                                         (Arith
                                                                                                                            Add
                                                                                                                            IntT)
                                                                                                                         [Var
                                                                                                                            (Short
                                                                                                                               «v4»);
                                                                                                                          Lit
                                                                                                                            (IntLit
                                                                                                                               2)];
                                                                                                                       Con
                                                                                                                         (SOME
                                                                                                                            (Short
                                                                                                                               «Reg_1»))
                                                                                                                         [App
                                                                                                                            (Arith
                                                                                                                               Add
                                                                                                                               IntT)
                                                                                                                            [Var
                                                                                                                               (Short
                                                                                                                                  «v4»);
                                                                                                                             Lit
                                                                                                                               (IntLit
                                                                                                                                  2)]]]]];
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
                                                                                                                               0);
                                                                                                                          Lit
                                                                                                                            (IntLit
                                                                                                                               0);
                                                                                                                          Con
                                                                                                                            (SOME
                                                                                                                               (Short
                                                                                                                                  «Imm_1»))
                                                                                                                            [App
                                                                                                                               Opapp
                                                                                                                               [Var
                                                                                                                                  (Long
                                                                                                                                     «from_labProg»
                                                                                                                                     (Short
                                                                                                                                        «asm_arch_bytes»));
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
                                                                                                                               «Mem»))
                                                                                                                         [Con
                                                                                                                            (SOME
                                                                                                                               (Short
                                                                                                                                  «Load»))
                                                                                                                            [];
                                                                                                                          Lit
                                                                                                                            (IntLit
                                                                                                                               4);
                                                                                                                          Con
                                                                                                                            (SOME
                                                                                                                               (Short
                                                                                                                                  «Addr»))
                                                                                                                            [Lit
                                                                                                                               (IntLit
                                                                                                                                  0);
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
                                                                                                                                     0);
                                                                                                                                Lit
                                                                                                                                  (IntLit
                                                                                                                                     0);
                                                                                                                                Con
                                                                                                                                  (SOME
                                                                                                                                     (Short
                                                                                                                                        «Imm_1»))
                                                                                                                                  [App
                                                                                                                                     Opapp
                                                                                                                                     [Var
                                                                                                                                        (Long
                                                                                                                                           «from_labProg»
                                                                                                                                           (Short
                                                                                                                                              «asm_arch_bytes»));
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
                                                                                                                                     «Mem»))
                                                                                                                               [Con
                                                                                                                                  (SOME
                                                                                                                                     (Short
                                                                                                                                        «Load»))
                                                                                                                                  [];
                                                                                                                                Lit
                                                                                                                                  (IntLit
                                                                                                                                     6);
                                                                                                                                Con
                                                                                                                                  (SOME
                                                                                                                                     (Short
                                                                                                                                        «Addr»))
                                                                                                                                  [Lit
                                                                                                                                     (IntLit
                                                                                                                                        0);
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
                                                                                                                                           0);
                                                                                                                                      Lit
                                                                                                                                        (IntLit
                                                                                                                                           0);
                                                                                                                                      Con
                                                                                                                                        (SOME
                                                                                                                                           (Short
                                                                                                                                              «Imm_1»))
                                                                                                                                        [App
                                                                                                                                           Opapp
                                                                                                                                           [Var
                                                                                                                                              (Long
                                                                                                                                                 «from_labProg»
                                                                                                                                                 (Short
                                                                                                                                                    «asm_arch_bytes»));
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
                                                                                                                                           «Mem»))
                                                                                                                                     [Con
                                                                                                                                        (SOME
                                                                                                                                           (Short
                                                                                                                                              «Load»))
                                                                                                                                        [];
                                                                                                                                      Lit
                                                                                                                                        (IntLit
                                                                                                                                           7);
                                                                                                                                      Con
                                                                                                                                        (SOME
                                                                                                                                           (Short
                                                                                                                                              «Addr»))
                                                                                                                                        [Lit
                                                                                                                                           (IntLit
                                                                                                                                              0);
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
                                                                                                                                                 0);
                                                                                                                                            Lit
                                                                                                                                              (IntLit
                                                                                                                                                 0);
                                                                                                                                            Con
                                                                                                                                              (SOME
                                                                                                                                                 (Short
                                                                                                                                                    «Imm_1»))
                                                                                                                                              [App
                                                                                                                                                 Opapp
                                                                                                                                                 [Var
                                                                                                                                                    (Long
                                                                                                                                                       «from_labProg»
                                                                                                                                                       (Short
                                                                                                                                                          «asm_arch_bytes»));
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
                                                                                                                                                 «Mem»))
                                                                                                                                           [Con
                                                                                                                                              (SOME
                                                                                                                                                 (Short
                                                                                                                                                    «Load»))
                                                                                                                                              [];
                                                                                                                                            Lit
                                                                                                                                              (IntLit
                                                                                                                                                 1);
                                                                                                                                            Con
                                                                                                                                              (SOME
                                                                                                                                                 (Short
                                                                                                                                                    «Addr»))
                                                                                                                                              [Lit
                                                                                                                                                 (IntLit
                                                                                                                                                    0);
                                                                                                                                               Lit
                                                                                                                                                 (IntLit
                                                                                                                                                    0)]]];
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
                                                                                                                                                       «stack_remove_init_memory»);
                                                                                                                                                  Var
                                                                                                                                                    (Short
                                                                                                                                                       «v2»)];
                                                                                                                                               Var
                                                                                                                                                 (Short
                                                                                                                                                    «v4»)];
                                                                                                                                            App
                                                                                                                                              Opapp
                                                                                                                                              [App
                                                                                                                                                 Opapp
                                                                                                                                                 [Var
                                                                                                                                                    (Long
                                                                                                                                                       «List»
                                                                                                                                                       (Short
                                                                                                                                                          «map»));
                                                                                                                                                  App
                                                                                                                                                    Opapp
                                                                                                                                                    [App
                                                                                                                                                       Opapp
                                                                                                                                                       [Var
                                                                                                                                                          (Short
                                                                                                                                                             «stack_remove_store_init»);
                                                                                                                                                        Var
                                                                                                                                                          (Short
                                                                                                                                                             «v3»)];
                                                                                                                                                     Var
                                                                                                                                                       (Short
                                                                                                                                                          «v4»)]];
                                                                                                                                               App
                                                                                                                                                 Opapp
                                                                                                                                                 [Var
                                                                                                                                                    (Long
                                                                                                                                                       «List»
                                                                                                                                                       (Short
                                                                                                                                                          «rev»));
                                                                                                                                                  Var
                                                                                                                                                    (Short
                                                                                                                                                       «stack_remove_store_list»)]]];
                                                                                                                                         Con
                                                                                                                                           (SOME
                                                                                                                                              (Short
                                                                                                                                                 «::»))
                                                                                                                                           [Con
                                                                                                                                              (SOME
                                                                                                                                                 (Short
                                                                                                                                                    «Locvalue»))
                                                                                                                                              [Lit
                                                                                                                                                 (IntLit
                                                                                                                                                    0);
                                                                                                                                               Lit
                                                                                                                                                 (IntLit
                                                                                                                                                    1);
                                                                                                                                               Lit
                                                                                                                                                 (IntLit
                                                                                                                                                    0)];
                                                                                                                                            Con
                                                                                                                                              (SOME
                                                                                                                                                 (Short
                                                                                                                                                    «[]»))
                                                                                                                                              []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]))))) -/
def stack_remove_init_code_v : v :=
  Closure (merge_env from_stackProg_env_70 (merge_env from_labProg_env_280 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v5"))
        (Fun (implode (lit "v4"))
          (Let (some (implode (lit "v1")))
            (ast.If
              (App (Test (Compare Lt) IntT)
                [App (Arith ast.Mul IntT)
                    [Ident («namespace».Short (implode (lit "v5"))),
                      App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "asm_arch_bytes")))),
                          Ident («namespace».Short (implode (lit "v2")))]],
                  App Opapp
                    [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                      App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "asm_arch_width_bits")))),
                          Ident («namespace».Short (implode (lit "v2")))]]])
              (App (Arith ast.Mul IntT)
                [Ident («namespace».Short (implode (lit "v5"))),
                  App Opapp
                    [Ident
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "asm_arch_bytes")))),
                      Ident («namespace».Short (implode (lit "v2")))]])
              (Lit (IntLit (-int_of_num 1))))
            (App Opapp
              [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con (some («namespace».Short (implode (lit "Inst_1"))))
                      [Con (some («namespace».Short (implode (lit "Arith"))))
                          [Con (some («namespace».Short (implode (lit "Binop"))))
                              [Con (some («namespace».Short (implode (lit "Or")))) [], Lit (IntLit (int_of_num 0)),
                                Lit (IntLit (int_of_num 4)),
                                Con (some («namespace».Short (implode (lit "Reg_1")))) [Lit (IntLit (int_of_num 4))]]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Short (implode (lit "Inst_1"))))
                          [Con (some («namespace».Short (implode (lit "Arith"))))
                              [Con (some («namespace».Short (implode (lit "Binop"))))
                                  [Con (some («namespace».Short (implode (lit "Sub")))) [], Lit (IntLit (int_of_num 0)),
                                    Lit (IntLit (int_of_num 0)),
                                    Con (some («namespace».Short (implode (lit "Reg_1"))))
                                      [Lit (IntLit (int_of_num 2))]]]],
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
                                          [App (Arith ast.Add IntT)
                                              [Lit (IntLit (int_of_num 1)),
                                                App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "from_labProg"))
                                                        («namespace».Short (implode (lit "asm_arch_shift")))),
                                                    Ident («namespace».Short (implode (lit "v2")))]]]]]],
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
                                                    Ident («namespace».Short (implode (lit "v2")))]]]]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                      [Con (some («namespace».Short (implode (lit "Arith"))))
                                          [Con (some («namespace».Short (implode (lit "Binop"))))
                                              [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0)),
                                                Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                  [Lit (IntLit (int_of_num 2))]]]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                          [Con (some («namespace».Short (implode (lit "Const_1"))))
                                              [Lit (IntLit (int_of_num 5)),
                                                App (Arith ast.Mul IntT)
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "stack_remove_max_stack_alloc"))),
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "from_labProg"))
                                                            («namespace».Short (implode (lit "asm_arch_bytes")))),
                                                        Ident («namespace».Short (implode (lit "v2")))]]]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                              [Con (some («namespace».Short (implode (lit "Arith"))))
                                                  [Con (some («namespace».Short (implode (lit "Binop"))))
                                                      [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                        Lit (IntLit (int_of_num 2)), Lit (IntLit (int_of_num 2)),
                                                        Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                          [Lit (IntLit (int_of_num 5))]]]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                  [Con (some («namespace».Short (implode (lit "Arith"))))
                                                      [Con (some («namespace».Short (implode (lit "Binop"))))
                                                          [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                                            Lit (IntLit (int_of_num 4)), Lit (IntLit (int_of_num 4)),
                                                            Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                              [Lit (IntLit (int_of_num 5))]]]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con (some («namespace».Short (implode (lit "If"))))
                                                      [Con (some («namespace».Short (implode (lit "Lower")))) [],
                                                        Lit (IntLit (int_of_num 3)),
                                                        Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                          [Lit (IntLit (int_of_num 2))],
                                                        Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                          [Con (some («namespace».Short (implode (lit "Arith"))))
                                                              [Con (some («namespace».Short (implode (lit "Binop"))))
                                                                  [Con (some («namespace».Short (implode (lit "Or"))))
                                                                      [],
                                                                    Lit (IntLit (int_of_num 3)),
                                                                    Lit (IntLit (int_of_num 0)),
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "Reg_1"))))
                                                                      [Lit (IntLit (int_of_num 0))]]]],
                                                        Con (some («namespace».Short (implode (lit "If"))))
                                                          [Con (some («namespace».Short (implode (lit "Lower")))) [],
                                                            Lit (IntLit (int_of_num 4)),
                                                            Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                              [Lit (IntLit (int_of_num 3))],
                                                            Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                              [Con (some («namespace».Short (implode (lit "Arith"))))
                                                                  [Con
                                                                      (some («namespace».Short (implode (lit "Binop"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Or"))))
                                                                          [],
                                                                        Lit (IntLit (int_of_num 3)),
                                                                        Lit (IntLit (int_of_num 0)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Reg_1"))))
                                                                          [Lit (IntLit (int_of_num 0))]]]],
                                                            Con (some («namespace».Short (implode (lit "Skip_1"))))
                                                              []]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                          [Con (some («namespace».Short (implode (lit "Const_1"))))
                                                              [Lit (IntLit (int_of_num 0)),
                                                                App (Arith ast.Mul IntT)
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "stack_remove_max_stack_alloc"))),
                                                                    App Opapp
                                                                      [Ident
                                                                          («namespace».Long
                                                                            (implode (lit "from_labProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "asm_arch_bytes")))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v2")))]]]],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                              [Con (some («namespace».Short (implode (lit "Arith"))))
                                                                  [Con
                                                                      (some («namespace».Short (implode (lit "Binop"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Sub"))))
                                                                          [],
                                                                        Lit (IntLit (int_of_num 2)),
                                                                        Lit (IntLit (int_of_num 2)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Reg_1"))))
                                                                          [Lit (IntLit (int_of_num 0))]]]],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                                  [Con
                                                                      (some («namespace».Short (implode (lit "Arith"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Binop"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Add"))))
                                                                              [],
                                                                            Lit (IntLit (int_of_num 4)),
                                                                            Lit (IntLit (int_of_num 4)),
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
                                                                                Lit (IntLit (int_of_num 0)),
                                                                                Lit (IntLit (int_of_num 3)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Reg_1"))))
                                                                                  [Lit (IntLit (int_of_num 3))]]]],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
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
                                                                                    Lit (IntLit (int_of_num 0)),
                                                                                    Lit (IntLit (int_of_num 0)),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "Reg_1"))))
                                                                                      [Lit (IntLit (int_of_num 2))]]]],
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
                                                                                      (implode (lit "Const_1"))))
                                                                                  [Lit (IntLit (int_of_num 5)),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v1")))]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "If"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "Lower"))))
                                                                                      [],
                                                                                    Lit (IntLit (int_of_num 5)),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "Reg_1"))))
                                                                                      [Lit (IntLit (int_of_num 0))],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "Seq"))))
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
                                                                                                            (lit
                                                                                                              "Or"))))
                                                                                                      [],
                                                                                                    Lit
                                                                                                      (IntLit
                                                                                                        (int_of_num 3)),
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
                                                                                                              2))]]]],
                                                                                        Con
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
                                                                                                            (lit
                                                                                                              "Add"))))
                                                                                                      [],
                                                                                                    Lit
                                                                                                      (IntLit
                                                                                                        (int_of_num 3)),
                                                                                                    Lit
                                                                                                      (IntLit
                                                                                                        (int_of_num 3)),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Reg_1"))))
                                                                                                      [Lit
                                                                                                          (IntLit
                                                                                                            (int_of_num
                                                                                                              5))]]]]],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "Skip_1"))))
                                                                                      []],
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
                                                                                                        (lit "Sub"))))
                                                                                                  [],
                                                                                                Lit
                                                                                                  (IntLit
                                                                                                    (int_of_num 3)),
                                                                                                Lit
                                                                                                  (IntLit
                                                                                                    (int_of_num 3)),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "Reg_1"))))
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
                                                                                                        (lit
                                                                                                          "Shift_1"))))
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
                                                                                                        (int_of_num 3)),
                                                                                                    Lit
                                                                                                      (IntLit
                                                                                                        (int_of_num 3)),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Imm_1"))))
                                                                                                      [App
                                                                                                          (Arith ast.Add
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
                                                                                                                          "asm_arch_shift")))),
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v2")))],
                                                                                                            Lit
                                                                                                              (IntLit
                                                                                                                (int_of_num
                                                                                                                  1))]]]]],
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
                                                                                                                  "Imm_1"))))
                                                                                                          [App
                                                                                                              (Arith
                                                                                                                ast.Add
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
                                                                                                                              "asm_arch_shift")))),
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v2")))],
                                                                                                                Lit
                                                                                                                  (IntLit
                                                                                                                    (int_of_num
                                                                                                                      1))]]]]],
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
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
                                                                                                                          3))]]]],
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
                                                                                                                                    "Lsr")))))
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
                                                                                                                                  "Imm_1"))))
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
                                                                                                                                      "Or"))))
                                                                                                                              [],
                                                                                                                            App
                                                                                                                              (Arith
                                                                                                                                ast.Add
                                                                                                                                IntT)
                                                                                                                              [Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "v4"))),
                                                                                                                                Lit
                                                                                                                                  (IntLit
                                                                                                                                    (int_of_num
                                                                                                                                      2))],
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
                                                                                                                                          5))]]]],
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
                                                                                                                                    Ident
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "v4"))),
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
                                                                                                                                              "Binop"))))
                                                                                                                                      [Con
                                                                                                                                          (some
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "Or"))))
                                                                                                                                          [],
                                                                                                                                        App
                                                                                                                                          (Arith
                                                                                                                                            ast.Add
                                                                                                                                            IntT)
                                                                                                                                          [Ident
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "v4"))),
                                                                                                                                            Lit
                                                                                                                                              (IntLit
                                                                                                                                                (int_of_num
                                                                                                                                                  1))],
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
                                                                                                                                                  3))]]]],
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
                                                                                                                                                  "Load"))))
                                                                                                                                          [],
                                                                                                                                        Lit
                                                                                                                                          (IntLit
                                                                                                                                            (int_of_num
                                                                                                                                              3)),
                                                                                                                                        Con
                                                                                                                                          (some
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "Addr"))))
                                                                                                                                          [App
                                                                                                                                              (Arith
                                                                                                                                                ast.Add
                                                                                                                                                IntT)
                                                                                                                                              [Ident
                                                                                                                                                  («namespace».Short
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        "v4"))),
                                                                                                                                                Lit
                                                                                                                                                  (IntLit
                                                                                                                                                    (int_of_num
                                                                                                                                                      2))],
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
                                                                                                                                                            "Lsr")))))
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
                                                                                                                                                          0)),
                                                                                                                                                    App
                                                                                                                                                      (Arith
                                                                                                                                                        ast.Add
                                                                                                                                                        IntT)
                                                                                                                                                      [Ident
                                                                                                                                                          («namespace».Short
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "v4"))),
                                                                                                                                                        Lit
                                                                                                                                                          (IntLit
                                                                                                                                                            (int_of_num
                                                                                                                                                              2))],
                                                                                                                                                    Con
                                                                                                                                                      (some
                                                                                                                                                        («namespace».Short
                                                                                                                                                          (implode
                                                                                                                                                            (lit
                                                                                                                                                              "Reg_1"))))
                                                                                                                                                      [App
                                                                                                                                                          (Arith
                                                                                                                                                            ast.Add
                                                                                                                                                            IntT)
                                                                                                                                                          [Ident
                                                                                                                                                              («namespace».Short
                                                                                                                                                                (implode
                                                                                                                                                                  (lit
                                                                                                                                                                    "v4"))),
                                                                                                                                                            Lit
                                                                                                                                                              (IntLit
                                                                                                                                                                (int_of_num
                                                                                                                                                                  2))]]]]],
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
                                                                                                                                                                          "asm_arch_bytes")))),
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
                                                                                                                                                              "Mem"))))
                                                                                                                                                      [Con
                                                                                                                                                          (some
                                                                                                                                                            («namespace».Short
                                                                                                                                                              (implode
                                                                                                                                                                (lit
                                                                                                                                                                  "Load"))))
                                                                                                                                                          [],
                                                                                                                                                        Lit
                                                                                                                                                          (IntLit
                                                                                                                                                            (int_of_num
                                                                                                                                                              4)),
                                                                                                                                                        Con
                                                                                                                                                          (some
                                                                                                                                                            («namespace».Short
                                                                                                                                                              (implode
                                                                                                                                                                (lit
                                                                                                                                                                  "Addr"))))
                                                                                                                                                          [Lit
                                                                                                                                                              (IntLit
                                                                                                                                                                (int_of_num
                                                                                                                                                                  0)),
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
                                                                                                                                                                          "Add"))))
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
                                                                                                                                                                                  "asm_arch_bytes")))),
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
                                                                                                                                                                      "Mem"))))
                                                                                                                                                              [Con
                                                                                                                                                                  (some
                                                                                                                                                                    («namespace».Short
                                                                                                                                                                      (implode
                                                                                                                                                                        (lit
                                                                                                                                                                          "Load"))))
                                                                                                                                                                  [],
                                                                                                                                                                Lit
                                                                                                                                                                  (IntLit
                                                                                                                                                                    (int_of_num
                                                                                                                                                                      6)),
                                                                                                                                                                Con
                                                                                                                                                                  (some
                                                                                                                                                                    («namespace».Short
                                                                                                                                                                      (implode
                                                                                                                                                                        (lit
                                                                                                                                                                          "Addr"))))
                                                                                                                                                                  [Lit
                                                                                                                                                                      (IntLit
                                                                                                                                                                        (int_of_num
                                                                                                                                                                          0)),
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
                                                                                                                                                                                  "Add"))))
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
                                                                                                                                                                                          "asm_arch_bytes")))),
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
                                                                                                                                                                              "Mem"))))
                                                                                                                                                                      [Con
                                                                                                                                                                          (some
                                                                                                                                                                            («namespace».Short
                                                                                                                                                                              (implode
                                                                                                                                                                                (lit
                                                                                                                                                                                  "Load"))))
                                                                                                                                                                          [],
                                                                                                                                                                        Lit
                                                                                                                                                                          (IntLit
                                                                                                                                                                            (int_of_num
                                                                                                                                                                              7)),
                                                                                                                                                                        Con
                                                                                                                                                                          (some
                                                                                                                                                                            («namespace».Short
                                                                                                                                                                              (implode
                                                                                                                                                                                (lit
                                                                                                                                                                                  "Addr"))))
                                                                                                                                                                          [Lit
                                                                                                                                                                              (IntLit
                                                                                                                                                                                (int_of_num
                                                                                                                                                                                  0)),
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
                                                                                                                                                                                          "Add"))))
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
                                                                                                                                                                                                  "asm_arch_bytes")))),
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
                                                                                                                                                                                      "Mem"))))
                                                                                                                                                                              [Con
                                                                                                                                                                                  (some
                                                                                                                                                                                    («namespace».Short
                                                                                                                                                                                      (implode
                                                                                                                                                                                        (lit
                                                                                                                                                                                          "Load"))))
                                                                                                                                                                                  [],
                                                                                                                                                                                Lit
                                                                                                                                                                                  (IntLit
                                                                                                                                                                                    (int_of_num
                                                                                                                                                                                      1)),
                                                                                                                                                                                Con
                                                                                                                                                                                  (some
                                                                                                                                                                                    («namespace».Short
                                                                                                                                                                                      (implode
                                                                                                                                                                                        (lit
                                                                                                                                                                                          "Addr"))))
                                                                                                                                                                                  [Lit
                                                                                                                                                                                      (IntLit
                                                                                                                                                                                        (int_of_num
                                                                                                                                                                                          0)),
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
                                                                                                                                                                                                "stack_remove_init_memory"))),
                                                                                                                                                                                        Ident
                                                                                                                                                                                          («namespace».Short
                                                                                                                                                                                            (implode
                                                                                                                                                                                              (lit
                                                                                                                                                                                                "v2")))],
                                                                                                                                                                                    Ident
                                                                                                                                                                                      («namespace».Short
                                                                                                                                                                                        (implode
                                                                                                                                                                                          (lit
                                                                                                                                                                                            "v4")))],
                                                                                                                                                                                App
                                                                                                                                                                                  Opapp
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
                                                                                                                                                                                                  "map")))),
                                                                                                                                                                                        App
                                                                                                                                                                                          Opapp
                                                                                                                                                                                          [App
                                                                                                                                                                                              Opapp
                                                                                                                                                                                              [Ident
                                                                                                                                                                                                  («namespace».Short
                                                                                                                                                                                                    (implode
                                                                                                                                                                                                      (lit
                                                                                                                                                                                                        "stack_remove_store_init"))),
                                                                                                                                                                                                Ident
                                                                                                                                                                                                  («namespace».Short
                                                                                                                                                                                                    (implode
                                                                                                                                                                                                      (lit
                                                                                                                                                                                                        "v3")))],
                                                                                                                                                                                            Ident
                                                                                                                                                                                              («namespace».Short
                                                                                                                                                                                                (implode
                                                                                                                                                                                                  (lit
                                                                                                                                                                                                    "v4")))]],
                                                                                                                                                                                    App
                                                                                                                                                                                      Opapp
                                                                                                                                                                                      [Ident
                                                                                                                                                                                          («namespace».Long
                                                                                                                                                                                            (implode
                                                                                                                                                                                              (lit
                                                                                                                                                                                                "List"))
                                                                                                                                                                                            («namespace».Short
                                                                                                                                                                                              (implode
                                                                                                                                                                                                (lit
                                                                                                                                                                                                  "rev")))),
                                                                                                                                                                                        Ident
                                                                                                                                                                                          («namespace».Short
                                                                                                                                                                                            (implode
                                                                                                                                                                                              (lit
                                                                                                                                                                                                "stack_remove_store_list")))]]],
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
                                                                                                                                                                                          "Locvalue"))))
                                                                                                                                                                                  [Lit
                                                                                                                                                                                      (IntLit
                                                                                                                                                                                        (int_of_num
                                                                                                                                                                                          0)),
                                                                                                                                                                                    Lit
                                                                                                                                                                                      (IntLit
                                                                                                                                                                                        (int_of_num
                                                                                                                                                                                          1)),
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
                                                                                                                                                                                  []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]])))))

/- HOL4: from_stackProg_env_71 = write «stack_remove_init_code» stack_remove_init_code_v from_stackProg_env_70 -/
def from_stackProg_env_71 : sem_env v :=
  write (implode (lit "stack_remove_init_code")) stack_remove_init_code_v from_stackProg_env_70

/- HOL4: stack_remove_init_stubs_v =
  Closure (merge_env from_stackProg_env_71 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (Fun «v4»
          (Fun «v3»
             (Fun «v5»
                (Con (SOME (Short «::»))
                   [Con NONE
                      [Lit (IntLit 0);
                       Con NONE
                         [Con (SOME (Short «Seq»))
                            [App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp [Var (Short «stack_remove_init_code»); Var (Short «v1»)];
                                      Var (Short «v2»)]; Var (Short «v4»)]; Var (Short «v3»)];
                             Con (SOME (Short «Call_1»))
                               [Con (SOME (Short «None»)) []; Con (SOME (Short «Inl»)) [Var (Short «v5»)];
                                Con (SOME (Short «None»)) []]];
                          Con (SOME (Long «explorerProg» (Short «Metadata»)))
                            [Lit (StrLit «_Init»);
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Stub»))) []; Con (SOME (Short «[]»)) []]]]];
                    Con (SOME (Short «::»))
                      [Con NONE
                         [Lit (IntLit 1);
                          Con NONE
                            [App Opapp [Var (Short «stack_remove_halt_inst»); Lit (IntLit 0)];
                             Con (SOME (Long «explorerProg» (Short «Metadata»)))
                               [Lit (StrLit «_Halt0»);
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Stub»))) []; Con (SOME (Short «[]»)) []]]]];
                       Con (SOME (Short «::»))
                         [Con NONE
                            [Lit (IntLit 2);
                             Con NONE
                               [App Opapp [Var (Short «stack_remove_halt_inst»); Lit (IntLit 2)];
                                Con (SOME (Long «explorerProg» (Short «Metadata»)))
                                  [Lit (StrLit «_Halt2»);
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «Stub»))) []; Con (SOME (Short «[]»)) []]]]];
                          Con (SOME (Short «[]»)) []]]]))))) -/
def stack_remove_init_stubs_v : v :=
  Closure (merge_env from_stackProg_env_71 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v4"))
        (Fun (implode (lit "v3"))
          (Fun (implode (lit "v5"))
            (Con (some («namespace».Short (implode (lit "::"))))
              [Con none
                  [Lit (IntLit (int_of_num 0)),
                    Con none
                      [Con (some («namespace».Short (implode (lit "Seq"))))
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "stack_remove_init_code"))),
                                            Ident («namespace».Short (implode (lit "v1")))],
                                        Ident («namespace».Short (implode (lit "v2")))],
                                    Ident («namespace».Short (implode (lit "v4")))],
                                Ident («namespace».Short (implode (lit "v3")))],
                            Con (some («namespace».Short (implode (lit "Call_1"))))
                              [Con (some («namespace».Short (implode (lit "None")))) [],
                                Con (some («namespace».Short (implode (lit "Inl"))))
                                  [Ident («namespace».Short (implode (lit "v5")))],
                                Con (some («namespace».Short (implode (lit "None")))) []]],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Metadata")))))
                          [Lit (StrLit (implode (lit "_Init"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Stub")))))
                                  [],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con none
                      [Lit (IntLit (int_of_num 1)),
                        Con none
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "stack_remove_halt_inst"))),
                                Lit (IntLit (int_of_num 0))],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Metadata")))))
                              [Lit (StrLit (implode (lit "_Halt0"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Stub")))))
                                      [],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con none
                          [Lit (IntLit (int_of_num 2)),
                            Con none
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "stack_remove_halt_inst"))),
                                    Lit (IntLit (int_of_num 2))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Metadata")))))
                                  [Lit (StrLit (implode (lit "_Halt2"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Stub")))))
                                          [],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]])))))

/- HOL4: from_stackProg_env_72 = write «stack_remove_init_stubs» stack_remove_init_stubs_v from_stackProg_env_71 -/
def from_stackProg_env_72 : sem_env v :=
  write (implode (lit "stack_remove_init_stubs")) stack_remove_init_stubs_v from_stackProg_env_71

/- HOL4: stack_remove_compile_v =
  Closure (merge_env from_stackProg_env_72 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v3»
       (Fun «v6»
          (Fun «v2»
             (Fun «v5»
                (Fun «v4»
                   (Fun «v8»
                      (Fun «v7»
                         (App ListAppend
                            [App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «stack_remove_init_stubs»); Var (Short «v1»)];
                                         Var (Short «v2»)]; Var (Short «v5»)]; Var (Short «v4»)]; Var (Short «v8»)];
                             App Opapp
                               [App Opapp
                                  [Var (Long «List» (Short «map»));
                                   App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «stack_remove_prog_comp»); Var (Short «v1»)];
                                            Var (Short «v3»)]; Var (Short «v6»)]; Var (Short «v4»)]]; Var (Short «v7»)]])))))))) -/
def stack_remove_compile_v : v :=
  Closure (merge_env from_stackProg_env_72 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v6"))
        (Fun (implode (lit "v2"))
          (Fun (implode (lit "v5"))
            (Fun (implode (lit "v4"))
              (Fun (implode (lit "v8"))
                (Fun (implode (lit "v7"))
                  (App ListAppend
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "stack_remove_init_stubs"))),
                                          Ident («namespace».Short (implode (lit "v1")))],
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  Ident («namespace».Short (implode (lit "v5")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v8")))],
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
                                      Ident («namespace».Short (implode (lit "v6")))],
                                  Ident («namespace».Short (implode (lit "v4")))]],
                          Ident («namespace».Short (implode (lit "v7")))]]))))))))

/- HOL4: from_stackProg_env_73 = write «stack_remove_compile» stack_remove_compile_v from_stackProg_env_72 -/
def from_stackProg_env_73 : sem_env v :=
  write (implode (lit "stack_remove_compile")) stack_remove_compile_v from_stackProg_env_72

/- HOL4: misc_tlookup_v =
  Closure (merge_env from_stackProg_env_73 (merge_env from_labProg_env_280 init_env)) «v3»
    (Fun «v2»
       (Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v2»)]; Var (Short «v3»)])
          [(Pcon (SOME (Short «None»)) [],Var (Short «v2»)); (Pcon (SOME (Short «Some»)) [Pvar «v1»],Var (Short «v1»))])) -/
def misc_tlookup_v : v :=
  Closure (merge_env from_stackProg_env_73 (merge_env from_labProg_env_280 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (Mat
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                Ident («namespace».Short (implode (lit "v2")))],
            Ident («namespace».Short (implode (lit "v3")))])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [], Ident («namespace».Short (implode (lit "v2")))),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
            Ident («namespace».Short (implode (lit "v1"))))]))

/- HOL4: from_stackProg_env_74 = write «misc_tlookup» misc_tlookup_v from_stackProg_env_73 -/
def from_stackProg_env_74 : sem_env v :=
  write (implode (lit "misc_tlookup")) misc_tlookup_v from_stackProg_env_73

/- HOL4: stack_names_ri_find_name_v =
  Closure (merge_env from_stackProg_env_74 (merge_env from_labProg_env_280 init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Reg_1»)) [Pvar «v1»],
            Con (SOME (Short «Reg_1»))
              [App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v3»)]; Var (Short «v1»)]]);
           (Pcon (SOME (Short «Imm_1»)) [Pvar «v2»],Con (SOME (Short «Imm_1»)) [Var (Short «v2»)])])) -/
def stack_names_ri_find_name_v : v :=
  Closure (merge_env from_stackProg_env_74 (merge_env from_labProg_env_280 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Reg_1"))))
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                        Ident («namespace».Short (implode (lit "v3")))],
                    Ident («namespace».Short (implode (lit "v1")))]]),
          (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v2"))],
            Con (some («namespace».Short (implode (lit "Imm_1")))) [Ident («namespace».Short (implode (lit "v2")))])]))

/- HOL4: from_stackProg_env_75 = write «stack_names_ri_find_name» stack_names_ri_find_name_v from_stackProg_env_74 -/
def from_stackProg_env_75 : sem_env v :=
  write (implode (lit "stack_names_ri_find_name")) stack_names_ri_find_name_v from_stackProg_env_74

/- HOL4: stack_names_inst_find_name_v =
  Closure (merge_env from_stackProg_env_75 (merge_env from_labProg_env_280 init_env)) «v92»
    (Fun «v93»
       (Mat (Var (Short «v93»))
          [(Pcon (SOME (Short «Skip»)) [],Con (SOME (Short «Skip»)) []);
           (Pcon (SOME (Short «Const_1»)) [Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Const_1»))
              [App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v2»)];
               Var (Short «v1»)]);
           (Pcon (SOME (Short «Arith»)) [Pvar «v43»],
            Mat (Var (Short «v43»))
              [(Pcon (SOME (Short «Binop»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
                Con (SOME (Short «Arith»))
                  [Con (SOME (Short «Binop»))
                     [Var (Short «v6»);
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v5»)];
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v4»)];
                      App Opapp
                        [App Opapp [Var (Short «stack_names_ri_find_name»); Var (Short «v92»)]; Var (Short «v3»)]]]);
               (Pcon (SOME (Short «Shift_1»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»],
                Con (SOME (Short «Arith»))
                  [Con (SOME (Short «Shift_1»))
                     [Var (Short «v10»);
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v9»)];
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v8»)];
                      App Opapp
                        [App Opapp [Var (Short «stack_names_ri_find_name»); Var (Short «v92»)]; Var (Short «v7»)]]]);
               (Pcon (SOME (Short «Div_1»)) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
                Con (SOME (Short «Arith»))
                  [Con (SOME (Short «Div_1»))
                     [App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v13»)];
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v12»)];
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v11»)]]]);
               (Pcon (SOME (Short «Longmul»)) [Pvar «v17»; Pvar «v16»; Pvar «v15»; Pvar «v14»],
                Con (SOME (Short «Arith»))
                  [Con (SOME (Short «Longmul»))
                     [App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v17»)];
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v16»)];
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v15»)];
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v14»)]]]);
               (Pcon (SOME (Short «Longdiv»)) [Pvar «v22»; Pvar «v21»; Pvar «v20»; Pvar «v19»; Pvar «v18»],
                Con (SOME (Short «Arith»))
                  [Con (SOME (Short «Longdiv»))
                     [App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v22»)];
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v21»)];
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v20»)];
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v19»)];
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v18»)]]]);
               (Pcon (SOME (Short «Addcarry»)) [Pvar «v26»; Pvar «v25»; Pvar «v24»; Pvar «v23»],
                Con (SOME (Short «Arith»))
                  [Con (SOME (Short «Addcarry»))
                     [App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v26»)];
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v25»)];
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v24»)];
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v23»)]]]);
               (Pcon (SOME (Short «Addoverflow»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»],
                Con (SOME (Short «Arith»))
                  [Con (SOME (Short «Addoverflow»))
                     [App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v30»)];
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v29»)];
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v28»)];
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v27»)]]]);
               (Pcon (SOME (Short «Suboverflow»)) [Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»],
                Con (SOME (Short «Arith»))
                  [Con (SOME (Short «Suboverflow»))
                     [App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v34»)];
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v33»)];
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v32»)];
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v31»)]]]);
               (Pcon (SOME (Short «Imul»)) [Pvar «v38»; Pvar «v37»; Pvar «v36»; Pvar «v35»],
                Con (SOME (Short «Arith»))
                  [Con (SOME (Short «Imul»))
                     [App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v38»)];
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v37»)];
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v36»)];
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v35»)]]]);
               (Pcon (SOME (Short «Idiv»)) [Pvar «v42»; Pvar «v41»; Pvar «v40»; Pvar «v39»],
                Con (SOME (Short «Arith»))
                  [Con (SOME (Short «Idiv»))
                     [App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v42»)];
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v41»)];
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v40»)];
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v39»)]]])]);
           (Pcon (SOME (Short «Mem»)) [Pvar «v48»; Pvar «v47»; Pvar «v46»],
            Mat (Var (Short «v46»))
              [(Pcon (SOME (Short «Addr»)) [Pvar «v45»; Pvar «v44»],
                Con (SOME (Short «Mem»))
                  [Var (Short «v48»);
                   App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v47»)];
                   Con (SOME (Short «Addr»))
                     [App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v45»)];
                      Var (Short «v44»)]])]);
           (Pcon (SOME (Short «Fp»)) [Pvar «v91»],
            Mat (Var (Short «v91»))
              [(Pcon (SOME (Short «Fpless»)) [Pvar «v51»; Pvar «v50»; Pvar «v49»],
                Con (SOME (Short «Fp»))
                  [Con (SOME (Short «Fpless»))
                     [App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v51»)];
                      Var (Short «v50»); Var (Short «v49»)]]);
               (Pcon (SOME (Short «Fplessequal»)) [Pvar «v54»; Pvar «v53»; Pvar «v52»],
                Con (SOME (Short «Fp»))
                  [Con (SOME (Short «Fplessequal»))
                     [App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v54»)];
                      Var (Short «v53»); Var (Short «v52»)]]);
               (Pcon (SOME (Short «Fpequal»)) [Pvar «v57»; Pvar «v56»; Pvar «v55»],
                Con (SOME (Short «Fp»))
                  [Con (SOME (Short «Fpequal»))
                     [App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v57»)];
                      Var (Short «v56»); Var (Short «v55»)]]);
               (Pcon (SOME (Short «Fpabs»)) [Pvar «v59»; Pvar «v58»],
                Con (SOME (Short «Fp»)) [Con (SOME (Short «Fpabs»)) [Var (Short «v59»); Var (Short «v58»)]]);
               (Pcon (SOME (Short «Fpneg»)) [Pvar «v61»; Pvar «v60»],
                Con (SOME (Short «Fp»)) [Con (SOME (Short «Fpneg»)) [Var (Short «v61»); Var (Short «v60»)]]);
               (Pcon (SOME (Short «Fpsqrt»)) [Pvar «v63»; Pvar «v62»],
                Con (SOME (Short «Fp»)) [Con (SOME (Short «Fpsqrt»)) [Var (Short «v63»); Var (Short «v62»)]]);
               (Pcon (SOME (Short «Fpadd»)) [Pvar «v66»; Pvar «v65»; Pvar «v64»],
                Con (SOME (Short «Fp»))
                  [Con (SOME (Short «Fpadd»)) [Var (Short «v66»); Var (Short «v65»); Var (Short «v64»)]]);
               (Pcon (SOME (Short «Fpsub»)) [Pvar «v69»; Pvar «v68»; Pvar «v67»],
                Con (SOME (Short «Fp»))
                  [Con (SOME (Short «Fpsub»)) [Var (Short «v69»); Var (Short «v68»); Var (Short «v67»)]]);
               (Pcon (SOME (Short «Fpmul»)) [Pvar «v72»; Pvar «v71»; Pvar «v70»],
                Con (SOME (Short «Fp»))
                  [Con (SOME (Short «Fpmul»)) [Var (Short «v72»); Var (Short «v71»); Var (Short «v70»)]]);
               (Pcon (SOME (Short «Fpdiv»)) [Pvar «v75»; Pvar «v74»; Pvar «v73»],
                Con (SOME (Short «Fp»))
                  [Con (SOME (Short «Fpdiv»)) [Var (Short «v75»); Var (Short «v74»); Var (Short «v73»)]]);
               (Pcon (SOME (Short «Fpfma»)) [Pvar «v78»; Pvar «v77»; Pvar «v76»],
                Con (SOME (Short «Fp»))
                  [Con (SOME (Short «Fpfma»)) [Var (Short «v78»); Var (Short «v77»); Var (Short «v76»)]]);
               (Pcon (SOME (Short «Fpmov»)) [Pvar «v80»; Pvar «v79»],
                Con (SOME (Short «Fp»)) [Con (SOME (Short «Fpmov»)) [Var (Short «v80»); Var (Short «v79»)]]);
               (Pcon (SOME (Short «Fpmovtoreg»)) [Pvar «v83»; Pvar «v82»; Pvar «v81»],
                Con (SOME (Short «Fp»))
                  [Con (SOME (Short «Fpmovtoreg»))
                     [App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v83»)];
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v82»)];
                      Var (Short «v81»)]]);
               (Pcon (SOME (Short «Fpmovfromreg»)) [Pvar «v86»; Pvar «v85»; Pvar «v84»],
                Con (SOME (Short «Fp»))
                  [Con (SOME (Short «Fpmovfromreg»))
                     [Var (Short «v86»);
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v85»)];
                      App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v92»)]; Var (Short «v84»)]]]);
               (Pcon (SOME (Short «Fptoint»)) [Pvar «v88»; Pvar «v87»],
                Con (SOME (Short «Fp»)) [Con (SOME (Short «Fptoint»)) [Var (Short «v88»); Var (Short «v87»)]]);
               (Pcon (SOME (Short «Fpfromint»)) [Pvar «v90»; Pvar «v89»],
                Con (SOME (Short «Fp»)) [Con (SOME (Short «Fpfromint»)) [Var (Short «v90»); Var (Short «v89»)]])])])) -/
def stack_names_inst_find_name_v : v :=
  Closure (merge_env from_stackProg_env_75 (merge_env from_labProg_env_280 init_env)) (implode (lit "v92"))
    (Fun (implode (lit "v93"))
      (Mat (Ident («namespace».Short (implode (lit "v93"))))
        [(Pcon (some («namespace».Short (implode (lit "Skip")))) [],
            Con (some («namespace».Short (implode (lit "Skip")))) []),
          (Pcon (some («namespace».Short (implode (lit "Const_1"))))
              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Const_1"))))
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                        Ident («namespace».Short (implode (lit "v92")))],
                    Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))]),
          (Pcon (some («namespace».Short (implode (lit "Arith")))) [Pvar (implode (lit "v43"))],
            Mat (Ident («namespace».Short (implode (lit "v43"))))
              [(Pcon (some («namespace».Short (implode (lit "Binop"))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                      Pvar (implode (lit "v3"))],
                  Con (some («namespace».Short (implode (lit "Arith"))))
                    [Con (some («namespace».Short (implode (lit "Binop"))))
                        [Ident («namespace».Short (implode (lit "v6"))),
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v5")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "stack_names_ri_find_name"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v3")))]]]),
                (Pcon (some («namespace».Short (implode (lit "Shift_1"))))
                    [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                      Pvar (implode (lit "v7"))],
                  Con (some («namespace».Short (implode (lit "Arith"))))
                    [Con (some («namespace».Short (implode (lit "Shift_1"))))
                        [Ident («namespace».Short (implode (lit "v10"))),
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v9")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v8")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "stack_names_ri_find_name"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v7")))]]]),
                (Pcon (some («namespace».Short (implode (lit "Div_1"))))
                    [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                  Con (some («namespace».Short (implode (lit "Arith"))))
                    [Con (some («namespace».Short (implode (lit "Div_1"))))
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v13")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v12")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v11")))]]]),
                (Pcon (some («namespace».Short (implode (lit "Longmul"))))
                    [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15")),
                      Pvar (implode (lit "v14"))],
                  Con (some («namespace».Short (implode (lit "Arith"))))
                    [Con (some («namespace».Short (implode (lit "Longmul"))))
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v17")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v16")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v15")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v14")))]]]),
                (Pcon (some («namespace».Short (implode (lit "Longdiv"))))
                    [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20")),
                      Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                  Con (some («namespace».Short (implode (lit "Arith"))))
                    [Con (some («namespace».Short (implode (lit "Longdiv"))))
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v22")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v21")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v20")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v19")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v18")))]]]),
                (Pcon (some («namespace».Short (implode (lit "Addcarry"))))
                    [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24")),
                      Pvar (implode (lit "v23"))],
                  Con (some («namespace».Short (implode (lit "Arith"))))
                    [Con (some («namespace».Short (implode (lit "Addcarry"))))
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v26")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v25")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v24")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v23")))]]]),
                (Pcon (some («namespace».Short (implode (lit "Addoverflow"))))
                    [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28")),
                      Pvar (implode (lit "v27"))],
                  Con (some («namespace».Short (implode (lit "Arith"))))
                    [Con (some («namespace».Short (implode (lit "Addoverflow"))))
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v30")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v29")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v28")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v27")))]]]),
                (Pcon (some («namespace».Short (implode (lit "Suboverflow"))))
                    [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32")),
                      Pvar (implode (lit "v31"))],
                  Con (some («namespace».Short (implode (lit "Arith"))))
                    [Con (some («namespace».Short (implode (lit "Suboverflow"))))
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v34")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v33")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v32")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v31")))]]]),
                (Pcon (some («namespace».Short (implode (lit "Imul"))))
                    [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36")),
                      Pvar (implode (lit "v35"))],
                  Con (some («namespace».Short (implode (lit "Arith"))))
                    [Con (some («namespace».Short (implode (lit "Imul"))))
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v38")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v37")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v36")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v35")))]]]),
                (Pcon (some («namespace».Short (implode (lit "Idiv"))))
                    [Pvar (implode (lit "v42")), Pvar (implode (lit "v41")), Pvar (implode (lit "v40")),
                      Pvar (implode (lit "v39"))],
                  Con (some («namespace».Short (implode (lit "Arith"))))
                    [Con (some («namespace».Short (implode (lit "Idiv"))))
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v42")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v41")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v40")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v39")))]]])]),
          (Pcon (some («namespace».Short (implode (lit "Mem"))))
              [Pvar (implode (lit "v48")), Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
            Mat (Ident («namespace».Short (implode (lit "v46"))))
              [(Pcon (some («namespace».Short (implode (lit "Addr"))))
                    [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                  Con (some («namespace».Short (implode (lit "Mem"))))
                    [Ident («namespace».Short (implode (lit "v48"))),
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                              Ident («namespace».Short (implode (lit "v92")))],
                          Ident («namespace».Short (implode (lit "v47")))],
                      Con (some («namespace».Short (implode (lit "Addr"))))
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v45")))],
                          Ident («namespace».Short (implode (lit "v44")))]])]),
          (Pcon (some («namespace».Short (implode (lit "Fp")))) [Pvar (implode (lit "v91"))],
            Mat (Ident («namespace».Short (implode (lit "v91"))))
              [(Pcon (some («namespace».Short (implode (lit "Fpless"))))
                    [Pvar (implode (lit "v51")), Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fpless"))))
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v51")))],
                          Ident («namespace».Short (implode (lit "v50"))),
                          Ident («namespace».Short (implode (lit "v49")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fplessequal"))))
                    [Pvar (implode (lit "v54")), Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fplessequal"))))
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v54")))],
                          Ident («namespace».Short (implode (lit "v53"))),
                          Ident («namespace».Short (implode (lit "v52")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fpequal"))))
                    [Pvar (implode (lit "v57")), Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fpequal"))))
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v57")))],
                          Ident («namespace».Short (implode (lit "v56"))),
                          Ident («namespace».Short (implode (lit "v55")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fpabs"))))
                    [Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fpabs"))))
                        [Ident («namespace».Short (implode (lit "v59"))),
                          Ident («namespace».Short (implode (lit "v58")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fpneg"))))
                    [Pvar (implode (lit "v61")), Pvar (implode (lit "v60"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fpneg"))))
                        [Ident («namespace».Short (implode (lit "v61"))),
                          Ident («namespace».Short (implode (lit "v60")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fpsqrt"))))
                    [Pvar (implode (lit "v63")), Pvar (implode (lit "v62"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fpsqrt"))))
                        [Ident («namespace».Short (implode (lit "v63"))),
                          Ident («namespace».Short (implode (lit "v62")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fpadd"))))
                    [Pvar (implode (lit "v66")), Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fpadd"))))
                        [Ident («namespace».Short (implode (lit "v66"))),
                          Ident («namespace».Short (implode (lit "v65"))),
                          Ident («namespace».Short (implode (lit "v64")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fpsub"))))
                    [Pvar (implode (lit "v69")), Pvar (implode (lit "v68")), Pvar (implode (lit "v67"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fpsub"))))
                        [Ident («namespace».Short (implode (lit "v69"))),
                          Ident («namespace».Short (implode (lit "v68"))),
                          Ident («namespace».Short (implode (lit "v67")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fpmul"))))
                    [Pvar (implode (lit "v72")), Pvar (implode (lit "v71")), Pvar (implode (lit "v70"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fpmul"))))
                        [Ident («namespace».Short (implode (lit "v72"))),
                          Ident («namespace».Short (implode (lit "v71"))),
                          Ident («namespace».Short (implode (lit "v70")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fpdiv"))))
                    [Pvar (implode (lit "v75")), Pvar (implode (lit "v74")), Pvar (implode (lit "v73"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fpdiv"))))
                        [Ident («namespace».Short (implode (lit "v75"))),
                          Ident («namespace».Short (implode (lit "v74"))),
                          Ident («namespace».Short (implode (lit "v73")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fpfma"))))
                    [Pvar (implode (lit "v78")), Pvar (implode (lit "v77")), Pvar (implode (lit "v76"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fpfma"))))
                        [Ident («namespace».Short (implode (lit "v78"))),
                          Ident («namespace».Short (implode (lit "v77"))),
                          Ident («namespace».Short (implode (lit "v76")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fpmov"))))
                    [Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fpmov"))))
                        [Ident («namespace».Short (implode (lit "v80"))),
                          Ident («namespace».Short (implode (lit "v79")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fpmovtoreg"))))
                    [Pvar (implode (lit "v83")), Pvar (implode (lit "v82")), Pvar (implode (lit "v81"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fpmovtoreg"))))
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v83")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v82")))],
                          Ident («namespace».Short (implode (lit "v81")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fpmovfromreg"))))
                    [Pvar (implode (lit "v86")), Pvar (implode (lit "v85")), Pvar (implode (lit "v84"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fpmovfromreg"))))
                        [Ident («namespace».Short (implode (lit "v86"))),
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v85")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                                  Ident («namespace».Short (implode (lit "v92")))],
                              Ident («namespace».Short (implode (lit "v84")))]]]),
                (Pcon (some («namespace».Short (implode (lit "Fptoint"))))
                    [Pvar (implode (lit "v88")), Pvar (implode (lit "v87"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fptoint"))))
                        [Ident («namespace».Short (implode (lit "v88"))),
                          Ident («namespace».Short (implode (lit "v87")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fpfromint"))))
                    [Pvar (implode (lit "v90")), Pvar (implode (lit "v89"))],
                  Con (some («namespace».Short (implode (lit "Fp"))))
                    [Con (some («namespace».Short (implode (lit "Fpfromint"))))
                        [Ident («namespace».Short (implode (lit "v90"))),
                          Ident («namespace».Short (implode (lit "v89")))]])])]))

/- HOL4: from_stackProg_env_76 = write «stack_names_inst_find_name» stack_names_inst_find_name_v from_stackProg_env_75 -/
def from_stackProg_env_76 : sem_env v :=
  write (implode (lit "stack_names_inst_find_name")) stack_names_inst_find_name_v from_stackProg_env_75

/- HOL4: stack_names_dest_find_name_v =
  Closure (merge_env from_stackProg_env_76 (merge_env from_labProg_env_280 init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Inl»)) [Pvar «v1»],Con (SOME (Short «Inl»)) [Var (Short «v1»)]);
           (Pcon (SOME (Short «Inr»)) [Pvar «v2»],
            Con (SOME (Short «Inr»))
              [App Opapp [App Opapp [Var (Short «misc_tlookup»); Var (Short «v3»)]; Var (Short «v2»)]])])) -/
def stack_names_dest_find_name_v : v :=
  Closure (merge_env from_stackProg_env_76 (merge_env from_labProg_env_280 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Inl")))) [Ident («namespace».Short (implode (lit "v1")))]),
          (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v2"))],
            Con (some («namespace».Short (implode (lit "Inr"))))
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "misc_tlookup"))),
                        Ident («namespace».Short (implode (lit "v3")))],
                    Ident («namespace».Short (implode (lit "v2")))]])]))

/- HOL4: from_stackProg_env_77 = write «stack_names_dest_find_name» stack_names_dest_find_name_v from_stackProg_env_76 -/
def from_stackProg_env_77 : sem_env v :=
  write (implode (lit "stack_names_dest_find_name")) stack_names_dest_find_name_v from_stackProg_env_76

end from_stackProg
