import CakeML.CvTranslator.Generated.ToDataCv3
noncomputable section
open Classical
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace to_data_cv
open HOL
open asm (AddCarry AddOverflow Addr Arch32 Arch64 Arith Binop FP FPAbs FPAdd FPDiv FPEqual FPFma FPFromInt FPLess FPLessEqual FPMov FPMovFromReg FPMovToReg FPMul FPNeg FPSqrt FPSub FPToInt IDiv IMul Imm JumpReg Load16 Load32 Load8 Loc LongDiv LongMul Lower Mem NotEqual NotLess NotLower NotTest Reg Store16 Store32 Store8 SubOverflow Test addr arch_width asm binop cmp fp inst memop reg_imm)
open ast (ast_t dec opb shift test thunk_op word_size)
open backend_common (Andw BVI_Worker Metadata MustInline Orw SmallAdd SmallDiv SmallEqual SmallGreater SmallGreaterEq SmallLess SmallLessEq SmallMod SmallMult SmallSub SourceLoc Stub annotation metadata opw smallnum_op tra tuple_tag)
open backend_passes (Bvi Bvl Data Flat Source Stack Word any_prog)
open basis_cv (cv_misc_SmartAppend cv_misc_append cv_mlint_num_to_str cv_mlint_toString cv_mlstring_concat cv_mlstring_explode cv_mlstring_strcat cv_mlstring_strlen cv_mlstring_strsub cv_rich_list_MAX_LIST from_mlstring_fmap from_mlstring_mlstring_mlstring)
open bvi (LetCall)
open bvi_inline (remove_ticks_exp)
open bvi_tailrec (assoc_op decide_ty is_rec v_ty)
open bvi_tmc (CallBlock RCall call_block pure_exp)
open bvi_to_data (compile_part compile_sing)
open bvl_handle (compile_any)
open bvl_inline (let_op_sing optimise remove_ticks_sing)
open closLang (AllocGlobal BlockOp BoolNot BoolTest BoundsCheckArray BoundsCheckBit BoundsCheckBlock BoundsCheckByte Build ConcatByteVec ConfigGC ConsExtend ConstCons ConstInt ConstStr ConstWord64 Constant CopyByte CopyWord DerefBit DerefByte DerefByteVec ElemAt EqualConst FP_bop FP_cmp FP_top FP_uop FinaliseCons Fn FromList FromListByte GlobOp Global GlobalsPtr GreaterEq IntOp IsSmallnum Length LengthBlock LengthByte LengthByteVec LessEq ListAppend MemOp Mult MutCons PolyCompare PtrEqual RefArray RefByte ScanByte SetGlobal SetGlobalsPtr Smallnum Str StringCmp TagEq ThunkOp ToListByte Update UpdateBit UpdateByte UpdateCons W64 WordFromInt WordFromWord WordOp WordOpw WordShift WordShiftVar WordTest WordToInt XorByte block_op const const_part glob_op int_op mem_op pure word_op)
open clos_annotate (annotate_sing get_var)
open clos_call (closed)
open clos_known (ClosNoInline Impossible Other gO_Int gO_None gO_NullTuple globalOpt inlD_Annotate inlD_LetInline inlD_Nothing inliningDecision val_approx)
open clos_op (dest_Cons dest_Const dest_Constant dest_Op dest_Op_Nil)
open clos_to_bvl (code_for_recc_case generate_generic_app generate_partial_app_closure_fn mk_cl_call mk_const mk_label num_stubs partial_app_fn_location)
open cv_std (count_loop cv_ALL_DISTINCT cv_SNOC cv_SUM cv_count_loop cv_delete cv_findi cv_fromList cv_inter cv_isPREFIX cv_list_insert cv_list_to_num_set cv_oEL cv_subspt cv_toAList cv_toSortedAList cv_union list_mapi)
open dataLang (MakeSpace)
open data_simp (simp)
open data_space (part_space_req)
open data_to_word (Generational Simple gc_kind)
open db_vars (db_var_set)
open displayLang (Item sExp)
open ffi (ExtCall MappedRead MappedWrite SharedMem ffiname shmem_op)
open flatLang (Fun GlobalVarAlloc GlobalVarInit GlobalVarLookup Mat Pany Pas Pcon Plit Pref Pvar Src Var_local encode_ctor_tag pat_size)
open flat_pattern (compile_dec compile_pat_rhs enc_num_to_name encode_pat)
open flat_to_clos (arg1 arg2 compile_smallnum_arith compile_smallnum_test compile_unsafe_index join_strings)
open fpSem (FP_Abs FP_Add FP_Div FP_Equal FP_Fma FP_Greater FP_GreaterEqual FP_Less FP_LessEqual FP_Mul FP_Neg FP_Sqrt FP_Sub fp_bop fp_cmp_t fp_top fp_uop)
open labLang (Asm Asmi CallFFI LabAsm Section ShareMem asm_or_shmem asm_with_lab lab line sec)
open lab_to_target (shmem_info_num)
open misc (lookup_any)
open mlint (num_to_str)
open mlsexp (GrabLine str_tree)
open mlstring (implode mlstring)
open pattern_common (EmptyPos Pos position)
open pattern_comp (is_Or_row is_const_row)
open pattern_exh (RefC TagC TupC ctor)
open pattern_semantics (Conj Disj Fail Leaf LitEq PosTest TypeFail dGuard dTest dTree)
open presLang (ast_t_to_display const_part_to_display display_num_as_varn exp_to_display num_to_display string_imp tap_config)
open source_cv (from_ast_ast_dec from_ast_ast_exp from_ast_ast_lit from_ast_ast_op from_ast_ast_opb from_ast_ast_shift from_ast_ast_test from_ast_ast_thunk_op from_ast_ast_word_size from_namespace_namespace_namespace)
open source_dce (Names is_used long_names total_pat)
open source_lift_consts (KeepValue Lift LiftFunctions LiftValues lift_mode lift_tree)
open source_to_flat (Glob InfoLit InfoPrim Local NoInfo alloc_tags environment environment_generation_store environment_store glob_info next_indices var_name)
open sptree (lookup)
open stackLang (AllocSize BitmapBase BitmapBuffer BitmapBufferEnd BitmapLoad CodeBuffer CodeBufferEnd CurrHeap EndOfHeap GenStart GlobReal Globals Handler HeapLength JumpLower NextFree OtherHeap ProgStart RawCall ShMemOp StackAlloc StackFree StackGetSize StackLoad StackLoadAny StackSetSize StackStore StackStoreAny Temp TriggerGC store_name)
open wordLang (Lookup MustTerminate PtrEq ShareInst)


/- HOL4: ∀cv.
    cv_clos_interp_clos_interpreter_body cv =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv$Num 3)
         (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 1)))
            (cv$Pair
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv$Num 3)
                     (cv$Pair
                        (cv$Pair (cv$Num 10)
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 3) (cv$Num 0)))
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))) (cv$Num 0)))))
                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair
                                    (cv$Pair
                                       (cv$Pair (cv$Num 7)
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 7)
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 7)
                                                                  (cv$Pair (cv$Num 3)
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 10)
                                                                              (cv$Pair (cv$Num 3)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 5)
                                                                                       (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                                    (cv$Num 0))))
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 0)
                                                                                 (cv$Pair (cv$Num 3) (cv$Num 2)))
                                                                              (cv$Num 0))))))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 10)
                                                                     (cv$Pair (cv$Num 3)
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 4)
                                                                              (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                           (cv$Num 0)))) (cv$Num 0))))))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 10)
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv$Num 0)))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))
                                                                  (cv$Num 0))))) (cv$Num 0))))))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 7)
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 7)
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 7)
                                                                     (cv$Pair (cv$Num 3)
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 10)
                                                                                 (cv$Pair (cv$Num 3)
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 5)
                                                                                          (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                                       (cv$Num 0))))
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 0)
                                                                                    (cv$Pair (cv$Num 3) (cv$Num 2)))
                                                                                 (cv$Num 0))))))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 10)
                                                                        (cv$Pair (cv$Num 3)
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 4)
                                                                                 (cv$Pair (cv$Num 0) (cv$Num 1)))
                                                                              (cv$Num 0)))) (cv$Num 0))))))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 10)
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv$Num 1)))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))
                                                                     (cv$Num 0))))) (cv$Num 0)))))) (cv$Num 0)))
                                    (cv$Pair (cv$Num 10)
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv$Num 0)))
                                             (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 1)))
                                                (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))) (cv$Num 0)))))))))))))
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv$Num 3)
                     (cv$Pair
                        (cv$Pair (cv$Num 10)
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 2))))
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))) (cv$Num 0)))))
                        (cv$Pair
                           (cv$Pair (cv$Num 7)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 7)
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 7)
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 7)
                                                                  (cv$Pair (cv$Num 3)
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 10)
                                                                              (cv$Pair (cv$Num 3)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 5)
                                                                                       (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                                    (cv$Num 0))))
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 0)
                                                                                 (cv$Pair (cv$Num 3) (cv$Num 2)))
                                                                              (cv$Num 0))))))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 10)
                                                                     (cv$Pair (cv$Num 3)
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 4)
                                                                              (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                           (cv$Num 0)))) (cv$Num 0))))))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 10)
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv$Num 0)))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))
                                                                  (cv$Num 0))))) (cv$Num 0))))))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 7)
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 7)
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 7)
                                                                     (cv$Pair (cv$Num 3)
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 10)
                                                                                 (cv$Pair (cv$Num 3)
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 5)
                                                                                          (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                                       (cv$Num 0))))
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 0)
                                                                                    (cv$Pair (cv$Num 3) (cv$Num 2)))
                                                                                 (cv$Num 0))))))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 10)
                                                                        (cv$Pair (cv$Num 3)
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 4)
                                                                                 (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                              (cv$Num 0)))) (cv$Num 0))))))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 10)
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv$Num 1)))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))
                                                                     (cv$Num 0))))) (cv$Num 0)))))) (cv$Num 0))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 10)
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 1) (cv$Num 1))))
                                             (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))) (cv$Num 0)))))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 10)
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv$Num 0)))
                                                (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))) (cv$Num 0)))))
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 10)
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 4)
                                                            (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 2) (cv$Num 1))))
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))
                                                            (cv$Num 0)))))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 10)
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 10)
                                                                  (cv$Pair (cv$Num 3)
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 4)
                                                                           (cv$Pair (cv$Num 1) (cv$Num 0)))
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 0)
                                                                              (cv$Pair (cv$Num 3) (cv$Num 0)))
                                                                           (cv$Num 0))))) (cv$Num 0)))))
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 10)
                                                               (cv$Pair (cv$Num 3)
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 4)
                                                                        (cv$Pair (cv$Num 2)
                                                                           (cv$Pair (cv$Num 0) (cv$Num 1))))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv$Pair (cv$Num 3) (cv$Num 0))) (cv$Num 0)))))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 9)
                                                                  (cv$Pair (cv$Num 0)
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv$Pair
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 1)
                                                                                    (cv$Pair (cv$Num 8)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 0) (cv$Num 0))
                                                                                          (cv$Pair (cv$Num 0)
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Pair (cv$Num 1)
                                                                                                   (cv_clos_interp_clos_interp_el
                                                                                                      (cv$Num 0))))))))
                                                                                 (cv$Num 0))
                                                                              (cv$Pair (cv$Num 7)
                                                                                 (cv$Pair (cv$Num 3)
                                                                                    (cv$Pair (cv$Num 0)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 7)
                                                                                             (cv$Pair (cv$Num 3)
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv$Pair
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 0)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 3)
                                                                                                            (cv$Num 0)))
                                                                                                      (cv$Pair
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 10)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 3)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        4)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           1)
                                                                                                                        (cv$Num
                                                                                                                           0)))
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           0)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              3)
                                                                                                                           (cv$Num
                                                                                                                              1)))
                                                                                                                     (cv$Num
                                                                                                                        0)))))
                                                                                                         (cv$Num 0))))))
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Pair (cv$Num 3)
                                                                                                   (cv$Num 3)))
                                                                                             (cv$Num 0)))))))))))
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv$Pair (cv$Num 3)
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 10)
                                                                           (cv$Pair (cv$Num 3)
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 4)
                                                                                    (cv$Pair (cv$Num 2)
                                                                                       (cv$Pair (cv$Num 1) (cv$Num 2))))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 0)
                                                                                       (cv$Pair (cv$Num 3) (cv$Num 0)))
                                                                                    (cv$Num 0)))))
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 2)
                                                                              (cv$Pair (cv$Num 3)
                                                                                 (cv$Pair
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 7)
                                                                                          (cv$Pair (cv$Num 3)
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Pair
                                                                                                   (cv$Pair (cv$Num 7)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 3)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 0)
                                                                                                            (cv$Pair
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     7)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        3)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           0)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 10)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    3)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          5)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             0)
                                                                                                                                          (cv$Num
                                                                                                                                             0)))
                                                                                                                                    (cv$Num
                                                                                                                                       0))))
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    0)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       3)
                                                                                                                                    (cv$Num
                                                                                                                                       2)))
                                                                                                                              (cv$Num
                                                                                                                                 0))))))
                                                                                                               (cv$Pair
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        10)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           3)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 4)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    0)
                                                                                                                                 (cv$Num
                                                                                                                                    1)))
                                                                                                                           (cv$Num
                                                                                                                              0))))
                                                                                                                  (cv$Num
                                                                                                                     0))))))
                                                                                                   (cv$Pair
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 10)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 3)
                                                                                                            (cv$Pair
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     4)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        1)
                                                                                                                     (cv$Num
                                                                                                                        0)))
                                                                                                               (cv$Pair
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        0)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           3)
                                                                                                                        (cv$Num
                                                                                                                           0)))
                                                                                                                  (cv$Num
                                                                                                                     0)))))
                                                                                                      (cv$Num 0))))))
                                                                                       (cv$Num 0))
                                                                                    (cv$Pair (cv$Num 7)
                                                                                       (cv$Pair (cv$Num 3)
                                                                                          (cv$Pair (cv$Num 0)
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 7)
                                                                                                   (cv$Pair (cv$Num 3)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 0)
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 7)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     3)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        0)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              10)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 3)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       5)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          0)
                                                                                                                                       (cv$Num
                                                                                                                                          0)))
                                                                                                                                 (cv$Num
                                                                                                                                    0))))
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 10)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    3)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          4)
                                                                                                                                       (cv$Num
                                                                                                                                          11))
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             0)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                3)
                                                                                                                                             (cv$Num
                                                                                                                                                3)))
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                0)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   3)
                                                                                                                                                (cv$Num
                                                                                                                                                   0)))
                                                                                                                                          (cv$Num
                                                                                                                                             0))))))
                                                                                                                           (cv$Num
                                                                                                                              0))))))
                                                                                                            (cv$Pair
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     10)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        3)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              4)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 0)
                                                                                                                              (cv$Num
                                                                                                                                 0)))
                                                                                                                        (cv$Num
                                                                                                                           0))))
                                                                                                               (cv$Num 0))))))
                                                                                                (cv$Pair
                                                                                                   (cv$Pair (cv$Num 10)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 3)
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 4)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     1)
                                                                                                                  (cv$Num
                                                                                                                     1)))
                                                                                                            (cv$Pair
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     0)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        3)
                                                                                                                     (cv$Num
                                                                                                                        1)))
                                                                                                               (cv$Num 0)))))
                                                                                                   (cv$Num 0)))))))))
                                                                           (cv$Pair (cv$Num 1)
                                                                              (cv$Pair (cv$Num 3)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 10)
                                                                                       (cv$Pair (cv$Num 3)
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 4)
                                                                                                (cv$Pair (cv$Num 2)
                                                                                                   (cv$Pair (cv$Num 2)
                                                                                                      (cv$Num 2))))
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv$Pair (cv$Num 3)
                                                                                                      (cv$Num 0)))
                                                                                                (cv$Num 0)))))
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 4)
                                                                                          (cv$Pair (cv$Num 3)
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 7)
                                                                                                   (cv$Pair (cv$Num 3)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 0)
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 7)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     3)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        0)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              7)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 3)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    0)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          10)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             3)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   5)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      0)
                                                                                                                                                   (cv$Num
                                                                                                                                                      0)))
                                                                                                                                             (cv$Num
                                                                                                                                                0))))
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             0)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                3)
                                                                                                                                             (cv$Num
                                                                                                                                                2)))
                                                                                                                                       (cv$Num
                                                                                                                                          0))))))
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 10)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    3)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          4)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             0)
                                                                                                                                          (cv$Num
                                                                                                                                             0)))
                                                                                                                                    (cv$Num
                                                                                                                                       0))))
                                                                                                                           (cv$Num
                                                                                                                              0))))))
                                                                                                            (cv$Pair
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     10)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        3)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              4)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 1)
                                                                                                                              (cv$Num
                                                                                                                                 0)))
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 0)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    3)
                                                                                                                                 (cv$Num
                                                                                                                                    0)))
                                                                                                                           (cv$Num
                                                                                                                              0)))))
                                                                                                               (cv$Num 0))))))
                                                                                                (cv$Pair (cv$Num 7)
                                                                                                   (cv$Pair (cv$Num 3)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 0)
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 7)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     3)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        0)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              7)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 3)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    0)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          10)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             3)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   5)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      0)
                                                                                                                                                   (cv$Num
                                                                                                                                                      0)))
                                                                                                                                             (cv$Num
                                                                                                                                                0))))
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             10)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                3)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      4)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         0)
                                                                                                                                                      (cv$Num
                                                                                                                                                         0)))
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         0)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            3)
                                                                                                                                                         (cv$Num
                                                                                                                                                            3)))
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            0)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               3)
                                                                                                                                                            (cv$Num
                                                                                                                                                               0)))
                                                                                                                                                      (cv$Num
                                                                                                                                                         0))))))
                                                                                                                                       (cv$Num
                                                                                                                                          0))))))
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 10)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    3)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          4)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             0)
                                                                                                                                          (cv$Num
                                                                                                                                             0)))
                                                                                                                                    (cv$Num
                                                                                                                                       0))))
                                                                                                                           (cv$Num
                                                                                                                              0))))))
                                                                                                            (cv$Pair
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     10)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        3)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              4)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 1)
                                                                                                                              (cv$Num
                                                                                                                                 1)))
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 0)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    3)
                                                                                                                                 (cv$Num
                                                                                                                                    1)))
                                                                                                                           (cv$Num
                                                                                                                              0)))))
                                                                                                               (cv$Num 0)))))))))
                                                                                       (cv$Pair (cv$Num 1)
                                                                                          (cv$Pair (cv$Num 3)
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 10)
                                                                                                   (cv$Pair (cv$Num 3)
                                                                                                      (cv$Pair
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 4)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 2)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     0)
                                                                                                                  (cv$Num
                                                                                                                     3))))
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 0)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     3)
                                                                                                                  (cv$Num
                                                                                                                     0)))
                                                                                                            (cv$Num 0)))))
                                                                                                (cv$Pair
                                                                                                   (cv$Pair (cv$Num 1)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 3)
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 7)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     3)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        0)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              7)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 3)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    0)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          7)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             3)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                0)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      10)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         3)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               5)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  0)
                                                                                                                                                               (cv$Num
                                                                                                                                                                  0)))
                                                                                                                                                         (cv$Num
                                                                                                                                                            0))))
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         0)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            3)
                                                                                                                                                         (cv$Num
                                                                                                                                                            2)))
                                                                                                                                                   (cv$Num
                                                                                                                                                      0))))))
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             10)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                3)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      4)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         0)
                                                                                                                                                      (cv$Num
                                                                                                                                                         0)))
                                                                                                                                                (cv$Num
                                                                                                                                                   0))))
                                                                                                                                       (cv$Num
                                                                                                                                          0))))))
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 10)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    3)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          4)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             1)
                                                                                                                                          (cv$Num
                                                                                                                                             0)))
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             0)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                3)
                                                                                                                                             (cv$Num
                                                                                                                                                0)))
                                                                                                                                       (cv$Num
                                                                                                                                          0)))))
                                                                                                                           (cv$Num
                                                                                                                              0))))))
                                                                                                            (cv$Pair
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     7)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        3)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           0)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 7)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    3)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       0)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             7)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                3)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   0)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         10)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            3)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  5)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     0)
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     0)))
                                                                                                                                                            (cv$Num
                                                                                                                                                               0))))
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            0)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               3)
                                                                                                                                                            (cv$Num
                                                                                                                                                               2)))
                                                                                                                                                      (cv$Num
                                                                                                                                                         0))))))
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                10)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   3)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         4)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            0)
                                                                                                                                                         (cv$Num
                                                                                                                                                            0)))
                                                                                                                                                   (cv$Num
                                                                                                                                                      0))))
                                                                                                                                          (cv$Num
                                                                                                                                             0))))))
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    10)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       3)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             4)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                1)
                                                                                                                                             (cv$Num
                                                                                                                                                1)))
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                0)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   3)
                                                                                                                                                (cv$Num
                                                                                                                                                   0)))
                                                                                                                                          (cv$Num
                                                                                                                                             0)))))
                                                                                                                              (cv$Num
                                                                                                                                 0))))))
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     7)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        3)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           0)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 7)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    3)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       0)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             7)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                3)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   0)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         10)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            3)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  5)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     0)
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     0)))
                                                                                                                                                            (cv$Num
                                                                                                                                                               0))))
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            0)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               3)
                                                                                                                                                            (cv$Num
                                                                                                                                                               2)))
                                                                                                                                                      (cv$Num
                                                                                                                                                         0))))))
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                10)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   3)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         4)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            0)
                                                                                                                                                         (cv$Num
                                                                                                                                                            0)))
                                                                                                                                                   (cv$Num
                                                                                                                                                      0))))
                                                                                                                                          (cv$Num
                                                                                                                                             0))))))
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    10)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       3)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             4)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                1)
                                                                                                                                             (cv$Num
                                                                                                                                                2)))
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                0)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   3)
                                                                                                                                                (cv$Num
                                                                                                                                                   0)))
                                                                                                                                          (cv$Num
                                                                                                                                             0)))))
                                                                                                                              (cv$Num
                                                                                                                                 0))))))))))
                                                                                                   (cv$Pair (cv$Num 1)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 3)
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  10)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     3)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           4)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              2)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 3)
                                                                                                                              (cv$Num
                                                                                                                                 1))))
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              0)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 3)
                                                                                                                              (cv$Num
                                                                                                                                 0)))
                                                                                                                        (cv$Num
                                                                                                                           0)))))
                                                                                                            (cv$Pair
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     3)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        3)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           7)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              3)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 0)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       7)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          3)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             0)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   7)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      3)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         0)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               10)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  3)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        5)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           0)
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           0)))
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     0))))
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  0)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     3)
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     2)))
                                                                                                                                                            (cv$Num
                                                                                                                                                               0))))))
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      10)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         3)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               4)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  0)
                                                                                                                                                               (cv$Num
                                                                                                                                                                  0)))
                                                                                                                                                         (cv$Num
                                                                                                                                                            0))))
                                                                                                                                                (cv$Num
                                                                                                                                                   0))))))
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          10)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             3)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   4)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      1)
                                                                                                                                                   (cv$Num
                                                                                                                                                      0)))
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      0)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         3)
                                                                                                                                                      (cv$Num
                                                                                                                                                         0)))
                                                                                                                                                (cv$Num
                                                                                                                                                   0)))))
                                                                                                                                    (cv$Num
                                                                                                                                       0))))))))
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     1)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        3)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              10)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 3)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       4)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          2)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             4)
                                                                                                                                          (cv$Num
                                                                                                                                             1))))
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          0)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             3)
                                                                                                                                          (cv$Num
                                                                                                                                             0)))
                                                                                                                                    (cv$Num
                                                                                                                                       0)))))
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 7)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    3)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       0)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             7)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                3)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   0)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         7)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            3)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               0)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     10)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        3)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              5)
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 0)
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 0)))
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           0))))
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        0)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           3)
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           2)))
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     0))))))
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            10)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               3)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     4)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        0)
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        0)))
                                                                                                                                                               (cv$Num
                                                                                                                                                                  0))))
                                                                                                                                                      (cv$Num
                                                                                                                                                         0))))))
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                10)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   3)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         4)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            1)
                                                                                                                                                         (cv$Num
                                                                                                                                                            0)))
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            0)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               3)
                                                                                                                                                            (cv$Num
                                                                                                                                                               0)))
                                                                                                                                                      (cv$Num
                                                                                                                                                         0)))))
                                                                                                                                          (cv$Num
                                                                                                                                             0))))))
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 2)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    3)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             7)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                3)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   0)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         7)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            3)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               0)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     7)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        3)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           0)
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 10)
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    3)
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          5)
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             0)
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             0)))
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       0))))
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    0)
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       3)
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       2)))
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 0))))))
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        10)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           3)
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 4)
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    0)
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    1)))
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              0))))
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     0))))))
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            10)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               3)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     4)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        1)
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        0)))
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        0)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           3)
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           0)))
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     0)))))
                                                                                                                                                      (cv$Num
                                                                                                                                                         0))))))
                                                                                                                                       (cv$Num
                                                                                                                                          0))
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          9)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             0)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                0)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   0)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            1)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               8)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     0)
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     0))
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     0)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        0)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           1)
                                                                                                                                                                        (cv_clos_interp_clos_interp_rev
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              0))))))))
                                                                                                                                                      (cv$Num
                                                                                                                                                         0))
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         2)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            3)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     7)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        3)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           0)
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 7)
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    3)
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       0)
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             0)
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                3)
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                0)))
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                0)
                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   3)
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   1)))
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             0))))))
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    10)
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       3)
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             4)
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                0)
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                0)))
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          0))))
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 0))))))
                                                                                                                                                               (cv$Num
                                                                                                                                                                  0))
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  2)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     3)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              0)
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 3)
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 3)))
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           0))
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           1)
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              3)
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    10)
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       3)
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             4)
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                2)
                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   5)
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   1))))
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                0)
                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   3)
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   0)))
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             0)))))
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       10)
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          3)
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                4)
                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   10)
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   0)))
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   0)
                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                      3)
                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                      1)))
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                0)))))
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       1)
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          3)
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                10)
                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   3)
                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                         4)
                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                            2)
                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               6)
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               1))))
                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                            0)
                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               3)
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               0)))
                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                         0)))))
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   10)
                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                      3)
                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                            4)
                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               10)
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               1)))
                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               0)
                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                  3)
                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                  1)))
                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                            0)))))
                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   1)
                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                      3)
                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                            10)
                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               3)
                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                               (cv$Pair
                                                                                                                                                                                                                  (cv$Num
                                                                                                                                                                                                                     4)
                                                                                                                                                                                                                  (cv$Pair
                                                                                                                                                                                                                     (cv$Num
                                                                                                                                                                                                                        2)
                                                                                                                                                                                                                     (cv$Pair
                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                           7)
                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                           1))))
                                                                                                                                                                                                               (cv$Pair
                                                                                                                                                                                                                  (cv$Pair
                                                                                                                                                                                                                     (cv$Num
                                                                                                                                                                                                                        0)
                                                                                                                                                                                                                     (cv$Pair
                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                           3)
                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                           0)))
                                                                                                                                                                                                                  (cv$Num
                                                                                                                                                                                                                     0)))))
                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               10)
                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                  3)
                                                                                                                                                                                                               (cv$Pair
                                                                                                                                                                                                                  (cv$Pair
                                                                                                                                                                                                                     (cv$Num
                                                                                                                                                                                                                        4)
                                                                                                                                                                                                                     (cv$Pair
                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                           10)
                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                           2)))
                                                                                                                                                                                                                  (cv$Pair
                                                                                                                                                                                                                     (cv$Pair
                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                           0)
                                                                                                                                                                                                                        (cv$Pair
                                                                                                                                                                                                                           (cv$Num
                                                                                                                                                                                                                              3)
                                                                                                                                                                                                                           (cv$Num
                                                                                                                                                                                                                              1)))
                                                                                                                                                                                                                     (cv$Num
                                                                                                                                                                                                                        0)))))
                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               10)
                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                  3)
                                                                                                                                                                                                               (cv$Pair
                                                                                                                                                                                                                  (cv$Pair
                                                                                                                                                                                                                     (cv$Num
                                                                                                                                                                                                                        4)
                                                                                                                                                                                                                     (cv$Pair
                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                           0)
                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                           0)))
                                                                                                                                                                                                                  (cv$Num
                                                                                                                                                                                                                     0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) -/
def cv_clos_interp_clos_interpreter_body (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 1)
    (HOL.cv.Pair (HOL.cv.Num 3)
      (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 1)))
        (HOL.cv.Pair
          (HOL.cv.Pair (HOL.cv.Num 1)
            (HOL.cv.Pair (HOL.cv.Num 3)
              (HOL.cv.Pair
                (HOL.cv.Pair (HOL.cv.Num 10)
                  (HOL.cv.Pair (HOL.cv.Num 3)
                    (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 0)))
                      (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 0)))
                        (HOL.cv.Num 0)))))
                (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 0)))
                  (HOL.cv.Pair (HOL.cv.Num 2)
                    (HOL.cv.Pair (HOL.cv.Num 3)
                      (HOL.cv.Pair
                        (HOL.cv.Pair
                          (HOL.cv.Pair (HOL.cv.Num 7)
                            (HOL.cv.Pair (HOL.cv.Num 3)
                              (HOL.cv.Pair (HOL.cv.Num 0)
                                (HOL.cv.Pair
                                  (HOL.cv.Pair (HOL.cv.Num 7)
                                    (HOL.cv.Pair (HOL.cv.Num 3)
                                      (HOL.cv.Pair (HOL.cv.Num 0)
                                        (HOL.cv.Pair
                                          (HOL.cv.Pair (HOL.cv.Num 7)
                                            (HOL.cv.Pair (HOL.cv.Num 3)
                                              (HOL.cv.Pair (HOL.cv.Num 0)
                                                (HOL.cv.Pair
                                                  (HOL.cv.Pair (HOL.cv.Num 10)
                                                    (HOL.cv.Pair (HOL.cv.Num 3)
                                                      (HOL.cv.Pair
                                                        (HOL.cv.Pair (HOL.cv.Num 5)
                                                          (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                                                        (HOL.cv.Num 0))))
                                                  (HOL.cv.Pair
                                                    (HOL.cv.Pair (HOL.cv.Num 0)
                                                      (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 2)))
                                                    (HOL.cv.Num 0))))))
                                          (HOL.cv.Pair
                                            (HOL.cv.Pair (HOL.cv.Num 10)
                                              (HOL.cv.Pair (HOL.cv.Num 3)
                                                (HOL.cv.Pair
                                                  (HOL.cv.Pair (HOL.cv.Num 4)
                                                    (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                                                  (HOL.cv.Num 0))))
                                            (HOL.cv.Num 0))))))
                                  (HOL.cv.Pair
                                    (HOL.cv.Pair (HOL.cv.Num 10)
                                      (HOL.cv.Pair (HOL.cv.Num 3)
                                        (HOL.cv.Pair
                                          (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 0)))
                                          (HOL.cv.Pair
                                            (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 0)))
                                            (HOL.cv.Num 0)))))
                                    (HOL.cv.Num 0))))))
                          (HOL.cv.Pair
                            (HOL.cv.Pair (HOL.cv.Num 7)
                              (HOL.cv.Pair (HOL.cv.Num 3)
                                (HOL.cv.Pair (HOL.cv.Num 0)
                                  (HOL.cv.Pair
                                    (HOL.cv.Pair (HOL.cv.Num 7)
                                      (HOL.cv.Pair (HOL.cv.Num 3)
                                        (HOL.cv.Pair (HOL.cv.Num 0)
                                          (HOL.cv.Pair
                                            (HOL.cv.Pair (HOL.cv.Num 7)
                                              (HOL.cv.Pair (HOL.cv.Num 3)
                                                (HOL.cv.Pair (HOL.cv.Num 0)
                                                  (HOL.cv.Pair
                                                    (HOL.cv.Pair (HOL.cv.Num 10)
                                                      (HOL.cv.Pair (HOL.cv.Num 3)
                                                        (HOL.cv.Pair
                                                          (HOL.cv.Pair (HOL.cv.Num 5)
                                                            (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                                                          (HOL.cv.Num 0))))
                                                    (HOL.cv.Pair
                                                      (HOL.cv.Pair (HOL.cv.Num 0)
                                                        (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 2)))
                                                      (HOL.cv.Num 0))))))
                                            (HOL.cv.Pair
                                              (HOL.cv.Pair (HOL.cv.Num 10)
                                                (HOL.cv.Pair (HOL.cv.Num 3)
                                                  (HOL.cv.Pair
                                                    (HOL.cv.Pair (HOL.cv.Num 4)
                                                      (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1)))
                                                    (HOL.cv.Num 0))))
                                              (HOL.cv.Num 0))))))
                                    (HOL.cv.Pair
                                      (HOL.cv.Pair (HOL.cv.Num 10)
                                        (HOL.cv.Pair (HOL.cv.Num 3)
                                          (HOL.cv.Pair
                                            (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 1)))
                                            (HOL.cv.Pair
                                              (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 0)))
                                              (HOL.cv.Num 0)))))
                                      (HOL.cv.Num 0))))))
                            (HOL.cv.Num 0)))
                        (HOL.cv.Pair (HOL.cv.Num 10)
                          (HOL.cv.Pair (HOL.cv.Num 3)
                            (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                              (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 1)))
                                (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 0)))
                                  (HOL.cv.Num 0)))))))))))))
          (HOL.cv.Pair (HOL.cv.Num 1)
            (HOL.cv.Pair (HOL.cv.Num 3)
              (HOL.cv.Pair
                (HOL.cv.Pair (HOL.cv.Num 10)
                  (HOL.cv.Pair (HOL.cv.Num 3)
                    (HOL.cv.Pair
                      (HOL.cv.Pair (HOL.cv.Num 4)
                        (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 2))))
                      (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 0)))
                        (HOL.cv.Num 0)))))
                (HOL.cv.Pair
                  (HOL.cv.Pair (HOL.cv.Num 7)
                    (HOL.cv.Pair (HOL.cv.Num 3)
                      (HOL.cv.Pair (HOL.cv.Num 0)
                        (HOL.cv.Pair
                          (HOL.cv.Pair (HOL.cv.Num 7)
                            (HOL.cv.Pair (HOL.cv.Num 3)
                              (HOL.cv.Pair (HOL.cv.Num 0)
                                (HOL.cv.Pair
                                  (HOL.cv.Pair (HOL.cv.Num 7)
                                    (HOL.cv.Pair (HOL.cv.Num 3)
                                      (HOL.cv.Pair (HOL.cv.Num 0)
                                        (HOL.cv.Pair
                                          (HOL.cv.Pair (HOL.cv.Num 7)
                                            (HOL.cv.Pair (HOL.cv.Num 3)
                                              (HOL.cv.Pair (HOL.cv.Num 0)
                                                (HOL.cv.Pair
                                                  (HOL.cv.Pair (HOL.cv.Num 10)
                                                    (HOL.cv.Pair (HOL.cv.Num 3)
                                                      (HOL.cv.Pair
                                                        (HOL.cv.Pair (HOL.cv.Num 5)
                                                          (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                                                        (HOL.cv.Num 0))))
                                                  (HOL.cv.Pair
                                                    (HOL.cv.Pair (HOL.cv.Num 0)
                                                      (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 2)))
                                                    (HOL.cv.Num 0))))))
                                          (HOL.cv.Pair
                                            (HOL.cv.Pair (HOL.cv.Num 10)
                                              (HOL.cv.Pair (HOL.cv.Num 3)
                                                (HOL.cv.Pair
                                                  (HOL.cv.Pair (HOL.cv.Num 4)
                                                    (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                                                  (HOL.cv.Num 0))))
                                            (HOL.cv.Num 0))))))
                                  (HOL.cv.Pair
                                    (HOL.cv.Pair (HOL.cv.Num 10)
                                      (HOL.cv.Pair (HOL.cv.Num 3)
                                        (HOL.cv.Pair
                                          (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 0)))
                                          (HOL.cv.Pair
                                            (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 0)))
                                            (HOL.cv.Num 0)))))
                                    (HOL.cv.Num 0))))))
                          (HOL.cv.Pair
                            (HOL.cv.Pair (HOL.cv.Num 7)
                              (HOL.cv.Pair (HOL.cv.Num 3)
                                (HOL.cv.Pair (HOL.cv.Num 0)
                                  (HOL.cv.Pair
                                    (HOL.cv.Pair (HOL.cv.Num 7)
                                      (HOL.cv.Pair (HOL.cv.Num 3)
                                        (HOL.cv.Pair (HOL.cv.Num 0)
                                          (HOL.cv.Pair
                                            (HOL.cv.Pair (HOL.cv.Num 7)
                                              (HOL.cv.Pair (HOL.cv.Num 3)
                                                (HOL.cv.Pair (HOL.cv.Num 0)
                                                  (HOL.cv.Pair
                                                    (HOL.cv.Pair (HOL.cv.Num 10)
                                                      (HOL.cv.Pair (HOL.cv.Num 3)
                                                        (HOL.cv.Pair
                                                          (HOL.cv.Pair (HOL.cv.Num 5)
                                                            (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                                                          (HOL.cv.Num 0))))
                                                    (HOL.cv.Pair
                                                      (HOL.cv.Pair (HOL.cv.Num 0)
                                                        (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 2)))
                                                      (HOL.cv.Num 0))))))
                                            (HOL.cv.Pair
                                              (HOL.cv.Pair (HOL.cv.Num 10)
                                                (HOL.cv.Pair (HOL.cv.Num 3)
                                                  (HOL.cv.Pair
                                                    (HOL.cv.Pair (HOL.cv.Num 4)
                                                      (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                                                    (HOL.cv.Num 0))))
                                              (HOL.cv.Num 0))))))
                                    (HOL.cv.Pair
                                      (HOL.cv.Pair (HOL.cv.Num 10)
                                        (HOL.cv.Pair (HOL.cv.Num 3)
                                          (HOL.cv.Pair
                                            (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 1)))
                                            (HOL.cv.Pair
                                              (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 0)))
                                              (HOL.cv.Num 0)))))
                                      (HOL.cv.Num 0))))))
                            (HOL.cv.Num 0))))))
                  (HOL.cv.Pair (HOL.cv.Num 1)
                    (HOL.cv.Pair (HOL.cv.Num 3)
                      (HOL.cv.Pair
                        (HOL.cv.Pair (HOL.cv.Num 10)
                          (HOL.cv.Pair (HOL.cv.Num 3)
                            (HOL.cv.Pair
                              (HOL.cv.Pair (HOL.cv.Num 4)
                                (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 1))))
                              (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 0)))
                                (HOL.cv.Num 0)))))
                        (HOL.cv.Pair
                          (HOL.cv.Pair (HOL.cv.Num 10)
                            (HOL.cv.Pair (HOL.cv.Num 3)
                              (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 0)))
                                (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 0)))
                                  (HOL.cv.Num 0)))))
                          (HOL.cv.Pair (HOL.cv.Num 1)
                            (HOL.cv.Pair (HOL.cv.Num 3)
                              (HOL.cv.Pair
                                (HOL.cv.Pair (HOL.cv.Num 10)
                                  (HOL.cv.Pair (HOL.cv.Num 3)
                                    (HOL.cv.Pair
                                      (HOL.cv.Pair (HOL.cv.Num 4)
                                        (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Num 1))))
                                      (HOL.cv.Pair
                                        (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 0)))
                                        (HOL.cv.Num 0)))))
                                (HOL.cv.Pair
                                  (HOL.cv.Pair (HOL.cv.Num 10)
                                    (HOL.cv.Pair (HOL.cv.Num 3)
                                      (HOL.cv.Pair
                                        (HOL.cv.Pair (HOL.cv.Num 5) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                                        (HOL.cv.Pair
                                          (HOL.cv.Pair (HOL.cv.Num 10)
                                            (HOL.cv.Pair (HOL.cv.Num 3)
                                              (HOL.cv.Pair
                                                (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 0)))
                                                (HOL.cv.Pair
                                                  (HOL.cv.Pair (HOL.cv.Num 0)
                                                    (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 0)))
                                                  (HOL.cv.Num 0)))))
                                          (HOL.cv.Num 0)))))
                                  (HOL.cv.Pair (HOL.cv.Num 1)
                                    (HOL.cv.Pair (HOL.cv.Num 3)
                                      (HOL.cv.Pair
                                        (HOL.cv.Pair (HOL.cv.Num 10)
                                          (HOL.cv.Pair (HOL.cv.Num 3)
                                            (HOL.cv.Pair
                                              (HOL.cv.Pair (HOL.cv.Num 4)
                                                (HOL.cv.Pair (HOL.cv.Num 2)
                                                  (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1))))
                                              (HOL.cv.Pair
                                                (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 0)))
                                                (HOL.cv.Num 0)))))
                                        (HOL.cv.Pair
                                          (HOL.cv.Pair (HOL.cv.Num 9)
                                            (HOL.cv.Pair (HOL.cv.Num 0)
                                              (HOL.cv.Pair (HOL.cv.Num 0)
                                                (HOL.cv.Pair (HOL.cv.Num 0)
                                                  (HOL.cv.Pair
                                                    (HOL.cv.Pair
                                                      (HOL.cv.Pair (HOL.cv.Num 1)
                                                        (HOL.cv.Pair (HOL.cv.Num 8)
                                                          (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0))
                                                            (HOL.cv.Pair (HOL.cv.Num 0)
                                                              (HOL.cv.Pair (HOL.cv.Num 0)
                                                                (HOL.cv.Pair (HOL.cv.Num 1)
                                                                  (cv_clos_interp_clos_interp_el (HOL.cv.Num 0))))))))
                                                      (HOL.cv.Num 0))
                                                    (HOL.cv.Pair (HOL.cv.Num 7)
                                                      (HOL.cv.Pair (HOL.cv.Num 3)
                                                        (HOL.cv.Pair (HOL.cv.Num 0)
                                                          (HOL.cv.Pair
                                                            (HOL.cv.Pair (HOL.cv.Num 7)
                                                              (HOL.cv.Pair (HOL.cv.Num 3)
                                                                (HOL.cv.Pair (HOL.cv.Num 0)
                                                                  (HOL.cv.Pair
                                                                    (HOL.cv.Pair (HOL.cv.Num 0)
                                                                      (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 0)))
                                                                    (HOL.cv.Pair
                                                                      (HOL.cv.Pair (HOL.cv.Num 10)
                                                                        (HOL.cv.Pair (HOL.cv.Num 3)
                                                                          (HOL.cv.Pair
                                                                            (HOL.cv.Pair (HOL.cv.Num 4)
                                                                              (HOL.cv.Pair (HOL.cv.Num 1)
                                                                                (HOL.cv.Num 0)))
                                                                            (HOL.cv.Pair
                                                                              (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                  (HOL.cv.Num 1)))
                                                                              (HOL.cv.Num 0)))))
                                                                      (HOL.cv.Num 0))))))
                                                            (HOL.cv.Pair
                                                              (HOL.cv.Pair (HOL.cv.Num 0)
                                                                (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 3)))
                                                              (HOL.cv.Num 0)))))))))))
                                          (HOL.cv.Pair (HOL.cv.Num 1)
                                            (HOL.cv.Pair (HOL.cv.Num 3)
                                              (HOL.cv.Pair
                                                (HOL.cv.Pair (HOL.cv.Num 10)
                                                  (HOL.cv.Pair (HOL.cv.Num 3)
                                                    (HOL.cv.Pair
                                                      (HOL.cv.Pair (HOL.cv.Num 4)
                                                        (HOL.cv.Pair (HOL.cv.Num 2)
                                                          (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 2))))
                                                      (HOL.cv.Pair
                                                        (HOL.cv.Pair (HOL.cv.Num 0)
                                                          (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 0)))
                                                        (HOL.cv.Num 0)))))
                                                (HOL.cv.Pair
                                                  (HOL.cv.Pair (HOL.cv.Num 2)
                                                    (HOL.cv.Pair (HOL.cv.Num 3)
                                                      (HOL.cv.Pair
                                                        (HOL.cv.Pair
                                                          (HOL.cv.Pair (HOL.cv.Num 7)
                                                            (HOL.cv.Pair (HOL.cv.Num 3)
                                                              (HOL.cv.Pair (HOL.cv.Num 0)
                                                                (HOL.cv.Pair
                                                                  (HOL.cv.Pair (HOL.cv.Num 7)
                                                                    (HOL.cv.Pair (HOL.cv.Num 3)
                                                                      (HOL.cv.Pair (HOL.cv.Num 0)
                                                                        (HOL.cv.Pair
                                                                          (HOL.cv.Pair (HOL.cv.Num 7)
                                                                            (HOL.cv.Pair (HOL.cv.Num 3)
                                                                              (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                (HOL.cv.Pair
                                                                                  (HOL.cv.Pair (HOL.cv.Num 10)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                      (HOL.cv.Pair
                                                                                        (HOL.cv.Pair (HOL.cv.Num 5)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                            (HOL.cv.Num 0)))
                                                                                        (HOL.cv.Num 0))))
                                                                                  (HOL.cv.Pair
                                                                                    (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                      (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                        (HOL.cv.Num 2)))
                                                                                    (HOL.cv.Num 0))))))
                                                                          (HOL.cv.Pair
                                                                            (HOL.cv.Pair (HOL.cv.Num 10)
                                                                              (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                (HOL.cv.Pair
                                                                                  (HOL.cv.Pair (HOL.cv.Num 4)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                      (HOL.cv.Num 1)))
                                                                                  (HOL.cv.Num 0))))
                                                                            (HOL.cv.Num 0))))))
                                                                  (HOL.cv.Pair
                                                                    (HOL.cv.Pair (HOL.cv.Num 10)
                                                                      (HOL.cv.Pair (HOL.cv.Num 3)
                                                                        (HOL.cv.Pair
                                                                          (HOL.cv.Pair (HOL.cv.Num 4)
                                                                            (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 0)))
                                                                          (HOL.cv.Pair
                                                                            (HOL.cv.Pair (HOL.cv.Num 0)
                                                                              (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                (HOL.cv.Num 0)))
                                                                            (HOL.cv.Num 0)))))
                                                                    (HOL.cv.Num 0))))))
                                                          (HOL.cv.Num 0))
                                                        (HOL.cv.Pair (HOL.cv.Num 7)
                                                          (HOL.cv.Pair (HOL.cv.Num 3)
                                                            (HOL.cv.Pair (HOL.cv.Num 0)
                                                              (HOL.cv.Pair
                                                                (HOL.cv.Pair (HOL.cv.Num 7)
                                                                  (HOL.cv.Pair (HOL.cv.Num 3)
                                                                    (HOL.cv.Pair (HOL.cv.Num 0)
                                                                      (HOL.cv.Pair
                                                                        (HOL.cv.Pair (HOL.cv.Num 7)
                                                                          (HOL.cv.Pair (HOL.cv.Num 3)
                                                                            (HOL.cv.Pair (HOL.cv.Num 0)
                                                                              (HOL.cv.Pair
                                                                                (HOL.cv.Pair (HOL.cv.Num 10)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                    (HOL.cv.Pair
                                                                                      (HOL.cv.Pair (HOL.cv.Num 5)
                                                                                        (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                          (HOL.cv.Num 0)))
                                                                                      (HOL.cv.Num 0))))
                                                                                (HOL.cv.Pair
                                                                                  (HOL.cv.Pair (HOL.cv.Num 10)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                      (HOL.cv.Pair
                                                                                        (HOL.cv.Pair (HOL.cv.Num 4)
                                                                                          (HOL.cv.Num 11))
                                                                                        (HOL.cv.Pair
                                                                                          (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                            (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                              (HOL.cv.Num 3)))
                                                                                          (HOL.cv.Pair
                                                                                            (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 3)
                                                                                                (HOL.cv.Num 0)))
                                                                                            (HOL.cv.Num 0))))))
                                                                                  (HOL.cv.Num 0))))))
                                                                        (HOL.cv.Pair
                                                                          (HOL.cv.Pair (HOL.cv.Num 10)
                                                                            (HOL.cv.Pair (HOL.cv.Num 3)
                                                                              (HOL.cv.Pair
                                                                                (HOL.cv.Pair (HOL.cv.Num 4)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                    (HOL.cv.Num 0)))
                                                                                (HOL.cv.Num 0))))
                                                                          (HOL.cv.Num 0))))))
                                                                (HOL.cv.Pair
                                                                  (HOL.cv.Pair (HOL.cv.Num 10)
                                                                    (HOL.cv.Pair (HOL.cv.Num 3)
                                                                      (HOL.cv.Pair
                                                                        (HOL.cv.Pair (HOL.cv.Num 4)
                                                                          (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 1)))
                                                                        (HOL.cv.Pair
                                                                          (HOL.cv.Pair (HOL.cv.Num 0)
                                                                            (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 1)))
                                                                          (HOL.cv.Num 0)))))
                                                                  (HOL.cv.Num 0)))))))))
                                                  (HOL.cv.Pair (HOL.cv.Num 1)
                                                    (HOL.cv.Pair (HOL.cv.Num 3)
                                                      (HOL.cv.Pair
                                                        (HOL.cv.Pair (HOL.cv.Num 10)
                                                          (HOL.cv.Pair (HOL.cv.Num 3)
                                                            (HOL.cv.Pair
                                                              (HOL.cv.Pair (HOL.cv.Num 4)
                                                                (HOL.cv.Pair (HOL.cv.Num 2)
                                                                  (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Num 2))))
                                                              (HOL.cv.Pair
                                                                (HOL.cv.Pair (HOL.cv.Num 0)
                                                                  (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 0)))
                                                                (HOL.cv.Num 0)))))
                                                        (HOL.cv.Pair
                                                          (HOL.cv.Pair (HOL.cv.Num 4)
                                                            (HOL.cv.Pair (HOL.cv.Num 3)
                                                              (HOL.cv.Pair
                                                                (HOL.cv.Pair (HOL.cv.Num 7)
                                                                  (HOL.cv.Pair (HOL.cv.Num 3)
                                                                    (HOL.cv.Pair (HOL.cv.Num 0)
                                                                      (HOL.cv.Pair
                                                                        (HOL.cv.Pair (HOL.cv.Num 7)
                                                                          (HOL.cv.Pair (HOL.cv.Num 3)
                                                                            (HOL.cv.Pair (HOL.cv.Num 0)
                                                                              (HOL.cv.Pair
                                                                                (HOL.cv.Pair (HOL.cv.Num 7)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                      (HOL.cv.Pair
                                                                                        (HOL.cv.Pair (HOL.cv.Num 10)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                            (HOL.cv.Pair
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 5)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 0)
                                                                                                  (HOL.cv.Num 0)))
                                                                                              (HOL.cv.Num 0))))
                                                                                        (HOL.cv.Pair
                                                                                          (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                            (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                              (HOL.cv.Num 2)))
                                                                                          (HOL.cv.Num 0))))))
                                                                                (HOL.cv.Pair
                                                                                  (HOL.cv.Pair (HOL.cv.Num 10)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                      (HOL.cv.Pair
                                                                                        (HOL.cv.Pair (HOL.cv.Num 4)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                            (HOL.cv.Num 0)))
                                                                                        (HOL.cv.Num 0))))
                                                                                  (HOL.cv.Num 0))))))
                                                                        (HOL.cv.Pair
                                                                          (HOL.cv.Pair (HOL.cv.Num 10)
                                                                            (HOL.cv.Pair (HOL.cv.Num 3)
                                                                              (HOL.cv.Pair
                                                                                (HOL.cv.Pair (HOL.cv.Num 4)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 1)
                                                                                    (HOL.cv.Num 0)))
                                                                                (HOL.cv.Pair
                                                                                  (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                      (HOL.cv.Num 0)))
                                                                                  (HOL.cv.Num 0)))))
                                                                          (HOL.cv.Num 0))))))
                                                                (HOL.cv.Pair (HOL.cv.Num 7)
                                                                  (HOL.cv.Pair (HOL.cv.Num 3)
                                                                    (HOL.cv.Pair (HOL.cv.Num 0)
                                                                      (HOL.cv.Pair
                                                                        (HOL.cv.Pair (HOL.cv.Num 7)
                                                                          (HOL.cv.Pair (HOL.cv.Num 3)
                                                                            (HOL.cv.Pair (HOL.cv.Num 0)
                                                                              (HOL.cv.Pair
                                                                                (HOL.cv.Pair (HOL.cv.Num 7)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                      (HOL.cv.Pair
                                                                                        (HOL.cv.Pair (HOL.cv.Num 10)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                            (HOL.cv.Pair
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 5)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 0)
                                                                                                  (HOL.cv.Num 0)))
                                                                                              (HOL.cv.Num 0))))
                                                                                        (HOL.cv.Pair
                                                                                          (HOL.cv.Pair (HOL.cv.Num 10)
                                                                                            (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 4)
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 0)
                                                                                                    (HOL.cv.Num 0)))
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 0)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 3)
                                                                                                      (HOL.cv.Num 3)))
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 0)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 3)
                                                                                                        (HOL.cv.Num 0)))
                                                                                                    (HOL.cv.Num 0))))))
                                                                                          (HOL.cv.Num 0))))))
                                                                                (HOL.cv.Pair
                                                                                  (HOL.cv.Pair (HOL.cv.Num 10)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                      (HOL.cv.Pair
                                                                                        (HOL.cv.Pair (HOL.cv.Num 4)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                            (HOL.cv.Num 0)))
                                                                                        (HOL.cv.Num 0))))
                                                                                  (HOL.cv.Num 0))))))
                                                                        (HOL.cv.Pair
                                                                          (HOL.cv.Pair (HOL.cv.Num 10)
                                                                            (HOL.cv.Pair (HOL.cv.Num 3)
                                                                              (HOL.cv.Pair
                                                                                (HOL.cv.Pair (HOL.cv.Num 4)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 1)
                                                                                    (HOL.cv.Num 1)))
                                                                                (HOL.cv.Pair
                                                                                  (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                      (HOL.cv.Num 1)))
                                                                                  (HOL.cv.Num 0)))))
                                                                          (HOL.cv.Num 0)))))))))
                                                          (HOL.cv.Pair (HOL.cv.Num 1)
                                                            (HOL.cv.Pair (HOL.cv.Num 3)
                                                              (HOL.cv.Pair
                                                                (HOL.cv.Pair (HOL.cv.Num 10)
                                                                  (HOL.cv.Pair (HOL.cv.Num 3)
                                                                    (HOL.cv.Pair
                                                                      (HOL.cv.Pair (HOL.cv.Num 4)
                                                                        (HOL.cv.Pair (HOL.cv.Num 2)
                                                                          (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 3))))
                                                                      (HOL.cv.Pair
                                                                        (HOL.cv.Pair (HOL.cv.Num 0)
                                                                          (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 0)))
                                                                        (HOL.cv.Num 0)))))
                                                                (HOL.cv.Pair
                                                                  (HOL.cv.Pair (HOL.cv.Num 1)
                                                                    (HOL.cv.Pair (HOL.cv.Num 3)
                                                                      (HOL.cv.Pair
                                                                        (HOL.cv.Pair (HOL.cv.Num 7)
                                                                          (HOL.cv.Pair (HOL.cv.Num 3)
                                                                            (HOL.cv.Pair (HOL.cv.Num 0)
                                                                              (HOL.cv.Pair
                                                                                (HOL.cv.Pair (HOL.cv.Num 7)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                      (HOL.cv.Pair
                                                                                        (HOL.cv.Pair (HOL.cv.Num 7)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                            (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 10)
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 3)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 5)
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Num 0)
                                                                                                          (HOL.cv.Num
                                                                                                            0)))
                                                                                                      (HOL.cv.Num 0))))
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 0)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 3)
                                                                                                      (HOL.cv.Num 2)))
                                                                                                  (HOL.cv.Num 0))))))
                                                                                        (HOL.cv.Pair
                                                                                          (HOL.cv.Pair (HOL.cv.Num 10)
                                                                                            (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 4)
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 0)
                                                                                                    (HOL.cv.Num 0)))
                                                                                                (HOL.cv.Num 0))))
                                                                                          (HOL.cv.Num 0))))))
                                                                                (HOL.cv.Pair
                                                                                  (HOL.cv.Pair (HOL.cv.Num 10)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                      (HOL.cv.Pair
                                                                                        (HOL.cv.Pair (HOL.cv.Num 4)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 1)
                                                                                            (HOL.cv.Num 0)))
                                                                                        (HOL.cv.Pair
                                                                                          (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                            (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                              (HOL.cv.Num 0)))
                                                                                          (HOL.cv.Num 0)))))
                                                                                  (HOL.cv.Num 0))))))
                                                                        (HOL.cv.Pair
                                                                          (HOL.cv.Pair (HOL.cv.Num 7)
                                                                            (HOL.cv.Pair (HOL.cv.Num 3)
                                                                              (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                (HOL.cv.Pair
                                                                                  (HOL.cv.Pair (HOL.cv.Num 7)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                      (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                        (HOL.cv.Pair
                                                                                          (HOL.cv.Pair (HOL.cv.Num 7)
                                                                                            (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 0)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 10)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 3)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Num 5)
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              0)
                                                                                                            (HOL.cv.Num
                                                                                                              0)))
                                                                                                        (HOL.cv.Num
                                                                                                          0))))
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 0)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 3)
                                                                                                        (HOL.cv.Num 2)))
                                                                                                    (HOL.cv.Num 0))))))
                                                                                          (HOL.cv.Pair
                                                                                            (HOL.cv.Pair (HOL.cv.Num 10)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 3)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 4)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 0)
                                                                                                      (HOL.cv.Num 0)))
                                                                                                  (HOL.cv.Num 0))))
                                                                                            (HOL.cv.Num 0))))))
                                                                                  (HOL.cv.Pair
                                                                                    (HOL.cv.Pair (HOL.cv.Num 10)
                                                                                      (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                        (HOL.cv.Pair
                                                                                          (HOL.cv.Pair (HOL.cv.Num 4)
                                                                                            (HOL.cv.Pair (HOL.cv.Num 1)
                                                                                              (HOL.cv.Num 1)))
                                                                                          (HOL.cv.Pair
                                                                                            (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 3)
                                                                                                (HOL.cv.Num 0)))
                                                                                            (HOL.cv.Num 0)))))
                                                                                    (HOL.cv.Num 0))))))
                                                                          (HOL.cv.Pair (HOL.cv.Num 7)
                                                                            (HOL.cv.Pair (HOL.cv.Num 3)
                                                                              (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                (HOL.cv.Pair
                                                                                  (HOL.cv.Pair (HOL.cv.Num 7)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                      (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                        (HOL.cv.Pair
                                                                                          (HOL.cv.Pair (HOL.cv.Num 7)
                                                                                            (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 0)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 10)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 3)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Num 5)
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              0)
                                                                                                            (HOL.cv.Num
                                                                                                              0)))
                                                                                                        (HOL.cv.Num
                                                                                                          0))))
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 0)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 3)
                                                                                                        (HOL.cv.Num 2)))
                                                                                                    (HOL.cv.Num 0))))))
                                                                                          (HOL.cv.Pair
                                                                                            (HOL.cv.Pair (HOL.cv.Num 10)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 3)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 4)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 0)
                                                                                                      (HOL.cv.Num 0)))
                                                                                                  (HOL.cv.Num 0))))
                                                                                            (HOL.cv.Num 0))))))
                                                                                  (HOL.cv.Pair
                                                                                    (HOL.cv.Pair (HOL.cv.Num 10)
                                                                                      (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                        (HOL.cv.Pair
                                                                                          (HOL.cv.Pair (HOL.cv.Num 4)
                                                                                            (HOL.cv.Pair (HOL.cv.Num 1)
                                                                                              (HOL.cv.Num 2)))
                                                                                          (HOL.cv.Pair
                                                                                            (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 3)
                                                                                                (HOL.cv.Num 0)))
                                                                                            (HOL.cv.Num 0)))))
                                                                                    (HOL.cv.Num 0))))))))))
                                                                  (HOL.cv.Pair (HOL.cv.Num 1)
                                                                    (HOL.cv.Pair (HOL.cv.Num 3)
                                                                      (HOL.cv.Pair
                                                                        (HOL.cv.Pair (HOL.cv.Num 10)
                                                                          (HOL.cv.Pair (HOL.cv.Num 3)
                                                                            (HOL.cv.Pair
                                                                              (HOL.cv.Pair (HOL.cv.Num 4)
                                                                                (HOL.cv.Pair (HOL.cv.Num 2)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                    (HOL.cv.Num 1))))
                                                                              (HOL.cv.Pair
                                                                                (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                    (HOL.cv.Num 0)))
                                                                                (HOL.cv.Num 0)))))
                                                                        (HOL.cv.Pair
                                                                          (HOL.cv.Pair (HOL.cv.Num 3)
                                                                            (HOL.cv.Pair (HOL.cv.Num 3)
                                                                              (HOL.cv.Pair (HOL.cv.Num 7)
                                                                                (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                    (HOL.cv.Pair
                                                                                      (HOL.cv.Pair (HOL.cv.Num 7)
                                                                                        (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                            (HOL.cv.Pair
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 7)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 3)
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 0)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 10)
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Num 3)
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                5)
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Num
                                                                                                                  0)
                                                                                                                (HOL.cv.Num
                                                                                                                  0)))
                                                                                                            (HOL.cv.Num
                                                                                                              0))))
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Num 0)
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              3)
                                                                                                            (HOL.cv.Num
                                                                                                              2)))
                                                                                                        (HOL.cv.Num
                                                                                                          0))))))
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 10)
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 3)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 4)
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Num 0)
                                                                                                          (HOL.cv.Num
                                                                                                            0)))
                                                                                                      (HOL.cv.Num 0))))
                                                                                                (HOL.cv.Num 0))))))
                                                                                      (HOL.cv.Pair
                                                                                        (HOL.cv.Pair (HOL.cv.Num 10)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                            (HOL.cv.Pair
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 4)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 1)
                                                                                                  (HOL.cv.Num 0)))
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 0)
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 3)
                                                                                                    (HOL.cv.Num 0)))
                                                                                                (HOL.cv.Num 0)))))
                                                                                        (HOL.cv.Num 0))))))))
                                                                          (HOL.cv.Pair (HOL.cv.Num 1)
                                                                            (HOL.cv.Pair (HOL.cv.Num 3)
                                                                              (HOL.cv.Pair
                                                                                (HOL.cv.Pair (HOL.cv.Num 10)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                    (HOL.cv.Pair
                                                                                      (HOL.cv.Pair (HOL.cv.Num 4)
                                                                                        (HOL.cv.Pair (HOL.cv.Num 2)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 4)
                                                                                            (HOL.cv.Num 1))))
                                                                                      (HOL.cv.Pair
                                                                                        (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                            (HOL.cv.Num 0)))
                                                                                        (HOL.cv.Num 0)))))
                                                                                (HOL.cv.Pair
                                                                                  (HOL.cv.Pair (HOL.cv.Num 7)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                      (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                        (HOL.cv.Pair
                                                                                          (HOL.cv.Pair (HOL.cv.Num 7)
                                                                                            (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 0)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 7)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 3)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 0)
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              10)
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                3)
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Pair
                                                                                                                  (HOL.cv.Num
                                                                                                                    5)
                                                                                                                  (HOL.cv.Pair
                                                                                                                    (HOL.cv.Num
                                                                                                                      0)
                                                                                                                    (HOL.cv.Num
                                                                                                                      0)))
                                                                                                                (HOL.cv.Num
                                                                                                                  0))))
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                0)
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Num
                                                                                                                  3)
                                                                                                                (HOL.cv.Num
                                                                                                                  2)))
                                                                                                            (HOL.cv.Num
                                                                                                              0))))))
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 10)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 3)
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              4)
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                0)
                                                                                                              (HOL.cv.Num
                                                                                                                0)))
                                                                                                          (HOL.cv.Num
                                                                                                            0))))
                                                                                                    (HOL.cv.Num 0))))))
                                                                                          (HOL.cv.Pair
                                                                                            (HOL.cv.Pair (HOL.cv.Num 10)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 3)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 4)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 1)
                                                                                                      (HOL.cv.Num 0)))
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 0)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 3)
                                                                                                        (HOL.cv.Num 0)))
                                                                                                    (HOL.cv.Num 0)))))
                                                                                            (HOL.cv.Num 0))))))
                                                                                  (HOL.cv.Pair (HOL.cv.Num 2)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                      (HOL.cv.Pair
                                                                                        (HOL.cv.Pair
                                                                                          (HOL.cv.Pair (HOL.cv.Num 7)
                                                                                            (HOL.cv.Pair (HOL.cv.Num 3)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 0)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 7)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 3)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 0)
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              7)
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                3)
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Num
                                                                                                                  0)
                                                                                                                (HOL.cv.Pair
                                                                                                                  (HOL.cv.Pair
                                                                                                                    (HOL.cv.Num
                                                                                                                      10)
                                                                                                                    (HOL.cv.Pair
                                                                                                                      (HOL.cv.Num
                                                                                                                        3)
                                                                                                                      (HOL.cv.Pair
                                                                                                                        (HOL.cv.Pair
                                                                                                                          (HOL.cv.Num
                                                                                                                            5)
                                                                                                                          (HOL.cv.Pair
                                                                                                                            (HOL.cv.Num
                                                                                                                              0)
                                                                                                                            (HOL.cv.Num
                                                                                                                              0)))
                                                                                                                        (HOL.cv.Num
                                                                                                                          0))))
                                                                                                                  (HOL.cv.Pair
                                                                                                                    (HOL.cv.Pair
                                                                                                                      (HOL.cv.Num
                                                                                                                        0)
                                                                                                                      (HOL.cv.Pair
                                                                                                                        (HOL.cv.Num
                                                                                                                          3)
                                                                                                                        (HOL.cv.Num
                                                                                                                          2)))
                                                                                                                    (HOL.cv.Num
                                                                                                                      0))))))
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                10)
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Num
                                                                                                                  3)
                                                                                                                (HOL.cv.Pair
                                                                                                                  (HOL.cv.Pair
                                                                                                                    (HOL.cv.Num
                                                                                                                      4)
                                                                                                                    (HOL.cv.Pair
                                                                                                                      (HOL.cv.Num
                                                                                                                        0)
                                                                                                                      (HOL.cv.Num
                                                                                                                        1)))
                                                                                                                  (HOL.cv.Num
                                                                                                                    0))))
                                                                                                            (HOL.cv.Num
                                                                                                              0))))))
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 10)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 3)
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              4)
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                1)
                                                                                                              (HOL.cv.Num
                                                                                                                0)))
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                0)
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Num
                                                                                                                  3)
                                                                                                                (HOL.cv.Num
                                                                                                                  0)))
                                                                                                            (HOL.cv.Num
                                                                                                              0)))))
                                                                                                    (HOL.cv.Num 0))))))
                                                                                          (HOL.cv.Num 0))
                                                                                        (HOL.cv.Pair (HOL.cv.Num 9)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                            (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 0)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 1)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 8)
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              0)
                                                                                                            (HOL.cv.Num
                                                                                                              0))
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              0)
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                0)
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Num
                                                                                                                  1)
                                                                                                                (cv_clos_interp_clos_interp_rev
                                                                                                                  (HOL.cv.Num
                                                                                                                    0))))))))
                                                                                                    (HOL.cv.Num 0))
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 2)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 3)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              7)
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                3)
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Num
                                                                                                                  0)
                                                                                                                (HOL.cv.Pair
                                                                                                                  (HOL.cv.Pair
                                                                                                                    (HOL.cv.Num
                                                                                                                      7)
                                                                                                                    (HOL.cv.Pair
                                                                                                                      (HOL.cv.Num
                                                                                                                        3)
                                                                                                                      (HOL.cv.Pair
                                                                                                                        (HOL.cv.Num
                                                                                                                          0)
                                                                                                                        (HOL.cv.Pair
                                                                                                                          (HOL.cv.Pair
                                                                                                                            (HOL.cv.Num
                                                                                                                              0)
                                                                                                                            (HOL.cv.Pair
                                                                                                                              (HOL.cv.Num
                                                                                                                                3)
                                                                                                                              (HOL.cv.Num
                                                                                                                                0)))
                                                                                                                          (HOL.cv.Pair
                                                                                                                            (HOL.cv.Pair
                                                                                                                              (HOL.cv.Num
                                                                                                                                0)
                                                                                                                              (HOL.cv.Pair
                                                                                                                                (HOL.cv.Num
                                                                                                                                  3)
                                                                                                                                (HOL.cv.Num
                                                                                                                                  1)))
                                                                                                                            (HOL.cv.Num
                                                                                                                              0))))))
                                                                                                                  (HOL.cv.Pair
                                                                                                                    (HOL.cv.Pair
                                                                                                                      (HOL.cv.Num
                                                                                                                        10)
                                                                                                                      (HOL.cv.Pair
                                                                                                                        (HOL.cv.Num
                                                                                                                          3)
                                                                                                                        (HOL.cv.Pair
                                                                                                                          (HOL.cv.Pair
                                                                                                                            (HOL.cv.Num
                                                                                                                              4)
                                                                                                                            (HOL.cv.Pair
                                                                                                                              (HOL.cv.Num
                                                                                                                                0)
                                                                                                                              (HOL.cv.Num
                                                                                                                                0)))
                                                                                                                          (HOL.cv.Num
                                                                                                                            0))))
                                                                                                                    (HOL.cv.Num
                                                                                                                      0))))))
                                                                                                          (HOL.cv.Num
                                                                                                            0))
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Num 2)
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              3)
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Pair
                                                                                                                  (HOL.cv.Num
                                                                                                                    0)
                                                                                                                  (HOL.cv.Pair
                                                                                                                    (HOL.cv.Num
                                                                                                                      3)
                                                                                                                    (HOL.cv.Num
                                                                                                                      3)))
                                                                                                                (HOL.cv.Num
                                                                                                                  0))
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Num
                                                                                                                  1)
                                                                                                                (HOL.cv.Pair
                                                                                                                  (HOL.cv.Num
                                                                                                                    3)
                                                                                                                  (HOL.cv.Pair
                                                                                                                    (HOL.cv.Pair
                                                                                                                      (HOL.cv.Num
                                                                                                                        10)
                                                                                                                      (HOL.cv.Pair
                                                                                                                        (HOL.cv.Num
                                                                                                                          3)
                                                                                                                        (HOL.cv.Pair
                                                                                                                          (HOL.cv.Pair
                                                                                                                            (HOL.cv.Num
                                                                                                                              4)
                                                                                                                            (HOL.cv.Pair
                                                                                                                              (HOL.cv.Num
                                                                                                                                2)
                                                                                                                              (HOL.cv.Pair
                                                                                                                                (HOL.cv.Num
                                                                                                                                  5)
                                                                                                                                (HOL.cv.Num
                                                                                                                                  1))))
                                                                                                                          (HOL.cv.Pair
                                                                                                                            (HOL.cv.Pair
                                                                                                                              (HOL.cv.Num
                                                                                                                                0)
                                                                                                                              (HOL.cv.Pair
                                                                                                                                (HOL.cv.Num
                                                                                                                                  3)
                                                                                                                                (HOL.cv.Num
                                                                                                                                  0)))
                                                                                                                            (HOL.cv.Num
                                                                                                                              0)))))
                                                                                                                    (HOL.cv.Pair
                                                                                                                      (HOL.cv.Pair
                                                                                                                        (HOL.cv.Num
                                                                                                                          10)
                                                                                                                        (HOL.cv.Pair
                                                                                                                          (HOL.cv.Num
                                                                                                                            3)
                                                                                                                          (HOL.cv.Pair
                                                                                                                            (HOL.cv.Pair
                                                                                                                              (HOL.cv.Num
                                                                                                                                4)
                                                                                                                              (HOL.cv.Pair
                                                                                                                                (HOL.cv.Num
                                                                                                                                  10)
                                                                                                                                (HOL.cv.Num
                                                                                                                                  0)))
                                                                                                                            (HOL.cv.Pair
                                                                                                                              (HOL.cv.Pair
                                                                                                                                (HOL.cv.Num
                                                                                                                                  0)
                                                                                                                                (HOL.cv.Pair
                                                                                                                                  (HOL.cv.Num
                                                                                                                                    3)
                                                                                                                                  (HOL.cv.Num
                                                                                                                                    1)))
                                                                                                                              (HOL.cv.Num
                                                                                                                                0)))))
                                                                                                                      (HOL.cv.Pair
                                                                                                                        (HOL.cv.Num
                                                                                                                          1)
                                                                                                                        (HOL.cv.Pair
                                                                                                                          (HOL.cv.Num
                                                                                                                            3)
                                                                                                                          (HOL.cv.Pair
                                                                                                                            (HOL.cv.Pair
                                                                                                                              (HOL.cv.Num
                                                                                                                                10)
                                                                                                                              (HOL.cv.Pair
                                                                                                                                (HOL.cv.Num
                                                                                                                                  3)
                                                                                                                                (HOL.cv.Pair
                                                                                                                                  (HOL.cv.Pair
                                                                                                                                    (HOL.cv.Num
                                                                                                                                      4)
                                                                                                                                    (HOL.cv.Pair
                                                                                                                                      (HOL.cv.Num
                                                                                                                                        2)
                                                                                                                                      (HOL.cv.Pair
                                                                                                                                        (HOL.cv.Num
                                                                                                                                          6)
                                                                                                                                        (HOL.cv.Num
                                                                                                                                          1))))
                                                                                                                                  (HOL.cv.Pair
                                                                                                                                    (HOL.cv.Pair
                                                                                                                                      (HOL.cv.Num
                                                                                                                                        0)
                                                                                                                                      (HOL.cv.Pair
                                                                                                                                        (HOL.cv.Num
                                                                                                                                          3)
                                                                                                                                        (HOL.cv.Num
                                                                                                                                          0)))
                                                                                                                                    (HOL.cv.Num
                                                                                                                                      0)))))
                                                                                                                            (HOL.cv.Pair
                                                                                                                              (HOL.cv.Pair
                                                                                                                                (HOL.cv.Num
                                                                                                                                  10)
                                                                                                                                (HOL.cv.Pair
                                                                                                                                  (HOL.cv.Num
                                                                                                                                    3)
                                                                                                                                  (HOL.cv.Pair
                                                                                                                                    (HOL.cv.Pair
                                                                                                                                      (HOL.cv.Num
                                                                                                                                        4)
                                                                                                                                      (HOL.cv.Pair
                                                                                                                                        (HOL.cv.Num
                                                                                                                                          10)
                                                                                                                                        (HOL.cv.Num
                                                                                                                                          1)))
                                                                                                                                    (HOL.cv.Pair
                                                                                                                                      (HOL.cv.Pair
                                                                                                                                        (HOL.cv.Num
                                                                                                                                          0)
                                                                                                                                        (HOL.cv.Pair
                                                                                                                                          (HOL.cv.Num
                                                                                                                                            3)
                                                                                                                                          (HOL.cv.Num
                                                                                                                                            1)))
                                                                                                                                      (HOL.cv.Num
                                                                                                                                        0)))))
                                                                                                                              (HOL.cv.Pair
                                                                                                                                (HOL.cv.Num
                                                                                                                                  1)
                                                                                                                                (HOL.cv.Pair
                                                                                                                                  (HOL.cv.Num
                                                                                                                                    3)
                                                                                                                                  (HOL.cv.Pair
                                                                                                                                    (HOL.cv.Pair
                                                                                                                                      (HOL.cv.Num
                                                                                                                                        10)
                                                                                                                                      (HOL.cv.Pair
                                                                                                                                        (HOL.cv.Num
                                                                                                                                          3)
                                                                                                                                        (HOL.cv.Pair
                                                                                                                                          (HOL.cv.Pair
                                                                                                                                            (HOL.cv.Num
                                                                                                                                              4)
                                                                                                                                            (HOL.cv.Pair
                                                                                                                                              (HOL.cv.Num
                                                                                                                                                2)
                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                (HOL.cv.Num
                                                                                                                                                  7)
                                                                                                                                                (HOL.cv.Num
                                                                                                                                                  1))))
                                                                                                                                          (HOL.cv.Pair
                                                                                                                                            (HOL.cv.Pair
                                                                                                                                              (HOL.cv.Num
                                                                                                                                                0)
                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                (HOL.cv.Num
                                                                                                                                                  3)
                                                                                                                                                (HOL.cv.Num
                                                                                                                                                  0)))
                                                                                                                                            (HOL.cv.Num
                                                                                                                                              0)))))
                                                                                                                                    (HOL.cv.Pair
                                                                                                                                      (HOL.cv.Pair
                                                                                                                                        (HOL.cv.Num
                                                                                                                                          10)
                                                                                                                                        (HOL.cv.Pair
                                                                                                                                          (HOL.cv.Num
                                                                                                                                            3)
                                                                                                                                          (HOL.cv.Pair
                                                                                                                                            (HOL.cv.Pair
                                                                                                                                              (HOL.cv.Num
                                                                                                                                                4)
                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                (HOL.cv.Num
                                                                                                                                                  10)
                                                                                                                                                (HOL.cv.Num
                                                                                                                                                  2)))
                                                                                                                                            (HOL.cv.Pair
                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                (HOL.cv.Num
                                                                                                                                                  0)
                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                    3)
                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                    1)))
                                                                                                                                              (HOL.cv.Num
                                                                                                                                                0)))))
                                                                                                                                      (HOL.cv.Pair
                                                                                                                                        (HOL.cv.Num
                                                                                                                                          10)
                                                                                                                                        (HOL.cv.Pair
                                                                                                                                          (HOL.cv.Num
                                                                                                                                            3)
                                                                                                                                          (HOL.cv.Pair
                                                                                                                                            (HOL.cv.Pair
                                                                                                                                              (HOL.cv.Num
                                                                                                                                                4)
                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                (HOL.cv.Num
                                                                                                                                                  0)
                                                                                                                                                (HOL.cv.Num
                                                                                                                                                  0)))
                                                                                                                                            (HOL.cv.Num
                                                                                                                                              0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/- HOL4: ∀cv.
    cv_clos_interp_clos_interpreter cv =
    cv$Pair (cv$Num 8)
      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 118) (cv$Num 0)))))
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv$Num 8)
                     (cv$Pair
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 120) (cv$Pair (cv$Num 112) (cv$Num 0)))))
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv_clos_interp_clos_interpreter_body (cv$Num 0))))))))))) -/
def cv_clos_interp_clos_interpreter (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 8)
    (HOL.cv.Pair
      (HOL.cv.Pair (HOL.cv.Num 0)
        (HOL.cv.Pair (HOL.cv.Num 101) (HOL.cv.Pair (HOL.cv.Num 110) (HOL.cv.Pair (HOL.cv.Num 118) (HOL.cv.Num 0)))))
      (HOL.cv.Pair (HOL.cv.Num 0)
        (HOL.cv.Pair (HOL.cv.Num 0)
          (HOL.cv.Pair (HOL.cv.Num 1)
            (HOL.cv.Pair (HOL.cv.Num 8)
              (HOL.cv.Pair
                (HOL.cv.Pair (HOL.cv.Num 0)
                  (HOL.cv.Pair (HOL.cv.Num 101)
                    (HOL.cv.Pair (HOL.cv.Num 120) (HOL.cv.Pair (HOL.cv.Num 112) (HOL.cv.Num 0)))))
                (HOL.cv.Pair (HOL.cv.Num 0)
                  (HOL.cv.Pair (HOL.cv.Num 0)
                    (HOL.cv.Pair (HOL.cv.Num 1) (cv_clos_interp_clos_interpreter_body (HOL.cv.Num 0)))))))))))

/- HOL4: ∀cv_b.
    cv_clos_interp_compile_init cv_b =
    cv$Pair (cv$Num 2)
      (cv$Pair (cv$Num 3)
         (cv$Pair
            (cv$Pair
               (cv$Pair (cv$Num 10)
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Pair (cv$Num 5) (cv$Num 2))
                        (cv$Pair
                           (cv$Pair (cv$Num 10)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 1))) (cv$Num 0)))) (cv$Num 0)))))
               (cv$Pair
                  (cv_if cv_b
                     (cv$Pair (cv$Num 8)
                        (cv$Pair
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 99)
                                 (cv$Pair (cv$Num 108)
                                    (cv$Pair (cv$Num 111)
                                       (cv$Pair (cv$Num 115)
                                          (cv$Pair (cv$Num 95)
                                             (cv$Pair (cv$Num 105)
                                                (cv$Pair (cv$Num 110)
                                                   (cv$Pair (cv$Num 116)
                                                      (cv$Pair (cv$Num 101)
                                                         (cv$Pair (cv$Num 114)
                                                            (cv$Pair (cv$Num 112)
                                                               (cv$Pair (cv$Num 114)
                                                                  (cv$Pair (cv$Num 101)
                                                                     (cv$Pair (cv$Num 116)
                                                                        (cv$Pair (cv$Num 101)
                                                                           (cv$Pair (cv$Num 114) (cv$Num 0))))))))))))))))))
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv_clos_interp_clos_interpreter (cv$Num 0)))))))
                     (cv$Pair (cv$Num 10)
                        (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))))
                  (cv$Num 0)))
            (cv$Pair (cv$Num 10)
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 1) (cv$Num 0)))
                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 1))) (cv$Num 0))))))) -/
def cv_clos_interp_compile_init (cv_b : cv) : cv :=
  cv.Pair (cv.Num 2)
    (cv.Pair (cv.Num 3)
      (cv.Pair
        (cv.Pair
          (cv.Pair (cv.Num 10)
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Pair (cv.Num 5) (cv.Num 2))
                (cv.Pair
                  (cv.Pair (cv.Num 10)
                    (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 1))) (cv.Num 0))))
                  (cv.Num 0)))))
          (cv.Pair
            (cv_if cv_b
              (cv.Pair (cv.Num 8)
                (cv.Pair
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 99)
                      (cv.Pair (cv.Num 108)
                        (cv.Pair (cv.Num 111)
                          (cv.Pair (cv.Num 115)
                            (cv.Pair (cv.Num 95)
                              (cv.Pair (cv.Num 105)
                                (cv.Pair (cv.Num 110)
                                  (cv.Pair (cv.Num 116)
                                    (cv.Pair (cv.Num 101)
                                      (cv.Pair (cv.Num 114)
                                        (cv.Pair (cv.Num 112)
                                          (cv.Pair (cv.Num 114)
                                            (cv.Pair (cv.Num 101)
                                              (cv.Pair (cv.Num 116)
                                                (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 114) (cv.Num 0))))))))))))))))))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv_clos_interp_clos_interpreter (cv.Num 0)))))))
              (cv.Pair (cv.Num 10)
                (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0)))))
            (cv.Num 0)))
        (cv.Pair (cv.Num 10)
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 1) (cv.Num 0)))
              (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 1))) (cv.Num 0)))))))

/- HOL4: ∀cv_xs.
    cv_clos_interp_attach_interpreter cv_xs =
    cv$Pair (cv_clos_interp_compile_init (cv_closLang_has_install_list cv_xs)) cv_xs -/
def cv_clos_interp_attach_interpreter (cv_xs : cv) : cv :=
  cv.Pair (cv_clos_interp_compile_init (cv_closLang_has_install_list cv_xs)) cv_xs

/- HOL4: ∀cv_v.
    cv_flat_to_clos_compile_decs cv_v =
    cv_if (cv_ispair cv_v)
      (cv_APPEND (cv_flat_to_clos_compile (cv$Num 0) (cv$Pair (cv_fst cv_v) (cv$Num 0)))
         (cv_flat_to_clos_compile_decs (cv_snd cv_v))) (cv$Num 0) -/
def cv_flat_to_clos_compile_decs (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_APPEND (cv_flat_to_clos_compile (cv.Num 0) (cv.Pair (cv_fst cv_v) (cv.Num 0)))
      (cv_flat_to_clos_compile_decs (cv_snd cv_v)))
    (cv.Num 0)

/- HOL4: ∀cv_xs. cv_flat_to_clos_compile_prog cv_xs = cv_clos_interp_attach_interpreter (cv_flat_to_clos_compile_decs cv_xs) -/
def cv_flat_to_clos_compile_prog (cv_xs : cv) : cv :=
  cv_clos_interp_attach_interpreter (cv_flat_to_clos_compile_decs cv_xs)

/- HOL4: ∀x_v y_fvs. FILTER_lam_IS_SOME_lookup x_v y_fvs = FILTER (λv1. IS_SOME (lookup v1 y_fvs)) x_v -/
def FILTER_lam_IS_SOME_lookup {α : Type} (x_v : List Nat) (y_fvs : spt α) : List Nat :=
  FILTER (fun v1 => IS_SOME (lookup v1 y_fvs)) x_v

/- HOL4: ∀x_v y_v. FILTER_lam_IS_SOME_lookup_FST_ x_v y_v = FILTER (λv16. IS_SOME (lookup (FST (SND (SND v16))) (FST y_v))) x_v -/
def FILTER_lam_IS_SOME_lookup_FST_ (x_v : List ((Nat × mlstring) × flatLang.pat × Nat × flatLang.exp)) (y_v : spt Unit × flatLang.exp) : List ((Nat × mlstring) × flatLang.pat × Nat × flatLang.exp) :=
  FILTER (fun v16 => IS_SOME (lookup (Prod.fst (Prod.snd (Prod.snd v16))) (Prod.fst y_v))) x_v

/- HOL4: ∀x_v y_v. FILTER_lam__ x_v y_v = FILTER (λv7. v7 < y_v) x_v -/
def FILTER_lam__ (x_v : List Nat) (y_v : Nat) : List Nat := FILTER (fun v7 => v7 < y_v) x_v

/- HOL4: ∀x_v. FILTER_lam___is_const_row x_v = FILTER (λv1. ¬is_const_row v1) x_v -/
def FILTER_lam___is_const_row {α : Type} (x_v : List (pattern_semantics.pat × α)) : List (pattern_semantics.pat × α) :=
  FILTER (fun v1 => ¬is_const_row v1) x_v

/- HOL4: ∀x_v. FILTER_is_const_row x_v = FILTER is_const_row x_v -/
def FILTER_is_const_row {α : Type} (x_v : List (pattern_semantics.pat × α)) : List (pattern_semantics.pat × α) :=
  FILTER is_const_row x_v

/- HOL4: (∀cv_v.
     cv_exp_size_alt cv_v =
     cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
                (cv_add (cv$Num 1) (cv_exp_sizes_alt (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv_add
                   (cv_add (cv$Num 1) (cv_exp_sizes_alt (cv_map_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                   (cv_exp_size_alt (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
             (cv_add (cv$Num 1) (cv_exp_size_alt (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
                (cv_add (cv_add (cv$Num 1) (cv_exp_size_alt (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                   (cv_exp_sizes_alt (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                (cv_add (cv$Num 1) (cv_exp_sizes_alt (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
             (cv_add (cv$Num 1) (cv_exp_size_alt (cv_snd (cv_snd cv_v))))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
                (cv_add (cv_add (cv$Num 1) (cv_exp_size_alt (cv_fst (cv_snd (cv_snd cv_v)))))
                   (cv_exp_size_alt (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv_add (cv$Num 1) (cv_exp_size_alt (cv_snd (cv_snd cv_v)))))
             (cv_add (cv_add (cv$Num 1) (cv_exp_size_alt (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv_exp_sizes_alt (cv_fst (cv_snd (cv_snd cv_v))))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv_add
                (cv_add (cv_add (cv$Num 1) (cv_exp_size_alt (cv_fst (cv_snd (cv_snd cv_v)))))
                   (cv_exp_size_alt (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                (cv_exp_size_alt (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
             (cv_if (cv_ispair cv_v) (cv$Num 1) (cv$Num 0))))) ∧
  ∀cv_v.
    cv_exp_sizes_alt cv_v =
    cv_if (cv_ispair cv_v) (cv_add (cv_add (cv$Num 1) (cv_exp_size_alt (cv_fst cv_v))) (cv_exp_sizes_alt (cv_snd cv_v)))
      (cv$Num 0) -/
mutual
def cv_exp_size_alt (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 8) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 9) (cv_fst cv_v)) (cv_add (cv.Num 1) (cv_exp_sizes_alt (cv_snd (cv_snd (cv_snd cv_v)))))
          (cv_add (cv_add (cv.Num 1) (cv_exp_sizes_alt (cv_map_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
            (cv_exp_size_alt (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
        (cv_add (cv.Num 1) (cv_exp_size_alt (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
          (cv_add (cv_add (cv.Num 1) (cv_exp_size_alt (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
            (cv_exp_sizes_alt (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
          (cv_add (cv.Num 1) (cv_exp_sizes_alt (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
        (cv_add (cv.Num 1) (cv_exp_size_alt (cv_snd (cv_snd cv_v))))))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
          (cv_add (cv_add (cv.Num 1) (cv_exp_size_alt (cv_fst (cv_snd (cv_snd cv_v)))))
            (cv_exp_size_alt (cv_snd (cv_snd (cv_snd cv_v)))))
          (cv_add (cv.Num 1) (cv_exp_size_alt (cv_snd (cv_snd cv_v)))))
        (cv_add (cv_add (cv.Num 1) (cv_exp_size_alt (cv_snd (cv_snd (cv_snd cv_v)))))
          (cv_exp_sizes_alt (cv_fst (cv_snd (cv_snd cv_v))))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv_add
          (cv_add (cv_add (cv.Num 1) (cv_exp_size_alt (cv_fst (cv_snd (cv_snd cv_v)))))
            (cv_exp_size_alt (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
          (cv_exp_size_alt (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
        (cv_if (cv_ispair cv_v) (cv.Num 1) (cv.Num 0))))
def cv_exp_sizes_alt (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_add (cv_add (cv.Num 1) (cv_exp_size_alt (cv_fst cv_v))) (cv_exp_sizes_alt (cv_snd cv_v)))
    (cv.Num 0)
end

/- HOL4: ∀x_v. EXISTS_total_pat_MAP_FST x_v ⇔ EXISTS total_pat x_v -/
def EXISTS_total_pat_MAP_FST (x_v : List ast.pat) : Prop := EXISTS total_pat x_v

/- HOL4: ∀x_v. EXISTS_lam_pair_CASE_lam_lam_p x_v ⇔ EXISTS (λv10. case v10 of (v11,v13,v15,v17,v18) => v17) x_v -/
def EXISTS_lam_pair_CASE_lam_lam_p (x_v : List (mlstring × mlstring × Nat × Prop × flatLang.exp)) : Prop :=
  EXISTS
    (fun v10 =>
      match v10 with
      | (_, v12) =>
        match v12 with
        | (_, v14) =>
          match v14 with
          | (_, v16) =>
            match v16 with
            | (v17, _) => v17)
    x_v

/- HOL4: ∀x_v y_loc. EXISTS_is_rec x_v y_loc ⇔ EXISTS (is_rec y_loc) x_v -/
def EXISTS_is_rec (x_v : List bvi.exp) (y_loc : Nat) : Prop := EXISTS (is_rec y_loc) x_v

/- HOL4: ∀x_v. EXISTS_is_Or_row x_v ⇔ EXISTS is_Or_row x_v -/
def EXISTS_is_Or_row {α : Type} (x_v : List (pattern_semantics.pat × α)) : Prop := EXISTS is_Or_row x_v

/- HOL4: ∀x_v.
    EVERY_UNCURRY_lam_lam_pair_CAS x_v ⇔
    EVERY (λ(v10,v11). case v10 of (v12,v13) => closed (Fn «» NONE NONE v12 v11)) x_v -/
def EVERY_UNCURRY_lam_lam_pair_CAS (x_v : List ((Nat × closLang.exp) × closLang.exp)) : Prop :=
  EVERY
    (fun (v10, v11) =>
      match v10 with
      | (v12, _) => closed (Fn (implode []) none none v12 v11))
    x_v

/- HOL4: ∀x_v. EVERY_pure x_v ⇔ EVERY pure x_v -/
def EVERY_pure (x_v : List closLang.exp) : Prop := EVERY closLang.pure x_v

/- HOL4: ∀x_v y_m. EVERY_pure_exp x_v y_m ⇔ EVERY (pure_exp y_m) x_v -/
def EVERY_pure_exp (x_v : List bvi.exp) (y_m : Nat) : Prop := EVERY (pure_exp y_m) x_v

/- HOL4: ∀x_v y_used. EVERY_lam_pair_CASE_lam_lam_pa x_v y_used ⇔ EVERY (λv2. case v2 of (v3,v5,v6) => ¬is_used y_used v3) x_v -/
def EVERY_lam_pair_CASE_lam_lam_pa (x_v : List (mlstring × mlstring × ast.exp)) (y_used : fmap mlstring Unit × long_names) : Prop :=
  EVERY
    (fun v2 =>
      match v2 with
      | (v3, v4) =>
        match v4 with
        | (_, _) => ¬is_used y_used v3)
    x_v

/- HOL4: ∀x_v y_used. EVERY_lam___is_used_pat_bindin x_v y_used ⇔ EVERY (λv3. ¬is_used y_used v3) x_v -/
def EVERY_lam___is_used_pat_bindin (x_v : List mlstring) (y_used : fmap mlstring Unit × long_names) : Prop :=
  EVERY (fun v3 => ¬is_used y_used v3) x_v

/- HOL4: (∀cv_v.
     cv_displayLang_display_to_str_tree cv_v =
     cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
          (cv_if (cv_NULL (cv_snd cv_v))
             (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 40) (cv$Pair (cv$Num 41) (cv$Num 0)))))
             (cv$Pair (cv$Num 1)
                (cv_MAP_GrabLine_display_to_str_tr (cv_displayLang_display_to_str_tree_list (cv_snd cv_v)))))
          (cv_if (cv_NULL (cv_snd cv_v))
             (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 40) (cv$Pair (cv$Num 41) (cv$Num 0)))))
             (cv$Pair (cv$Num 1) (cv_displayLang_display_to_str_tree_list (cv_snd cv_v)))))
       (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Pair (cv$Num 0) (cv_snd cv_v))
          (cv_if (cv_ispair cv_v)
             (cv$Pair (cv$Num 1)
                (cv$Pair (cv$Pair (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_v))))
                   (cv_displayLang_display_to_str_tree_list (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)))) ∧
  ∀cv_v.
    cv_displayLang_display_to_str_tree_list cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair (cv_displayLang_display_to_str_tree (cv_fst cv_v))
         (cv_displayLang_display_to_str_tree_list (cv_snd cv_v))) (cv$Num 0) -/
mutual
def cv_displayLang_display_to_str_tree (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
      (cv_if (cv_NULL (cv_snd cv_v))
        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 40) (cv.Pair (cv.Num 41) (cv.Num 0)))))
        (cv.Pair (cv.Num 1)
          (cv_MAP_GrabLine_display_to_str_tr (cv_displayLang_display_to_str_tree_list (cv_snd cv_v)))))
      (cv_if (cv_NULL (cv_snd cv_v))
        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 40) (cv.Pair (cv.Num 41) (cv.Num 0)))))
        (cv.Pair (cv.Num 1) (cv_displayLang_display_to_str_tree_list (cv_snd cv_v)))))
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Pair (cv.Num 0) (cv_snd cv_v))
      (cv_if (cv_ispair cv_v)
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Pair (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_v))))
            (cv_displayLang_display_to_str_tree_list (cv_snd (cv_snd (cv_snd cv_v))))))
        (cv.Num 0)))
def cv_displayLang_display_to_str_tree_list (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv.Pair (cv_displayLang_display_to_str_tree (cv_fst cv_v)) (cv_displayLang_display_to_str_tree_list (cv_snd cv_v)))
    (cv.Num 0)
end

/- HOL4: ∀x_x. dest_Op_Nil_dest_Constant x_x = dest_Op_Nil dest_Constant x_x -/
def dest_Op_Nil_dest_Constant (x_x : closLang.exp) : Option const_part := dest_Op_Nil dest_Constant x_x

/- HOL4: ∀x_x. dest_Op_Nil_dest_Const x_x = dest_Op_Nil dest_Const x_x -/
def dest_Op_Nil_dest_Const (x_x : closLang.exp) : Option Int := dest_Op_Nil dest_Const x_x

/- HOL4: ∀x_x. dest_Op_Nil_dest_Cons x_x = dest_Op_Nil dest_Cons x_x -/
def dest_Op_Nil_dest_Cons (x_x : closLang.exp) : Option Nat := dest_Op_Nil dest_Cons x_x

/- HOL4: ∀x_v. dest_Op_dest_Constant x_v = dest_Op dest_Constant x_v -/
def dest_Op_dest_Constant (x_v : closLang.exp) : Option (const_part × List closLang.exp) :=
  dest_Op dest_Constant x_v

/- HOL4: ∀x_v. dest_Op_dest_Const x_v = dest_Op dest_Const x_v -/
def dest_Op_dest_Const (x_v : closLang.exp) : Option (Int × List closLang.exp) := dest_Op dest_Const x_v

/- HOL4: ∀x_v. dest_Op_dest_Cons x_v = dest_Op dest_Cons x_v -/
def dest_Op_dest_Cons (x_v : closLang.exp) : Option (Nat × List closLang.exp) := dest_Op dest_Cons x_v

/- HOL4: from_clos_known_clos_known_inliningDecision inlD_Nothing = cv$Num 0 ∧
  (∀v0. from_clos_known_clos_known_inliningDecision (inlD_Annotate v0) = cv$Pair (cv$Num 1) (cv$Num v0)) ∧
  ∀v0.
    from_clos_known_clos_known_inliningDecision (inlD_LetInline v0) = cv$Pair (cv$Num 2) (from_closLang_closLang_exp v0) -/
def from_clos_known_clos_known_inliningDecision : inliningDecision → cv
  | inlD_Nothing => cv.Num 0
  | inlD_Annotate v0 => cv.Pair (cv.Num 1) (cv.Num v0)
  | inlD_LetInline v0 => cv.Pair (cv.Num 2) (from_closLang_closLang_exp v0)

/- HOL4: ∀x_xs y_v0 y_t x_t.
    compile_unsafe_index_lam_compi x_xs y_v0 y_t x_t =
    compile_unsafe_index x_t (λv2. compile_smallnum_arith y_t y_v0 v2) x_xs -/
def compile_unsafe_index_lam_compi (x_xs : List closLang.exp) (y_v0 : ast.arith) (y_t : tra) (x_t : tra) : closLang.exp :=
  compile_unsafe_index x_t (fun v2 => compile_smallnum_arith y_t y_v0 v2) x_xs

/- HOL4: ∀x_xs y_v0 y_t x_t.
    compile_unsafe_index_lam_compi_2 x_xs y_v0 y_t x_t =
    compile_unsafe_index x_t (λv2. compile_smallnum_test y_t y_v0 v2) x_xs -/
def compile_unsafe_index_lam_compi_2 (x_xs : List closLang.exp) (y_v0 : test) (y_t : tra) (x_t : tra) : closLang.exp :=
  compile_unsafe_index x_t (fun v2 => compile_smallnum_test y_t y_v0 v2) x_xs

/- HOL4: ∀cv_v. cv_clos_to_bvl_recordtype.config.seldef.start cv_v = cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (cv$Num 0) -/
def cv_clos_to_bvl_recordtype.config.seldef.start (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (cv.Num 0)

/- HOL4: ∀v0 v1 v2 v3.
    from_clos_known_clos_known_config (config v0 v1 v2 v3) =
    cv$Pair (cv$Num v0)
      (cv$Pair (cv$Num v1) (cv$Pair (cv$Num v2) (from_sptree_sptree_spt from_clos_known_clos_known_val_approx v3))) -/
def from_clos_known_clos_known_config : clos_known.config → cv
  | { inline_max_body_size := v0, inline_factor := v1, initial_inline_factor := v2, val_approx_spt := v3 } =>
    cv.Pair (cv.Num v0)
      (cv.Pair (cv.Num v1) (cv.Pair (cv.Num v2) (from_sptree_sptree_spt from_clos_known_clos_known_val_approx v3)))

/- HOL4: ∀v0 v1 v2 v3 v4 v5 v6.
    from_clos_to_bvl_clos_to_bvl_config (config v0 v1 v2 v3 v4 v5 v6) =
    cv$Pair (cv$Num v0)
      (cv$Pair (cv$Num v1)
         (cv$Pair (b2c v2)
            (cv$Pair (from_option from_clos_known_clos_known_config v3)
               (cv$Pair (b2c v4)
                  (cv$Pair
                     (from_pair (from_sptree_sptree_spt from_unit)
                        (from_list (from_pair cv$Num (from_pair cv$Num from_closLang_closLang_exp))) v5) (cv$Num v6)))))) -/
def from_clos_to_bvl_clos_to_bvl_config : clos_to_bvl.config → cv
  | { next_loc := v0, start := v1, do_mti := v2, known_conf := v3, do_call := v4, call_state := v5, max_app := v6 } =>
    cv.Pair (cv.Num v0)
      (cv.Pair (cv.Num v1)
        (cv.Pair (b2c v2)
          (cv.Pair (from_option from_clos_known_clos_known_config v3)
            (cv.Pair (b2c v4)
              (cv.Pair
                (from_pair (from_sptree_sptree_spt from_unit)
                  (from_list (from_pair cv.Num (from_pair cv.Num from_closLang_closLang_exp))) v5)
                (cv.Num v6))))))

/- HOL4: ∀cv_v. cv_clos_to_bvl_recordtype.config.seldef.next_loc cv_v = cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv$Num 0) -/
def cv_clos_to_bvl_recordtype.config.seldef.next_loc (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_clos_to_bvl_recordtype.config.seldef.max_app cv_v =
    cv_if (cv_ispair cv_v) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0) -/
def cv_clos_to_bvl_recordtype.config.seldef.max_app (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_clos_to_bvl_recordtype.config.seldef.known_conf cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0) -/
def cv_clos_to_bvl_recordtype.config.seldef.known_conf (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_clos_to_bvl_recordtype.config.seldef.do_mti cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0) -/
def cv_clos_to_bvl_recordtype.config.seldef.do_mti (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_clos_to_bvl_recordtype.config.seldef.do_call cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0) -/
def cv_clos_to_bvl_recordtype.config.seldef.do_call (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)

/- HOL4: ∀cv_n cv_num_args cv_i.
    cv_clos_to_bvl_recc_Let cv_n cv_num_args cv_i =
    cv$Pair (cv$Num 2)
      (cv$Pair
         (cv$Pair
            (cv$Pair (cv$Num 8)
               (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv$Num 2)))
                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0)))) (cv$Num 0))
         (cv$Pair (cv$Num 2)
            (cv$Pair
               (cv$Pair
                  (cv$Pair (cv$Num 8)
                     (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv$Num 30)))
                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                           (cv$Pair (cv_clos_to_bvl_mk_const (cv_sub cv_num_args (cv$Num 1)))
                              (cv$Pair (cv_clos_to_bvl_mk_label cv_n) (cv$Num 0)))))) (cv$Num 0))
               (cv$Pair (cv$Num 2)
                  (cv$Pair
                     (cv$Pair
                        (cv$Pair (cv$Num 8)
                           (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 1))
                              (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                 (cv$Pair (cv_clos_to_bvl_mk_const cv_i)
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0)))))) (cv$Num 0))
                     (cv$Pair (cv$Num 0) (cv$Num 1))))))) -/
def cv_clos_to_bvl_recc_Let (cv_n : cv) (cv_num_args : cv) (cv_i : cv) : cv :=
  cv.Pair (cv.Num 2)
    (cv.Pair
      (cv.Pair
        (cv.Pair (cv.Num 8)
          (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) (cv.Num 2)))
            (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 0))))
        (cv.Num 0))
      (cv.Pair (cv.Num 2)
        (cv.Pair
          (cv.Pair
            (cv.Pair (cv.Num 8)
              (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv.Num 30)))
                (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0))
                  (cv.Pair (cv_clos_to_bvl_mk_const (cv_sub cv_num_args (cv.Num 1)))
                    (cv.Pair (cv_clos_to_bvl_mk_label cv_n) (cv.Num 0))))))
            (cv.Num 0))
          (cv.Pair (cv.Num 2)
            (cv.Pair
              (cv.Pair
                (cv.Pair (cv.Num 8)
                  (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 1))
                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0))
                      (cv.Pair (cv_clos_to_bvl_mk_const cv_i) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0))))))
                (cv.Num 0))
              (cv.Pair (cv.Num 0) (cv.Num 1)))))))

/- HOL4: ∀cv_rest cv_nargs cv_n cv_k.
    cv_clos_to_bvl_recc_Lets cv_n cv_nargs cv_k cv_rest =
    cv_if (cv_lt (cv$Num 0) cv_k)
      (let
         cv0 = cv_sub cv_k (cv$Num 1)
       in
         cv$Pair (cv$Num 2)
           (cv$Pair
              (cv$Pair (cv_clos_to_bvl_recc_Let (cv_add cv_n (cv_mul (cv$Num 2) cv0)) (cv_fst cv_nargs) cv0) (cv$Num 0))
              (cv_clos_to_bvl_recc_Lets cv_n (cv_snd cv_nargs) cv0 cv_rest))) cv_rest -/
def cv_clos_to_bvl_recc_Lets (cv_n : cv) (cv_nargs : cv) (cv_k : cv) (cv_rest : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_k)
    (let cv0 := cv_sub cv_k (cv.Num 1);
    cv.Pair (cv.Num 2)
      (cv.Pair
        (cv.Pair (cv_clos_to_bvl_recc_Let (cv_add cv_n (cv_mul (cv.Num 2) cv0)) (cv_fst cv_nargs) cv0) (cv.Num 0))
        (cv_clos_to_bvl_recc_Lets cv_n (cv_snd cv_nargs) cv0 cv_rest)))
    cv_rest

/- HOL4: ∀cv_n cv_num_args cv_i.
    cv_clos_to_bvl_recc_Let0 cv_n cv_num_args cv_i =
    cv$Pair (cv$Num 2)
      (cv$Pair
         (cv$Pair
            (cv$Pair (cv$Num 8)
               (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv$Num 30)))
                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                     (cv$Pair (cv_clos_to_bvl_mk_const (cv_sub cv_num_args (cv$Num 1)))
                        (cv$Pair (cv_clos_to_bvl_mk_label cv_n) (cv$Num 0)))))) (cv$Num 0))
         (cv$Pair (cv$Num 2)
            (cv$Pair
               (cv$Pair
                  (cv$Pair (cv$Num 8)
                     (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 1))
                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                           (cv$Pair (cv_clos_to_bvl_mk_const cv_i) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0))))))
                  (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Num 1))))) -/
def cv_clos_to_bvl_recc_Let0 (cv_n : cv) (cv_num_args : cv) (cv_i : cv) : cv :=
  cv.Pair (cv.Num 2)
    (cv.Pair
      (cv.Pair
        (cv.Pair (cv.Num 8)
          (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv.Num 30)))
            (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0))
              (cv.Pair (cv_clos_to_bvl_mk_const (cv_sub cv_num_args (cv.Num 1)))
                (cv.Pair (cv_clos_to_bvl_mk_label cv_n) (cv.Num 0))))))
        (cv.Num 0))
      (cv.Pair (cv.Num 2)
        (cv.Pair
          (cv.Pair
            (cv.Pair (cv.Num 8)
              (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 1))
                (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0))
                  (cv.Pair (cv_clos_to_bvl_mk_const cv_i) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0))))))
            (cv.Num 0))
          (cv.Pair (cv.Num 0) (cv.Num 1)))))

/- HOL4: ∀cv_v.
    cv_clos_to_bvl_part_hash cv_v =
    cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv_mod (cv_add (cv$Num 17) (cv_snd cv_v)) (cv$Num 999983))
         (cv_mod
            (cv_add (cv_mlstring_strlen (cv_snd cv_v))
               (cv_mul (cv$Num 3) (cv_SUM (cv_MAP_ORD_explode (cv_mlstring_explode (cv_snd cv_v)))))) (cv$Num 999983)))
      (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv_mod (cv_abs (cv_integer_ABS (cv_snd cv_v))) (cv$Num 999983))
         (cv_if (cv_ispair cv_v)
            (cv_mod
               (cv_add (cv_add (cv$Num 18) (cv_mul (cv$Num 5) (cv_fst (cv_snd cv_v))))
                  (cv_mul (cv$Num 7) (cv_SUM (cv_snd (cv_snd cv_v))))) (cv$Num 999983)) (cv$Num 0))) -/
def cv_clos_to_bvl_part_hash (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv_mod (cv_add (cv.Num 17) (cv_snd cv_v)) (cv.Num 999983))
      (cv_mod
        (cv_add (cv_mlstring_strlen (cv_snd cv_v))
          (cv_mul (cv.Num 3) (cv_SUM (cv_MAP_ORD_explode (cv_mlstring_explode (cv_snd cv_v))))))
        (cv.Num 999983)))
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv_mod (cv_abs (cv_integer_ABS (cv_snd cv_v))) (cv.Num 999983))
      (cv_if (cv_ispair cv_v)
        (cv_mod
          (cv_add (cv_add (cv.Num 18) (cv_mul (cv.Num 5) (cv_fst (cv_snd cv_v))))
            (cv_mul (cv.Num 7) (cv_SUM (cv_snd (cv_snd cv_v)))))
          (cv.Num 999983))
        (cv.Num 0)))

/- HOL4: ∀cv_max_app cv_start_loc.
    cv_clos_to_bvl_init_globals cv_max_app cv_start_loc =
    cv$Pair (cv$Num 2)
      (cv$Pair
         (cv$Pair
            (cv$Pair (cv$Num 8)
               (cv$Pair (cv$Pair (cv$Num 5) (cv$Num 2))
                  (cv$Pair
                     (cv$Pair (cv$Num 8) (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 1))) (cv$Num 0)))
                     (cv$Num 0)))) (cv$Num 0))
         (cv$Pair (cv$Num 2)
            (cv$Pair
               (cv$Pair
                  (cv$Pair (cv$Num 8)
                     (cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 1) (cv$Num 0)))
                        (cv$Pair
                           (cv$Pair (cv$Num 8)
                              (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv$Num 0)))
                                 (cv_REVERSE (cv_genlist_0_lam_Op_BlockOp_Cons_ cv_max_app cv_max_app (cv$Num 0)))))
                           (cv$Num 0)))) (cv$Num 0))
               (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv$Num 1) cv_start_loc) (cv$Num 0))))))) -/
def cv_clos_to_bvl_init_globals (cv_max_app : cv) (cv_start_loc : cv) : cv :=
  cv.Pair (cv.Num 2)
    (cv.Pair
      (cv.Pair
        (cv.Pair (cv.Num 8)
          (cv.Pair (cv.Pair (cv.Num 5) (cv.Num 2))
            (cv.Pair (cv.Pair (cv.Num 8) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 1))) (cv.Num 0)))
              (cv.Num 0))))
        (cv.Num 0))
      (cv.Pair (cv.Num 2)
        (cv.Pair
          (cv.Pair
            (cv.Pair (cv.Num 8)
              (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 1) (cv.Num 0)))
                (cv.Pair
                  (cv.Pair (cv.Num 8)
                    (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv.Num 0)))
                      (cv_REVERSE (cv_genlist_0_lam_Op_BlockOp_Cons_ cv_max_app cv_max_app (cv.Num 0)))))
                  (cv.Num 0))))
            (cv.Num 0))
          (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 1) cv_start_loc) (cv.Num 0)))))))

/- HOL4: ∀cv_max_app.
    cv_clos_to_bvl_init_code cv_max_app =
    cv_fromList
      (cv_APPEND (cv_genlist_0_lam_____2_generate_g cv_max_app cv_max_app (cv$Num 0))
         (cv_FLAT (cv_genlist_0_lam_genlist_0_lam___ cv_max_app (cv$Num 0)))) -/
def cv_clos_to_bvl_init_code (cv_max_app : cv) : cv :=
  cv_fromList
    (cv_APPEND (cv_genlist_0_lam_____2_generate_g cv_max_app cv_max_app (cv.Num 0))
      (cv_FLAT (cv_genlist_0_lam_genlist_0_lam___ cv_max_app (cv.Num 0))))

/- HOL4: ∀cv_n cv_v cv_l.
    cv_clos_to_bvl_add_src_names cv_n cv_v cv_l =
    cv_if (cv_ispair cv_v)
      (cv_clos_to_bvl_add_src_names (cv_add cv_n (cv$Num 2)) (cv_snd cv_v)
         (cv_insert cv_n
            (cv_mlstring_concat
               (cv$Pair (cv_fst cv_v)
                  (cv$Pair
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 95)
                           (cv$Pair (cv$Num 99)
                              (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 115) (cv$Num 0)))))))
                     (cv$Num 0)))) (cv_insert (cv_add cv_n (cv$Num 1)) (cv_fst cv_v) cv_l))) cv_l -/
def cv_clos_to_bvl_add_src_names (cv_n : cv) (cv_v : cv) (cv_l : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_clos_to_bvl_add_src_names (cv_add cv_n (cv.Num 2)) (cv_snd cv_v)
      (cv_insert cv_n
        (cv_mlstring_concat
          (cv.Pair (cv_fst cv_v)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 95)
                  (cv.Pair (cv.Num 99)
                    (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 115) (cv.Num 0)))))))
              (cv.Num 0))))
        (cv_insert (cv_add cv_n (cv.Num 1)) (cv_fst cv_v) cv_l)))
    cv_l

/- HOL4: (∀cv_v cv_l.
     cv_clos_to_bvl_get_src_names_sing cv_v cv_l =
     cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
                (cv_clos_to_bvl_get_src_names_list (cv_snd (cv_snd (cv_snd cv_v))) cv_l)
                (let
                   cv0 =
                     cv_clos_to_bvl_get_src_names_list (cv_map_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                       cv_l;
                   cv1 = cv_clos_to_bvl_get_src_names_sing (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv0
                 in
                   cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                     (cv_clos_to_bvl_add_src_names (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd cv_v)) cv1)
                     cv1))
             (let
                cv0 = cv_clos_to_bvl_get_src_names_sing (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_l
              in
                cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv_clos_to_bvl_add_src_names (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))
                     (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Num 0)) cv0) cv0))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
                (cv_clos_to_bvl_get_src_names_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                   (cv_clos_to_bvl_get_src_names_sing (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_l))
                (cv_clos_to_bvl_get_src_names_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) cv_l))
             (cv_clos_to_bvl_get_src_names_sing (cv_snd (cv_snd cv_v)) cv_l)))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
                (cv_clos_to_bvl_get_src_names_sing (cv_fst (cv_snd (cv_snd cv_v)))
                   (cv_clos_to_bvl_get_src_names_sing (cv_snd (cv_snd (cv_snd cv_v))) cv_l))
                (cv_clos_to_bvl_get_src_names_sing (cv_snd (cv_snd cv_v)) cv_l))
             (cv_clos_to_bvl_get_src_names_list (cv_fst (cv_snd (cv_snd cv_v)))
                (cv_clos_to_bvl_get_src_names_sing (cv_snd (cv_snd (cv_snd cv_v))) cv_l)))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv_clos_to_bvl_get_src_names_sing (cv_fst (cv_snd (cv_snd cv_v)))
                (cv_clos_to_bvl_get_src_names_sing (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                   (cv_clos_to_bvl_get_src_names_sing (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) cv_l)))
             (cv_if (cv_ispair cv_v) cv_l (cv$Num 0))))) ∧
  ∀cv_v cv_l.
    cv_clos_to_bvl_get_src_names_list cv_v cv_l =
    cv_if (cv_ispair cv_v)
      (cv_clos_to_bvl_get_src_names_list (cv_snd cv_v) (cv_clos_to_bvl_get_src_names_sing (cv_fst cv_v) cv_l)) cv_l -/
mutual
def cv_clos_to_bvl_get_src_names_sing : cv → cv → cv
  | cv_v, cv_l =>
    if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
            cv_clos_to_bvl_get_src_names_list (cv_snd (cv_snd (cv_snd cv_v))) cv_l
          else
            let cv0 :=
              cv_clos_to_bvl_get_src_names_list (cv_map_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) cv_l;
            let cv1 := cv_clos_to_bvl_get_src_names_sing (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv0;
            cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
              (cv_clos_to_bvl_add_src_names (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd cv_v)) cv1) cv1
        else
          let cv0 := cv_clos_to_bvl_get_src_names_sing (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_l;
          cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
            (cv_clos_to_bvl_add_src_names (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))
              (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Num 0)) cv0)
            cv0
      else
        if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
            cv_clos_to_bvl_get_src_names_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
              (cv_clos_to_bvl_get_src_names_sing (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_l)
          else cv_clos_to_bvl_get_src_names_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) cv_l
        else cv_clos_to_bvl_get_src_names_sing (cv_snd (cv_snd cv_v)) cv_l
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
            cv_clos_to_bvl_get_src_names_sing (cv_fst (cv_snd (cv_snd cv_v)))
              (cv_clos_to_bvl_get_src_names_sing (cv_snd (cv_snd (cv_snd cv_v))) cv_l)
          else cv_clos_to_bvl_get_src_names_sing (cv_snd (cv_snd cv_v)) cv_l
        else
          cv_clos_to_bvl_get_src_names_list (cv_fst (cv_snd (cv_snd cv_v)))
            (cv_clos_to_bvl_get_src_names_sing (cv_snd (cv_snd (cv_snd cv_v))) cv_l)
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          cv_clos_to_bvl_get_src_names_sing (cv_fst (cv_snd (cv_snd cv_v)))
            (cv_clos_to_bvl_get_src_names_sing (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
              (cv_clos_to_bvl_get_src_names_sing (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) cv_l))
        else cv_if (cv_ispair cv_v) cv_l (cv.Num 0)
  termination_by v _ => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_clos_to_bvl_get_src_names_list : cv → cv → cv
  | cv_v, cv_l =>
    if h : c2b (cv_ispair cv_v) then
      cv_clos_to_bvl_get_src_names_list (cv_snd cv_v) (cv_clos_to_bvl_get_src_names_sing (cv_fst cv_v) cv_l)
    else cv_l
  termination_by v _ => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_es cv_l. cv_clos_to_bvl_get_src_names cv_es cv_l = cv_clos_to_bvl_get_src_names_list cv_es cv_l -/
def cv_clos_to_bvl_get_src_names (cv_es : cv) (cv_l : cv) : cv := cv_clos_to_bvl_get_src_names_list cv_es cv_l

/- HOL4: ∀cv_cl cv_n. cv_clos_to_bvl_free_let cv_cl cv_n = cv_genlist_0_lam_Op_BlockOp_ElemA_1 cv_n cv_cl (cv$Num 0) -/
def cv_clos_to_bvl_free_let (cv_cl : cv) (cv_n : cv) : cv :=
  cv_genlist_0_lam_Op_BlockOp_ElemA_1 cv_n cv_cl (cv.Num 0)

/- HOL4: ∀cv.
    cv_clos_to_bvl_force_thunk_code cv =
    cv$Pair (cv$Num 1)
      (cv$Pair
         (cv$Pair (cv$Num 8)
            (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 16) (cv$Pair (cv$Num 1) (cv$Num 0))))
               (cv$Pair
                  (cv$Pair (cv$Num 8)
                     (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv$Num 1)))
                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0)))) (cv$Num 0))))
         (cv$Pair
            (cv$Pair (cv$Num 2)
               (cv$Pair
                  (cv$Pair
                     (cv$Pair (cv$Num 6)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair
                                 (cv$Pair (cv$Num 8)
                                    (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 8)
                                          (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv$Num 0)))
                                             (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0)))) (cv$Num 0)))))))
                     (cv$Num 0))
                  (cv$Pair (cv$Num 2)
                     (cv$Pair
                        (cv$Pair
                           (cv$Pair (cv$Num 8)
                              (cv$Pair (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 1) (cv$Num 0)))
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0))))) (cv$Num 0))
                        (cv$Pair (cv$Num 0) (cv$Num 1))))))
            (cv$Pair (cv$Num 2)
               (cv$Pair
                  (cv$Pair
                     (cv$Pair (cv$Num 6)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                              (cv$Pair
                                 (cv$Pair (cv$Num 8)
                                    (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0)))))) (cv$Num 0))
                  (cv$Pair (cv$Num 2)
                     (cv$Pair
                        (cv$Pair
                           (cv$Pair (cv$Num 8)
                              (cv$Pair (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 1) (cv$Num 0)))
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0))))) (cv$Num 0))
                        (cv$Pair (cv$Num 0) (cv$Num 1)))))))) -/
def cv_clos_to_bvl_force_thunk_code (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 1)
    (HOL.cv.Pair
      (HOL.cv.Pair (HOL.cv.Num 8)
        (HOL.cv.Pair
          (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 16) (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 0))))
          (HOL.cv.Pair
            (HOL.cv.Pair (HOL.cv.Num 8)
              (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 1)))
                (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1)) (HOL.cv.Num 0))))
            (HOL.cv.Num 0))))
      (HOL.cv.Pair
        (HOL.cv.Pair (HOL.cv.Num 2)
          (HOL.cv.Pair
            (HOL.cv.Pair
              (HOL.cv.Pair (HOL.cv.Num 6)
                (HOL.cv.Pair (HOL.cv.Num 0)
                  (HOL.cv.Pair (HOL.cv.Num 0)
                    (HOL.cv.Pair
                      (HOL.cv.Pair (HOL.cv.Num 8)
                        (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                          (HOL.cv.Num 0)))
                      (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1))
                        (HOL.cv.Pair
                          (HOL.cv.Pair (HOL.cv.Num 8)
                            (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 0)))
                              (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1)) (HOL.cv.Num 0))))
                          (HOL.cv.Num 0)))))))
              (HOL.cv.Num 0))
            (HOL.cv.Pair (HOL.cv.Num 2)
              (HOL.cv.Pair
                (HOL.cv.Pair
                  (HOL.cv.Pair (HOL.cv.Num 8)
                    (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 8) (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 0)))
                      (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0))
                        (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1)) (HOL.cv.Num 0)))))
                  (HOL.cv.Num 0))
                (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1))))))
        (HOL.cv.Pair (HOL.cv.Num 2)
          (HOL.cv.Pair
            (HOL.cv.Pair
              (HOL.cv.Pair (HOL.cv.Num 6)
                (HOL.cv.Pair (HOL.cv.Num 0)
                  (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 0))
                    (HOL.cv.Pair
                      (HOL.cv.Pair (HOL.cv.Num 8)
                        (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                          (HOL.cv.Num 0)))
                      (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1)) (HOL.cv.Num 0))))))
              (HOL.cv.Num 0))
            (HOL.cv.Pair (HOL.cv.Num 2)
              (HOL.cv.Pair
                (HOL.cv.Pair
                  (HOL.cv.Pair (HOL.cv.Num 8)
                    (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 8) (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 0)))
                      (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0))
                        (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1)) (HOL.cv.Num 0)))))
                  (HOL.cv.Num 0))
                (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1))))))))

/- HOL4: ∀cv_ys cv_xs.
    cv_clos_to_bvl_code_merge cv_xs cv_ys =
    (let
       cv0 = cv$Pair cv_xs cv_ys
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_ispair (cv_snd cv0))
               (cv_if (cv_lt (cv_fst (cv_fst (cv_fst cv0))) (cv_fst (cv_fst (cv_snd cv0))))
                  (cv$Pair (cv_fst (cv_fst cv0)) (cv_clos_to_bvl_code_merge (cv_snd (cv_fst cv0)) cv_ys))
                  (cv$Pair (cv_fst (cv_snd cv0)) (cv_clos_to_bvl_code_merge cv_xs (cv_snd (cv_snd cv0))))) cv_xs)
            (cv_if (cv_ispair (cv_snd cv0)) cv_ys (cv$Num 0))) (cv$Num 0)) -/
def cv_clos_to_bvl_code_merge (cv_xs : cv) (cv_ys : cv) : cv :=
  let cv0 := cv.Pair cv_xs cv_ys;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_fst cv0))
      (cv_if (cv_ispair (cv_snd cv0))
        (cv_if (cv_lt (cv_fst (cv_fst (cv_fst cv0))) (cv_fst (cv_fst (cv_snd cv0))))
          (cv.Pair (cv_fst (cv_fst cv0)) (cv_clos_to_bvl_code_merge (cv_snd (cv_fst cv0)) cv_ys))
          (cv.Pair (cv_fst (cv_snd cv0)) (cv_clos_to_bvl_code_merge cv_xs (cv_snd (cv_snd cv0)))))
        cv_xs)
      (cv_if (cv_ispair (cv_snd cv0)) cv_ys (cv.Num 0)))
    (cv.Num 0)

theorem cv_clos_to_bvl_code_split_le (v xs ys : cv) : 3 ≤ sizeOf xs ∧ 3 ≤ sizeOf ys →
    sizeOf (cv_fst (cv_clos_to_bvl_code_split v xs ys)) + 3 ≤ sizeOf v + sizeOf xs + sizeOf ys ∧
    sizeOf (cv_snd (cv_clos_to_bvl_code_split v xs ys)) + 3 ≤ sizeOf v + sizeOf xs + sizeOf ys := by
  induction v generalizing xs ys with
  | Num n => intro h; rw [cv_clos_to_bvl_code_split]; simp only [cv_if, CvLess.c2b_ispair, cvp, CvLess.fst_pair, CvLess.snd_pair, CvLess.size_num, Nat.zero_ne_one, if_false]; omega
  | Pair a b _ ih =>
    intro h; rw [cv_clos_to_bvl_code_split]; simp only [cv_if, CvLess.c2b_ispair, cvp, if_true, CvLess.fst_pair, CvLess.snd_pair]
    have := ih (.Pair a ys) xs; simp only [CvLess.size_pair] at *; omega

/- HOL4: ∀cv_v.
    cv_clos_to_bvl_code_sort cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (let
            cv0 =
              cv_clos_to_bvl_code_split (cv_snd (cv_snd cv_v)) (cv$Pair (cv_fst cv_v) (cv$Num 0))
                (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Num 0))
          in
            cv_if (cv_ispair cv0)
              (cv_clos_to_bvl_code_merge (cv_clos_to_bvl_code_sort (cv_fst cv0)) (cv_clos_to_bvl_code_sort (cv_snd cv0)))
              (cv$Num 0)) (cv$Pair (cv_fst cv_v) (cv$Num 0))) (cv$Num 0) -/
def cv_clos_to_bvl_code_sort (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (let cv0 :=
        cv_clos_to_bvl_code_split (cv_snd (cv_snd cv_v)) (cv.Pair (cv_fst cv_v) (cv.Num 0))
          (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Num 0));
      cv_if (cv_ispair cv0)
        (cv_clos_to_bvl_code_merge (cv_clos_to_bvl_code_sort (cv_fst cv0)) (cv_clos_to_bvl_code_sort (cv_snd cv0)))
        (cv.Num 0))
      (cv.Pair (cv_fst cv_v) (cv.Num 0)))
    (cv.Num 0)

/- HOL4: ∀cv_md cv_xs. cv_backend_common_add_metadata cv_md cv_xs = cv_MAP_lam_pair_CASE_lam_lam_pair_3 cv_xs cv_md -/
def cv_backend_common_add_metadata (cv_md : cv) (cv_xs : cv) : cv :=
  cv_MAP_lam_pair_CASE_lam_lam_pair_3 cv_xs cv_md

/- HOL4: ∀cv. cv_backend_common_empty_metadata cv = cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0) -/
def cv_backend_common_empty_metadata (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)) (HOL.cv.Num 0)

/- HOL4: ∀cv_prog. cv_clos_annotate_compile cv_prog = cv_MAP_lam_pair_CASE_lam_lam_pair_2 cv_prog -/
def cv_clos_annotate_compile (cv_prog : cv) : cv := cv_MAP_lam_pair_CASE_lam_lam_pair_2 cv_prog

/- HOL4: ∀cv_t cv_n cv_i.
    cv_clos_call_GENLIST_Var cv_t cv_i cv_n =
    cv_if (cv_lt (cv$Num 0) cv_n)
      (cv_APPEND (cv_clos_call_GENLIST_Var cv_t (cv_add cv_i (cv$Num 1)) (cv_sub cv_n (cv$Num 1)))
         (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv_sub cv_n (cv$Num 1)))) (cv$Num 0))) (cv$Num 0) -/
def cv_clos_call_GENLIST_Var (cv_t : cv) (cv_i : cv) (cv_n : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_n)
    (cv_APPEND (cv_clos_call_GENLIST_Var cv_t (cv_add cv_i (cv.Num 1)) (cv_sub cv_n (cv.Num 1)))
      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv_sub cv_n (cv.Num 1)))) (cv.Num 0)))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_t cv_loc cv_i.
    cv_clos_call_calls_list cv_t cv_i cv_loc cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv$Pair
            (cv$Pair (cv_fst (cv_fst cv_v))
               (cv$Pair (cv$Num 6)
                  (cv$Pair cv_t
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv_add cv_loc (cv$Num 1))
                           (cv_clos_call_GENLIST_Var cv_t (cv$Num 1) (cv_fst (cv_fst cv_v))))))))
            (cv_clos_call_calls_list cv_t (cv_add cv_i (cv$Num 1)) (cv_add cv_loc (cv$Num 2)) (cv_snd cv_v))) (cv$Num 0))
      (cv$Num 0) -/
def cv_clos_call_calls_list (cv_t : cv) (cv_i : cv) (cv_loc : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv.Pair
        (cv.Pair (cv_fst (cv_fst cv_v))
          (cv.Pair (cv.Num 6)
            (cv.Pair cv_t
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv_add cv_loc (cv.Num 1))
                  (cv_clos_call_GENLIST_Var cv_t (cv.Num 1) (cv_fst (cv_fst cv_v))))))))
        (cv_clos_call_calls_list cv_t (cv_add cv_i (cv.Num 1)) (cv_add cv_loc (cv.Num 2)) (cv_snd cv_v)))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_loc cv_v0 cv_v.
    cv_clos_call_code_list cv_loc cv_v0 cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_ispair (cv_fst (cv_fst cv0)))
               (cv_if (cv_ispair (cv_snd cv0))
                  (cv_clos_call_code_list (cv_add cv_loc (cv$Num 2)) (cv_snd (cv_fst cv0))
                     (cv$Pair (cv_fst (cv_snd cv0))
                        (cv$Pair
                           (cv$Pair (cv_add cv_loc (cv$Num 1))
                              (cv$Pair (cv_fst (cv_fst (cv_fst cv0))) (cv_snd (cv_fst (cv_fst cv0)))))
                           (cv_snd (cv_snd cv0))))) (cv$Num 0)) (cv$Num 0)) (cv_snd cv0)) (cv$Num 0)) -/
def cv_clos_call_code_list (cv_loc : cv) (cv_v0 : cv) (cv_v : cv) : cv :=
  let cv0 := cv.Pair cv_v0 cv_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_fst cv0))
      (cv_if (cv_ispair (cv_fst (cv_fst cv0)))
        (cv_if (cv_ispair (cv_snd cv0))
          (cv_clos_call_code_list (cv_add cv_loc (cv.Num 2)) (cv_snd (cv_fst cv0))
            (cv.Pair (cv_fst (cv_snd cv0))
              (cv.Pair
                (cv.Pair (cv_add cv_loc (cv.Num 1))
                  (cv.Pair (cv_fst (cv_fst (cv_fst cv0))) (cv_snd (cv_fst (cv_fst cv0)))))
                (cv_snd (cv_snd cv0)))))
          (cv.Num 0))
        (cv.Num 0))
      (cv_snd cv0))
    (cv.Num 0)

/- HOL4: ∀cv_p cv_v0 cv_v.
    cv_clos_call_insert_each cv_p cv_v0 cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv0))
            (let
               cv1 = cv_sub (cv_fst cv0) (cv$Num 1)
             in
               cv_if (cv_ispair (cv_snd cv0))
                 (cv_clos_call_insert_each (cv_add cv_p (cv$Num 2)) cv1
                    (cv$Pair (cv_insert cv_p (cv$Num 0) (cv_fst (cv_snd cv0))) (cv_snd (cv_snd cv0)))) (cv$Num 0))
            (cv_snd cv0)) (cv$Num 0)) -/
def cv_clos_call_insert_each (cv_p : cv) (cv_v0 : cv) (cv_v : cv) : cv :=
  let cv0 := cv.Pair cv_v0 cv_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv0))
      (let cv1 := cv_sub (cv_fst cv0) (cv.Num 1);
      cv_if (cv_ispair (cv_snd cv0))
        (cv_clos_call_insert_each (cv_add cv_p (cv.Num 2)) cv1
          (cv.Pair (cv_insert cv_p (cv.Num 0) (cv_fst (cv_snd cv0))) (cv_snd (cv_snd cv0))))
        (cv.Num 0))
      (cv_snd cv0))
    (cv.Num 0)

/- HOL4: (∀cv_v cv_g.
     cv_clos_call_calls_sing cv_v cv_g =
     cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
                (let
                   cv0 = cv_clos_call_calls_sing_list (cv_snd (cv_snd (cv_snd cv_v))) cv_g
                 in
                   cv_if (cv_ispair cv0)
                     (cv$Pair
                        (cv$Pair (cv$Num 10)
                           (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst cv0))))
                        (cv_snd cv0)) (cv$Num 0))
                (let
                   cv0 =
                     cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v)))) (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))
                       (cv$Num 0);
                   cv1 = cv_clos_call_insert_each cv0 (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) cv_g;
                   cv2 = cv_clos_call_calls_sing_list (cv_map_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) cv1
                 in
                   cv_if (cv_ispair cv2)
                     (cv_if
                        (cv_if
                           (cv_eq (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv_LENGTH (cv_fst cv2)))
                           (cv_EVERY_UNCURRY_lam_lam_pair_CAS
                              (cv_ZIP (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_fst cv2))))
                           (cv$Num 0))
                        (let
                           cv3 =
                             cv_clos_call_code_list cv0
                               (cv_ZIP
                                  (cv$Pair (cv_map_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv_fst cv2)))
                               (cv_snd cv2);
                           cv4 = cv_clos_call_calls_sing (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv3
                         in
                           cv_if (cv_ispair cv4)
                             (cv$Pair
                                (cv$Pair (cv$Num 9)
                                   (cv$Pair (cv_fst (cv_snd cv_v))
                                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                            (cv$Pair
                                               (cv_clos_call_calls_list (cv$Num 3) (cv$Num 1) cv0
                                                  (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv_fst cv4))))))
                                (cv_snd cv4)) (cv$Num 0))
                        (let
                           cv3 =
                             cv_clos_call_calls_sing_list (cv_map_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                               cv_g
                         in
                           cv_if (cv_ispair cv3)
                             (let
                                cv4 =
                                  cv_clos_call_calls_sing (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd cv3)
                              in
                                cv_if (cv_ispair cv4)
                                  (cv$Pair
                                     (cv$Pair (cv$Num 9)
                                        (cv$Pair (cv_fst (cv_snd cv_v))
                                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                 (cv$Pair
                                                    (cv_ZIP
                                                       (cv$Pair
                                                          (cv_map_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                          (cv_fst cv3))) (cv_fst cv4)))))) (cv_snd cv4)) (cv$Num 0))
                             (cv$Num 0))) (cv$Num 0)))
             (let
                cv0 =
                  cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v)))) (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0);
                cv1 = cv_clos_call_insert_each cv0 (cv$Num 1) cv_g;
                cv2 = cv_clos_call_calls_sing (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv1
              in
                cv_if (cv_ispair cv2)
                  (let
                     cv3 =
                       cv$Pair (cv_fst (cv_snd cv2))
                         (cv$Pair
                            (cv$Pair (cv_add cv0 (cv$Num 1))
                               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_fst cv2)))
                            (cv_snd (cv_snd cv2)))
                   in
                     cv_if
                       (cv_clos_call_closed
                          (cv$Pair (cv$Num 8)
                             (cv$Pair (cv_fst (cv_snd cv_v))
                                (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_fst cv2)))))))
                       (cv$Pair
                          (cv$Pair (cv$Num 8)
                             (cv$Pair (cv_fst (cv_snd cv_v))
                                (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                         (cv$Pair (cv$Num 6)
                                            (cv$Pair (cv$Num 3)
                                               (cv$Pair (cv$Num 0)
                                                  (cv$Pair (cv_add cv0 (cv$Num 1))
                                                     (cv_clos_call_GENLIST_Var (cv$Num 3) (cv$Num 1)
                                                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))) cv3)
                       (let
                          cv4 = cv_clos_call_calls_sing (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_g
                        in
                          cv_if (cv_ispair cv4)
                            (cv$Pair
                               (cv$Pair (cv$Num 8)
                                  (cv$Pair (cv_fst (cv_snd cv_v))
                                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_fst cv4))))))
                               (cv_snd cv4)) (cv$Num 0))) (cv$Num 0)))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
                (let
                   cv0 = cv_clos_call_calls_sing_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) cv_g
                 in
                   cv_if (cv_ispair cv0)
                     (let
                        cv1 = cv_clos_call_calls_sing (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd cv0)
                      in
                        cv_if (cv_ispair cv1)
                          (let
                             cv2 =
                               cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                                 (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0)
                           in
                             cv_if
                               (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                                  (cv_ispair (cv_lookup cv2 (cv_fst (cv_snd cv1)))) (cv$Num 0))
                               (cv_if (cv_closLang_pure (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                  (cv$Pair
                                     (cv$Pair (cv$Num 6)
                                        (cv$Pair (cv_fst (cv_snd cv_v))
                                           (cv$Pair (cv_LENGTH (cv_fst cv0))
                                              (cv$Pair (cv_add cv2 (cv$Num 1)) (cv_fst cv0))))) (cv_snd cv1))
                                  (cv$Pair
                                     (cv$Pair (cv$Num 2)
                                        (cv$Pair (cv_backend_common_mk_cons (cv_fst (cv_snd cv_v)) (cv$Num 0))
                                           (cv$Pair (cv_SNOC (cv_fst cv1) (cv_fst cv0))
                                              (cv$Pair (cv$Num 6)
                                                 (cv$Pair (cv_backend_common_mk_cons (cv_fst (cv_snd cv_v)) (cv$Num 1))
                                                    (cv$Pair (cv_LENGTH (cv_fst cv0))
                                                       (cv$Pair (cv_add cv2 (cv$Num 1))
                                                          (cv_clos_call_GENLIST_Var (cv$Num 3) (cv$Num 2)
                                                             (cv_LENGTH (cv_fst cv0)))))))))) (cv_snd cv1)))
                               (cv$Pair
                                  (cv$Pair (cv$Num 7)
                                     (cv$Pair (cv_fst (cv_snd cv_v))
                                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair (cv_fst cv1) (cv_fst cv0)))))
                                  (cv_snd cv1))) (cv$Num 0)) (cv$Num 0))
                (let
                   cv0 = cv_clos_call_calls_sing_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) cv_g
                 in
                   cv_if (cv_ispair cv0)
                     (cv$Pair
                        (cv$Pair (cv$Num 6)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst cv0))))) (cv_snd cv0))
                     (cv$Num 0)))
             (let
                cv0 = cv_clos_call_calls_sing (cv_snd (cv_snd cv_v)) cv_g
              in
                cv_if (cv_ispair cv0)
                  (cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_fst cv0))) (cv_snd cv0)) (cv$Num 0))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
                (let
                   cv0 = cv_clos_call_calls_sing (cv_fst (cv_snd (cv_snd cv_v))) cv_g
                 in
                   cv_if (cv_ispair cv0)
                     (let
                        cv1 = cv_clos_call_calls_sing (cv_snd (cv_snd (cv_snd cv_v))) (cv_snd cv0)
                      in
                        cv_if (cv_ispair cv1)
                          (cv$Pair
                             (cv$Pair (cv$Num 4) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst cv0) (cv_fst cv1))))
                             (cv_snd cv1)) (cv$Num 0)) (cv$Num 0))
                (let
                   cv0 = cv_clos_call_calls_sing (cv_snd (cv_snd cv_v)) cv_g
                 in
                   cv_if (cv_ispair cv0)
                     (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_fst cv0))) (cv_snd cv0))
                     (cv$Num 0)))
             (let
                cv0 = cv_clos_call_calls_sing_list (cv_fst (cv_snd (cv_snd cv_v))) cv_g
              in
                cv_if (cv_ispair cv0)
                  (let
                     cv1 = cv_clos_call_calls_sing (cv_snd (cv_snd (cv_snd cv_v))) (cv_snd cv0)
                   in
                     cv_if (cv_ispair cv1)
                       (cv$Pair
                          (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst cv0) (cv_fst cv1))))
                          (cv_snd cv1)) (cv$Num 0)) (cv$Num 0)))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (let
                cv0 = cv_clos_call_calls_sing (cv_fst (cv_snd (cv_snd cv_v))) cv_g
              in
                cv_if (cv_ispair cv0)
                  (let
                     cv1 = cv_clos_call_calls_sing (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd cv0)
                   in
                     cv_if (cv_ispair cv1)
                       (let
                          cv2 = cv_clos_call_calls_sing (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd cv1)
                        in
                          cv_if (cv_ispair cv2)
                            (cv$Pair
                               (cv$Pair (cv$Num 1)
                                  (cv$Pair (cv_fst (cv_snd cv_v))
                                     (cv$Pair (cv_fst cv0) (cv$Pair (cv_fst cv1) (cv_fst cv2))))) (cv_snd cv2))
                            (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
             (cv_if (cv_ispair cv_v)
                (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) cv_g) (cv$Num 0))))) ∧
  ∀cv_v cv_g.
    cv_clos_call_calls_sing_list cv_v cv_g =
    cv_if (cv_ispair cv_v)
      (let
         cv0 = cv_clos_call_calls_sing (cv_fst cv_v) cv_g
       in
         cv_if (cv_ispair cv0)
           (let
              cv1 = cv_clos_call_calls_sing_list (cv_snd cv_v) (cv_snd cv0)
            in
              cv_if (cv_ispair cv1) (cv$Pair (cv$Pair (cv_fst cv0) (cv_fst cv1)) (cv_snd cv1)) (cv$Num 0)) (cv$Num 0))
      (cv$Pair (cv$Num 0) cv_g) -/
mutual
def cv_clos_call_calls_sing : cv → cv → cv
  | cv_v, cv_g =>
    if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
            let cv0 := cv_clos_call_calls_sing_list (cv_snd (cv_snd (cv_snd cv_v))) cv_g;
            cv_if (cv_ispair cv0)
              (cv.Pair
                (cv.Pair (cv.Num 10)
                  (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst cv0))))
                (cv_snd cv0))
              (cv.Num 0)
          else
            let cv0 :=
              cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v)))) (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 0);
            let cv1 := cv_clos_call_insert_each cv0 (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) cv_g;
            let cv2 := cv_clos_call_calls_sing_list (cv_map_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) cv1;
            if h : c2b (cv_ispair cv2) then
              if h :
                  c2b
                    (cv_if (cv_eq (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv_LENGTH (cv_fst cv2)))
                      (cv_EVERY_UNCURRY_lam_lam_pair_CAS
                        (cv_ZIP (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_fst cv2))))
                      (cv.Num 0)) then
                let cv3 :=
                  cv_clos_call_code_list cv0
                    (cv_ZIP (cv.Pair (cv_map_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv_fst cv2)))
                    (cv_snd cv2);
                let cv4 := cv_clos_call_calls_sing (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv3;
                cv_if (cv_ispair cv4)
                  (cv.Pair
                    (cv.Pair (cv.Num 9)
                      (cv.Pair (cv_fst (cv_snd cv_v))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv.Pair
                              (cv_clos_call_calls_list (cv.Num 3) (cv.Num 1) cv0
                                (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                              (cv_fst cv4))))))
                    (cv_snd cv4))
                  (cv.Num 0)
              else
                let cv3 :=
                  cv_clos_call_calls_sing_list (cv_map_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) cv_g;
                if h : c2b (cv_ispair cv3) then
                  let cv4 := cv_clos_call_calls_sing (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd cv3);
                  cv_if (cv_ispair cv4)
                    (cv.Pair
                      (cv.Pair (cv.Num 9)
                        (cv.Pair (cv_fst (cv_snd cv_v))
                          (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                              (cv.Pair
                                (cv_ZIP
                                  (cv.Pair (cv_map_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv_fst cv3)))
                                (cv_fst cv4))))))
                      (cv_snd cv4))
                    (cv.Num 0)
                else cv.Num 0
            else cv.Num 0
        else
          let cv0 :=
            cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v)))) (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 0);
          let cv1 := cv_clos_call_insert_each cv0 (cv.Num 1) cv_g;
          let cv2 := cv_clos_call_calls_sing (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv1;
          if h : c2b (cv_ispair cv2) then
            let cv3 :=
              cv.Pair (cv_fst (cv_snd cv2))
                (cv.Pair
                  (cv.Pair (cv_add cv0 (cv.Num 1))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_fst cv2)))
                  (cv_snd (cv_snd cv2)));
            if h :
                c2b
                  (cv_clos_call_closed
                    (cv.Pair (cv.Num 8)
                      (cv.Pair (cv_fst (cv_snd cv_v))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_fst cv2))))))) then
              cv.Pair
                (cv.Pair (cv.Num 8)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv.Pair (cv.Num 6)
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv_add cv0 (cv.Num 1))
                                  (cv_clos_call_GENLIST_Var (cv.Num 3) (cv.Num 1)
                                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))))
                cv3
            else
              let cv4 := cv_clos_call_calls_sing (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_g;
              cv_if (cv_ispair cv4)
                (cv.Pair
                  (cv.Pair (cv.Num 8)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_fst cv4))))))
                  (cv_snd cv4))
                (cv.Num 0)
          else cv.Num 0
      else
        if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
            let cv0 := cv_clos_call_calls_sing_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) cv_g;
            if h : c2b (cv_ispair cv0) then
              let cv1 := cv_clos_call_calls_sing (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd cv0);
              cv_if (cv_ispair cv1)
                (let cv2 :=
                  cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v)))) (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 0);
                cv_if
                  (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v)))) (cv_ispair (cv_lookup cv2 (cv_fst (cv_snd cv1))))
                    (cv.Num 0))
                  (cv_if (cv_closLang_pure (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv.Pair
                      (cv.Pair (cv.Num 6)
                        (cv.Pair (cv_fst (cv_snd cv_v))
                          (cv.Pair (cv_LENGTH (cv_fst cv0)) (cv.Pair (cv_add cv2 (cv.Num 1)) (cv_fst cv0)))))
                      (cv_snd cv1))
                    (cv.Pair
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv_backend_common_mk_cons (cv_fst (cv_snd cv_v)) (cv.Num 0))
                          (cv.Pair (cv_SNOC (cv_fst cv1) (cv_fst cv0))
                            (cv.Pair (cv.Num 6)
                              (cv.Pair (cv_backend_common_mk_cons (cv_fst (cv_snd cv_v)) (cv.Num 1))
                                (cv.Pair (cv_LENGTH (cv_fst cv0))
                                  (cv.Pair (cv_add cv2 (cv.Num 1))
                                    (cv_clos_call_GENLIST_Var (cv.Num 3) (cv.Num 2) (cv_LENGTH (cv_fst cv0))))))))))
                      (cv_snd cv1)))
                  (cv.Pair
                    (cv.Pair (cv.Num 7)
                      (cv.Pair (cv_fst (cv_snd cv_v))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv_fst cv1) (cv_fst cv0)))))
                    (cv_snd cv1)))
                (cv.Num 0)
            else cv.Num 0
          else
            let cv0 := cv_clos_call_calls_sing_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) cv_g;
            cv_if (cv_ispair cv0)
              (cv.Pair
                (cv.Pair (cv.Num 6)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst cv0)))))
                (cv_snd cv0))
              (cv.Num 0)
        else
          let cv0 := cv_clos_call_calls_sing (cv_snd (cv_snd cv_v)) cv_g;
          cv_if (cv_ispair cv0) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_fst cv0))) (cv_snd cv0))
            (cv.Num 0)
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
            let cv0 := cv_clos_call_calls_sing (cv_fst (cv_snd (cv_snd cv_v))) cv_g;
            if h : c2b (cv_ispair cv0) then
              let cv1 := cv_clos_call_calls_sing (cv_snd (cv_snd (cv_snd cv_v))) (cv_snd cv0);
              cv_if (cv_ispair cv1)
                (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst cv0) (cv_fst cv1))))
                  (cv_snd cv1))
                (cv.Num 0)
            else cv.Num 0
          else
            let cv0 := cv_clos_call_calls_sing (cv_snd (cv_snd cv_v)) cv_g;
            cv_if (cv_ispair cv0)
              (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_fst cv0))) (cv_snd cv0)) (cv.Num 0)
        else
          let cv0 := cv_clos_call_calls_sing_list (cv_fst (cv_snd (cv_snd cv_v))) cv_g;
          if h : c2b (cv_ispair cv0) then
            let cv1 := cv_clos_call_calls_sing (cv_snd (cv_snd (cv_snd cv_v))) (cv_snd cv0);
            cv_if (cv_ispair cv1)
              (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst cv0) (cv_fst cv1))))
                (cv_snd cv1))
              (cv.Num 0)
          else cv.Num 0
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          let cv0 := cv_clos_call_calls_sing (cv_fst (cv_snd (cv_snd cv_v))) cv_g;
          if h : c2b (cv_ispair cv0) then
            let cv1 := cv_clos_call_calls_sing (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd cv0);
            if h : c2b (cv_ispair cv1) then
              let cv2 := cv_clos_call_calls_sing (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd cv1);
              cv_if (cv_ispair cv2)
                (cv.Pair
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst cv0) (cv.Pair (cv_fst cv1) (cv_fst cv2)))))
                  (cv_snd cv2))
                (cv.Num 0)
            else cv.Num 0
          else cv.Num 0
        else
          cv_if (cv_ispair cv_v)
            (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) cv_g) (cv.Num 0)
  termination_by v _ => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_clos_call_calls_sing_list : cv → cv → cv
  | cv_v, cv_g =>
    if h : c2b (cv_ispair cv_v) then
      let cv0 := cv_clos_call_calls_sing (cv_fst cv_v) cv_g;
      if h : c2b (cv_ispair cv0) then
        let cv1 := cv_clos_call_calls_sing_list (cv_snd cv_v) (cv_snd cv0);
        cv_if (cv_ispair cv1) (cv.Pair (cv.Pair (cv_fst cv0) (cv_fst cv1)) (cv_snd cv1)) (cv.Num 0)
      else cv.Num 0
    else cv.Pair (cv.Num 0) cv_g
  termination_by v _ => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_es cv_g. cv_clos_call_calls cv_es cv_g = cv_clos_call_calls_sing_list cv_es cv_g -/
def cv_clos_call_calls (cv_es : cv) (cv_g : cv) : cv := cv_clos_call_calls_sing_list cv_es cv_g

/- HOL4: ∀cv_v cv_x.
    cv_clos_call_compile cv_v cv_x =
    cv_if cv_v
      (let
         cv0 = cv_clos_call_calls cv_x (cv$Pair (cv$Num 0) (cv$Num 0))
       in
         cv_if (cv_ispair cv0) (cv$Pair (cv_fst cv0) (cv_snd cv0)) (cv$Num 0))
      (cv$Pair cv_x (cv$Pair (cv$Num 0) (cv$Num 0))) -/
def cv_clos_call_compile (cv_v : cv) (cv_x : cv) : cv :=
  cv_if cv_v
    (let cv0 := cv_clos_call_calls cv_x (cv.Pair (cv.Num 0) (cv.Num 0));
    cv_if (cv_ispair cv0) (cv.Pair (cv_fst cv0) (cv_snd cv0)) (cv.Num 0))
    (cv.Pair cv_x (cv.Pair (cv.Num 0) (cv.Num 0)))

/- HOL4: (∀cv_v cv_fvs.
     cv_clos_fvs_remove_fvs_sing cv_fvs cv_v =
     cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
                (cv$Pair (cv$Num 10)
                   (cv$Pair (cv_fst (cv_snd cv_v))
                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                         (cv_clos_fvs_remove_fvs_list cv_fvs (cv_snd (cv_snd (cv_snd cv_v)))))))
                (let
                   cv0 = cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                   cv1 =
                     cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                       (cv_LENGTH (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))) cv_fvs;
                   cv2 = cv_clos_fvs_remove_fvs_let cv0 cv1 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                 in
                   cv$Pair (cv$Num 9)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                              (cv$Pair cv2
                                 (cv_clos_fvs_remove_fvs_sing (cv_add cv0 cv_fvs)
                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
             (let
                cv0 =
                  cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_LENGTH (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))) cv_fvs
              in
                cv$Pair (cv$Num 8)
                  (cv$Pair (cv_fst (cv_snd cv_v))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv_clos_fvs_remove_fvs_sing
                                 (cv_add (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv0)
                                 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
                (cv$Pair (cv$Num 7)
                   (cv$Pair (cv_fst (cv_snd cv_v))
                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                         (cv$Pair (cv_clos_fvs_remove_fvs_sing cv_fvs (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv_clos_fvs_remove_fvs_list cv_fvs (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                (cv$Pair (cv$Num 6)
                   (cv$Pair (cv_fst (cv_snd cv_v))
                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv_clos_fvs_remove_fvs_list cv_fvs (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
             (cv$Pair (cv$Num 5)
                (cv$Pair (cv_fst (cv_snd cv_v)) (cv_clos_fvs_remove_fvs_sing cv_fvs (cv_snd (cv_snd cv_v)))))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
                (cv$Pair (cv$Num 4)
                   (cv$Pair (cv_fst (cv_snd cv_v))
                      (cv$Pair (cv_clos_fvs_remove_fvs_sing cv_fvs (cv_fst (cv_snd (cv_snd cv_v))))
                         (cv_clos_fvs_remove_fvs_sing (cv_add cv_fvs (cv$Num 1)) (cv_snd (cv_snd (cv_snd cv_v)))))))
                (cv$Pair (cv$Num 3)
                   (cv$Pair (cv_fst (cv_snd cv_v)) (cv_clos_fvs_remove_fvs_sing cv_fvs (cv_snd (cv_snd cv_v))))))
             (let
                cv0 = cv_clos_fvs_remove_fvs_list cv_fvs (cv_fst (cv_snd (cv_snd cv_v)));
                cv1 = cv_LENGTH cv0;
                cv2 = cv_clos_fvs_remove_fvs_sing (cv_add cv_fvs cv1) (cv_snd (cv_snd (cv_snd cv_v)))
              in
                cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair cv0 cv2))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv$Pair (cv$Num 1)
                (cv$Pair (cv_fst (cv_snd cv_v))
                   (cv$Pair (cv_clos_fvs_remove_fvs_sing cv_fvs (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv$Pair (cv_clos_fvs_remove_fvs_sing cv_fvs (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                         (cv_clos_fvs_remove_fvs_sing cv_fvs (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
             (cv_if (cv_ispair cv_v)
                (cv_if (cv_lt (cv_snd (cv_snd cv_v)) cv_fvs)
                   (cv$Pair (cv$Num 0) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                   (cv$Pair (cv$Num 10)
                      (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 2)) (cv$Num 0))))) (cv$Num 0))))) ∧
  (∀cv_v cv_fvs.
     cv_clos_fvs_remove_fvs_list cv_fvs cv_v =
     cv_if (cv_ispair cv_v)
       (cv$Pair (cv_clos_fvs_remove_fvs_sing cv_fvs (cv_fst cv_v)) (cv_clos_fvs_remove_fvs_list cv_fvs (cv_snd cv_v)))
       (cv$Num 0)) ∧
  ∀cv_v cv_m cv_fvs.
    cv_clos_fvs_remove_fvs_let cv_m cv_fvs cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv$Pair
            (cv$Pair (cv_fst (cv_fst cv_v))
               (cv_clos_fvs_remove_fvs_sing (cv_add (cv_add (cv_fst (cv_fst cv_v)) cv_m) cv_fvs) (cv_snd (cv_fst cv_v))))
            (cv_clos_fvs_remove_fvs_let cv_m cv_fvs (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0) -/
mutual
def cv_clos_fvs_remove_fvs_sing : cv → cv → cv
  | cv_fvs, cv_v =>
    if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
            cv.Pair (cv.Num 10)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv_clos_fvs_remove_fvs_list cv_fvs (cv_snd (cv_snd (cv_snd cv_v))))))
          else
            let cv0 := cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
            let cv1 :=
              cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv_LENGTH (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))) cv_fvs;
            let cv2 := cv_clos_fvs_remove_fvs_let cv0 cv1 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
            cv.Pair (cv.Num 9)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                    (cv.Pair cv2
                      (cv_clos_fvs_remove_fvs_sing (cv_add cv0 cv_fvs)
                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
        else
          let cv0 :=
            cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
              (cv_LENGTH (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))) cv_fvs;
          cv.Pair (cv.Num 8)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_clos_fvs_remove_fvs_sing (cv_add (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv0)
                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
      else
        if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
            cv.Pair (cv.Num 7)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv.Pair (cv_clos_fvs_remove_fvs_sing cv_fvs (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_clos_fvs_remove_fvs_list cv_fvs (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
          else
            cv.Pair (cv.Num 6)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                    (cv_clos_fvs_remove_fvs_list cv_fvs (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
        else
          cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_clos_fvs_remove_fvs_sing cv_fvs (cv_snd (cv_snd cv_v))))
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
            cv.Pair (cv.Num 4)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_clos_fvs_remove_fvs_sing cv_fvs (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv_clos_fvs_remove_fvs_sing (cv_add cv_fvs (cv.Num 1)) (cv_snd (cv_snd (cv_snd cv_v))))))
          else
            cv.Pair (cv.Num 3)
              (cv.Pair (cv_fst (cv_snd cv_v)) (cv_clos_fvs_remove_fvs_sing cv_fvs (cv_snd (cv_snd cv_v))))
        else
          let cv0 := cv_clos_fvs_remove_fvs_list cv_fvs (cv_fst (cv_snd (cv_snd cv_v)));
          let cv1 := cv_LENGTH cv0;
          let cv2 := cv_clos_fvs_remove_fvs_sing (cv_add cv_fvs cv1) (cv_snd (cv_snd (cv_snd cv_v)));
          cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair cv0 cv2))
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          cv.Pair (cv.Num 1)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_clos_fvs_remove_fvs_sing cv_fvs (cv_fst (cv_snd (cv_snd cv_v))))
                (cv.Pair (cv_clos_fvs_remove_fvs_sing cv_fvs (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv_clos_fvs_remove_fvs_sing cv_fvs (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
        else
          cv_if (cv_ispair cv_v)
            (cv_if (cv_lt (cv_snd (cv_snd cv_v)) cv_fvs)
              (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
              (cv.Pair (cv.Num 10) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 2)) (cv.Num 0)))))
            (cv.Num 0)
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_clos_fvs_remove_fvs_list : cv → cv → cv
  | cv_fvs, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      cv.Pair (cv_clos_fvs_remove_fvs_sing cv_fvs (cv_fst cv_v)) (cv_clos_fvs_remove_fvs_list cv_fvs (cv_snd cv_v))
    else cv.Num 0
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_clos_fvs_remove_fvs_let : cv → cv → cv → cv
  | cv_m, cv_fvs, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        cv.Pair
          (cv.Pair (cv_fst (cv_fst cv_v))
            (cv_clos_fvs_remove_fvs_sing (cv_add (cv_add (cv_fst (cv_fst cv_v)) cv_m) cv_fvs) (cv_snd (cv_fst cv_v))))
          (cv_clos_fvs_remove_fvs_let cv_m cv_fvs (cv_snd cv_v))
      else cv.Num 0
    else cv.Num 0
  termination_by _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_fvs cv_es. cv_clos_fvs_remove_fvs cv_fvs cv_es = cv_clos_fvs_remove_fvs_list cv_fvs cv_es -/
def cv_clos_fvs_remove_fvs (cv_fvs : cv) (cv_es : cv) : cv := cv_clos_fvs_remove_fvs_list cv_fvs cv_es

/- HOL4: ∀cv_exps. cv_clos_fvs_compile cv_exps = cv_clos_fvs_remove_fvs (cv$Num 0) cv_exps -/
def cv_clos_fvs_compile (cv_exps : cv) : cv := cv_clos_fvs_remove_fvs (cv.Num 0) cv_exps

/- HOL4: ∀cv_v.
    cv_clos_known_recordtype.config.seldef.inline_factor cv_v = cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (cv$Num 0) -/
def cv_clos_known_recordtype.config.seldef.inline_factor (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_clos_known_recordtype.config.seldef.inline_max_body_size cv_v = cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv$Num 0) -/
def cv_clos_known_recordtype.config.seldef.inline_max_body_size (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv.Num 0)

/- HOL4: ∀cv_c cv_v cv_vs cv_g.
    cv_clos_known_known cv_c cv_v cv_vs cv_g =
    cv_known_alts (cv_clos_known_recordtype.config.seldef.inline_factor cv_c)
      (cv_clos_known_recordtype.config.seldef.inline_max_body_size cv_c) cv_v cv_vs cv_g -/
def cv_clos_known_known (cv_c : cv) (cv_v : cv) (cv_vs : cv) (cv_g : cv) : cv :=
  cv_known_alts (cv_clos_known_recordtype.config.seldef.inline_factor cv_c)
    (cv_clos_known_recordtype.config.seldef.inline_max_body_size cv_c) cv_v cv_vs cv_g

/- HOL4: ∀cv_n cv_v0 cv_v.
    cv_clos_letop_var_list cv_n cv_v0 cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_fst (cv_fst cv0)))) (cv$Num 0)
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_fst cv0)))) (cv$Num 0)
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_fst cv0)))) (cv$Num 0)
                     (cv_if (cv_ispair (cv_fst (cv_fst cv0)))
                        (cv_if (cv_ispair (cv_snd cv0))
                           (cv_if (cv_eq (cv_snd (cv_snd (cv_fst (cv_fst cv0)))) cv_n)
                              (cv_clos_letop_var_list (cv_add cv_n (cv$Num 1)) (cv_snd (cv_fst cv0))
                                 (cv_snd (cv_snd cv0))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))))
            (cv_if (cv_ispair (cv_snd cv0)) (cv$Num 0) (cv$Num 1))) (cv$Num 0)) -/
def cv_clos_letop_var_list (cv_n : cv) (cv_v0 : cv) (cv_v : cv) : cv :=
  let cv0 := cv.Pair cv_v0 cv_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_fst cv0))
      (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_fst (cv_fst cv0)))) (cv.Num 0)
        (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_fst cv0)))) (cv.Num 0)
          (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_fst cv0)))) (cv.Num 0)
            (cv_if (cv_ispair (cv_fst (cv_fst cv0)))
              (cv_if (cv_ispair (cv_snd cv0))
                (cv_if (cv_eq (cv_snd (cv_snd (cv_fst (cv_fst cv0)))) cv_n)
                  (cv_clos_letop_var_list (cv_add cv_n (cv.Num 1)) (cv_snd (cv_fst cv0)) (cv_snd (cv_snd cv0)))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Num 0)))))
      (cv_if (cv_ispair (cv_snd cv0)) (cv.Num 0) (cv.Num 1)))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_args.
    cv_clos_letop_dest_op cv_v cv_args =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
               (cv_if (cv_clos_letop_var_list (cv$Num 0) (cv_snd (cv_snd (cv_snd cv_v))) cv_args)
                  (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
      (cv$Num 0) -/
def cv_clos_letop_dest_op (cv_v : cv) (cv_args : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 8) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 9) (cv_fst cv_v))
          (cv_if (cv_clos_letop_var_list (cv.Num 0) (cv_snd (cv_snd (cv_snd cv_v))) cv_args)
            (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: (∀cv_v.
     cv_clos_letop_let_op_sing cv_v =
     cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
                (cv$Pair (cv$Num 10)
                   (cv$Pair (cv_fst (cv_snd cv_v))
                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                         (cv_clos_letop_let_op_list (cv_snd (cv_snd (cv_snd cv_v)))))))
                (let
                   cv0 = cv_clos_letop_let_op_let (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                 in
                   cv$Pair (cv$Num 9)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                              (cv$Pair cv0 (cv_clos_letop_let_op_sing (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
             (cv$Pair (cv$Num 8)
                (cv$Pair (cv_fst (cv_snd cv_v))
                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv_clos_letop_let_op_sing (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
                (cv$Pair (cv$Num 7)
                   (cv$Pair (cv_fst (cv_snd cv_v))
                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                         (cv$Pair (cv_clos_letop_let_op_sing (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv_clos_letop_let_op_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                (cv$Pair (cv$Num 6)
                   (cv$Pair (cv_fst (cv_snd cv_v))
                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv_clos_letop_let_op_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
             (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_clos_letop_let_op_sing (cv_snd (cv_snd cv_v)))))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
                (cv$Pair (cv$Num 4)
                   (cv$Pair (cv_fst (cv_snd cv_v))
                      (cv$Pair (cv_clos_letop_let_op_sing (cv_fst (cv_snd (cv_snd cv_v))))
                         (cv_clos_letop_let_op_sing (cv_snd (cv_snd (cv_snd cv_v)))))))
                (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_clos_letop_let_op_sing (cv_snd (cv_snd cv_v))))))
             (let
                cv0 = cv_clos_letop_let_op_list (cv_fst (cv_snd (cv_snd cv_v)));
                cv1 = cv_clos_letop_let_op_sing (cv_snd (cv_snd (cv_snd cv_v)));
                cv2 = cv_clos_letop_dest_op cv1 cv0
              in
                cv_if (cv_ispair cv2) (cv$Pair (cv$Num 10) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_snd cv2) cv0)))
                  (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair cv0 cv1)))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv$Pair (cv$Num 1)
                (cv$Pair (cv_fst (cv_snd cv_v))
                   (cv$Pair (cv_clos_letop_let_op_sing (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv$Pair (cv_clos_letop_let_op_sing (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                         (cv_clos_letop_let_op_sing (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
             (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                (cv$Num 0))))) ∧
  (∀cv_v.
     cv_clos_letop_let_op_list cv_v =
     cv_if (cv_ispair cv_v)
       (cv$Pair (cv_clos_letop_let_op_sing (cv_fst cv_v)) (cv_clos_letop_let_op_list (cv_snd cv_v))) (cv$Num 0)) ∧
  ∀cv_v.
    cv_clos_letop_let_op_let cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv$Pair (cv$Pair (cv_fst (cv_fst cv_v)) (cv_clos_letop_let_op_sing (cv_snd (cv_fst cv_v))))
            (cv_clos_letop_let_op_let (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0) -/
mutual
def cv_clos_letop_let_op_sing : cv → cv
  | cv_v =>
    if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
            cv.Pair (cv.Num 10)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_clos_letop_let_op_list (cv_snd (cv_snd (cv_snd cv_v))))))
          else
            let cv0 := cv_clos_letop_let_op_let (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
            cv.Pair (cv.Num 9)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                    (cv.Pair cv0 (cv_clos_letop_let_op_sing (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
        else
          cv.Pair (cv.Num 8)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_clos_letop_let_op_sing (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
      else
        if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
            cv.Pair (cv.Num 7)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv.Pair (cv_clos_letop_let_op_sing (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_clos_letop_let_op_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
          else
            cv.Pair (cv.Num 6)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                    (cv_clos_letop_let_op_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
        else cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_clos_letop_let_op_sing (cv_snd (cv_snd cv_v))))
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
            cv.Pair (cv.Num 4)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_clos_letop_let_op_sing (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv_clos_letop_let_op_sing (cv_snd (cv_snd (cv_snd cv_v))))))
          else cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_clos_letop_let_op_sing (cv_snd (cv_snd cv_v))))
        else
          let cv0 := cv_clos_letop_let_op_list (cv_fst (cv_snd (cv_snd cv_v)));
          let cv1 := cv_clos_letop_let_op_sing (cv_snd (cv_snd (cv_snd cv_v)));
          let cv2 := cv_clos_letop_dest_op cv1 cv0;
          cv_if (cv_ispair cv2) (cv.Pair (cv.Num 10) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_snd cv2) cv0)))
            (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair cv0 cv1)))
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          cv.Pair (cv.Num 1)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_clos_letop_let_op_sing (cv_fst (cv_snd (cv_snd cv_v))))
                (cv.Pair (cv_clos_letop_let_op_sing (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv_clos_letop_let_op_sing (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
        else
          cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) (cv.Num 0)
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_clos_letop_let_op_list : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      cv.Pair (cv_clos_letop_let_op_sing (cv_fst cv_v)) (cv_clos_letop_let_op_list (cv_snd cv_v))
    else cv.Num 0
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_clos_letop_let_op_let : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        cv.Pair (cv.Pair (cv_fst (cv_fst cv_v)) (cv_clos_letop_let_op_sing (cv_snd (cv_fst cv_v))))
          (cv_clos_letop_let_op_let (cv_snd cv_v))
      else cv.Num 0
    else cv.Num 0
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_es. cv_clos_letop_let_op cv_es = cv_clos_letop_let_op_list cv_es -/
def cv_clos_letop_let_op (cv_es : cv) : cv := cv_clos_letop_let_op_list cv_es

/- HOL4: (∀cv_v.
     cv_clos_ticks_remove_ticks_sing cv_v =
     cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
                (cv$Pair (cv$Num 10)
                   (cv$Pair (cv_fst (cv_snd cv_v))
                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                         (cv_clos_ticks_remove_ticks_list (cv_snd (cv_snd (cv_snd cv_v)))))))
                (let
                   cv0 = cv_clos_ticks_remove_ticks_let (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                 in
                   cv$Pair (cv$Num 9)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                              (cv$Pair cv0
                                 (cv_clos_ticks_remove_ticks_sing (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
             (cv$Pair (cv$Num 8)
                (cv$Pair (cv_fst (cv_snd cv_v))
                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv_clos_ticks_remove_ticks_sing (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
                (cv$Pair (cv$Num 7)
                   (cv$Pair (cv_fst (cv_snd cv_v))
                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                         (cv$Pair (cv_clos_ticks_remove_ticks_sing (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv_clos_ticks_remove_ticks_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                (cv$Pair (cv$Num 6)
                   (cv$Pair (cv_fst (cv_snd cv_v))
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv_clos_ticks_remove_ticks_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
             (cv_clos_ticks_remove_ticks_sing (cv_snd (cv_snd cv_v)))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
                (cv$Pair (cv$Num 4)
                   (cv$Pair (cv_fst (cv_snd cv_v))
                      (cv$Pair (cv_clos_ticks_remove_ticks_sing (cv_fst (cv_snd (cv_snd cv_v))))
                         (cv_clos_ticks_remove_ticks_sing (cv_snd (cv_snd (cv_snd cv_v)))))))
                (cv$Pair (cv$Num 3)
                   (cv$Pair (cv_fst (cv_snd cv_v)) (cv_clos_ticks_remove_ticks_sing (cv_snd (cv_snd cv_v))))))
             (cv$Pair (cv$Num 2)
                (cv$Pair (cv_fst (cv_snd cv_v))
                   (cv$Pair (cv_clos_ticks_remove_ticks_list (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv_clos_ticks_remove_ticks_sing (cv_snd (cv_snd (cv_snd cv_v))))))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv$Pair (cv$Num 1)
                (cv$Pair (cv_fst (cv_snd cv_v))
                   (cv$Pair (cv_clos_ticks_remove_ticks_sing (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv$Pair (cv_clos_ticks_remove_ticks_sing (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                         (cv_clos_ticks_remove_ticks_sing (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
             (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                (cv$Num 0))))) ∧
  (∀cv_v.
     cv_clos_ticks_remove_ticks_list cv_v =
     cv_if (cv_ispair cv_v)
       (cv$Pair (cv_clos_ticks_remove_ticks_sing (cv_fst cv_v)) (cv_clos_ticks_remove_ticks_list (cv_snd cv_v)))
       (cv$Num 0)) ∧
  ∀cv_v.
    cv_clos_ticks_remove_ticks_let cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv$Pair (cv$Pair (cv_fst (cv_fst cv_v)) (cv_clos_ticks_remove_ticks_sing (cv_snd (cv_fst cv_v))))
            (cv_clos_ticks_remove_ticks_let (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0) -/
mutual
def cv_clos_ticks_remove_ticks_sing : cv → cv
  | cv_v =>
    if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
            cv.Pair (cv.Num 10)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv_clos_ticks_remove_ticks_list (cv_snd (cv_snd (cv_snd cv_v))))))
          else
            let cv0 := cv_clos_ticks_remove_ticks_let (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
            cv.Pair (cv.Num 9)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                    (cv.Pair cv0 (cv_clos_ticks_remove_ticks_sing (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
        else
          cv.Pair (cv.Num 8)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_clos_ticks_remove_ticks_sing (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
      else
        if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
            cv.Pair (cv.Num 7)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv.Pair (cv_clos_ticks_remove_ticks_sing (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_clos_ticks_remove_ticks_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
          else
            cv.Pair (cv.Num 6)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                    (cv_clos_ticks_remove_ticks_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
        else cv_clos_ticks_remove_ticks_sing (cv_snd (cv_snd cv_v))
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
            cv.Pair (cv.Num 4)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_clos_ticks_remove_ticks_sing (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv_clos_ticks_remove_ticks_sing (cv_snd (cv_snd (cv_snd cv_v))))))
          else
            cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_clos_ticks_remove_ticks_sing (cv_snd (cv_snd cv_v))))
        else
          cv.Pair (cv.Num 2)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_clos_ticks_remove_ticks_list (cv_fst (cv_snd (cv_snd cv_v))))
                (cv_clos_ticks_remove_ticks_sing (cv_snd (cv_snd (cv_snd cv_v))))))
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          cv.Pair (cv.Num 1)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_clos_ticks_remove_ticks_sing (cv_fst (cv_snd (cv_snd cv_v))))
                (cv.Pair (cv_clos_ticks_remove_ticks_sing (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv_clos_ticks_remove_ticks_sing (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
        else
          cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) (cv.Num 0)
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_clos_ticks_remove_ticks_list : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      cv.Pair (cv_clos_ticks_remove_ticks_sing (cv_fst cv_v)) (cv_clos_ticks_remove_ticks_list (cv_snd cv_v))
    else cv.Num 0
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_clos_ticks_remove_ticks_let : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        cv.Pair (cv.Pair (cv_fst (cv_fst cv_v)) (cv_clos_ticks_remove_ticks_sing (cv_snd (cv_fst cv_v))))
          (cv_clos_ticks_remove_ticks_let (cv_snd cv_v))
      else cv.Num 0
    else cv.Num 0
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_es. cv_clos_ticks_remove_ticks cv_es = cv_clos_ticks_remove_ticks_list cv_es -/
def cv_clos_ticks_remove_ticks (cv_es : cv) : cv := cv_clos_ticks_remove_ticks_list cv_es

/- HOL4: ∀cv_v cv_exps.
    cv_clos_known_compile cv_v cv_exps =
    cv_if (cv_ispair cv_v)
      (let
         cv0 = cv_clos_fvs_compile cv_exps;
         cv1 = cv_clos_known_known (cv_snd cv_v) cv0 (cv$Num 0) (cv$Num 0)
       in
         cv_if (cv_ispair cv1)
           (let
              cv2 = cv_clos_ticks_remove_ticks (cv_map_fst (cv_fst cv1));
              cv3 = cv_clos_letop_let_op cv2
            in
              cv$Pair
                (cv$Pair (cv$Num 1)
                   (cv_if (cv_ispair (cv_snd cv_v))
                      (cv$Pair (cv_fst (cv_snd cv_v))
                         (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                            (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd cv1)))) (cv$Num 0))) cv3)
           (cv$Num 0)) (cv$Pair (cv$Num 0) cv_exps) -/
def cv_clos_known_compile (cv_v : cv) (cv_exps : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (let cv0 := cv_clos_fvs_compile cv_exps;
    let cv1 := cv_clos_known_known (cv_snd cv_v) cv0 (cv.Num 0) (cv.Num 0);
    cv_if (cv_ispair cv1)
      (let cv2 := cv_clos_ticks_remove_ticks (cv_map_fst (cv_fst cv1));
      let cv3 := cv_clos_letop_let_op cv2;
      cv.Pair
        (cv.Pair (cv.Num 1)
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd cv1))))
            (cv.Num 0)))
        cv3)
      (cv.Num 0))
    (cv.Pair (cv.Num 0) cv_exps)

/- HOL4: ∀cv_max_app cv_es.
    cv_clos_mti_intro_multi cv_max_app cv_es = cv_intro_multis_alt (cv_exp_sizes_alt cv_es) cv_max_app cv_es -/
def cv_clos_mti_intro_multi (cv_max_app : cv) (cv_es : cv) : cv :=
  cv_intro_multis_alt (cv_exp_sizes_alt cv_es) cv_max_app cv_es

/- HOL4: ∀cv_v cv_max_app cv_exps.
    cv_clos_mti_compile cv_v cv_max_app cv_exps = cv_if cv_v (cv_clos_mti_intro_multi cv_max_app cv_exps) cv_exps -/
def cv_clos_mti_compile (cv_v : cv) (cv_max_app : cv) (cv_exps : cv) : cv :=
  cv_if cv_v (cv_clos_mti_intro_multi cv_max_app cv_exps) cv_exps

/- HOL4: (∀cv_v cv_n.
     cv_clos_number_renumber_code_locs_list cv_n cv_v =
     cv_if (cv_ispair cv_v)
       (let
          cv0 = cv_clos_number_renumber_code_locs cv_n (cv_fst cv_v)
        in
          cv_if (cv_ispair cv0)
            (let
               cv1 = cv_clos_number_renumber_code_locs_list (cv_fst cv0) (cv_snd cv_v)
             in
               cv_if (cv_ispair cv1) (cv$Pair (cv_fst cv1) (cv$Pair (cv_snd cv0) (cv_snd cv1))) (cv$Num 0)) (cv$Num 0))
       (cv$Pair cv_n (cv$Num 0))) ∧
  ∀cv_v cv_n.
    cv_clos_number_renumber_code_locs cv_n cv_v =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
               (let
                  cv0 = cv_clos_number_renumber_code_locs_list cv_n (cv_snd (cv_snd (cv_snd cv_v)))
                in
                  cv_if (cv_ispair cv0)
                    (cv$Pair (cv_fst cv0)
                       (cv$Pair (cv$Num 10)
                          (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd cv0)))))
                    (cv$Num 0))
               (let
                  cv0 =
                    cv_clos_number_renumber_code_locs_list cv_n
                      (cv_map_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                in
                  cv_if (cv_ispair cv0)
                    (let
                       cv1 =
                         cv_clos_number_renumber_code_locs
                           (cv_add (cv_fst cv0) (cv_mul (cv$Num 2) (cv_LENGTH (cv_snd cv0))))
                           (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                     in
                       cv_if (cv_ispair cv1)
                         (cv$Pair (cv_fst cv1)
                            (cv$Pair (cv$Num 9)
                               (cv$Pair (cv_fst (cv_snd cv_v))
                                  (cv$Pair (cv$Pair (cv$Num 1) (cv_fst cv0))
                                     (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                        (cv$Pair
                                           (cv_ZIP
                                              (cv$Pair (cv_map_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                 (cv_snd cv0))) (cv_snd cv1))))))) (cv$Num 0)) (cv$Num 0)))
            (let
               cv0 = cv_clos_number_renumber_code_locs cv_n (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
             in
               cv_if (cv_ispair cv0)
                 (cv$Pair (cv_add (cv_fst cv0) (cv$Num 2))
                    (cv$Pair (cv$Num 8)
                       (cv$Pair (cv_fst (cv_snd cv_v))
                          (cv$Pair (cv$Pair (cv$Num 1) (cv_fst cv0))
                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd cv0))))))) (cv$Num 0)))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
               (let
                  cv0 = cv_clos_number_renumber_code_locs cv_n (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                in
                  cv_if (cv_ispair cv0)
                    (let
                       cv1 =
                         cv_clos_number_renumber_code_locs_list (cv_fst cv0) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                     in
                       cv_if (cv_ispair cv1)
                         (cv$Pair (cv_fst cv1)
                            (cv$Pair (cv$Num 7)
                               (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv$Num 0) (cv$Pair (cv_snd cv0) (cv_snd cv1))))))
                         (cv$Num 0)) (cv$Num 0))
               (let
                  cv0 = cv_clos_number_renumber_code_locs_list cv_n (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                in
                  cv_if (cv_ispair cv0)
                    (cv$Pair (cv_fst cv0)
                       (cv$Pair (cv$Num 10)
                          (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 1)) (cv_snd cv0)))))
                    (cv$Num 0)))
            (let
               cv0 = cv_clos_number_renumber_code_locs cv_n (cv_snd (cv_snd cv_v))
             in
               cv_if (cv_ispair cv0)
                 (cv$Pair (cv_fst cv0) (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd cv0)))) (cv$Num 0))))
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
               (let
                  cv0 = cv_clos_number_renumber_code_locs cv_n (cv_fst (cv_snd (cv_snd cv_v)))
                in
                  cv_if (cv_ispair cv0)
                    (let
                       cv1 = cv_clos_number_renumber_code_locs (cv_fst cv0) (cv_snd (cv_snd (cv_snd cv_v)))
                     in
                       cv_if (cv_ispair cv1)
                         (cv$Pair (cv_fst cv1)
                            (cv$Pair (cv$Num 4) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_snd cv0) (cv_snd cv1)))))
                         (cv$Num 0)) (cv$Num 0))
               (let
                  cv0 = cv_clos_number_renumber_code_locs cv_n (cv_snd (cv_snd cv_v))
                in
                  cv_if (cv_ispair cv0)
                    (cv$Pair (cv_fst cv0) (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd cv0)))) (cv$Num 0)))
            (let
               cv0 = cv_clos_number_renumber_code_locs_list cv_n (cv_fst (cv_snd (cv_snd cv_v)))
             in
               cv_if (cv_ispair cv0)
                 (let
                    cv1 = cv_clos_number_renumber_code_locs (cv_fst cv0) (cv_snd (cv_snd (cv_snd cv_v)))
                  in
                    cv_if (cv_ispair cv1)
                      (cv$Pair (cv_fst cv1)
                         (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_snd cv0) (cv_snd cv1)))))
                      (cv$Num 0)) (cv$Num 0)))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
            (let
               cv0 = cv_clos_number_renumber_code_locs cv_n (cv_fst (cv_snd (cv_snd cv_v)))
             in
               cv_if (cv_ispair cv0)
                 (let
                    cv1 = cv_clos_number_renumber_code_locs (cv_fst cv0) (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                  in
                    cv_if (cv_ispair cv1)
                      (let
                         cv2 = cv_clos_number_renumber_code_locs (cv_fst cv1) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                       in
                         cv_if (cv_ispair cv2)
                           (cv$Pair (cv_fst cv2)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv_fst (cv_snd cv_v))
                                    (cv$Pair (cv_snd cv0) (cv$Pair (cv_snd cv1) (cv_snd cv2)))))) (cv$Num 0)) (cv$Num 0))
                 (cv$Num 0))
            (cv_if (cv_ispair cv_v)
               (cv$Pair cv_n (cv$Pair (cv$Num 0) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))) (cv$Num 0)))) -/
mutual
def cv_clos_number_renumber_code_locs_list : cv → cv → cv
  | cv_n, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      let cv0 := cv_clos_number_renumber_code_locs cv_n (cv_fst cv_v);
      if h : c2b (cv_ispair cv0) then
        let cv1 := cv_clos_number_renumber_code_locs_list (cv_fst cv0) (cv_snd cv_v);
        cv_if (cv_ispair cv1) (cv.Pair (cv_fst cv1) (cv.Pair (cv_snd cv0) (cv_snd cv1))) (cv.Num 0)
      else cv.Num 0
    else cv.Pair cv_n (cv.Num 0)
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_clos_number_renumber_code_locs : cv → cv → cv
  | cv_n, cv_v =>
    if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
            let cv0 := cv_clos_number_renumber_code_locs_list cv_n (cv_snd (cv_snd (cv_snd cv_v)));
            cv_if (cv_ispair cv0)
              (cv.Pair (cv_fst cv0)
                (cv.Pair (cv.Num 10)
                  (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd cv0)))))
              (cv.Num 0)
          else
            let cv0 :=
              cv_clos_number_renumber_code_locs_list cv_n (cv_map_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))));
            if h : c2b (cv_ispair cv0) then
              let cv1 :=
                cv_clos_number_renumber_code_locs (cv_add (cv_fst cv0) (cv_mul (cv.Num 2) (cv_LENGTH (cv_snd cv0))))
                  (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
              cv_if (cv_ispair cv1)
                (cv.Pair (cv_fst cv1)
                  (cv.Pair (cv.Num 9)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv.Pair (cv.Num 1) (cv_fst cv0))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                          (cv.Pair
                            (cv_ZIP (cv.Pair (cv_map_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv_snd cv0)))
                            (cv_snd cv1)))))))
                (cv.Num 0)
            else cv.Num 0
        else
          let cv0 := cv_clos_number_renumber_code_locs cv_n (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
          cv_if (cv_ispair cv0)
            (cv.Pair (cv_add (cv_fst cv0) (cv.Num 2))
              (cv.Pair (cv.Num 8)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv.Pair (cv.Num 1) (cv_fst cv0))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd cv0)))))))
            (cv.Num 0)
      else
        if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
            let cv0 := cv_clos_number_renumber_code_locs cv_n (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
            if h : c2b (cv_ispair cv0) then
              let cv1 := cv_clos_number_renumber_code_locs_list (cv_fst cv0) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))));
              cv_if (cv_ispair cv1)
                (cv.Pair (cv_fst cv1)
                  (cv.Pair (cv.Num 7)
                    (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv.Num 0) (cv.Pair (cv_snd cv0) (cv_snd cv1))))))
                (cv.Num 0)
            else cv.Num 0
          else
            let cv0 := cv_clos_number_renumber_code_locs_list cv_n (cv_snd (cv_snd (cv_snd (cv_snd cv_v))));
            cv_if (cv_ispair cv0)
              (cv.Pair (cv_fst cv0)
                (cv.Pair (cv.Num 10)
                  (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 1)) (cv_snd cv0)))))
              (cv.Num 0)
        else
          let cv0 := cv_clos_number_renumber_code_locs cv_n (cv_snd (cv_snd cv_v));
          cv_if (cv_ispair cv0) (cv.Pair (cv_fst cv0) (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd cv0))))
            (cv.Num 0)
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
            let cv0 := cv_clos_number_renumber_code_locs cv_n (cv_fst (cv_snd (cv_snd cv_v)));
            if h : c2b (cv_ispair cv0) then
              let cv1 := cv_clos_number_renumber_code_locs (cv_fst cv0) (cv_snd (cv_snd (cv_snd cv_v)));
              cv_if (cv_ispair cv1)
                (cv.Pair (cv_fst cv1)
                  (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_snd cv0) (cv_snd cv1)))))
                (cv.Num 0)
            else cv.Num 0
          else
            let cv0 := cv_clos_number_renumber_code_locs cv_n (cv_snd (cv_snd cv_v));
            cv_if (cv_ispair cv0)
              (cv.Pair (cv_fst cv0) (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd cv0)))) (cv.Num 0)
        else
          let cv0 := cv_clos_number_renumber_code_locs_list cv_n (cv_fst (cv_snd (cv_snd cv_v)));
          if h : c2b (cv_ispair cv0) then
            let cv1 := cv_clos_number_renumber_code_locs (cv_fst cv0) (cv_snd (cv_snd (cv_snd cv_v)));
            cv_if (cv_ispair cv1)
              (cv.Pair (cv_fst cv1)
                (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_snd cv0) (cv_snd cv1)))))
              (cv.Num 0)
          else cv.Num 0
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          let cv0 := cv_clos_number_renumber_code_locs cv_n (cv_fst (cv_snd (cv_snd cv_v)));
          if h : c2b (cv_ispair cv0) then
            let cv1 := cv_clos_number_renumber_code_locs (cv_fst cv0) (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
            if h : c2b (cv_ispair cv1) then
              let cv2 := cv_clos_number_renumber_code_locs (cv_fst cv1) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))));
              cv_if (cv_ispair cv2)
                (cv.Pair (cv_fst cv2)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_snd cv0) (cv.Pair (cv_snd cv1) (cv_snd cv2))))))
                (cv.Num 0)
            else cv.Num 0
          else cv.Num 0
        else
          cv_if (cv_ispair cv_v)
            (cv.Pair cv_n (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))) (cv.Num 0)
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_v cv_i.
    cv_clos_to_bvl_chain_exps cv_i cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv$Pair
            (cv$Pair cv_i
               (cv$Pair (cv$Num 0)
                  (cv$Pair
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Pair (cv_fst cv_v) (cv$Num 0))
                              (cv$Pair (cv$Num 6)
                                 (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair (cv_add cv_i (cv$Num 1)) (cv$Num 0))))))))
                     (cv$Pair
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 100) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 99) (cv$Num 0))))) (cv$Num 0)))))
            (cv_clos_to_bvl_chain_exps (cv_add cv_i (cv$Num 1)) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
         (cv$Pair
            (cv$Pair cv_i
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv_fst cv_v)
                     (cv$Pair
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 100) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 99) (cv$Num 0))))) (cv$Num 0)))))
            (cv$Num 0)))
      (cv$Pair
         (cv$Pair cv_i
            (cv$Pair (cv$Num 0)
               (cv$Pair
                  (cv$Pair (cv$Num 10)
                     (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0))))
                  (cv$Pair
                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 100) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 99) (cv$Num 0)))))
                     (cv$Num 0))))) (cv$Num 0)) -/
def cv_clos_to_bvl_chain_exps (cv_i : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv.Pair
        (cv.Pair cv_i
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Pair (cv_fst cv_v) (cv.Num 0))
                    (cv.Pair (cv.Num 6)
                      (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair (cv_add cv_i (cv.Num 1)) (cv.Num 0))))))))
              (cv.Pair
                (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 99) (cv.Num 0)))))
                (cv.Num 0)))))
        (cv_clos_to_bvl_chain_exps (cv_add cv_i (cv.Num 1)) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
      (cv.Pair
        (cv.Pair cv_i
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv_fst cv_v)
              (cv.Pair
                (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 99) (cv.Num 0)))))
                (cv.Num 0)))))
        (cv.Num 0)))
    (cv.Pair
      (cv.Pair cv_i
        (cv.Pair (cv.Num 0)
          (cv.Pair
            (cv.Pair (cv.Num 10)
              (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0))))
            (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 99) (cv.Num 0)))))
              (cv.Num 0)))))
      (cv.Num 0))

/- HOL4: ∀cv_c cv_es.
    cv_clos_to_bvl_compile_common cv_c cv_es =
    (let
       cv0 =
         cv_clos_mti_compile (cv_clos_to_bvl_recordtype.config.seldef.do_mti cv_c)
           (cv_clos_to_bvl_recordtype.config.seldef.max_app cv_c) cv_es;
       cv1 = cv_add (cv_clos_to_bvl_recordtype.config.seldef.next_loc cv_c) (cv_max (cv$Num 1) (cv_LENGTH cv0));
       cv2 = cv_if (cv_lt (cv$Num 0) (cv_mod cv1 (cv$Num 2))) (cv_add cv1 (cv$Num 1)) cv1;
       cv3 = cv_clos_number_renumber_code_locs_list cv2 cv0
     in
       cv_if (cv_ispair cv3)
         (let
            cv4 = cv_clos_known_compile (cv_clos_to_bvl_recordtype.config.seldef.known_conf cv_c) (cv_snd cv3)
          in
            cv_if (cv_ispair cv4)
              (let
                 cv5 = cv_clos_call_compile (cv_clos_to_bvl_recordtype.config.seldef.do_call cv_c) (cv_snd cv4)
               in
                 cv_if (cv_ispair cv5)
                   (cv_if (cv_ispair (cv_snd cv5))
                      (let
                         cv6 =
                           cv_APPEND
                             (cv_clos_to_bvl_chain_exps (cv_clos_to_bvl_recordtype.config.seldef.next_loc cv_c)
                                (cv_fst cv5))
                             (cv_backend_common_add_metadata (cv_backend_common_empty_metadata (cv$Num 0))
                                (cv_snd (cv_snd cv5)));
                         cv7 = cv_clos_annotate_compile cv6
                       in
                         cv$Pair
                           (cv_if (cv_ispair cv_c)
                              (cv$Pair (cv_fst cv3)
                                 (cv$Pair
                                    (cv_clos_to_bvl_recordtype.config.seldef.next_loc
                                       (cv$Pair (cv_fst cv_c)
                                          (cv$Pair (cv_fst (cv_snd cv_c))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd cv_c)))
                                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_c))))
                                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))
                                                      (cv$Pair
                                                         (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))
                                                         (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))))))))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_c)))
                                       (cv$Pair (cv_fst cv4)
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))
                                             (cv$Pair (cv$Pair (cv_fst (cv_snd cv5)) (cv_snd (cv_snd cv5)))
                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))))))
                              (cv$Num 0)) cv7) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) -/
def cv_clos_to_bvl_compile_common (cv_c : cv) (cv_es : cv) : cv :=
  let cv0 :=
    cv_clos_mti_compile (cv_clos_to_bvl_recordtype.config.seldef.do_mti cv_c)
      (cv_clos_to_bvl_recordtype.config.seldef.max_app cv_c) cv_es;
  let cv1 := cv_add (cv_clos_to_bvl_recordtype.config.seldef.next_loc cv_c) (cv_max (cv.Num 1) (cv_LENGTH cv0));
  let cv2 := cv_if (cv_lt (cv.Num 0) (cv_mod cv1 (cv.Num 2))) (cv_add cv1 (cv.Num 1)) cv1;
  let cv3 := cv_clos_number_renumber_code_locs_list cv2 cv0;
  cv_if (cv_ispair cv3)
    (let cv4 := cv_clos_known_compile (cv_clos_to_bvl_recordtype.config.seldef.known_conf cv_c) (cv_snd cv3);
    cv_if (cv_ispair cv4)
      (let cv5 := cv_clos_call_compile (cv_clos_to_bvl_recordtype.config.seldef.do_call cv_c) (cv_snd cv4);
      cv_if (cv_ispair cv5)
        (cv_if (cv_ispair (cv_snd cv5))
          (let cv6 :=
            cv_APPEND (cv_clos_to_bvl_chain_exps (cv_clos_to_bvl_recordtype.config.seldef.next_loc cv_c) (cv_fst cv5))
              (cv_backend_common_add_metadata (cv_backend_common_empty_metadata (cv.Num 0)) (cv_snd (cv_snd cv5)));
          let cv7 := cv_clos_annotate_compile cv6;
          cv.Pair
            (cv_if (cv_ispair cv_c)
              (cv.Pair (cv_fst cv3)
                (cv.Pair
                  (cv_clos_to_bvl_recordtype.config.seldef.next_loc
                    (cv.Pair (cv_fst cv_c)
                      (cv.Pair (cv_fst (cv_snd cv_c))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_c)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_c))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))
                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))))))))))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_c)))
                    (cv.Pair (cv_fst cv4)
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))
                        (cv.Pair (cv.Pair (cv_fst (cv_snd cv5)) (cv_snd (cv_snd cv5)))
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))))))
              (cv.Num 0))
            cv7)
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_i cv_v cv_aux.
    cv_clos_to_bvl_build_aux cv_i cv_v cv_aux =
    cv_if (cv_ispair cv_v)
      (cv_clos_to_bvl_build_aux (cv_add cv_i (cv$Num 2)) (cv_snd cv_v) (cv$Pair (cv$Pair cv_i (cv_fst cv_v)) cv_aux))
      (cv$Pair cv_i cv_aux) -/
def cv_clos_to_bvl_build_aux (cv_i : cv) (cv_v : cv) (cv_aux : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_clos_to_bvl_build_aux (cv_add cv_i (cv.Num 2)) (cv_snd cv_v) (cv.Pair (cv.Pair cv_i (cv_fst cv_v)) cv_aux))
    (cv.Pair cv_i cv_aux)

/- HOL4: ∀cv_nargs cv_vs cv_n1 cv_fns_l cv_c3.
    cv_clos_to_bvl_build_recc_lets cv_nargs cv_vs cv_n1 cv_fns_l cv_c3 =
    cv$Pair (cv$Num 2)
      (cv$Pair
         (cv$Pair
            (cv$Pair (cv$Num 2)
               (cv$Pair
                  (cv$Pair
                     (cv$Pair (cv$Num 8)
                        (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 0))
                           (cv_REVERSE (cv_APPEND (cv_MAP_K_mk_const_0 cv_nargs) (cv_MAP_Var cv_vs))))) (cv$Num 0))
                  (cv_clos_to_bvl_recc_Let0 (cv_add cv_n1 (cv_mul (cv$Num 2) (cv_sub cv_fns_l (cv$Num 1))))
                     (cv_fst (cv_REVERSE cv_nargs)) (cv_sub cv_fns_l (cv$Num 1))))) (cv$Num 0))
         (cv_clos_to_bvl_recc_Lets cv_n1 (cv_snd (cv_REVERSE cv_nargs)) (cv_sub cv_fns_l (cv$Num 1)) cv_c3)) -/
def cv_clos_to_bvl_build_recc_lets (cv_nargs : cv) (cv_vs : cv) (cv_n1 : cv) (cv_fns_l : cv) (cv_c3 : cv) : cv :=
  cv.Pair (cv.Num 2)
    (cv.Pair
      (cv.Pair
        (cv.Pair (cv.Num 2)
          (cv.Pair
            (cv.Pair
              (cv.Pair (cv.Num 8)
                (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 0))
                  (cv_REVERSE (cv_APPEND (cv_MAP_K_mk_const_0 cv_nargs) (cv_MAP_Var cv_vs)))))
              (cv.Num 0))
            (cv_clos_to_bvl_recc_Let0 (cv_add cv_n1 (cv_mul (cv.Num 2) (cv_sub cv_fns_l (cv.Num 1))))
              (cv_fst (cv_REVERSE cv_nargs)) (cv_sub cv_fns_l (cv.Num 1)))))
        (cv.Num 0))
      (cv_clos_to_bvl_recc_Lets cv_n1 (cv_snd (cv_REVERSE cv_nargs)) (cv_sub cv_fns_l (cv.Num 1)) cv_c3))

/- HOL4: ∀cv_tag. cv_backend_common_clos_tag_shift cv_tag = cv_if (cv_lt cv_tag (cv$Num 30)) cv_tag (cv_add cv_tag (cv$Num 2)) -/
def cv_backend_common_clos_tag_shift (cv_tag : cv) : cv :=
  cv_if (cv_lt cv_tag (cv.Num 30)) cv_tag (cv_add cv_tag (cv.Num 2))

/- HOL4: ∀cv_n cv_p cv_aux cv_acc.
    cv_clos_to_bvl_add_part cv_n cv_p cv_aux cv_acc =
    (let
       cv0 = cv_clos_to_bvl_part_hash cv_p;
       cv1 = cv_lookup cv0 cv_aux
     in
       cv_if (cv_ispair cv1)
         (let
            cv2 = cv_ALOOKUP (cv_snd cv1) cv_p
          in
            cv_if (cv_ispair cv2) (cv$Pair cv_n (cv$Pair (cv_snd cv2) (cv$Pair cv_aux cv_acc)))
              (cv$Pair (cv_add cv_n (cv$Num 1))
                 (cv$Pair cv_n
                    (cv$Pair (cv_insert cv0 (cv$Pair (cv$Pair cv_p cv_n) (cv_snd cv1)) cv_aux) (cv$Pair cv_p cv_acc)))))
         (cv$Pair (cv_add cv_n (cv$Num 1))
            (cv$Pair cv_n
               (cv$Pair (cv_insert cv0 (cv$Pair (cv$Pair cv_p cv_n) (cv$Num 0)) cv_aux) (cv$Pair cv_p cv_acc))))) -/
def cv_clos_to_bvl_add_part (cv_n : cv) (cv_p : cv) (cv_aux : cv) (cv_acc : cv) : cv :=
  let cv0 := cv_clos_to_bvl_part_hash cv_p;
  let cv1 := cv_lookup cv0 cv_aux;
  cv_if (cv_ispair cv1)
    (let cv2 := cv_ALOOKUP (cv_snd cv1) cv_p;
    cv_if (cv_ispair cv2) (cv.Pair cv_n (cv.Pair (cv_snd cv2) (cv.Pair cv_aux cv_acc)))
      (cv.Pair (cv_add cv_n (cv.Num 1))
        (cv.Pair cv_n
          (cv.Pair (cv_insert cv0 (cv.Pair (cv.Pair cv_p cv_n) (cv_snd cv1)) cv_aux) (cv.Pair cv_p cv_acc)))))
    (cv.Pair (cv_add cv_n (cv.Num 1))
      (cv.Pair cv_n (cv.Pair (cv_insert cv0 (cv.Pair (cv.Pair cv_p cv_n) (cv.Num 0)) cv_aux) (cv.Pair cv_p cv_acc))))

/- HOL4: (∀cv_v cv_n cv_aux cv_acc.
     cv_clos_to_bvl_add_parts cv_v cv_n cv_aux cv_acc =
     cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
          (cv_clos_to_bvl_add_part cv_n (cv$Pair (cv$Num 3) (cv_snd cv_v)) cv_aux cv_acc)
          (cv_clos_to_bvl_add_part cv_n (cv$Pair (cv$Num 2) (cv_snd cv_v)) cv_aux cv_acc))
       (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
          (cv_clos_to_bvl_add_part cv_n (cv$Pair (cv$Num 1) (cv_snd cv_v)) cv_aux cv_acc)
          (cv_if (cv_ispair cv_v)
             (let
                cv0 = cv_clos_to_bvl_add_parts_list (cv_snd (cv_snd cv_v)) cv_n cv_aux cv_acc
              in
                cv_if (cv_ispair cv0)
                  (cv_if (cv_ispair (cv_snd cv0))
                     (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                        (cv_clos_to_bvl_add_part (cv_fst cv0)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv_backend_common_clos_tag_shift (cv_fst (cv_snd cv_v))) (cv_fst (cv_snd cv0))))
                           (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0)))) (cv$Num 0)) (cv$Num 0))
                  (cv$Num 0)) (cv$Num 0)))) ∧
  ∀cv_v cv_n cv_aux cv_acc.
    cv_clos_to_bvl_add_parts_list cv_v cv_n cv_aux cv_acc =
    cv_if (cv_ispair cv_v)
      (let
         cv0 = cv_clos_to_bvl_add_parts (cv_fst cv_v) cv_n cv_aux cv_acc
       in
         cv_if (cv_ispair cv0)
           (cv_if (cv_ispair (cv_snd cv0))
              (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                 (let
                    cv1 =
                      cv_clos_to_bvl_add_parts_list (cv_snd cv_v) (cv_fst cv0) (cv_fst (cv_snd (cv_snd cv0)))
                        (cv_snd (cv_snd (cv_snd cv0)))
                  in
                    cv_if (cv_ispair cv1)
                      (cv_if (cv_ispair (cv_snd cv1))
                         (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
                            (cv$Pair (cv_fst cv1)
                               (cv$Pair (cv$Pair (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1)))
                                  (cv$Pair (cv_fst (cv_snd (cv_snd cv1))) (cv_snd (cv_snd (cv_snd cv1)))))) (cv$Num 0))
                         (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
      (cv$Pair cv_n (cv$Pair (cv$Num 0) (cv$Pair cv_aux cv_acc))) -/
mutual
def cv_clos_to_bvl_add_parts (cv_v : cv) (cv_n : cv) (cv_aux : cv) (cv_acc : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
      (cv_clos_to_bvl_add_part cv_n (cv.Pair (cv.Num 3) (cv_snd cv_v)) cv_aux cv_acc)
      (cv_clos_to_bvl_add_part cv_n (cv.Pair (cv.Num 2) (cv_snd cv_v)) cv_aux cv_acc))
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
      (cv_clos_to_bvl_add_part cv_n (cv.Pair (cv.Num 1) (cv_snd cv_v)) cv_aux cv_acc)
      (cv_if (cv_ispair cv_v)
        (let cv0 := cv_clos_to_bvl_add_parts_list (cv_snd (cv_snd cv_v)) cv_n cv_aux cv_acc;
        cv_if (cv_ispair cv0)
          (cv_if (cv_ispair (cv_snd cv0))
            (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
              (cv_clos_to_bvl_add_part (cv_fst cv0)
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv_backend_common_clos_tag_shift (cv_fst (cv_snd cv_v))) (cv_fst (cv_snd cv0))))
                (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0))))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0)))
def cv_clos_to_bvl_add_parts_list (cv_v : cv) (cv_n : cv) (cv_aux : cv) (cv_acc : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (let cv0 := cv_clos_to_bvl_add_parts (cv_fst cv_v) cv_n cv_aux cv_acc;
    cv_if (cv_ispair cv0)
      (cv_if (cv_ispair (cv_snd cv0))
        (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
          (let cv1 :=
            cv_clos_to_bvl_add_parts_list (cv_snd cv_v) (cv_fst cv0) (cv_fst (cv_snd (cv_snd cv0)))
              (cv_snd (cv_snd (cv_snd cv0)));
          cv_if (cv_ispair cv1)
            (cv_if (cv_ispair (cv_snd cv1))
              (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
                (cv.Pair (cv_fst cv1)
                  (cv.Pair (cv.Pair (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv1))) (cv_snd (cv_snd (cv_snd cv1))))))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Pair cv_n (cv.Pair (cv.Num 0) (cv.Pair cv_aux cv_acc)))
end

/- HOL4: ∀cv_v.
    cv_clos_to_bvl_compile_const cv_v =
    cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
         (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 17) (cv$Pair (cv$Pair (cv$Num 3) (cv_snd cv_v)) (cv$Num 0))))
         (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 17) (cv$Pair (cv$Pair (cv$Num 2) (cv_snd cv_v)) (cv$Num 0)))))
      (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv_snd cv_v)))
         (cv_if (cv_ispair cv_v)
            (cv_if (cv_NULL (cv_snd (cv_snd cv_v)))
               (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv_backend_common_clos_tag_shift (cv_fst (cv_snd cv_v)))))
               (let
                  cv0 = cv_clos_to_bvl_add_parts_list (cv_snd (cv_snd cv_v)) (cv$Num 0) (cv$Num 0) (cv$Num 0)
                in
                  cv_if (cv_ispair cv0)
                    (cv_if (cv_ispair (cv_snd cv0))
                       (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                          (cv$Pair (cv$Num 4)
                             (cv$Pair (cv$Num 17)
                                (cv_REVERSE
                                   (cv$Pair
                                      (cv$Pair (cv$Num 0)
                                         (cv$Pair (cv_backend_common_clos_tag_shift (cv_fst (cv_snd cv_v)))
                                            (cv_fst (cv_snd cv0)))) (cv_snd (cv_snd (cv_snd cv0))))))) (cv$Num 0))
                       (cv$Num 0)) (cv$Num 0))) (cv$Num 0))) -/
def cv_clos_to_bvl_compile_const (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
      (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 17) (cv.Pair (cv.Pair (cv.Num 3) (cv_snd cv_v)) (cv.Num 0))))
      (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 17) (cv.Pair (cv.Pair (cv.Num 2) (cv_snd cv_v)) (cv.Num 0)))))
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv_snd cv_v)))
      (cv_if (cv_ispair cv_v)
        (cv_if (cv_NULL (cv_snd (cv_snd cv_v)))
          (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv_backend_common_clos_tag_shift (cv_fst (cv_snd cv_v)))))
          (let cv0 := cv_clos_to_bvl_add_parts_list (cv_snd (cv_snd cv_v)) (cv.Num 0) (cv.Num 0) (cv.Num 0);
          cv_if (cv_ispair cv0)
            (cv_if (cv_ispair (cv_snd cv0))
              (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 17)
                    (cv_REVERSE
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv_backend_common_clos_tag_shift (cv_fst (cv_snd cv_v))) (cv_fst (cv_snd cv0))))
                        (cv_snd (cv_snd (cv_snd cv0)))))))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0)))
        (cv.Num 0)))

/- HOL4: ∀cv_v.
    cv_clos_to_bvl_compile_op cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v)) (cv$Pair (cv$Num 8) (cv_snd cv_v))
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 13) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 19) (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_lt (cv$Num 23) (cv_fst (cv_snd cv_v)))
                           (cv$Pair (cv$Num 6)
                              (cv$Pair (cv$Num 24)
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                           (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 23) (cv_snd (cv_snd cv_v)))))
                        (cv_if (cv_lt (cv$Num 14) (cv_fst (cv_snd cv_v)))
                           (cv$Pair (cv$Num 6)
                              (cv$Pair (cv$Num 19)
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                           (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 14) (cv_snd (cv_snd cv_v))))))
                     (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_v)))
                           (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 13) (cv_snd (cv_snd cv_v))))
                           (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 7) (cv_snd (cv_snd cv_v)))))
                        (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 5) (cv_snd (cv_snd cv_v))))))
                  (cv_if (cv_lt (cv$Num 11) (cv_snd cv_v))
                     (cv_if (cv_lt (cv$Num 18) (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 22) (cv_snd cv_v))
                           (cv_if (cv_lt (cv$Num 25) (cv_snd cv_v))
                              (cv_if (cv_lt (cv$Num 26) (cv_snd cv_v)) (cv$Pair (cv$Num 6) (cv$Num 27))
                                 (cv$Pair (cv$Num 6) (cv$Num 26))) (cv$Pair (cv$Num 6) (cv$Num 25)))
                           (cv_if (cv_lt (cv$Num 20) (cv_snd cv_v))
                              (cv_if (cv_lt (cv$Num 21) (cv_snd cv_v)) (cv$Pair (cv$Num 6) (cv$Num 22))
                                 (cv$Pair (cv$Num 6) (cv$Num 21))) (cv$Pair (cv$Num 6) (cv$Num 20))))
                        (cv_if (cv_lt (cv$Num 15) (cv_snd cv_v))
                           (cv_if (cv_lt (cv$Num 16) (cv_snd cv_v))
                              (cv_if (cv_lt (cv$Num 17) (cv_snd cv_v)) (cv$Pair (cv$Num 6) (cv$Num 8))
                                 (cv$Pair (cv$Num 6) (cv$Num 4))) (cv$Pair (cv$Num 6) (cv$Num 16)))
                           (cv_if (cv_lt (cv$Num 12) (cv_snd cv_v)) (cv$Pair (cv$Num 6) (cv$Num 15))
                              (cv$Pair (cv$Num 6) (cv$Num 12)))))
                     (cv_if (cv_lt (cv$Num 4) (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 8) (cv_snd cv_v))
                           (cv_if (cv_lt (cv$Num 9) (cv_snd cv_v))
                              (cv_if (cv_lt (cv$Num 10) (cv_snd cv_v)) (cv$Pair (cv$Num 6) (cv$Num 11))
                                 (cv$Pair (cv$Num 6) (cv$Num 10))) (cv$Pair (cv$Num 6) (cv$Num 9)))
                           (cv_if (cv_lt (cv$Num 6) (cv_snd cv_v)) (cv$Pair (cv$Num 6) (cv$Num 8))
                              (cv$Pair (cv$Num 6) (cv$Num 6))))
                        (cv_if (cv_lt (cv$Num 1) (cv_snd cv_v))
                           (cv_if (cv_lt (cv$Num 2) (cv_snd cv_v))
                              (cv_if (cv_lt (cv$Num 3) (cv_snd cv_v)) (cv$Pair (cv$Num 6) (cv$Num 4))
                                 (cv$Pair (cv$Num 6) (cv$Num 3))) (cv$Pair (cv$Num 6) (cv$Num 2)))
                           (cv_if (cv_lt (cv$Num 0) (cv_snd cv_v)) (cv$Pair (cv$Num 6) (cv$Num 1))
                              (cv$Pair (cv$Num 6) (cv$Num 0))))))))
            (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                     (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 1) (cv_add (cv_snd (cv_snd cv_v)) (cv$Num 1))))
                     (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 0) (cv_add (cv_snd (cv_snd cv_v)) (cv$Num 1)))))
                  (cv_if (cv_lt (cv$Num 2) (cv_snd cv_v))
                     (cv_if (cv_lt (cv$Num 3) (cv_snd cv_v)) (cv$Pair (cv$Num 5) (cv$Num 4))
                        (cv$Pair (cv$Num 5) (cv$Num 3))) (cv$Pair (cv$Num 5) (cv$Num 2))))
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 10) (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_snd cv_v)))
                           (cv_if (cv_lt (cv$Num 16) (cv_fst (cv_snd cv_v)))
                              (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 17) (cv_snd (cv_snd cv_v))))
                              (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 16) (cv_snd (cv_snd cv_v)))))
                           (cv_clos_to_bvl_compile_const (cv_snd (cv_snd cv_v))))
                        (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_v)))
                           (cv_if (cv_lt (cv$Num 9) (cv_fst (cv_snd cv_v)))
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 10) (cv_backend_common_clos_tag_shift (cv_snd (cv_snd cv_v)))))
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 9) (cv_backend_common_clos_tag_shift (cv_snd (cv_snd cv_v))))))
                           (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 6) (cv_snd (cv_snd cv_v))))))
                     (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                           (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 4) (cv_backend_common_clos_tag_shift (cv_snd (cv_snd cv_v)))))
                              (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 3) (cv_snd (cv_snd cv_v)))))
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair (cv_backend_common_clos_tag_shift (cv_fst (cv_snd (cv_snd cv_v))))
                                    (cv_snd (cv_snd (cv_snd cv_v)))))))
                        (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                           (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv_snd (cv_snd cv_v))))
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 0) (cv_backend_common_clos_tag_shift (cv_snd (cv_snd cv_v))))))))
                  (cv_if (cv_lt (cv$Num 8) (cv_snd cv_v))
                     (cv_if (cv_lt (cv$Num 13) (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 14) (cv_snd cv_v)) (cv$Pair (cv$Num 4) (cv$Num 15))
                           (cv$Pair (cv$Num 4) (cv$Num 14)))
                        (cv_if (cv_lt (cv$Num 11) (cv_snd cv_v)) (cv$Pair (cv$Num 4) (cv$Num 13))
                           (cv$Pair (cv$Num 4) (cv$Num 11))))
                     (cv_if (cv_lt (cv$Num 5) (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 7) (cv_snd cv_v)) (cv$Pair (cv$Num 4) (cv$Num 8))
                           (cv$Pair (cv$Num 4) (cv$Num 7))) (cv$Pair (cv$Num 4) (cv$Num 5)))))))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Pair (cv$Num 3) (cv_snd cv_v))
               (cv$Pair (cv$Num 2) (cv_snd cv_v)))
            (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Pair (cv$Num 1) (cv_snd cv_v))
               (cv$Pair (cv$Num 0) (cv_snd cv_v))))) (cv$Num 7) -/
def cv_clos_to_bvl_compile_op (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v)) (cv.Pair (cv.Num 8) (cv_snd cv_v))
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 13) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 19) (cv_fst (cv_snd cv_v)))
                (cv_if (cv_lt (cv.Num 23) (cv_fst (cv_snd cv_v)))
                  (cv.Pair (cv.Num 6)
                    (cv.Pair (cv.Num 24) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                  (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 23) (cv_snd (cv_snd cv_v)))))
                (cv_if (cv_lt (cv.Num 14) (cv_fst (cv_snd cv_v)))
                  (cv.Pair (cv.Num 6)
                    (cv.Pair (cv.Num 19) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                  (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 14) (cv_snd (cv_snd cv_v))))))
              (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_v)))
                (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_v)))
                  (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 13) (cv_snd (cv_snd cv_v))))
                  (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 7) (cv_snd (cv_snd cv_v)))))
                (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 5) (cv_snd (cv_snd cv_v))))))
            (cv_if (cv_lt (cv.Num 11) (cv_snd cv_v))
              (cv_if (cv_lt (cv.Num 18) (cv_snd cv_v))
                (cv_if (cv_lt (cv.Num 22) (cv_snd cv_v))
                  (cv_if (cv_lt (cv.Num 25) (cv_snd cv_v))
                    (cv_if (cv_lt (cv.Num 26) (cv_snd cv_v)) (cv.Pair (cv.Num 6) (cv.Num 27))
                      (cv.Pair (cv.Num 6) (cv.Num 26)))
                    (cv.Pair (cv.Num 6) (cv.Num 25)))
                  (cv_if (cv_lt (cv.Num 20) (cv_snd cv_v))
                    (cv_if (cv_lt (cv.Num 21) (cv_snd cv_v)) (cv.Pair (cv.Num 6) (cv.Num 22))
                      (cv.Pair (cv.Num 6) (cv.Num 21)))
                    (cv.Pair (cv.Num 6) (cv.Num 20))))
                (cv_if (cv_lt (cv.Num 15) (cv_snd cv_v))
                  (cv_if (cv_lt (cv.Num 16) (cv_snd cv_v))
                    (cv_if (cv_lt (cv.Num 17) (cv_snd cv_v)) (cv.Pair (cv.Num 6) (cv.Num 8))
                      (cv.Pair (cv.Num 6) (cv.Num 4)))
                    (cv.Pair (cv.Num 6) (cv.Num 16)))
                  (cv_if (cv_lt (cv.Num 12) (cv_snd cv_v)) (cv.Pair (cv.Num 6) (cv.Num 15))
                    (cv.Pair (cv.Num 6) (cv.Num 12)))))
              (cv_if (cv_lt (cv.Num 4) (cv_snd cv_v))
                (cv_if (cv_lt (cv.Num 8) (cv_snd cv_v))
                  (cv_if (cv_lt (cv.Num 9) (cv_snd cv_v))
                    (cv_if (cv_lt (cv.Num 10) (cv_snd cv_v)) (cv.Pair (cv.Num 6) (cv.Num 11))
                      (cv.Pair (cv.Num 6) (cv.Num 10)))
                    (cv.Pair (cv.Num 6) (cv.Num 9)))
                  (cv_if (cv_lt (cv.Num 6) (cv_snd cv_v)) (cv.Pair (cv.Num 6) (cv.Num 8))
                    (cv.Pair (cv.Num 6) (cv.Num 6))))
                (cv_if (cv_lt (cv.Num 1) (cv_snd cv_v))
                  (cv_if (cv_lt (cv.Num 2) (cv_snd cv_v))
                    (cv_if (cv_lt (cv.Num 3) (cv_snd cv_v)) (cv.Pair (cv.Num 6) (cv.Num 4))
                      (cv.Pair (cv.Num 6) (cv.Num 3)))
                    (cv.Pair (cv.Num 6) (cv.Num 2)))
                  (cv_if (cv_lt (cv.Num 0) (cv_snd cv_v)) (cv.Pair (cv.Num 6) (cv.Num 1))
                    (cv.Pair (cv.Num 6) (cv.Num 0))))))))
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 1) (cv_add (cv_snd (cv_snd cv_v)) (cv.Num 1))))
              (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 0) (cv_add (cv_snd (cv_snd cv_v)) (cv.Num 1)))))
            (cv_if (cv_lt (cv.Num 2) (cv_snd cv_v))
              (cv_if (cv_lt (cv.Num 3) (cv_snd cv_v)) (cv.Pair (cv.Num 5) (cv.Num 4)) (cv.Pair (cv.Num 5) (cv.Num 3)))
              (cv.Pair (cv.Num 5) (cv.Num 2))))
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 10) (cv_fst (cv_snd cv_v)))
                (cv_if (cv_lt (cv.Num 12) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv.Num 16) (cv_fst (cv_snd cv_v)))
                    (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 17) (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 16) (cv_snd (cv_snd cv_v)))))
                  (cv_clos_to_bvl_compile_const (cv_snd (cv_snd cv_v))))
                (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv.Num 9) (cv_fst (cv_snd cv_v)))
                    (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 10) (cv_backend_common_clos_tag_shift (cv_snd (cv_snd cv_v)))))
                    (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 9) (cv_backend_common_clos_tag_shift (cv_snd (cv_snd cv_v))))))
                  (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 6) (cv_snd (cv_snd cv_v))))))
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
                (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v)))
                    (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 4) (cv_backend_common_clos_tag_shift (cv_snd (cv_snd cv_v)))))
                    (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 3) (cv_snd (cv_snd cv_v)))))
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv_backend_common_clos_tag_shift (cv_fst (cv_snd (cv_snd cv_v))))
                        (cv_snd (cv_snd (cv_snd cv_v)))))))
                (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v)))
                  (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) (cv_snd (cv_snd cv_v))))
                  (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv_backend_common_clos_tag_shift (cv_snd (cv_snd cv_v))))))))
            (cv_if (cv_lt (cv.Num 8) (cv_snd cv_v))
              (cv_if (cv_lt (cv.Num 13) (cv_snd cv_v))
                (cv_if (cv_lt (cv.Num 14) (cv_snd cv_v)) (cv.Pair (cv.Num 4) (cv.Num 15))
                  (cv.Pair (cv.Num 4) (cv.Num 14)))
                (cv_if (cv_lt (cv.Num 11) (cv_snd cv_v)) (cv.Pair (cv.Num 4) (cv.Num 13))
                  (cv.Pair (cv.Num 4) (cv.Num 11))))
              (cv_if (cv_lt (cv.Num 5) (cv_snd cv_v))
                (cv_if (cv_lt (cv.Num 7) (cv_snd cv_v)) (cv.Pair (cv.Num 4) (cv.Num 8)) (cv.Pair (cv.Num 4) (cv.Num 7)))
                (cv.Pair (cv.Num 4) (cv.Num 5)))))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Pair (cv.Num 3) (cv_snd cv_v)) (cv.Pair (cv.Num 2) (cv_snd cv_v)))
        (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Pair (cv.Num 1) (cv_snd cv_v)) (cv.Pair (cv.Num 0) (cv_snd cv_v)))))
    (cv.Num 7)

/- HOL4: (∀cv_v cv_max_app cv_aux.
     cv_clos_to_bvl_compile_exp_sing cv_max_app cv_v cv_aux =
     cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
                (let
                   cv0 = cv_clos_to_bvl_compile_exp_list cv_max_app (cv_snd (cv_snd (cv_snd cv_v))) cv_aux
                 in
                   cv_if (cv_ispair cv0)
                     (cv$Pair
                        (cv_if (cv_eq (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 7))
                           (cv$Pair (cv$Num 6)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 7) (cv_fst cv0))) (cv$Num 0)))))
                           (cv_if (cv_eq (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair (cv$Num 8) (cv$Num 2)))
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair (cv_fst cv0)
                                    (cv$Pair (cv$Num 7)
                                       (cv$Pair (cv_sub (cv_clos_to_bvl_num_stubs cv_max_app) (cv$Num 2)) (cv$Num 0)))))
                              (cv$Pair (cv$Num 8)
                                 (cv$Pair (cv_clos_to_bvl_compile_op (cv_fst (cv_snd (cv_snd cv_v)))) (cv_fst cv0)))))
                        (cv_snd cv0)) (cv$Num 0))
                (let
                   cv0 =
                     cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v)))) (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))
                       (cv$Num 0);
                   cv1 =
                     cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                       (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                 in
                   cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                     (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                        (let
                           cv2 = cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                           cv3 = cv_add cv2 (cv_LENGTH cv1);
                           cv4 =
                             cv_clos_to_bvl_compile_exp_list cv_max_app
                               (cv_map_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) cv_aux
                         in
                           cv_if (cv_ispair cv4)
                             (let
                                cv5 =
                                  cv_MAP2_code_for_recc_case_MAP_FS (cv_fst cv4)
                                    (cv_map_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) cv3;
                                cv6 =
                                  cv_clos_to_bvl_build_aux (cv_add cv0 (cv_clos_to_bvl_num_stubs cv_max_app)) cv5
                                    (cv_snd cv4)
                              in
                                cv_if (cv_ispair cv6)
                                  (let
                                     cv7 =
                                       cv_clos_to_bvl_compile_exp_sing cv_max_app
                                         (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd cv6)
                                   in
                                     cv_if (cv_ispair cv7)
                                       (let
                                          cv8 =
                                            cv_clos_to_bvl_build_recc_lets
                                              (cv_map_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) cv1
                                              (cv_add cv0 (cv_clos_to_bvl_num_stubs cv_max_app)) cv2 (cv_fst cv7)
                                        in
                                          cv$Pair cv8 (cv_snd cv7)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                        (cv_if (cv_ispair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                           (let
                              cv2 =
                                cv_clos_to_bvl_compile_exp_sing cv_max_app
                                  (cv_snd (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) cv_aux
                            in
                              cv_if (cv_ispair cv2)
                                (let
                                   cv3 =
                                     cv$Pair (cv$Num 2)
                                       (cv$Pair
                                          (cv_APPEND
                                             (cv_APPEND
                                                (cv_genlist_0_Var_LENGTH_1
                                                   (cv_fst (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                   (cv$Num 0))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 0)
                                                      (cv_fst (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                                   (cv$Num 0)))
                                             (cv_clos_to_bvl_free_let
                                                (cv$Pair (cv$Num 0)
                                                   (cv_fst (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                                (cv_LENGTH cv1))) (cv_fst cv2));
                                   cv4 =
                                     cv_clos_to_bvl_compile_exp_sing cv_max_app
                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                       (cv$Pair
                                          (cv$Pair (cv_add cv0 (cv_clos_to_bvl_num_stubs cv_max_app))
                                             (cv$Pair
                                                (cv_add
                                                   (cv_fst (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                   (cv$Num 1)) cv3)) (cv_snd cv2))
                                 in
                                   cv_if (cv_ispair cv4)
                                     (let
                                        cv5 =
                                          cv$Pair (cv$Num 8)
                                            (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv$Num 30)))
                                               (cv_REVERSE
                                                  (cv$Pair
                                                     (cv_clos_to_bvl_mk_label
                                                        (cv_add cv0 (cv_clos_to_bvl_num_stubs cv_max_app)))
                                                     (cv$Pair
                                                        (cv_clos_to_bvl_mk_const
                                                           (cv_sub
                                                              (cv_fst
                                                                 (cv_fst
                                                                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                              (cv$Num 1))) (cv_MAP_Var cv1)))))
                                      in
                                        cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair cv5 (cv$Num 0)) (cv_fst cv4)))
                                          (cv_snd cv4)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
                     (cv_clos_to_bvl_compile_exp_sing cv_max_app (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                        cv_aux)))
             (let
                cv0 =
                  cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v)))) (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0);
                cv1 =
                  cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0);
                cv2 =
                  cv_clos_to_bvl_compile_exp_sing cv_max_app (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_aux
              in
                cv_if (cv_ispair cv2)
                  (let
                     cv3 =
                       cv$Pair (cv$Num 2)
                         (cv$Pair
                            (cv_APPEND
                               (cv_genlist_0_Var_LENGTH_1 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0))
                               (cv_clos_to_bvl_free_let
                                  (cv$Pair (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv_LENGTH cv1)))
                            (cv_fst cv2))
                   in
                     cv$Pair
                       (cv$Pair (cv$Num 8)
                          (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv$Num 30)))
                             (cv_REVERSE
                                (cv$Pair (cv_clos_to_bvl_mk_label (cv_add cv0 (cv_clos_to_bvl_num_stubs cv_max_app)))
                                   (cv$Pair
                                      (cv_clos_to_bvl_mk_const
                                         (cv_sub (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 1)))
                                      (cv_MAP_Var cv1))))))
                       (cv$Pair
                          (cv$Pair (cv_add cv0 (cv_clos_to_bvl_num_stubs cv_max_app))
                             (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 1)) cv3))
                          (cv_snd cv2))) (cv$Num 0)))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
                (let
                   cv0 = cv_clos_to_bvl_compile_exp_sing cv_max_app (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_aux
                 in
                   cv_if (cv_ispair cv0)
                     (let
                        cv1 =
                          cv_clos_to_bvl_compile_exp_list cv_max_app (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv_snd cv0)
                      in
                        cv_if (cv_ispair cv1)
                          (cv$Pair
                             (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                                (cv$Pair (cv$Num 6)
                                   (cv$Pair (cv_sub (cv_LENGTH (cv_fst cv1)) (cv$Num 1))
                                      (cv$Pair
                                         (cv$Pair (cv$Num 1)
                                            (cv_add (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))
                                               (cv_clos_to_bvl_num_stubs cv_max_app)))
                                         (cv_APPEND (cv_fst cv1) (cv$Pair (cv_fst cv0) (cv$Num 0))))))
                                (cv$Pair (cv$Num 2)
                                   (cv$Pair (cv_APPEND (cv_fst cv1) (cv$Pair (cv_fst cv0) (cv$Num 0)))
                                      (cv_clos_to_bvl_mk_cl_call (cv$Pair (cv$Num 0) (cv_LENGTH (cv_fst cv1)))
                                         (cv_genlist_0_Var_LENGTH_1 (cv_LENGTH (cv_fst cv1)) (cv$Num 0))))))
                             (cv_snd cv1)) (cv$Num 0)) (cv$Num 0))
                (let
                   cv0 = cv_clos_to_bvl_compile_exp_list cv_max_app (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) cv_aux
                 in
                   cv_if (cv_ispair cv0)
                     (cv$Pair
                        (cv$Pair (cv$Num 6)
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair
                                 (cv$Pair (cv$Num 1)
                                    (cv_add (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                       (cv_clos_to_bvl_num_stubs cv_max_app))) (cv_fst cv0)))) (cv_snd cv0)) (cv$Num 0)))
             (let
                cv0 = cv_clos_to_bvl_compile_exp_sing cv_max_app (cv_snd (cv_snd cv_v)) cv_aux
              in
                cv_if (cv_ispair cv0) (cv$Pair (cv$Pair (cv$Num 5) (cv_fst cv0)) (cv_snd cv0)) (cv$Num 0))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
                (let
                   cv0 = cv_clos_to_bvl_compile_exp_sing cv_max_app (cv_fst (cv_snd (cv_snd cv_v))) cv_aux
                 in
                   cv_if (cv_ispair cv0)
                     (let
                        cv1 = cv_clos_to_bvl_compile_exp_sing cv_max_app (cv_snd (cv_snd (cv_snd cv_v))) (cv_snd cv0)
                      in
                        cv_if (cv_ispair cv1)
                          (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv_fst cv0) (cv_fst cv1))) (cv_snd cv1)) (cv$Num 0))
                     (cv$Num 0))
                (let
                   cv0 = cv_clos_to_bvl_compile_exp_sing cv_max_app (cv_snd (cv_snd cv_v)) cv_aux
                 in
                   cv_if (cv_ispair cv0) (cv$Pair (cv$Pair (cv$Num 3) (cv_fst cv0)) (cv_snd cv0)) (cv$Num 0)))
             (let
                cv0 = cv_clos_to_bvl_compile_exp_list cv_max_app (cv_fst (cv_snd (cv_snd cv_v))) cv_aux
              in
                cv_if (cv_ispair cv0)
                  (let
                     cv1 = cv_clos_to_bvl_compile_exp_sing cv_max_app (cv_snd (cv_snd (cv_snd cv_v))) (cv_snd cv0)
                   in
                     cv_if (cv_ispair cv1)
                       (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv_fst cv0) (cv_fst cv1))) (cv_snd cv1)) (cv$Num 0))
                  (cv$Num 0)))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (let
                cv0 = cv_clos_to_bvl_compile_exp_sing cv_max_app (cv_fst (cv_snd (cv_snd cv_v))) cv_aux
              in
                cv_if (cv_ispair cv0)
                  (let
                     cv1 =
                       cv_clos_to_bvl_compile_exp_sing cv_max_app (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd cv0)
                   in
                     cv_if (cv_ispair cv1)
                       (let
                          cv2 =
                            cv_clos_to_bvl_compile_exp_sing cv_max_app (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                              (cv_snd cv1)
                        in
                          cv_if (cv_ispair cv2)
                            (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv_fst cv0) (cv$Pair (cv_fst cv1) (cv_fst cv2))))
                               (cv_snd cv2)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
             (cv_if (cv_ispair cv_v) (cv$Pair (cv$Pair (cv$Num 0) (cv_snd (cv_snd cv_v))) cv_aux) (cv$Num 0))))) ∧
  ∀cv_v cv_max_app cv_aux.
    cv_clos_to_bvl_compile_exp_list cv_max_app cv_v cv_aux =
    cv_if (cv_ispair cv_v)
      (let
         cv0 = cv_clos_to_bvl_compile_exp_sing cv_max_app (cv_fst cv_v) cv_aux
       in
         cv_if (cv_ispair cv0)
           (let
              cv1 = cv_clos_to_bvl_compile_exp_list cv_max_app (cv_snd cv_v) (cv_snd cv0)
            in
              cv_if (cv_ispair cv1) (cv$Pair (cv$Pair (cv_fst cv0) (cv_fst cv1)) (cv_snd cv1)) (cv$Num 0)) (cv$Num 0))
      (cv$Pair (cv$Num 0) cv_aux) -/
mutual
def cv_clos_to_bvl_compile_exp_sing : cv → cv → cv → cv
  | cv_max_app, cv_v, cv_aux =>
    if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
            let cv0 := cv_clos_to_bvl_compile_exp_list cv_max_app (cv_snd (cv_snd (cv_snd cv_v))) cv_aux;
            cv_if (cv_ispair cv0)
              (cv.Pair
                (cv_if (cv_eq (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 7))
                  (cv.Pair (cv.Num 6)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 7) (cv_fst cv0))) (cv.Num 0)))))
                  (cv_if (cv_eq (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv.Num 8) (cv.Num 2)))
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv_fst cv0)
                        (cv.Pair (cv.Num 7)
                          (cv.Pair (cv_sub (cv_clos_to_bvl_num_stubs cv_max_app) (cv.Num 2)) (cv.Num 0)))))
                    (cv.Pair (cv.Num 8)
                      (cv.Pair (cv_clos_to_bvl_compile_op (cv_fst (cv_snd (cv_snd cv_v)))) (cv_fst cv0)))))
                (cv_snd cv0))
              (cv.Num 0)
          else
            let cv0 :=
              cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v)))) (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 0);
            let cv1 :=
              cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv.Num 0);
            if h : c2b (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) then
              if h : c2b (cv_ispair (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) then
                let cv2 := cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                let cv3 := cv_add cv2 (cv_LENGTH cv1);
                let cv4 :=
                  cv_clos_to_bvl_compile_exp_list cv_max_app
                    (cv_map_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) cv_aux;
                if h : c2b (cv_ispair cv4) then
                  let cv5 :=
                    cv_MAP2_code_for_recc_case_MAP_FS (cv_fst cv4)
                      (cv_map_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) cv3;
                  let cv6 := cv_clos_to_bvl_build_aux (cv_add cv0 (cv_clos_to_bvl_num_stubs cv_max_app)) cv5 (cv_snd cv4);
                  if h : c2b (cv_ispair cv6) then
                    let cv7 :=
                      cv_clos_to_bvl_compile_exp_sing cv_max_app (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_snd cv6);
                    cv_if (cv_ispair cv7)
                      (let cv8 :=
                        cv_clos_to_bvl_build_recc_lets (cv_map_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) cv1
                          (cv_add cv0 (cv_clos_to_bvl_num_stubs cv_max_app)) cv2 (cv_fst cv7);
                      cv.Pair cv8 (cv_snd cv7))
                      (cv.Num 0)
                  else cv.Num 0
                else cv.Num 0
              else
                if h : c2b (cv_ispair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) then
                  let cv2 :=
                    cv_clos_to_bvl_compile_exp_sing cv_max_app
                      (cv_snd (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) cv_aux;
                  if h : c2b (cv_ispair cv2) then
                    let cv3 :=
                      cv.Pair (cv.Num 2)
                        (cv.Pair
                          (cv_APPEND
                            (cv_APPEND
                              (cv_genlist_0_Var_LENGTH_1
                                (cv_fst (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) (cv.Num 0))
                              (cv.Pair
                                (cv.Pair (cv.Num 0) (cv_fst (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                (cv.Num 0)))
                            (cv_clos_to_bvl_free_let
                              (cv.Pair (cv.Num 0) (cv_fst (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                              (cv_LENGTH cv1)))
                          (cv_fst cv2));
                    let cv4 :=
                      cv_clos_to_bvl_compile_exp_sing cv_max_app (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv.Pair
                          (cv.Pair (cv_add cv0 (cv_clos_to_bvl_num_stubs cv_max_app))
                            (cv.Pair
                              (cv_add (cv_fst (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) (cv.Num 1))
                              cv3))
                          (cv_snd cv2));
                    cv_if (cv_ispair cv4)
                      (let cv5 :=
                        cv.Pair (cv.Num 8)
                          (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv.Num 30)))
                            (cv_REVERSE
                              (cv.Pair (cv_clos_to_bvl_mk_label (cv_add cv0 (cv_clos_to_bvl_num_stubs cv_max_app)))
                                (cv.Pair
                                  (cv_clos_to_bvl_mk_const
                                    (cv_sub (cv_fst (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                      (cv.Num 1)))
                                  (cv_MAP_Var cv1)))));
                      cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair cv5 (cv.Num 0)) (cv_fst cv4))) (cv_snd cv4))
                      (cv.Num 0)
                  else cv.Num 0
                else cv.Num 0
            else cv_clos_to_bvl_compile_exp_sing cv_max_app (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_aux
        else
          let cv0 :=
            cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v)))) (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 0);
          let cv1 :=
            cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
              (cv.Num 0);
          let cv2 := cv_clos_to_bvl_compile_exp_sing cv_max_app (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_aux;
          cv_if (cv_ispair cv2)
            (let cv3 :=
              cv.Pair (cv.Num 2)
                (cv.Pair
                  (cv_APPEND (cv_genlist_0_Var_LENGTH_1 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0))
                    (cv_clos_to_bvl_free_let (cv.Pair (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                      (cv_LENGTH cv1)))
                  (cv_fst cv2));
            cv.Pair
              (cv.Pair (cv.Num 8)
                (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv.Num 30)))
                  (cv_REVERSE
                    (cv.Pair (cv_clos_to_bvl_mk_label (cv_add cv0 (cv_clos_to_bvl_num_stubs cv_max_app)))
                      (cv.Pair
                        (cv_clos_to_bvl_mk_const (cv_sub (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 1)))
                        (cv_MAP_Var cv1))))))
              (cv.Pair
                (cv.Pair (cv_add cv0 (cv_clos_to_bvl_num_stubs cv_max_app))
                  (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 1)) cv3))
                (cv_snd cv2)))
            (cv.Num 0)
      else
        if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
            let cv0 := cv_clos_to_bvl_compile_exp_sing cv_max_app (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_aux;
            if h : c2b (cv_ispair cv0) then
              let cv1 := cv_clos_to_bvl_compile_exp_list cv_max_app (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd cv0);
              cv_if (cv_ispair cv1)
                (cv.Pair
                  (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv.Num 6)
                      (cv.Pair (cv_sub (cv_LENGTH (cv_fst cv1)) (cv.Num 1))
                        (cv.Pair
                          (cv.Pair (cv.Num 1)
                            (cv_add (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))) (cv_clos_to_bvl_num_stubs cv_max_app)))
                          (cv_APPEND (cv_fst cv1) (cv.Pair (cv_fst cv0) (cv.Num 0))))))
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv_APPEND (cv_fst cv1) (cv.Pair (cv_fst cv0) (cv.Num 0)))
                        (cv_clos_to_bvl_mk_cl_call (cv.Pair (cv.Num 0) (cv_LENGTH (cv_fst cv1)))
                          (cv_genlist_0_Var_LENGTH_1 (cv_LENGTH (cv_fst cv1)) (cv.Num 0))))))
                  (cv_snd cv1))
                (cv.Num 0)
            else cv.Num 0
          else
            let cv0 := cv_clos_to_bvl_compile_exp_list cv_max_app (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) cv_aux;
            cv_if (cv_ispair cv0)
              (cv.Pair
                (cv.Pair (cv.Num 6)
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair
                      (cv.Pair (cv.Num 1)
                        (cv_add (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_clos_to_bvl_num_stubs cv_max_app)))
                      (cv_fst cv0))))
                (cv_snd cv0))
              (cv.Num 0)
        else
          let cv0 := cv_clos_to_bvl_compile_exp_sing cv_max_app (cv_snd (cv_snd cv_v)) cv_aux;
          cv_if (cv_ispair cv0) (cv.Pair (cv.Pair (cv.Num 5) (cv_fst cv0)) (cv_snd cv0)) (cv.Num 0)
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
            let cv0 := cv_clos_to_bvl_compile_exp_sing cv_max_app (cv_fst (cv_snd (cv_snd cv_v))) cv_aux;
            if h : c2b (cv_ispair cv0) then
              let cv1 := cv_clos_to_bvl_compile_exp_sing cv_max_app (cv_snd (cv_snd (cv_snd cv_v))) (cv_snd cv0);
              cv_if (cv_ispair cv1) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv_fst cv0) (cv_fst cv1))) (cv_snd cv1))
                (cv.Num 0)
            else cv.Num 0
          else
            let cv0 := cv_clos_to_bvl_compile_exp_sing cv_max_app (cv_snd (cv_snd cv_v)) cv_aux;
            cv_if (cv_ispair cv0) (cv.Pair (cv.Pair (cv.Num 3) (cv_fst cv0)) (cv_snd cv0)) (cv.Num 0)
        else
          let cv0 := cv_clos_to_bvl_compile_exp_list cv_max_app (cv_fst (cv_snd (cv_snd cv_v))) cv_aux;
          if h : c2b (cv_ispair cv0) then
            let cv1 := cv_clos_to_bvl_compile_exp_sing cv_max_app (cv_snd (cv_snd (cv_snd cv_v))) (cv_snd cv0);
            cv_if (cv_ispair cv1) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv_fst cv0) (cv_fst cv1))) (cv_snd cv1))
              (cv.Num 0)
          else cv.Num 0
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          let cv0 := cv_clos_to_bvl_compile_exp_sing cv_max_app (cv_fst (cv_snd (cv_snd cv_v))) cv_aux;
          if h : c2b (cv_ispair cv0) then
            let cv1 := cv_clos_to_bvl_compile_exp_sing cv_max_app (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd cv0);
            if h : c2b (cv_ispair cv1) then
              let cv2 := cv_clos_to_bvl_compile_exp_sing cv_max_app (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd cv1);
              cv_if (cv_ispair cv2)
                (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv_fst cv0) (cv.Pair (cv_fst cv1) (cv_fst cv2)))) (cv_snd cv2))
                (cv.Num 0)
            else cv.Num 0
          else cv.Num 0
        else cv_if (cv_ispair cv_v) (cv.Pair (cv.Pair (cv.Num 0) (cv_snd (cv_snd cv_v))) cv_aux) (cv.Num 0)
  termination_by _ v _ => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_clos_to_bvl_compile_exp_list : cv → cv → cv → cv
  | cv_max_app, cv_v, cv_aux =>
    if h : c2b (cv_ispair cv_v) then
      let cv0 := cv_clos_to_bvl_compile_exp_sing cv_max_app (cv_fst cv_v) cv_aux;
      if h : c2b (cv_ispair cv0) then
        let cv1 := cv_clos_to_bvl_compile_exp_list cv_max_app (cv_snd cv_v) (cv_snd cv0);
        cv_if (cv_ispair cv1) (cv.Pair (cv.Pair (cv_fst cv0) (cv_fst cv1)) (cv_snd cv1)) (cv.Num 0)
      else cv.Num 0
    else cv.Pair (cv.Num 0) cv_aux
  termination_by _ v _ => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_max_app cv_prog.
    cv_clos_to_bvl_compile_prog cv_max_app cv_prog =
    (let
       cv0 = cv_clos_to_bvl_get_src_names (cv_MAP_o_FST_o_SND_SND cv_prog) (cv$Num 0);
       cv1 = cv_clos_to_bvl_compile_exp_list cv_max_app (cv_MAP_o_FST_o_SND_SND cv_prog) (cv$Num 0)
     in
       cv_if (cv_ispair cv1)
         (cv_APPEND (cv_MAP2_lam_lam_pair_CASE_lam_lam (cv_fst cv1) cv_prog cv0 cv_max_app)
            (cv_MAP_lam_pair_CASE_lam_lam_pair_4 (cv_snd cv1) cv0 cv_max_app)) (cv$Num 0)) -/
def cv_clos_to_bvl_compile_prog (cv_max_app : cv) (cv_prog : cv) : cv :=
  let cv0 := cv_clos_to_bvl_get_src_names (cv_MAP_o_FST_o_SND_SND cv_prog) (cv.Num 0);
  let cv1 := cv_clos_to_bvl_compile_exp_list cv_max_app (cv_MAP_o_FST_o_SND_SND cv_prog) (cv.Num 0);
  cv_if (cv_ispair cv1)
    (cv_APPEND (cv_MAP2_lam_lam_pair_CASE_lam_lam (cv_fst cv1) cv_prog cv0 cv_max_app)
      (cv_MAP_lam_pair_CASE_lam_lam_pair_4 (cv_snd cv1) cv0 cv_max_app))
    (cv.Num 0)

/- HOL4: ∀cv_c0 cv_es.
    cv_clos_to_bvl_compile cv_c0 cv_es =
    (let
       cv0 = cv_clos_to_bvl_compile_common cv_c0 cv_es
     in
       cv_if (cv_ispair cv0)
         (let
            cv1 = cv_clos_to_bvl_num_stubs (cv_clos_to_bvl_recordtype.config.seldef.max_app (cv_fst cv0));
            cv2 =
              cv_MAP_lam_pair_CASE_lam_lam_pair_3
                (cv_toAList (cv_clos_to_bvl_init_code (cv_clos_to_bvl_recordtype.config.seldef.max_app (cv_fst cv0))))
                (cv$Pair
                   (cv$Pair (cv$Num 0)
                      (cv$Pair (cv$Num 98)
                         (cv$Pair (cv$Num 118)
                            (cv$Pair (cv$Num 108)
                               (cv$Pair (cv$Num 95)
                                  (cv$Pair (cv$Num 115)
                                     (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 98) (cv$Num 0))))))))))
                   (cv$Pair (cv$Num 1) (cv$Num 0)));
            cv3 =
              cv$Pair
                (cv$Pair (cv_sub cv1 (cv$Num 1))
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv_clos_to_bvl_init_globals (cv_clos_to_bvl_recordtype.config.seldef.max_app (cv_fst cv0))
                            (cv_add cv1 (cv_clos_to_bvl_recordtype.config.seldef.start (cv_fst cv0))))
                         (cv$Pair
                            (cv$Pair (cv$Num 0)
                               (cv$Pair (cv$Num 98)
                                  (cv$Pair (cv$Num 118)
                                     (cv$Pair (cv$Num 108)
                                        (cv$Pair (cv$Num 95)
                                           (cv$Pair (cv$Num 105)
                                              (cv$Pair (cv$Num 110)
                                                 (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 116) (cv$Num 0))))))))))
                            (cv$Pair (cv$Num 1) (cv$Num 0)))))) (cv$Num 0);
            cv4 =
              cv$Pair
                (cv$Pair (cv_sub cv1 (cv$Num 2))
                   (cv$Pair (cv$Num 2)
                      (cv$Pair (cv_clos_to_bvl_force_thunk_code (cv$Num 0))
                         (cv$Pair
                            (cv$Pair (cv$Num 0)
                               (cv$Pair (cv$Num 98)
                                  (cv$Pair (cv$Num 118)
                                     (cv$Pair (cv$Num 108)
                                        (cv$Pair (cv$Num 95)
                                           (cv$Pair (cv$Num 102)
                                              (cv$Pair (cv$Num 111)
                                                 (cv$Pair (cv$Num 114)
                                                    (cv$Pair (cv$Num 99) (cv$Pair (cv$Num 101) (cv$Num 0)))))))))))
                            (cv$Pair (cv$Num 1) (cv$Num 0)))))) (cv$Num 0);
            cv5 =
              cv_clos_to_bvl_compile_prog (cv_clos_to_bvl_recordtype.config.seldef.max_app (cv_fst cv0)) (cv_snd cv0);
            cv6 = cv_APPEND (cv_APPEND (cv_APPEND cv2 cv4) cv3) cv5;
            cv7 =
              cv_if (cv_ispair (cv_fst cv0))
                (cv$Pair (cv_fst (cv_fst cv0))
                   (cv$Pair (cv_sub cv1 (cv$Num 1))
                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))
                            (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                  (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))))))) (cv$Num 0)
          in
            cv$Pair cv7 (cv_clos_to_bvl_code_sort cv6)) (cv$Num 0)) -/
def cv_clos_to_bvl_compile (cv_c0 : cv) (cv_es : cv) : cv :=
  let cv0 := cv_clos_to_bvl_compile_common cv_c0 cv_es;
  cv_if (cv_ispair cv0)
    (let cv1 := cv_clos_to_bvl_num_stubs (cv_clos_to_bvl_recordtype.config.seldef.max_app (cv_fst cv0));
    let cv2 :=
      cv_MAP_lam_pair_CASE_lam_lam_pair_3
        (cv_toAList (cv_clos_to_bvl_init_code (cv_clos_to_bvl_recordtype.config.seldef.max_app (cv_fst cv0))))
        (cv.Pair
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 98)
              (cv.Pair (cv.Num 118)
                (cv.Pair (cv.Num 108)
                  (cv.Pair (cv.Num 95)
                    (cv.Pair (cv.Num 115)
                      (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 98) (cv.Num 0))))))))))
          (cv.Pair (cv.Num 1) (cv.Num 0)));
    let cv3 :=
      cv.Pair
        (cv.Pair (cv_sub cv1 (cv.Num 1))
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv_clos_to_bvl_init_globals (cv_clos_to_bvl_recordtype.config.seldef.max_app (cv_fst cv0))
                (cv_add cv1 (cv_clos_to_bvl_recordtype.config.seldef.start (cv_fst cv0))))
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 98)
                    (cv.Pair (cv.Num 118)
                      (cv.Pair (cv.Num 108)
                        (cv.Pair (cv.Num 95)
                          (cv.Pair (cv.Num 105)
                            (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 116) (cv.Num 0))))))))))
                (cv.Pair (cv.Num 1) (cv.Num 0))))))
        (cv.Num 0);
    let cv4 :=
      cv.Pair
        (cv.Pair (cv_sub cv1 (cv.Num 2))
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv_clos_to_bvl_force_thunk_code (cv.Num 0))
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 98)
                    (cv.Pair (cv.Num 118)
                      (cv.Pair (cv.Num 108)
                        (cv.Pair (cv.Num 95)
                          (cv.Pair (cv.Num 102)
                            (cv.Pair (cv.Num 111)
                              (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 101) (cv.Num 0)))))))))))
                (cv.Pair (cv.Num 1) (cv.Num 0))))))
        (cv.Num 0);
    let cv5 := cv_clos_to_bvl_compile_prog (cv_clos_to_bvl_recordtype.config.seldef.max_app (cv_fst cv0)) (cv_snd cv0);
    let cv6 := cv_APPEND (cv_APPEND (cv_APPEND cv2 cv4) cv3) cv5;
    let cv7 :=
      cv_if (cv_ispair (cv_fst cv0))
        (cv.Pair (cv_fst (cv_fst cv0))
          (cv.Pair (cv_sub cv1 (cv.Num 1))
            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))
                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))
        (cv.Num 0);
    cv.Pair cv7 (cv_clos_to_bvl_code_sort cv6))
    (cv.Num 0)

/- HOL4: ∀cv_x. cv_clos_op_cons_measure cv_x = cv_cons_measure_alt cv_x -/
def cv_clos_op_cons_measure (cv_x : cv) : cv := cv_cons_measure_alt cv_x

/- HOL4: (∀v0. from_clos_known_clos_known_globalOpt (gO_Int v0) = cv$Pair (cv$Num 0) (from_int v0)) ∧
  (∀v0. from_clos_known_clos_known_globalOpt (gO_NullTuple v0) = cv$Pair (cv$Num 1) (cv$Num v0)) ∧
  from_clos_known_clos_known_globalOpt gO_None = cv$Num 2 -/
def from_clos_known_clos_known_globalOpt : globalOpt → cv
  | gO_Int v0 => cv.Pair (cv.Num 0) (from_int v0)
  | gO_NullTuple v0 => cv.Pair (cv.Num 1) (cv.Num v0)
  | gO_None => cv.Num 2

/- HOL4: ∀cv.
    cv_bvl_to_bvi_ToListByte_code cv =
    cv$Pair (cv$Num 3)
      (cv$Pair (cv$Num 1)
         (cv$Pair
            (cv$Pair (cv$Num 7)
               (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 16) (cv$Pair (cv$Num 1) (cv$Num 0))))
                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0))))
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
               (cv$Pair (cv$Num 2)
                  (cv$Pair
                     (cv$Pair
                        (cv$Pair (cv$Num 7)
                           (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 11) (cv$Num 1)))
                              (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 2))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 7)
                                       (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 1))) (cv$Num 0)))
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0)))))) (cv$Num 0))
                     (cv$Pair (cv$Num 2)
                        (cv$Pair
                           (cv$Pair
                              (cv$Pair (cv$Num 7)
                                 (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 8))
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 3)) (cv$Num 0))))) (cv$Num 0))
                           (cv$Pair (cv$Num 5)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 72))
                                    (cv$Pair
                                       (cv$Pair
                                          (cv$Pair (cv$Num 7)
                                             (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 2))
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0)))))
                                          (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
                                             (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 4)) (cv$Num 0)))) (cv$Num 0)))))))))))) -/
def cv_bvl_to_bvi_ToListByte_code (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 3)
    (HOL.cv.Pair (HOL.cv.Num 1)
      (HOL.cv.Pair
        (HOL.cv.Pair (HOL.cv.Num 7)
          (HOL.cv.Pair
            (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 16) (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 0))))
            (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1)) (HOL.cv.Num 0))))
        (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0))
          (HOL.cv.Pair (HOL.cv.Num 2)
            (HOL.cv.Pair
              (HOL.cv.Pair
                (HOL.cv.Pair (HOL.cv.Num 7)
                  (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 11) (HOL.cv.Num 1)))
                    (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 2))
                      (HOL.cv.Pair
                        (HOL.cv.Pair (HOL.cv.Num 7)
                          (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1)))
                            (HOL.cv.Num 0)))
                        (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1)) (HOL.cv.Num 0))))))
                (HOL.cv.Num 0))
              (HOL.cv.Pair (HOL.cv.Num 2)
                (HOL.cv.Pair
                  (HOL.cv.Pair
                    (HOL.cv.Pair (HOL.cv.Num 7)
                      (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 6) (HOL.cv.Num 8))
                        (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0))
                          (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 3)) (HOL.cv.Num 0)))))
                    (HOL.cv.Num 0))
                  (HOL.cv.Pair (HOL.cv.Num 5)
                    (HOL.cv.Pair (HOL.cv.Num 0)
                      (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 72))
                        (HOL.cv.Pair
                          (HOL.cv.Pair
                            (HOL.cv.Pair (HOL.cv.Num 7)
                              (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                                (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 2))
                                  (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)) (HOL.cv.Num 0)))))
                            (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1))
                              (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 4)) (HOL.cv.Num 0))))
                          (HOL.cv.Num 0))))))))))))

/- HOL4: ∀cv.
    cv_bvl_to_bvi_SumListLength_code cv =
    cv$Pair (cv$Num 2)
      (cv$Pair (cv$Num 1)
         (cv$Pair
            (cv$Pair (cv$Num 7)
               (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))))
                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0))))
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
               (cv$Pair (cv$Num 5)
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 73))
                        (cv$Pair
                           (cv$Pair
                              (cv$Pair (cv$Num 7)
                                 (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 2))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 7)
                                          (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 1))) (cv$Num 0)))
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0)))))
                              (cv$Pair
                                 (cv$Pair (cv$Num 7)
                                    (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 1))
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 7)
                                                (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 4))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 7)
                                                         (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 2))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 7)
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                     (cv$Num 0)))
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0)))))
                                                      (cv$Num 0)))) (cv$Num 0))))) (cv$Num 0))) (cv$Num 0)))))))) -/
def cv_bvl_to_bvi_SumListLength_code (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 2)
    (HOL.cv.Pair (HOL.cv.Num 1)
      (HOL.cv.Pair
        (HOL.cv.Pair (HOL.cv.Num 7)
          (HOL.cv.Pair
            (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0))))
            (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)) (HOL.cv.Num 0))))
        (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1))
          (HOL.cv.Pair (HOL.cv.Num 5)
            (HOL.cv.Pair (HOL.cv.Num 0)
              (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 73))
                (HOL.cv.Pair
                  (HOL.cv.Pair
                    (HOL.cv.Pair (HOL.cv.Num 7)
                      (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 6) (HOL.cv.Num 2))
                        (HOL.cv.Pair
                          (HOL.cv.Pair (HOL.cv.Num 7)
                            (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1)))
                              (HOL.cv.Num 0)))
                          (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)) (HOL.cv.Num 0)))))
                    (HOL.cv.Pair
                      (HOL.cv.Pair (HOL.cv.Num 7)
                        (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Num 1))
                          (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1))
                            (HOL.cv.Pair
                              (HOL.cv.Pair (HOL.cv.Num 7)
                                (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 6) (HOL.cv.Num 4))
                                  (HOL.cv.Pair
                                    (HOL.cv.Pair (HOL.cv.Num 7)
                                      (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 6) (HOL.cv.Num 2))
                                        (HOL.cv.Pair
                                          (HOL.cv.Pair (HOL.cv.Num 7)
                                            (HOL.cv.Pair
                                              (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                                              (HOL.cv.Num 0)))
                                          (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)) (HOL.cv.Num 0)))))
                                    (HOL.cv.Num 0))))
                              (HOL.cv.Num 0)))))
                      (HOL.cv.Num 0)))
                  (HOL.cv.Num 0))))))))

/- HOL4: ∀cv.
    cv_bvl_to_bvi_AllocGlobal_code cv =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv$Num 2)
         (cv$Pair (cv$Pair (cv$Pair (cv$Num 7) (cv$Pair (cv$Pair (cv$Num 5) (cv$Num 3)) (cv$Num 0))) (cv$Num 0))
            (cv$Pair (cv$Num 2)
               (cv$Pair
                  (cv$Pair
                     (cv$Pair (cv$Num 7)
                        (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 2))
                           (cv$Pair
                              (cv$Pair (cv$Num 7)
                                 (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))
                              (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0))))) (cv$Num 0))
                  (cv$Pair (cv$Num 2)
                     (cv$Pair
                        (cv$Pair
                           (cv$Pair (cv$Num 7)
                              (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 1))
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 2)) (cv$Num 0))))) (cv$Num 0))
                        (cv$Pair (cv$Num 2)
                           (cv$Pair
                              (cv$Pair
                                 (cv$Pair (cv$Num 7)
                                    (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 3))
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 2)) (cv$Num 0)))) (cv$Num 0))
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair
                                    (cv$Pair
                                       (cv$Pair (cv$Num 7)
                                          (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 1))
                                             (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 7)
                                                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                         (cv$Num 0)))
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 3)) (cv$Num 0)))))) (cv$Num 0))
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 7)
                                             (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6))
                                                (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 2)) (cv$Num 0)))))
                                          (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 7)
                                                         (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 6))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 7)
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                     (cv$Num 0)))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 7)
                                                                     (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 1))
                                                                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 2))
                                                                           (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 2))
                                                                              (cv$Num 0))))) (cv$Num 0))))) (cv$Num 0))
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 7)
                                                               (cv$Pair (cv$Pair (cv$Num 5) (cv$Num 4))
                                                                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0))))
                                                            (cv$Num 0))
                                                         (cv$Pair (cv$Num 7)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 13) (cv$Num 0)))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 7)
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 2)
                                                                           (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))
                                                                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
                                                                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 3))
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 7)
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 2)
                                                                                    (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                                 (cv$Num 0)))
                                                                           (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 6))
                                                                              (cv$Num 0))))))))))))))))))))))))) -/
def cv_bvl_to_bvi_AllocGlobal_code (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 1)
    (HOL.cv.Pair (HOL.cv.Num 2)
      (HOL.cv.Pair
        (HOL.cv.Pair
          (HOL.cv.Pair (HOL.cv.Num 7) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 5) (HOL.cv.Num 3)) (HOL.cv.Num 0)))
          (HOL.cv.Num 0))
        (HOL.cv.Pair (HOL.cv.Num 2)
          (HOL.cv.Pair
            (HOL.cv.Pair
              (HOL.cv.Pair (HOL.cv.Num 7)
                (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 6) (HOL.cv.Num 2))
                  (HOL.cv.Pair
                    (HOL.cv.Pair (HOL.cv.Num 7)
                      (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                        (HOL.cv.Num 0)))
                    (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)) (HOL.cv.Num 0)))))
              (HOL.cv.Num 0))
            (HOL.cv.Pair (HOL.cv.Num 2)
              (HOL.cv.Pair
                (HOL.cv.Pair
                  (HOL.cv.Pair (HOL.cv.Num 7)
                    (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Num 1))
                      (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0))
                        (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 2)) (HOL.cv.Num 0)))))
                  (HOL.cv.Num 0))
                (HOL.cv.Pair (HOL.cv.Num 2)
                  (HOL.cv.Pair
                    (HOL.cv.Pair
                      (HOL.cv.Pair (HOL.cv.Num 7)
                        (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 6) (HOL.cv.Num 3))
                          (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 2)) (HOL.cv.Num 0))))
                      (HOL.cv.Num 0))
                    (HOL.cv.Pair (HOL.cv.Num 2)
                      (HOL.cv.Pair
                        (HOL.cv.Pair
                          (HOL.cv.Pair (HOL.cv.Num 7)
                            (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 6) (HOL.cv.Num 1))
                              (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1))
                                (HOL.cv.Pair
                                  (HOL.cv.Pair (HOL.cv.Num 7)
                                    (HOL.cv.Pair
                                      (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                                      (HOL.cv.Num 0)))
                                  (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 3)) (HOL.cv.Num 0))))))
                          (HOL.cv.Num 0))
                        (HOL.cv.Pair (HOL.cv.Num 1)
                          (HOL.cv.Pair
                            (HOL.cv.Pair (HOL.cv.Num 7)
                              (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Num 6))
                                (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1))
                                  (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 2)) (HOL.cv.Num 0)))))
                            (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0))
                              (HOL.cv.Pair (HOL.cv.Num 2)
                                (HOL.cv.Pair
                                  (HOL.cv.Pair
                                    (HOL.cv.Pair (HOL.cv.Num 7)
                                      (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 6) (HOL.cv.Num 6))
                                        (HOL.cv.Pair
                                          (HOL.cv.Pair (HOL.cv.Num 7)
                                            (HOL.cv.Pair
                                              (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                                              (HOL.cv.Num 0)))
                                          (HOL.cv.Pair
                                            (HOL.cv.Pair (HOL.cv.Num 7)
                                              (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Num 1))
                                                (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 2))
                                                  (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 2))
                                                    (HOL.cv.Num 0)))))
                                            (HOL.cv.Num 0)))))
                                    (HOL.cv.Num 0))
                                  (HOL.cv.Pair (HOL.cv.Num 2)
                                    (HOL.cv.Pair
                                      (HOL.cv.Pair
                                        (HOL.cv.Pair (HOL.cv.Num 7)
                                          (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 5) (HOL.cv.Num 4))
                                            (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)) (HOL.cv.Num 0))))
                                        (HOL.cv.Num 0))
                                      (HOL.cv.Pair (HOL.cv.Num 7)
                                        (HOL.cv.Pair
                                          (HOL.cv.Pair (HOL.cv.Num 6) (HOL.cv.Pair (HOL.cv.Num 13) (HOL.cv.Num 0)))
                                          (HOL.cv.Pair
                                            (HOL.cv.Pair (HOL.cv.Num 7)
                                              (HOL.cv.Pair
                                                (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                                                (HOL.cv.Num 0)))
                                            (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1))
                                              (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 3))
                                                (HOL.cv.Pair
                                                  (HOL.cv.Pair (HOL.cv.Num 7)
                                                    (HOL.cv.Pair
                                                      (HOL.cv.Pair (HOL.cv.Num 2)
                                                        (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                                                      (HOL.cv.Num 0)))
                                                  (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 6))
                                                    (HOL.cv.Num 0)))))))))))))))))))))))))

/- HOL4: ∀cv.
    cv_bvl_to_bvi_ConcatByte_code cv =
    cv$Pair (cv$Num 3)
      (cv$Pair (cv$Num 1)
         (cv$Pair
            (cv$Pair (cv$Num 7)
               (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))))
                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0))))
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 2))
               (cv$Pair (cv$Num 2)
                  (cv$Pair
                     (cv$Pair
                        (cv$Pair (cv$Num 7)
                           (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 2))
                              (cv$Pair
                                 (cv$Pair (cv$Num 7)
                                    (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0))))) (cv$Num 0))
                     (cv$Pair (cv$Num 2)
                        (cv$Pair
                           (cv$Pair
                              (cv$Pair (cv$Num 7)
                                 (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 4))
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0)))) (cv$Num 0))
                           (cv$Pair (cv$Num 2)
                              (cv$Pair
                                 (cv$Pair
                                    (cv$Pair (cv$Num 7)
                                       (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 14) (cv$Num 0)))
                                          (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 3))
                                             (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 4))
                                                (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 7)
                                                         (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                            (cv$Num 0)))
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0))))))))
                                    (cv$Num 0))
                                 (cv$Pair (cv$Num 5)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 74))
                                          (cv$Pair
                                             (cv$Pair
                                                (cv$Pair (cv$Num 7)
                                                   (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 2))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 7)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 1)))
                                                               (cv$Num 0)))
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 3)) (cv$Num 0)))))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 7)
                                                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 11) (cv$Num 0)))
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 5))
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 4))
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0))))))
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 5)) (cv$Num 0)))) (cv$Num 0)))))))))))))) -/
def cv_bvl_to_bvi_ConcatByte_code (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 3)
    (HOL.cv.Pair (HOL.cv.Num 1)
      (HOL.cv.Pair
        (HOL.cv.Pair (HOL.cv.Num 7)
          (HOL.cv.Pair
            (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0))))
            (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)) (HOL.cv.Num 0))))
        (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 2))
          (HOL.cv.Pair (HOL.cv.Num 2)
            (HOL.cv.Pair
              (HOL.cv.Pair
                (HOL.cv.Pair (HOL.cv.Num 7)
                  (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 6) (HOL.cv.Num 2))
                    (HOL.cv.Pair
                      (HOL.cv.Pair (HOL.cv.Num 7)
                        (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                          (HOL.cv.Num 0)))
                      (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)) (HOL.cv.Num 0)))))
                (HOL.cv.Num 0))
              (HOL.cv.Pair (HOL.cv.Num 2)
                (HOL.cv.Pair
                  (HOL.cv.Pair
                    (HOL.cv.Pair (HOL.cv.Num 7)
                      (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 6) (HOL.cv.Num 4))
                        (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)) (HOL.cv.Num 0))))
                    (HOL.cv.Num 0))
                  (HOL.cv.Pair (HOL.cv.Num 2)
                    (HOL.cv.Pair
                      (HOL.cv.Pair
                        (HOL.cv.Pair (HOL.cv.Num 7)
                          (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 6) (HOL.cv.Pair (HOL.cv.Num 14) (HOL.cv.Num 0)))
                            (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 3))
                              (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 4))
                                (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0))
                                  (HOL.cv.Pair
                                    (HOL.cv.Pair (HOL.cv.Num 7)
                                      (HOL.cv.Pair
                                        (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                                        (HOL.cv.Num 0)))
                                    (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1)) (HOL.cv.Num 0))))))))
                        (HOL.cv.Num 0))
                      (HOL.cv.Pair (HOL.cv.Num 5)
                        (HOL.cv.Pair (HOL.cv.Num 0)
                          (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 74))
                            (HOL.cv.Pair
                              (HOL.cv.Pair
                                (HOL.cv.Pair (HOL.cv.Num 7)
                                  (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 6) (HOL.cv.Num 2))
                                    (HOL.cv.Pair
                                      (HOL.cv.Pair (HOL.cv.Num 7)
                                        (HOL.cv.Pair
                                          (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1)))
                                          (HOL.cv.Num 0)))
                                      (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 3)) (HOL.cv.Num 0)))))
                                (HOL.cv.Pair
                                  (HOL.cv.Pair (HOL.cv.Num 7)
                                    (HOL.cv.Pair
                                      (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 11) (HOL.cv.Num 0)))
                                      (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 5))
                                        (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 4))
                                          (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1)) (HOL.cv.Num 0))))))
                                  (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 5)) (HOL.cv.Num 0))))
                              (HOL.cv.Num 0))))))))))))))

/- HOL4: ∀cv.
    cv_bvl_to_bvi_FromListByte_code cv =
    cv$Pair (cv$Num 3)
      (cv$Pair (cv$Num 1)
         (cv$Pair
            (cv$Pair (cv$Num 7)
               (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))))
                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0))))
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 2))
               (cv$Pair (cv$Num 2)
                  (cv$Pair
                     (cv$Pair
                        (cv$Pair (cv$Num 7)
                           (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 9))
                              (cv$Pair
                                 (cv$Pair (cv$Num 7)
                                    (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 2))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 7)
                                             (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))
                                          (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0)))))
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 2)) (cv$Num 0)))))) (cv$Num 0))
                     (cv$Pair (cv$Num 5)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 71))
                              (cv$Pair
                                 (cv$Pair
                                    (cv$Pair (cv$Num 7)
                                       (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 2))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 7)
                                                (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 1))) (cv$Num 0)))
                                             (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0)))))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 7)
                                          (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 11) (cv$Num 0)))
                                             (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 3))
                                                (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 2))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 7)
                                                         (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 1)))
                                                            (cv$Num 0))) (cv$Num 0))))))
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 3)) (cv$Num 0)))) (cv$Num 0)))))))))) -/
def cv_bvl_to_bvi_FromListByte_code (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 3)
    (HOL.cv.Pair (HOL.cv.Num 1)
      (HOL.cv.Pair
        (HOL.cv.Pair (HOL.cv.Num 7)
          (HOL.cv.Pair
            (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0))))
            (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)) (HOL.cv.Num 0))))
        (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 2))
          (HOL.cv.Pair (HOL.cv.Num 2)
            (HOL.cv.Pair
              (HOL.cv.Pair
                (HOL.cv.Pair (HOL.cv.Num 7)
                  (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 6) (HOL.cv.Num 9))
                    (HOL.cv.Pair
                      (HOL.cv.Pair (HOL.cv.Num 7)
                        (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 6) (HOL.cv.Num 2))
                          (HOL.cv.Pair
                            (HOL.cv.Pair (HOL.cv.Num 7)
                              (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                                (HOL.cv.Num 0)))
                            (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)) (HOL.cv.Num 0)))))
                      (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1))
                        (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 2)) (HOL.cv.Num 0))))))
                (HOL.cv.Num 0))
              (HOL.cv.Pair (HOL.cv.Num 5)
                (HOL.cv.Pair (HOL.cv.Num 0)
                  (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 71))
                    (HOL.cv.Pair
                      (HOL.cv.Pair
                        (HOL.cv.Pair (HOL.cv.Num 7)
                          (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 6) (HOL.cv.Num 2))
                            (HOL.cv.Pair
                              (HOL.cv.Pair (HOL.cv.Num 7)
                                (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1)))
                                  (HOL.cv.Num 0)))
                              (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1)) (HOL.cv.Num 0)))))
                        (HOL.cv.Pair
                          (HOL.cv.Pair (HOL.cv.Num 7)
                            (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 11) (HOL.cv.Num 0)))
                              (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 3))
                                (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 2))
                                  (HOL.cv.Pair
                                    (HOL.cv.Pair (HOL.cv.Num 7)
                                      (HOL.cv.Pair
                                        (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1)))
                                        (HOL.cv.Num 0)))
                                    (HOL.cv.Num 0))))))
                          (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 3)) (HOL.cv.Num 0))))
                      (HOL.cv.Num 0))))))))))

/- HOL4: ∀cv_start cv_n.
    cv_bvl_to_bvi_InitGlobals_code cv_start cv_n =
    cv$Pair (cv$Num 0)
      (let
         cv0 = cv_min (cv_max cv_n (cv$Num 1)) (cv$Num 10000)
       in
         cv$Pair (cv$Num 2)
           (cv$Pair
              (cv$Pair
                 (cv$Pair (cv$Num 7)
                    (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 6))
                       (cv$Pair
                          (cv$Pair (cv$Num 7) (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))
                          (cv$Pair
                             (cv$Pair (cv$Num 7) (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) cv0)) (cv$Num 0)))
                             (cv$Num 0))))) (cv$Num 0))
              (cv$Pair (cv$Num 2)
                 (cv$Pair
                    (cv$Pair
                       (cv$Pair (cv$Num 7)
                          (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 1))
                             (cv$Pair
                                (cv$Pair (cv$Num 7)
                                   (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 1))) (cv$Num 0)))
                                (cv$Pair
                                   (cv$Pair (cv$Num 7)
                                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))
                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0)))))) (cv$Num 0))
                    (cv$Pair (cv$Num 2)
                       (cv$Pair
                          (cv$Pair
                             (cv$Pair (cv$Num 7)
                                (cv$Pair (cv$Pair (cv$Num 5) (cv$Num 4))
                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0)))) (cv$Num 0))
                          (cv$Pair (cv$Num 5)
                             (cv$Pair (cv$Num 0)
                                (cv$Pair (cv$Pair (cv$Num 1) cv_start)
                                   (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 0))))))))))))) -/
def cv_bvl_to_bvi_InitGlobals_code (cv_start : cv) (cv_n : cv) : cv :=
  cv.Pair (cv.Num 0)
    (let cv0 := cv_min (cv_max cv_n (cv.Num 1)) (cv.Num 10000);
    cv.Pair (cv.Num 2)
      (cv.Pair
        (cv.Pair
          (cv.Pair (cv.Num 7)
            (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 6))
              (cv.Pair (cv.Pair (cv.Num 7) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0)))
                (cv.Pair (cv.Pair (cv.Num 7) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) cv0)) (cv.Num 0)))
                  (cv.Num 0)))))
          (cv.Num 0))
        (cv.Pair (cv.Num 2)
          (cv.Pair
            (cv.Pair
              (cv.Pair (cv.Num 7)
                (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 1))
                  (cv.Pair
                    (cv.Pair (cv.Num 7) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 1))) (cv.Num 0)))
                    (cv.Pair
                      (cv.Pair (cv.Num 7) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0)))
                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 0))))))
              (cv.Num 0))
            (cv.Pair (cv.Num 2)
              (cv.Pair
                (cv.Pair
                  (cv.Pair (cv.Num 7)
                    (cv.Pair (cv.Pair (cv.Num 5) (cv.Num 4)) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0))))
                  (cv.Num 0))
                (cv.Pair (cv.Num 5)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Pair (cv.Num 1) cv_start)
                      (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 0)))))))))))))

/- HOL4: ∀cv.
    cv_bvl_to_bvi_ListLength_code cv =
    cv$Pair (cv$Num 3)
      (cv$Pair (cv$Num 1)
         (cv$Pair
            (cv$Pair (cv$Num 7)
               (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))))
                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0))))
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
               (cv$Pair (cv$Num 5)
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 70))
                        (cv$Pair
                           (cv$Pair
                              (cv$Pair (cv$Num 7)
                                 (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 2))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 7)
                                          (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 1))) (cv$Num 0)))
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0)))))
                              (cv$Pair
                                 (cv$Pair (cv$Num 7)
                                    (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 11) (cv$Num 0)))
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 2))
                                          (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 7)
                                                   (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 1)))
                                                      (cv$Num 0))) (cv$Num 0))))))
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 2)) (cv$Num 0)))) (cv$Num 0)))))))) -/
def cv_bvl_to_bvi_ListLength_code (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 3)
    (HOL.cv.Pair (HOL.cv.Num 1)
      (HOL.cv.Pair
        (HOL.cv.Pair (HOL.cv.Num 7)
          (HOL.cv.Pair
            (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0))))
            (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)) (HOL.cv.Num 0))))
        (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1))
          (HOL.cv.Pair (HOL.cv.Num 5)
            (HOL.cv.Pair (HOL.cv.Num 0)
              (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 70))
                (HOL.cv.Pair
                  (HOL.cv.Pair
                    (HOL.cv.Pair (HOL.cv.Num 7)
                      (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 6) (HOL.cv.Num 2))
                        (HOL.cv.Pair
                          (HOL.cv.Pair (HOL.cv.Num 7)
                            (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1)))
                              (HOL.cv.Num 0)))
                          (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)) (HOL.cv.Num 0)))))
                    (HOL.cv.Pair
                      (HOL.cv.Pair (HOL.cv.Num 7)
                        (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 11) (HOL.cv.Num 0)))
                          (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 2))
                            (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1))
                              (HOL.cv.Pair
                                (HOL.cv.Pair (HOL.cv.Num 7)
                                  (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1)))
                                    (HOL.cv.Num 0)))
                                (HOL.cv.Num 0))))))
                      (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 2)) (HOL.cv.Num 0))))
                  (HOL.cv.Num 0))))))))

/- HOL4: ∀cv_start cv_n.
    cv_bvl_to_bvi_stubs cv_start cv_n =
    cv_MAP_UNCURRY_lam_UNCURRY_lam_la
      (cv$Pair
         (cv$Pair (cv$Num 68)
            (cv$Pair (cv_bvl_to_bvi_AllocGlobal_code (cv$Num 0))
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 65)
                     (cv$Pair (cv$Num 108)
                        (cv$Pair (cv$Num 108)
                           (cv$Pair (cv$Num 111)
                              (cv$Pair (cv$Num 99)
                                 (cv$Pair (cv$Num 71)
                                    (cv$Pair (cv$Num 108)
                                       (cv$Pair (cv$Num 111)
                                          (cv$Pair (cv$Num 98) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Num 0)))))))))))))))
         (cv$Pair
            (cv$Pair (cv$Num 69)
               (cv$Pair (cv_bvl_to_bvi_InitGlobals_code cv_start cv_n)
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 115)
                        (cv$Pair (cv$Num 116)
                           (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 116) (cv$Num 0)))))))))
            (cv$Pair
               (cv$Pair (cv$Num 70)
                  (cv$Pair (cv_bvl_to_bvi_ListLength_code (cv$Num 0))
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 76)
                           (cv$Pair (cv$Num 105)
                              (cv$Pair (cv$Num 115)
                                 (cv$Pair (cv$Num 116)
                                    (cv$Pair (cv$Num 76)
                                       (cv$Pair (cv$Num 101)
                                          (cv$Pair (cv$Num 110)
                                             (cv$Pair (cv$Num 103)
                                                (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 104) (cv$Num 0))))))))))))))
               (cv$Pair
                  (cv$Pair (cv$Num 71)
                     (cv$Pair (cv_bvl_to_bvi_FromListByte_code (cv$Num 0))
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 70)
                              (cv$Pair (cv$Num 114)
                                 (cv$Pair (cv$Num 111)
                                    (cv$Pair (cv$Num 109)
                                       (cv$Pair (cv$Num 76)
                                          (cv$Pair (cv$Num 105)
                                             (cv$Pair (cv$Num 115)
                                                (cv$Pair (cv$Num 116)
                                                   (cv$Pair (cv$Num 66)
                                                      (cv$Pair (cv$Num 121)
                                                         (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 101) (cv$Num 0))))))))))))))))
                  (cv$Pair
                     (cv$Pair (cv$Num 72)
                        (cv$Pair (cv_bvl_to_bvi_ToListByte_code (cv$Num 0))
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 84)
                                 (cv$Pair (cv$Num 111)
                                    (cv$Pair (cv$Num 76)
                                       (cv$Pair (cv$Num 105)
                                          (cv$Pair (cv$Num 115)
                                             (cv$Pair (cv$Num 116)
                                                (cv$Pair (cv$Num 66)
                                                   (cv$Pair (cv$Num 121)
                                                      (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 101) (cv$Num 0))))))))))))))
                     (cv$Pair
                        (cv$Pair (cv$Num 73)
                           (cv$Pair (cv_bvl_to_bvi_SumListLength_code (cv$Num 0))
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 83)
                                    (cv$Pair (cv$Num 117)
                                       (cv$Pair (cv$Num 109)
                                          (cv$Pair (cv$Num 76)
                                             (cv$Pair (cv$Num 105)
                                                (cv$Pair (cv$Num 115)
                                                   (cv$Pair (cv$Num 116)
                                                      (cv$Pair (cv$Num 76)
                                                         (cv$Pair (cv$Num 101)
                                                            (cv$Pair (cv$Num 110)
                                                               (cv$Pair (cv$Num 103)
                                                                  (cv$Pair (cv$Num 116)
                                                                     (cv$Pair (cv$Num 104) (cv$Num 0)))))))))))))))))
                        (cv$Pair
                           (cv$Pair (cv$Num 74)
                              (cv$Pair (cv_bvl_to_bvi_ConcatByte_code (cv$Num 0))
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 67)
                                       (cv$Pair (cv$Num 111)
                                          (cv$Pair (cv$Num 110)
                                             (cv$Pair (cv$Num 99)
                                                (cv$Pair (cv$Num 97)
                                                   (cv$Pair (cv$Num 116)
                                                      (cv$Pair (cv$Num 66)
                                                         (cv$Pair (cv$Num 121)
                                                            (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 101) (cv$Num 0))))))))))))))
                           (cv$Num 0)))))))) -/
def cv_bvl_to_bvi_stubs (cv_start : cv) (cv_n : cv) : cv :=
  cv_MAP_UNCURRY_lam_UNCURRY_lam_la
    (cv.Pair
      (cv.Pair (cv.Num 68)
        (cv.Pair (cv_bvl_to_bvi_AllocGlobal_code (cv.Num 0))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 65)
              (cv.Pair (cv.Num 108)
                (cv.Pair (cv.Num 108)
                  (cv.Pair (cv.Num 111)
                    (cv.Pair (cv.Num 99)
                      (cv.Pair (cv.Num 71)
                        (cv.Pair (cv.Num 108)
                          (cv.Pair (cv.Num 111)
                            (cv.Pair (cv.Num 98) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Num 0)))))))))))))))
      (cv.Pair
        (cv.Pair (cv.Num 69)
          (cv.Pair (cv_bvl_to_bvi_InitGlobals_code cv_start cv_n)
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 115)
                (cv.Pair (cv.Num 116)
                  (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 116) (cv.Num 0)))))))))
        (cv.Pair
          (cv.Pair (cv.Num 70)
            (cv.Pair (cv_bvl_to_bvi_ListLength_code (cv.Num 0))
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 76)
                  (cv.Pair (cv.Num 105)
                    (cv.Pair (cv.Num 115)
                      (cv.Pair (cv.Num 116)
                        (cv.Pair (cv.Num 76)
                          (cv.Pair (cv.Num 101)
                            (cv.Pair (cv.Num 110)
                              (cv.Pair (cv.Num 103) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 104) (cv.Num 0))))))))))))))
          (cv.Pair
            (cv.Pair (cv.Num 71)
              (cv.Pair (cv_bvl_to_bvi_FromListByte_code (cv.Num 0))
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 70)
                    (cv.Pair (cv.Num 114)
                      (cv.Pair (cv.Num 111)
                        (cv.Pair (cv.Num 109)
                          (cv.Pair (cv.Num 76)
                            (cv.Pair (cv.Num 105)
                              (cv.Pair (cv.Num 115)
                                (cv.Pair (cv.Num 116)
                                  (cv.Pair (cv.Num 66)
                                    (cv.Pair (cv.Num 121)
                                      (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))))))))
            (cv.Pair
              (cv.Pair (cv.Num 72)
                (cv.Pair (cv_bvl_to_bvi_ToListByte_code (cv.Num 0))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 84)
                      (cv.Pair (cv.Num 111)
                        (cv.Pair (cv.Num 76)
                          (cv.Pair (cv.Num 105)
                            (cv.Pair (cv.Num 115)
                              (cv.Pair (cv.Num 116)
                                (cv.Pair (cv.Num 66)
                                  (cv.Pair (cv.Num 121)
                                    (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))))))
              (cv.Pair
                (cv.Pair (cv.Num 73)
                  (cv.Pair (cv_bvl_to_bvi_SumListLength_code (cv.Num 0))
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 83)
                        (cv.Pair (cv.Num 117)
                          (cv.Pair (cv.Num 109)
                            (cv.Pair (cv.Num 76)
                              (cv.Pair (cv.Num 105)
                                (cv.Pair (cv.Num 115)
                                  (cv.Pair (cv.Num 116)
                                    (cv.Pair (cv.Num 76)
                                      (cv.Pair (cv.Num 101)
                                        (cv.Pair (cv.Num 110)
                                          (cv.Pair (cv.Num 103)
                                            (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 104) (cv.Num 0)))))))))))))))))
                (cv.Pair
                  (cv.Pair (cv.Num 74)
                    (cv.Pair (cv_bvl_to_bvi_ConcatByte_code (cv.Num 0))
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 67)
                          (cv.Pair (cv.Num 111)
                            (cv.Pair (cv.Num 110)
                              (cv.Pair (cv.Num 99)
                                (cv.Pair (cv.Num 97)
                                  (cv.Pair (cv.Num 116)
                                    (cv.Pair (cv.Num 66)
                                      (cv.Pair (cv.Num 121)
                                        (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))))))
                  (cv.Num 0))))))))

/- HOL4: ∀cv_v.
    cv_bvl_to_bvi_recordtype.config.seldef.split_main_at_seq cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0) -/
def cv_bvl_to_bvi_recordtype.config.seldef.split_main_at_seq (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0)

/- HOL4: ∀v0 v1 v2 v3 v4 v5 v6 v7 v8 v9.
    from_bvl_to_bvi_bvl_to_bvi_config (config v0 v1 v2 v3 v4 v5 v6 v7 v8 v9) =
    cv$Pair (cv$Num v0)
      (cv$Pair (cv$Num v1)
         (cv$Pair (b2c v2)
            (cv$Pair (cv$Num v3)
               (cv$Pair (cv$Num v4)
                  (cv$Pair (cv$Num v5)
                     (cv$Pair (b2c v6)
                        (cv$Pair (b2c v7)
                           (cv$Pair (from_sptree_sptree_spt (from_pair cv$Num from_bvl_bvl_exp) v8)
                              (from_sptree_sptree_spt (from_pair cv$Num from_bvi_bvi_exp) v9))))))))) -/
def from_bvl_to_bvi_bvl_to_bvi_config (c : bvl_to_bvi.config) : cv :=
  cv.Pair (cv.Num c.inline_size_limit)
    (cv.Pair (cv.Num c.exp_cut)
      (cv.Pair (b2c c.split_main_at_seq)
        (cv.Pair (cv.Num c.next_name1)
          (cv.Pair (cv.Num c.next_name2)
            (cv.Pair (cv.Num c.next_name3)
              (cv.Pair (b2c c.do_tailrec)
                (cv.Pair (b2c c.do_tmc)
                  (cv.Pair (from_sptree_sptree_spt (from_pair cv.Num from_bvl_bvl_exp) c.inlines)
                    (from_sptree_sptree_spt (from_pair cv.Num from_bvi_bvi_exp) c.bvi_inlines)))))))))

/- HOL4: ∀cv_v. cv_bvl_to_bvi_recordtype.config.seldef.inline_size_limit cv_v = cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv$Num 0) -/
def cv_bvl_to_bvi_recordtype.config.seldef.inline_size_limit (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv.Num 0)

/- HOL4: ∀cv_v. cv_bvl_to_bvi_recordtype.config.seldef.exp_cut cv_v = cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (cv$Num 0) -/
def cv_bvl_to_bvi_recordtype.config.seldef.exp_cut (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_bvl_to_bvi_recordtype.config.seldef.do_tmc cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) (cv$Num 0) -/
def cv_bvl_to_bvi_recordtype.config.seldef.do_tmc (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_bvl_to_bvi_recordtype.config.seldef.do_tailrec cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) (cv$Num 0) -/
def cv_bvl_to_bvi_recordtype.config.seldef.do_tailrec (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) (cv.Num 0)

/- HOL4: (∀cv_v.
     cv_bvl_to_bvi_global_count_sing cv_v =
     cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Pair (cv$Num 5) (cv$Num 2)))
                   (cv_add (cv$Num 1) (cv_bvl_to_bvi_global_count_list (cv_snd (cv_snd cv_v))))
                   (cv_bvl_to_bvi_global_count_list (cv_snd (cv_snd cv_v)))) (cv$Num 0))
             (cv_bvl_to_bvi_global_count_list (cv_snd (cv_snd (cv_snd cv_v)))))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv_bvl_to_bvi_global_count_sing (cv_snd cv_v))
             (cv_add (cv_bvl_to_bvi_global_count_sing (cv_fst (cv_snd cv_v)))
                (cv_bvl_to_bvi_global_count_sing (cv_snd (cv_snd cv_v))))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv_bvl_to_bvi_global_count_sing (cv_snd cv_v))
             (cv_add (cv_bvl_to_bvi_global_count_sing (cv_snd (cv_snd cv_v)))
                (cv_bvl_to_bvi_global_count_list (cv_fst (cv_snd cv_v)))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv_add
                (cv_add (cv_bvl_to_bvi_global_count_sing (cv_fst (cv_snd cv_v)))
                   (cv_bvl_to_bvi_global_count_sing (cv_fst (cv_snd (cv_snd cv_v)))))
                (cv_bvl_to_bvi_global_count_sing (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)))) ∧
  ∀cv_v.
    cv_bvl_to_bvi_global_count_list cv_v =
    cv_if (cv_ispair cv_v)
      (cv_add (cv_bvl_to_bvi_global_count_sing (cv_fst cv_v)) (cv_bvl_to_bvi_global_count_list (cv_snd cv_v)))
      (cv$Num 0) -/
mutual
def cv_bvl_to_bvi_global_count_sing (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
          (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv.Pair (cv.Num 5) (cv.Num 2)))
            (cv_add (cv.Num 1) (cv_bvl_to_bvi_global_count_list (cv_snd (cv_snd cv_v))))
            (cv_bvl_to_bvi_global_count_list (cv_snd (cv_snd cv_v))))
          (cv.Num 0))
        (cv_bvl_to_bvi_global_count_list (cv_snd (cv_snd (cv_snd cv_v)))))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv_bvl_to_bvi_global_count_sing (cv_snd cv_v))
        (cv_add (cv_bvl_to_bvi_global_count_sing (cv_fst (cv_snd cv_v)))
          (cv_bvl_to_bvi_global_count_sing (cv_snd (cv_snd cv_v))))))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv_bvl_to_bvi_global_count_sing (cv_snd cv_v))
        (cv_add (cv_bvl_to_bvi_global_count_sing (cv_snd (cv_snd cv_v)))
          (cv_bvl_to_bvi_global_count_list (cv_fst (cv_snd cv_v)))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv_add
          (cv_add (cv_bvl_to_bvi_global_count_sing (cv_fst (cv_snd cv_v)))
            (cv_bvl_to_bvi_global_count_sing (cv_fst (cv_snd (cv_snd cv_v)))))
          (cv_bvl_to_bvi_global_count_sing (cv_snd (cv_snd (cv_snd cv_v)))))
        (cv.Num 0)))
def cv_bvl_to_bvi_global_count_list (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_add (cv_bvl_to_bvi_global_count_sing (cv_fst cv_v)) (cv_bvl_to_bvi_global_count_list (cv_snd cv_v))) (cv.Num 0)
end

/- HOL4: ∀cv_n cv_e.
    cv_bvi_inline_bvi_mk_tick cv_n cv_e =
    cv_if (cv_lt (cv$Num 0) cv_n) (cv$Pair (cv$Num 4) (cv_bvi_inline_bvi_mk_tick (cv_sub cv_n (cv$Num 1)) cv_e)) cv_e -/
def cv_bvi_inline_bvi_mk_tick (cv_n : cv) (cv_e : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_n) (cv.Pair (cv.Num 4) (cv_bvi_inline_bvi_mk_tick (cv_sub cv_n (cv.Num 1)) cv_e)) cv_e

/- HOL4: (∀cv_v cv_cs.
     cv_bvi_inline_inline_exp cv_cs cv_v =
     cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                (cv$Pair (cv$Num 9) (cv_bvi_inline_inline_exps cv_cs (cv_snd cv_v)))
                (cv$Pair (cv$Num 8)
                   (cv$Pair (cv_fst (cv_snd cv_v))
                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv$Pair (cv_bvi_inline_inline_exps cv_cs (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                               (cv_bvi_inline_inline_exp cv_cs (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
             (cv$Pair (cv$Num 7)
                (cv$Pair (cv_fst (cv_snd cv_v)) (cv_bvi_inline_inline_exps cv_cs (cv_snd (cv_snd cv_v))))))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (cv$Pair (cv$Num 6) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
             (let
                cv0 = cv_bvi_inline_inline_exps cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
              in
                cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv$Pair (cv$Num 5)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                           (cv$Pair cv0
                              (cv$Pair (cv$Num 1)
                                 (cv_bvi_inline_inline_exp cv_cs (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                  (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                     (let
                        cv1 = cv_lookup (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))) cv_cs
                      in
                        cv_if (cv_ispair cv1)
                          (cv_if (cv_ispair (cv_snd cv1))
                             (cv_if (cv_eq (cv_LENGTH cv0) (cv_fst (cv_snd cv1)))
                                (cv$Pair (cv$Num 2)
                                   (cv$Pair cv0
                                      (cv_bvi_inline_bvi_mk_tick (cv_add (cv_fst (cv_snd cv_v)) (cv$Num 1))
                                         (cv_snd (cv_snd cv1)))))
                                (cv$Pair (cv$Num 5)
                                   (cv$Pair (cv_fst (cv_snd cv_v))
                                      (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))
                                         (cv$Pair cv0 (cv$Num 0)))))) (cv$Num 0))
                          (cv$Pair (cv$Num 5)
                             (cv$Pair (cv_fst (cv_snd cv_v))
                                (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))
                                   (cv$Pair cv0 (cv$Num 0))))))
                     (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv$Num 0) (cv$Pair cv0 (cv$Num 0)))))))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) (cv$Pair (cv$Num 4) (cv_bvi_inline_inline_exp cv_cs (cv_snd cv_v)))
                (cv$Pair (cv$Num 3) (cv_bvi_inline_inline_exp cv_cs (cv_snd cv_v))))
             (cv$Pair (cv$Num 2)
                (cv$Pair (cv_bvi_inline_inline_exps cv_cs (cv_fst (cv_snd cv_v)))
                   (cv_bvi_inline_inline_exp cv_cs (cv_snd (cv_snd cv_v))))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv$Pair (cv$Num 1)
                (cv$Pair (cv_bvi_inline_inline_exp cv_cs (cv_fst (cv_snd cv_v)))
                   (cv$Pair (cv_bvi_inline_inline_exp cv_cs (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv_bvi_inline_inline_exp cv_cs (cv_snd (cv_snd (cv_snd cv_v)))))))
             (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv_snd cv_v)) (cv$Num 0))))) ∧
  ∀cv_v cv_cs.
    cv_bvi_inline_inline_exps cv_cs cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair (cv_bvi_inline_inline_exp cv_cs (cv_fst cv_v)) (cv_bvi_inline_inline_exps cv_cs (cv_snd cv_v)))
      (cv$Num 0) -/
mutual
def cv_bvi_inline_inline_exp : cv → cv → cv
  | cv_cs, cv_v =>
    if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
            cv.Pair (cv.Num 9) (cv_bvi_inline_inline_exps cv_cs (cv_snd cv_v))
          else
            cv.Pair (cv.Num 8)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_bvi_inline_inline_exps cv_cs (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                      (cv_bvi_inline_inline_exp cv_cs (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
        else cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_bvi_inline_inline_exps cv_cs (cv_snd (cv_snd cv_v))))
      else
        if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
          cv.Pair (cv.Num 6) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))
        else
          let cv0 := cv_bvi_inline_inline_exps cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
          if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
            cv.Pair (cv.Num 5)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv.Pair cv0
                    (cv.Pair (cv.Num 1)
                      (cv_bvi_inline_inline_exp cv_cs (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
          else
            cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
              (let cv1 := cv_lookup (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))) cv_cs;
              cv_if (cv_ispair cv1)
                (cv_if (cv_ispair (cv_snd cv1))
                  (cv_if (cv_eq (cv_LENGTH cv0) (cv_fst (cv_snd cv1)))
                    (cv.Pair (cv.Num 2)
                      (cv.Pair cv0
                        (cv_bvi_inline_bvi_mk_tick (cv_add (cv_fst (cv_snd cv_v)) (cv.Num 1)) (cv_snd (cv_snd cv1)))))
                    (cv.Pair (cv.Num 5)
                      (cv.Pair (cv_fst (cv_snd cv_v))
                        (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))
                          (cv.Pair cv0 (cv.Num 0))))))
                  (cv.Num 0))
                (cv.Pair (cv.Num 5)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))) (cv.Pair cv0 (cv.Num 0))))))
              (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv.Num 0) (cv.Pair cv0 (cv.Num 0)))))
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
            cv.Pair (cv.Num 4) (cv_bvi_inline_inline_exp cv_cs (cv_snd cv_v))
          else cv.Pair (cv.Num 3) (cv_bvi_inline_inline_exp cv_cs (cv_snd cv_v))
        else
          cv.Pair (cv.Num 2)
            (cv.Pair (cv_bvi_inline_inline_exps cv_cs (cv_fst (cv_snd cv_v)))
              (cv_bvi_inline_inline_exp cv_cs (cv_snd (cv_snd cv_v))))
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          cv.Pair (cv.Num 1)
            (cv.Pair (cv_bvi_inline_inline_exp cv_cs (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv_bvi_inline_inline_exp cv_cs (cv_fst (cv_snd (cv_snd cv_v))))
                (cv_bvi_inline_inline_exp cv_cs (cv_snd (cv_snd (cv_snd cv_v))))))
        else cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 0) (cv_snd cv_v)) (cv.Num 0)
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_bvi_inline_inline_exps : cv → cv → cv
  | cv_cs, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      cv.Pair (cv_bvi_inline_inline_exp cv_cs (cv_fst cv_v)) (cv_bvi_inline_inline_exps cv_cs (cv_snd cv_v))
    else cv.Num 0
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_name cv_arity cv_v.
    cv_bvi_inline_canonical_wrapper cv_name cv_arity cv_v =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v)) (cv$Num 0)
               (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                  (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                     (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) (cv$Num 0)
                        (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                           (cv_if
                              (cv_lt (cv$Num 3)
                                 (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                              (cv_if
                                 (cv_lt (cv$Num 5)
                                    (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                                 (cv$Num 0)
                                 (cv_if
                                    (cv_lt (cv$Num 4)
                                       (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                                    (cv$Num 0)
                                    (cv_if
                                       (cv_ispair
                                          (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                                       (cv_if
                                          (cv_lt (cv$Num 4)
                                             (cv_fst
                                                (cv_snd
                                                   (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                                          (cv$Num 0)
                                          (cv_if
                                             (cv_lt (cv$Num 1)
                                                (cv_fst
                                                   (cv_snd
                                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                                             (cv$Num 0)
                                             (cv_if
                                                (cv_lt (cv$Num 0)
                                                   (cv_fst
                                                      (cv_snd
                                                         (cv_fst
                                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                                                (cv$Num 0)
                                                (cv_if
                                                   (cv_sub (cv$Num 1)
                                                      (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_name))
                                                   (cv_if
                                                      (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                                         (cv_genlist_0_Var cv_arity (cv$Num 0)))
                                                      (cv_eq
                                                         (cv_snd
                                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                         (cv_REVERSE
                                                            (cv_genlist_0_Var (cv_fst (cv_snd cv_v)) (cv$Num 0))))
                                                      (cv$Num 0)) (cv$Num 0))))) (cv$Num 0)))) (cv$Num 0)) (cv$Num 0)))
                     (cv$Num 0)) (cv$Num 0))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_bvi_inline_canonical_wrapper (cv_name : cv) (cv_arity : cv) (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 8) (cv_fst cv_v)) (cv.Num 0)
          (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
            (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
              (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) (cv.Num 0)
                (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                  (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                    (cv_if
                      (cv_lt (cv.Num 5) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                      (cv.Num 0)
                      (cv_if
                        (cv_lt (cv.Num 4) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                        (cv.Num 0)
                        (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                          (cv_if
                            (cv_lt (cv.Num 4)
                              (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                            (cv.Num 0)
                            (cv_if
                              (cv_lt (cv.Num 1)
                                (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                              (cv.Num 0)
                              (cv_if
                                (cv_lt (cv.Num 0)
                                  (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                                (cv.Num 0)
                                (cv_if (cv_sub (cv.Num 1) (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_name))
                                  (cv_if
                                    (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                      (cv_genlist_0_Var cv_arity (cv.Num 0)))
                                    (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                      (cv_REVERSE (cv_genlist_0_Var (cv_fst (cv_snd cv_v)) (cv.Num 0))))
                                    (cv.Num 0))
                                  (cv.Num 0)))))
                          (cv.Num 0))))
                    (cv.Num 0))
                  (cv.Num 0)))
              (cv.Num 0))
            (cv.Num 0)))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_name cv_arity cv_body.
    cv_bvi_inline_wrapper_ok cv_name cv_arity cv_body = cv_bvi_inline_canonical_wrapper cv_name cv_arity cv_body -/
def cv_bvi_inline_wrapper_ok (cv_name : cv) (cv_arity : cv) (cv_body : cv) : cv :=
  cv_bvi_inline_canonical_wrapper cv_name cv_arity cv_body

/- HOL4: ∀cv_v cv_cs.
    cv_bvi_inline_inline_all cv_cs cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_ispair (cv_snd (cv_fst cv_v)))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_v))))
               (let
                  cv0 = cv_bvi_inline_inline_exp cv_cs (cv_fst (cv_snd (cv_snd (cv_fst cv_v))));
                  cv1 =
                    cv_if (cv_bvi_inline_wrapper_ok (cv_fst (cv_fst cv_v)) (cv_fst (cv_snd (cv_fst cv_v))) cv0)
                      (cv_insert (cv_fst (cv_fst cv_v)) (cv$Pair (cv_fst (cv_snd (cv_fst cv_v))) cv0) cv_cs) cv_cs;
                  cv2 = cv_bvi_inline_inline_all cv1 (cv_snd cv_v)
                in
                  cv_if (cv_ispair cv2)
                    (cv$Pair (cv_fst cv2)
                       (cv$Pair
                          (cv$Pair (cv_fst (cv_fst cv_v))
                             (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                                (cv$Pair cv0 (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))) (cv_snd cv2))) (cv$Num 0))
               (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Pair cv_cs (cv$Num 0)) -/
def cv_bvi_inline_inline_all (cv_cs : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv_if (cv_ispair (cv_snd (cv_fst cv_v)))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_v))))
          (let cv0 := cv_bvi_inline_inline_exp cv_cs (cv_fst (cv_snd (cv_snd (cv_fst cv_v))));
          let cv1 :=
            cv_if (cv_bvi_inline_wrapper_ok (cv_fst (cv_fst cv_v)) (cv_fst (cv_snd (cv_fst cv_v))) cv0)
              (cv_insert (cv_fst (cv_fst cv_v)) (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) cv0) cv_cs) cv_cs;
          let cv2 := cv_bvi_inline_inline_all cv1 (cv_snd cv_v);
          cv_if (cv_ispair cv2)
            (cv.Pair (cv_fst cv2)
              (cv.Pair
                (cv.Pair (cv_fst (cv_fst cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv.Pair cv0 (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                (cv_snd cv2)))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Pair cv_cs (cv.Num 0))

/- HOL4: ∀cv_cs cv_prog.
    cv_bvi_inline_compile_inc cv_cs cv_prog =
    (let
       cv0 = cv_bvi_inline_inline_all cv_cs cv_prog
     in
       cv_if (cv_ispair cv0) (cv$Pair (cv_fst cv0) (cv_MAP_lam_pair_CASE_lam_lam_pair_5 (cv_snd cv0))) (cv$Num 0)) -/
def cv_bvi_inline_compile_inc (cv_cs : cv) (cv_prog : cv) : cv :=
  let cv0 := cv_bvi_inline_inline_all cv_cs cv_prog;
  cv_if (cv_ispair cv0) (cv.Pair (cv_fst cv0) (cv_MAP_lam_pair_CASE_lam_lam_pair_5 (cv_snd cv0))) (cv.Num 0)

/- HOL4: ∀cv_prog. cv_bvi_inline_compile_prog cv_prog = cv_bvi_inline_compile_inc (cv$Num 0) cv_prog -/
def cv_bvi_inline_compile_prog (cv_prog : cv) : cv := cv_bvi_inline_compile_inc (cv.Num 0) cv_prog

/- HOL4: ∀cv_a cv_v.
    cv_backend_common_add_annotation cv_a cv_v =
    cv_if (cv_ispair cv_v) (cv$Pair (cv_fst cv_v) (cv_APPEND (cv_snd cv_v) (cv$Pair cv_a (cv$Num 0)))) (cv$Num 0) -/
def cv_backend_common_add_annotation (cv_a : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv.Pair (cv_fst cv_v) (cv_APPEND (cv_snd cv_v) (cv.Pair cv_a (cv.Num 0)))) (cv.Num 0)

/- HOL4: (∀cv_v cv_loc.
     cv_bvi_tailrec_has_rec_sing cv_loc cv_v =
     cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v)) (cv$Num 0)
             (cv_if (cv_EXISTS_is_rec (cv_snd (cv_snd cv_v)) cv_loc) (cv$Num 1)
                (cv_bvi_tailrec_has_rec_list cv_loc (cv_snd (cv_snd cv_v))))) (cv$Num 0))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) (cv_bvi_tailrec_has_rec_sing cv_loc (cv_snd cv_v)) (cv$Num 0))
             (cv_bvi_tailrec_has_rec_sing cv_loc (cv_snd (cv_snd cv_v))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv_if (cv_bvi_tailrec_has_rec_sing cv_loc (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 1)
                (cv_bvi_tailrec_has_rec_sing cv_loc (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)))) ∧
  ∀cv_v cv_loc.
    cv_bvi_tailrec_has_rec_list cv_loc cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_bvi_tailrec_has_rec_sing cv_loc (cv_fst cv_v)) (cv$Num 1)
         (cv_bvi_tailrec_has_rec_list cv_loc (cv_snd cv_v))) (cv$Num 0) -/
mutual
def cv_bvi_tailrec_has_rec_sing (cv_loc : cv) (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v)) (cv.Num 0)
        (cv_if (cv_EXISTS_is_rec (cv_snd (cv_snd cv_v)) cv_loc) (cv.Num 1)
          (cv_bvi_tailrec_has_rec_list cv_loc (cv_snd (cv_snd cv_v)))))
      (cv.Num 0))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v)) (cv_bvi_tailrec_has_rec_sing cv_loc (cv_snd cv_v)) (cv.Num 0))
        (cv_bvi_tailrec_has_rec_sing cv_loc (cv_snd (cv_snd cv_v))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv_if (cv_bvi_tailrec_has_rec_sing cv_loc (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 1)
          (cv_bvi_tailrec_has_rec_sing cv_loc (cv_snd (cv_snd (cv_snd cv_v)))))
        (cv.Num 0)))
def cv_bvi_tailrec_has_rec_list (cv_loc : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_bvi_tailrec_has_rec_sing cv_loc (cv_fst cv_v)) (cv.Num 1)
      (cv_bvi_tailrec_has_rec_list cv_loc (cv_snd cv_v)))
    (cv.Num 0)
end

/- HOL4: ∀cv_v.
    cv_bvi_tailrec_op_type cv_v =
    cv_if (cv_lt (cv$Num 1) cv_v) (cv_if (cv_lt (cv$Num 2) cv_v) (cv$Num 2) (cv$Num 1)) (cv$Num 0) -/
def cv_bvi_tailrec_op_type (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) cv_v) (cv_if (cv_lt (cv.Num 2) cv_v) (cv.Num 2) (cv.Num 1)) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_bvi_tailrec_LAST1 cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v)) (cv_bvi_tailrec_LAST1 (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
         (cv$Pair (cv$Num 1) (cv_fst cv_v))) (cv$Num 0) -/
def cv_bvi_tailrec_LAST1 (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v)) (cv_bvi_tailrec_LAST1 (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
      (cv.Pair (cv.Num 1) (cv_fst cv_v)))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_bvi_tailrec_arg_ty cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v)) (cv$Num 2)
            (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv$Num 2)
               (cv_if (cv_ispair (cv_snd cv_v)) (cv$Num 2)
                  (cv_if (cv_lt (cv$Num 8) (cv_snd cv_v))
                     (cv_if (cv_lt (cv$Num 13) (cv_snd cv_v)) (cv$Num 2)
                        (cv_if (cv_lt (cv$Num 11) (cv_snd cv_v)) (cv$Num 2) (cv$Num 1))) (cv$Num 2)))))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Num 2)
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v))) (cv$Num 2)
                     (cv_if (cv_backend_common_small_enough_int (cv_snd (cv_snd cv_v))) (cv$Num 0) (cv$Num 2)))
                  (cv$Num 0))) (cv$Num 2))) (cv$Num 2) -/
def cv_bvi_tailrec_arg_ty (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v)) (cv.Num 2)
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv.Num 2)
          (cv_if (cv_ispair (cv_snd cv_v)) (cv.Num 2)
            (cv_if (cv_lt (cv.Num 8) (cv_snd cv_v))
              (cv_if (cv_lt (cv.Num 13) (cv_snd cv_v)) (cv.Num 2)
                (cv_if (cv_lt (cv.Num 11) (cv_snd cv_v)) (cv.Num 2) (cv.Num 1)))
              (cv.Num 2)))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Num 2)
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v))) (cv.Num 2)
              (cv_if (cv_backend_common_small_enough_int (cv_snd (cv_snd cv_v))) (cv.Num 0) (cv.Num 2)))
            (cv.Num 0)))
        (cv.Num 2)))
    (cv.Num 2)

/- HOL4: ∀cv_v.
    cv_bvi_tailrec_to_op cv_v =
    cv_if (cv_lt (cv$Num 1) cv_v)
      (cv_if (cv_lt (cv$Num 2) cv_v) (cv$Pair (cv$Num 2) (cv$Num 5)) (cv$Pair (cv$Num 4) (cv$Num 11)))
      (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Pair (cv$Num 2) (cv$Num 3)) (cv$Pair (cv$Num 2) (cv$Num 1))) -/
def cv_bvi_tailrec_to_op (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) cv_v)
    (cv_if (cv_lt (cv.Num 2) cv_v) (cv.Pair (cv.Num 2) (cv.Num 5)) (cv.Pair (cv.Num 4) (cv.Num 11)))
    (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Pair (cv.Num 2) (cv.Num 3)) (cv.Pair (cv.Num 2) (cv.Num 1)))

/- HOL4: ∀cv_op cv_e1 cv_e2.
    cv_bvi_tailrec_apply_op cv_op cv_e1 cv_e2 =
    cv$Pair (cv$Num 7) (cv$Pair (cv_bvi_tailrec_to_op cv_op) (cv$Pair cv_e1 (cv$Pair cv_e2 (cv$Num 0)))) -/
def cv_bvi_tailrec_apply_op (cv_op : cv) (cv_e1 : cv) (cv_e2 : cv) : cv :=
  cv.Pair (cv.Num 7) (cv.Pair (cv_bvi_tailrec_to_op cv_op) (cv.Pair cv_e1 (cv.Pair cv_e2 (cv.Num 0))))

/- HOL4: ∀cv_v0 cv_v.
    cv_bvi_tailrec_op_eq cv_v0 cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv0))
            (cv_if (cv_lt (cv$Num 2) (cv_fst cv0)) (cv$Num 0)
               (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv0)))
                  (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv0)))
                     (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv0))) (cv$Num 0)
                        (cv_eq (cv_fst (cv_snd (cv_snd cv0))) (cv$Pair (cv$Num 4) (cv$Num 11)))) (cv$Num 0)) (cv$Num 0)))
            (cv_if (cv_lt (cv$Num 0) (cv_fst cv0))
               (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv0)))
                  (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv0)))
                     (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv0))) (cv$Num 0)
                        (cv_eq (cv_fst (cv_snd (cv_snd cv0))) (cv$Pair (cv$Num 2) (cv$Num 3)))) (cv$Num 0)) (cv$Num 0))
               (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv0)))
                  (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv0)))
                     (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv0))) (cv$Num 0)
                        (cv_eq (cv_fst (cv_snd (cv_snd cv0))) (cv$Pair (cv$Num 2) (cv$Num 1)))) (cv$Num 0)) (cv$Num 0))))
         (cv$Num 0)) -/
def cv_bvi_tailrec_op_eq (cv_v0 : cv) (cv_v : cv) : cv :=
  let cv0 := cv.Pair cv_v0 cv_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv0))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv0)) (cv.Num 0)
        (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv0)))
          (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv0)))
            (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv0))) (cv.Num 0)
              (cv_eq (cv_fst (cv_snd (cv_snd cv0))) (cv.Pair (cv.Num 4) (cv.Num 11))))
            (cv.Num 0))
          (cv.Num 0)))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv0))
        (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv0)))
          (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv0)))
            (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv0))) (cv.Num 0)
              (cv_eq (cv_fst (cv_snd (cv_snd cv0))) (cv.Pair (cv.Num 2) (cv.Num 3))))
            (cv.Num 0))
          (cv.Num 0))
        (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv0)))
          (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv0)))
            (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv0))) (cv.Num 0)
              (cv_eq (cv_fst (cv_snd (cv_snd cv0))) (cv.Pair (cv.Num 2) (cv.Num 1))))
            (cv.Num 0))
          (cv.Num 0))))
    (cv.Num 0)

/- HOL4: ∀cv_opr cv_exp.
    cv_bvi_tailrec_opbinargs cv_opr cv_exp =
    cv_if (cv_sub (cv$Num 1) (cv_bvi_tailrec_op_eq cv_opr cv_exp)) (cv$Num 0) (cv_bvi_tailrec_get_bin_args cv_exp) -/
def cv_bvi_tailrec_opbinargs (cv_opr : cv) (cv_exp : cv) : cv :=
  cv_if (cv_sub (cv.Num 1) (cv_bvi_tailrec_op_eq cv_opr cv_exp)) (cv.Num 0) (cv_bvi_tailrec_get_bin_args cv_exp)

/- HOL4: ∀cv_op.
    cv_bvi_tailrec_is_arith cv_op =
    cv_if (cv_ispair cv_op)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_op)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_op))
            (cv_if (cv_lt (cv$Num 2) (cv_fst cv_op)) (cv$Num 0)
               (cv_if (cv_ispair (cv_snd cv_op)) (cv$Num 0)
                  (cv_if (cv_lt (cv$Num 4) (cv_snd cv_op)) (cv$Num 0)
                     (cv_if (cv_lt (cv$Num 2) (cv_snd cv_op))
                        (cv_if (cv_lt (cv$Num 3) (cv_snd cv_op)) (cv$Num 0) (cv$Num 1)) (cv$Num 1))))) (cv$Num 0)))
      (cv$Num 0) -/
def cv_bvi_tailrec_is_arith (cv_op : cv) : cv :=
  cv_if (cv_ispair cv_op)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_op)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_op))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_op)) (cv.Num 0)
          (cv_if (cv_ispair (cv_snd cv_op)) (cv.Num 0)
            (cv_if (cv_lt (cv.Num 4) (cv_snd cv_op)) (cv.Num 0)
              (cv_if (cv_lt (cv.Num 2) (cv_snd cv_op)) (cv_if (cv_lt (cv.Num 3) (cv_snd cv_op)) (cv.Num 0) (cv.Num 1))
                (cv.Num 1)))))
        (cv.Num 0)))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_bvi_tailrec_is_const cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Num 0)
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                     (cv_backend_common_small_enough_int (cv_snd (cv_snd cv_v)))) (cv$Num 0))) (cv$Num 0))) (cv$Num 0) -/
def cv_bvi_tailrec_is_const (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Num 0)
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v))) (cv.Num 0)
              (cv_backend_common_small_enough_int (cv_snd (cv_snd cv_v))))
            (cv.Num 0)))
        (cv.Num 0)))
    (cv.Num 0)

/- HOL4: ∀cv_op.
    cv_bvi_tailrec_is_rel cv_op =
    cv_if (cv_ispair cv_op)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_op)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_op))
            (cv_if (cv_lt (cv$Num 2) (cv_fst cv_op)) (cv$Num 0)
               (cv_if (cv_ispair (cv_snd cv_op)) (cv$Num 0)
                  (cv_if (cv_lt (cv$Num 4) (cv_snd cv_op))
                     (cv_if (cv_lt (cv$Num 6) (cv_snd cv_op)) (cv$Num 1)
                        (cv_if (cv_lt (cv$Num 5) (cv_snd cv_op)) (cv$Num 1) (cv$Num 0))) (cv$Num 0)))) (cv$Num 0)))
      (cv$Num 0) -/
def cv_bvi_tailrec_is_rel (cv_op : cv) : cv :=
  cv_if (cv_ispair cv_op)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_op)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_op))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_op)) (cv.Num 0)
          (cv_if (cv_ispair (cv_snd cv_op)) (cv.Num 0)
            (cv_if (cv_lt (cv.Num 4) (cv_snd cv_op))
              (cv_if (cv_lt (cv.Num 6) (cv_snd cv_op)) (cv.Num 1)
                (cv_if (cv_lt (cv.Num 5) (cv_snd cv_op)) (cv.Num 1) (cv.Num 0)))
              (cv.Num 0))))
        (cv.Num 0)))
    (cv.Num 0)

/- HOL4: ∀cv_ts cv_expr.
    cv_bvi_tailrec_term_ok_int cv_ts cv_expr =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_expr))
      (cv_if (cv_lt (cv$Num 6) (cv_fst cv_expr))
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_expr)) (cv$Num 0)
            (cv_if
               (cv_if (cv_eq (cv_snd (cv_snd cv_expr)) (cv$Num 0)) (cv_bvi_tailrec_is_const (cv_fst (cv_snd cv_expr)))
                  (cv$Num 0)) (cv$Num 1)
               (cv_if (cv_ispair (cv_snd (cv_snd cv_expr)))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_expr))))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_expr))))) (cv$Num 0)
                        (cv_if (cv_bvi_tailrec_is_arith (cv_fst (cv_snd cv_expr)))
                           (cv_if (cv_bvi_tailrec_term_ok_int cv_ts (cv_fst (cv_snd (cv_snd cv_expr))))
                              (cv_bvi_tailrec_term_ok_int cv_ts (cv_fst (cv_snd (cv_snd (cv_snd cv_expr))))) (cv$Num 0))
                           (cv$Num 0))) (cv$Num 0)) (cv$Num 0)))) (cv$Num 0))
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_expr)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_expr)) (cv$Num 0)
            (cv_if (cv_ispair cv_expr)
               (cv_if (cv_lt (cv_snd cv_expr) (cv_LENGTH cv_ts)) (cv_eq (cv_EL (cv_snd cv_expr) cv_ts) (cv$Num 0))
                  (cv$Num 0)) (cv$Num 0)))) -/
def cv_bvi_tailrec_term_ok_int (cv_ts : cv) (cv_expr : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_expr))
    (cv_if (cv_lt (cv.Num 6) (cv_fst cv_expr))
      (cv_if (cv_lt (cv.Num 7) (cv_fst cv_expr)) (cv.Num 0)
        (cv_if
          (cv_if (cv_eq (cv_snd (cv_snd cv_expr)) (cv.Num 0)) (cv_bvi_tailrec_is_const (cv_fst (cv_snd cv_expr)))
            (cv.Num 0))
          (cv.Num 1)
          (cv_if (cv_ispair (cv_snd (cv_snd cv_expr)))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_expr))))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_expr))))) (cv.Num 0)
                (cv_if (cv_bvi_tailrec_is_arith (cv_fst (cv_snd cv_expr)))
                  (cv_if (cv_bvi_tailrec_term_ok_int cv_ts (cv_fst (cv_snd (cv_snd cv_expr))))
                    (cv_bvi_tailrec_term_ok_int cv_ts (cv_fst (cv_snd (cv_snd (cv_snd cv_expr))))) (cv.Num 0))
                  (cv.Num 0)))
              (cv.Num 0))
            (cv.Num 0))))
      (cv.Num 0))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_expr)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_expr)) (cv.Num 0)
        (cv_if (cv_ispair cv_expr)
          (cv_if (cv_lt (cv_snd cv_expr) (cv_LENGTH cv_ts)) (cv_eq (cv_EL (cv_snd cv_expr) cv_ts) (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0))))

theorem cv_bvi_tailrec_get_bin_args_le (v : cv) : cvp (cv_snd (cv_bvi_tailrec_get_bin_args v)) = 1 → sizeOf (cv_fst (cv_snd (cv_bvi_tailrec_get_bin_args v))) < sizeOf v ∧ sizeOf (cv_snd (cv_snd (cv_bvi_tailrec_get_bin_args v))) < sizeOf v ∧ cvp (cv_snd (cv_snd v)) = 1 := by cv_le [cv_bvi_tailrec_get_bin_args]

/- HOL4: ∀cv_v cv_ts cv_list.
    cv_bvi_tailrec_term_ok_any cv_ts cv_list cv_v =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v)) (cv$Num 0)
            (let
               cv0 =
                 cv_bvi_tailrec_get_bin_args
                   (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
             in
               cv_if (cv_ispair cv0)
                 (cv_if (cv_ispair (cv_snd cv0))
                    (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Pair (cv$Num 4) (cv$Num 11)))
                       (cv_if (cv_bvi_tailrec_term_ok_any cv_ts (cv$Num 1) (cv_fst (cv_snd cv0)))
                          (cv_bvi_tailrec_term_ok_any cv_ts (cv$Num 1) (cv_snd (cv_snd cv0))) (cv$Num 0))
                       (cv_if
                          (cv_if (cv_sub (cv$Num 1) cv_list) (cv_bvi_tailrec_is_arith (cv_fst (cv_snd cv_v))) (cv$Num 0))
                          (cv_if (cv_bvi_tailrec_term_ok_int cv_ts (cv_fst (cv_snd cv0)))
                             (cv_bvi_tailrec_term_ok_int cv_ts (cv_snd (cv_snd cv0))) (cv$Num 0))
                          (cv_if
                             (cv_if (cv_sub (cv$Num 1) cv_list) (cv_bvi_tailrec_is_rel (cv_fst (cv_snd cv_v)))
                                (cv$Num 0))
                             (cv_if (cv_bvi_tailrec_term_ok_int cv_ts (cv_fst (cv_snd cv0)))
                                (cv_bvi_tailrec_term_ok_int cv_ts (cv_snd (cv_snd cv0))) (cv$Num 0))
                             (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                (cv_if (cv_bvi_tailrec_term_ok_any cv_ts (cv$Num 1) (cv_fst (cv_snd cv0)))
                                   (cv_bvi_tailrec_term_ok_any cv_ts (cv$Num 0) (cv_snd (cv_snd cv0))) (cv$Num 0))
                                (cv$Num 0))))) (cv$Num 0))
                 (cv_if (cv_eq (cv_snd (cv_snd cv_v)) (cv$Num 0))
                    (cv_if cv_list (cv_eq (cv_fst (cv_snd cv_v)) (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv$Num 0))))
                       (cv_bvi_tailrec_is_const (cv_fst (cv_snd cv_v)))) (cv$Num 0)))) (cv$Num 0))
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_ispair cv_v)
               (cv_if (cv_sub (cv$Num 1) cv_list) (cv_lt (cv_snd cv_v) (cv_LENGTH cv_ts))
                  (cv_if (cv_lt (cv_snd cv_v) (cv_LENGTH cv_ts)) (cv_eq (cv_EL (cv_snd cv_v) cv_ts) (cv$Num 1))
                     (cv$Num 0))) (cv$Num 0)))) -/
def cv_bvi_tailrec_term_ok_any : cv → cv → cv → cv
  | cv_ts, cv_list, cv_v =>
    if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then cv.Num 0
        else
          let cv0 :=
            cv_bvi_tailrec_get_bin_args (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))));
          if h : c2b (cv_ispair cv0) then
            if h : c2b (cv_ispair (cv_snd cv0)) then
              if h : c2b (cv_eq (cv_fst (cv_snd cv_v)) (cv.Pair (cv.Num 4) (cv.Num 11))) then
                if h : c2b (cv_bvi_tailrec_term_ok_any cv_ts (cv.Num 1) (cv_fst (cv_snd cv0))) then
                  cv_bvi_tailrec_term_ok_any cv_ts (cv.Num 1) (cv_snd (cv_snd cv0))
                else cv.Num 0
              else
                if h :
                    c2b
                      (cv_if (cv_sub (cv.Num 1) cv_list) (cv_bvi_tailrec_is_arith (cv_fst (cv_snd cv_v))) (cv.Num 0)) then
                  cv_if (cv_bvi_tailrec_term_ok_int cv_ts (cv_fst (cv_snd cv0)))
                    (cv_bvi_tailrec_term_ok_int cv_ts (cv_snd (cv_snd cv0))) (cv.Num 0)
                else
                  if h :
                      c2b
                        (cv_if (cv_sub (cv.Num 1) cv_list) (cv_bvi_tailrec_is_rel (cv_fst (cv_snd cv_v))) (cv.Num 0)) then
                    cv_if (cv_bvi_tailrec_term_ok_int cv_ts (cv_fst (cv_snd cv0)))
                      (cv_bvi_tailrec_term_ok_int cv_ts (cv_snd (cv_snd cv0))) (cv.Num 0)
                  else
                    if h : c2b (cv_eq (cv_fst (cv_snd cv_v)) (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv.Num 0)))) then
                      if h : c2b (cv_bvi_tailrec_term_ok_any cv_ts (cv.Num 1) (cv_fst (cv_snd cv0))) then
                        cv_bvi_tailrec_term_ok_any cv_ts (cv.Num 0) (cv_snd (cv_snd cv0))
                      else cv.Num 0
                    else cv.Num 0
            else cv.Num 0
          else
            cv_if (cv_eq (cv_snd (cv_snd cv_v)) (cv.Num 0))
              (cv_if cv_list (cv_eq (cv_fst (cv_snd cv_v)) (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv.Num 0))))
                (cv_bvi_tailrec_is_const (cv_fst (cv_snd cv_v))))
              (cv.Num 0)
      else cv.Num 0
    else
      cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv.Num 0)
        (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Num 0)
          (cv_if (cv_ispair cv_v)
            (cv_if (cv_sub (cv.Num 1) cv_list) (cv_lt (cv_snd cv_v) (cv_LENGTH cv_ts))
              (cv_if (cv_lt (cv_snd cv_v) (cv_LENGTH cv_ts)) (cv_eq (cv_EL (cv_snd cv_v) cv_ts) (cv.Num 1)) (cv.Num 0)))
            (cv.Num 0)))
  termination_by _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_ts cv_ty cv_expr.
    cv_bvi_tailrec_term_ok cv_ts cv_ty cv_expr =
    cv_if (cv_lt (cv$Num 0) cv_ty)
      (cv_if (cv_lt (cv$Num 1) cv_ty) (cv_bvi_tailrec_term_ok_any cv_ts (cv$Num 0) cv_expr)
         (cv_bvi_tailrec_term_ok_any cv_ts (cv$Num 1) cv_expr)) (cv_bvi_tailrec_term_ok_int cv_ts cv_expr) -/
def cv_bvi_tailrec_term_ok (cv_ts : cv) (cv_ty : cv) (cv_expr : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_ty)
    (cv_if (cv_lt (cv.Num 1) cv_ty) (cv_bvi_tailrec_term_ok_any cv_ts (cv.Num 0) cv_expr)
      (cv_bvi_tailrec_term_ok_any cv_ts (cv.Num 1) cv_expr))
    (cv_bvi_tailrec_term_ok_int cv_ts cv_expr)

/- HOL4: ∀cv_loc cv_v cv_exp.
    cv_bvi_tailrec_try_swap cv_loc cv_v cv_exp =
    cv_if (cv_lt (cv$Num 1) cv_v)
      (cv_if (cv_lt (cv$Num 2) cv_v)
         (let
            cv0 = cv_bvi_tailrec_opbinargs (cv$Num 3) cv_exp
          in
            cv_if (cv_ispair cv0)
              (cv_if (cv_ispair (cv_snd cv0))
                 (cv_if (cv_bvi_tailrec_is_rec cv_loc (cv_fst (cv_snd cv0)))
                    (cv_bvi_tailrec_apply_op (cv$Num 3) (cv_snd (cv_snd cv0)) (cv_fst (cv_snd cv0))) cv_exp) (cv$Num 0))
              cv_exp) cv_exp)
      (cv_if (cv_lt (cv$Num 0) cv_v)
         (let
            cv0 = cv_bvi_tailrec_opbinargs (cv$Num 1) cv_exp
          in
            cv_if (cv_ispair cv0)
              (cv_if (cv_ispair (cv_snd cv0))
                 (cv_if (cv_bvi_tailrec_is_rec cv_loc (cv_fst (cv_snd cv0)))
                    (cv_bvi_tailrec_apply_op (cv$Num 1) (cv_snd (cv_snd cv0)) (cv_fst (cv_snd cv0))) cv_exp) (cv$Num 0))
              cv_exp)
         (let
            cv0 = cv_bvi_tailrec_opbinargs (cv$Num 0) cv_exp
          in
            cv_if (cv_ispair cv0)
              (cv_if (cv_ispair (cv_snd cv0))
                 (cv_if (cv_bvi_tailrec_is_rec cv_loc (cv_fst (cv_snd cv0)))
                    (cv_bvi_tailrec_apply_op (cv$Num 0) (cv_snd (cv_snd cv0)) (cv_fst (cv_snd cv0))) cv_exp) (cv$Num 0))
              cv_exp)) -/
def cv_bvi_tailrec_try_swap (cv_loc : cv) (cv_v : cv) (cv_exp : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) cv_v)
    (cv_if (cv_lt (cv.Num 2) cv_v)
      (let cv0 := cv_bvi_tailrec_opbinargs (cv.Num 3) cv_exp;
      cv_if (cv_ispair cv0)
        (cv_if (cv_ispair (cv_snd cv0))
          (cv_if (cv_bvi_tailrec_is_rec cv_loc (cv_fst (cv_snd cv0)))
            (cv_bvi_tailrec_apply_op (cv.Num 3) (cv_snd (cv_snd cv0)) (cv_fst (cv_snd cv0))) cv_exp)
          (cv.Num 0))
        cv_exp)
      cv_exp)
    (cv_if (cv_lt (cv.Num 0) cv_v)
      (let cv0 := cv_bvi_tailrec_opbinargs (cv.Num 1) cv_exp;
      cv_if (cv_ispair cv0)
        (cv_if (cv_ispair (cv_snd cv0))
          (cv_if (cv_bvi_tailrec_is_rec cv_loc (cv_fst (cv_snd cv0)))
            (cv_bvi_tailrec_apply_op (cv.Num 1) (cv_snd (cv_snd cv0)) (cv_fst (cv_snd cv0))) cv_exp)
          (cv.Num 0))
        cv_exp)
      (let cv0 := cv_bvi_tailrec_opbinargs (cv.Num 0) cv_exp;
      cv_if (cv_ispair cv0)
        (cv_if (cv_ispair (cv_snd cv0))
          (cv_if (cv_bvi_tailrec_is_rec cv_loc (cv_fst (cv_snd cv0)))
            (cv_bvi_tailrec_apply_op (cv.Num 0) (cv_snd (cv_snd cv0)) (cv_fst (cv_snd cv0))) cv_exp)
          (cv.Num 0))
        cv_exp))

/- HOL4: ∀cv_ts cv_opr cv_loc cv_exp.
    cv_bvi_tailrec_check_op cv_ts cv_opr cv_loc cv_exp =
    (let
       cv0 = cv_bvi_tailrec_opbinargs cv_opr (cv_bvi_tailrec_try_swap cv_loc cv_opr cv_exp)
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_snd cv0))
            (cv_if
               (cv_if (cv_bvi_tailrec_is_rec cv_loc (cv_snd (cv_snd cv0)))
                  (cv_bvi_tailrec_term_ok cv_ts (cv_bvi_tailrec_op_type cv_opr) (cv_fst (cv_snd cv0))) (cv$Num 0))
               (cv$Pair (cv$Num 1) (cv_bvi_tailrec_apply_op cv_opr (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
               (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) -/
def cv_bvi_tailrec_check_op (cv_ts : cv) (cv_opr : cv) (cv_loc : cv) (cv_exp : cv) : cv :=
  let cv0 := cv_bvi_tailrec_opbinargs cv_opr (cv_bvi_tailrec_try_swap cv_loc cv_opr cv_exp);
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_snd cv0))
      (cv_if
        (cv_if (cv_bvi_tailrec_is_rec cv_loc (cv_snd (cv_snd cv0)))
          (cv_bvi_tailrec_term_ok cv_ts (cv_bvi_tailrec_op_type cv_opr) (cv_fst (cv_snd cv0))) (cv.Num 0))
        (cv.Pair (cv.Num 1) (cv_bvi_tailrec_apply_op cv_opr (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))) (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_op.
    cv_bvi_tailrec_from_op cv_op =
    cv_if (cv_eq cv_op (cv$Pair (cv$Num 2) (cv$Num 1))) (cv$Num 0)
      (cv_if (cv_eq cv_op (cv$Pair (cv$Num 2) (cv$Num 3))) (cv$Num 1)
         (cv_if (cv_eq cv_op (cv$Pair (cv$Num 4) (cv$Num 11))) (cv$Num 2) (cv$Num 3))) -/
def cv_bvi_tailrec_from_op (cv_op : cv) : cv :=
  cv_if (cv_eq cv_op (cv.Pair (cv.Num 2) (cv.Num 1))) (cv.Num 0)
    (cv_if (cv_eq cv_op (cv.Pair (cv.Num 2) (cv.Num 3))) (cv.Num 1)
      (cv_if (cv_eq cv_op (cv.Pair (cv.Num 4) (cv.Num 11))) (cv.Num 2) (cv.Num 3)))

/- HOL4: ∀cv_v.
    cv_bvi_tailrec_index_of cv_v =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv$Num 0)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 1) (cv_snd cv_v)) (cv$Num 0)))) -/
def cv_bvi_tailrec_index_of (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv.Num 0)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Num 0)
        (cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 1) (cv_snd cv_v)) (cv.Num 0))))

/- HOL4: ∀cv_vty cv_v cv_ts.
    cv_bvi_tailrec_try_update cv_vty cv_v cv_ts =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv_snd cv_v) (cv_LENGTH cv_ts))
         (cv_if (cv_eq (cv_EL (cv_snd cv_v) cv_ts) (cv$Num 2))
            (cv_APPEND (cv_APPEND (cv_TAKE (cv_snd cv_v) cv_ts) (cv$Pair cv_vty (cv$Num 0)))
               (cv_DROP (cv_add (cv_snd cv_v) (cv$Num 1)) cv_ts)) cv_ts) cv_ts) cv_ts -/
def cv_bvi_tailrec_try_update (cv_vty : cv) (cv_v : cv) (cv_ts : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv_snd cv_v) (cv_LENGTH cv_ts))
      (cv_if (cv_eq (cv_EL (cv_snd cv_v) cv_ts) (cv.Num 2))
        (cv_APPEND (cv_APPEND (cv_TAKE (cv_snd cv_v) cv_ts) (cv.Pair cv_vty (cv.Num 0)))
          (cv_DROP (cv_add (cv_snd cv_v) (cv.Num 1)) cv_ts))
        cv_ts)
      cv_ts)
    cv_ts

/- HOL4: ∀cv_ty cv_ts cv_x1 cv_x2.
    cv_bvi_tailrec_update_context cv_ty cv_ts cv_x1 cv_x2 =
    cv_bvi_tailrec_try_update cv_ty (cv_bvi_tailrec_index_of cv_x2)
      (cv_bvi_tailrec_try_update cv_ty (cv_bvi_tailrec_index_of cv_x1) cv_ts) -/
def cv_bvi_tailrec_update_context (cv_ty : cv) (cv_ts : cv) (cv_x1 : cv) (cv_x2 : cv) : cv :=
  cv_bvi_tailrec_try_update cv_ty (cv_bvi_tailrec_index_of cv_x2)
    (cv_bvi_tailrec_try_update cv_ty (cv_bvi_tailrec_index_of cv_x1) cv_ts)

/- HOL4: (∀cv_v cv_ts cv_loc.
     cv_bvi_tailrec_scan_expr_sing cv_ts cv_loc cv_v =
     cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v)) (cv$Pair cv_ts (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))))
             (let
                cv0 = cv_bvi_tailrec_from_op (cv_fst (cv_snd cv_v));
                cv1 = cv_bvi_tailrec_op_type cv0
              in
                cv_if (cv_lt (cv$Num 1) cv0)
                  (cv_if (cv_lt (cv$Num 2) cv0)
                     (cv_if (cv_eq (cv_bvi_tailrec_arg_ty (cv_fst (cv_snd cv_v))) (cv$Num 0))
                        (let
                           cv2 =
                             cv_bvi_tailrec_get_bin_args
                               (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                         in
                           cv_if (cv_ispair cv2)
                             (cv_if (cv_ispair (cv_snd cv2))
                                (cv_if (cv_sub (cv$Num 1) (cv_bvi_tailrec_is_const (cv_fst (cv_snd cv_v))))
                                   (cv$Pair
                                      (cv_bvi_tailrec_update_context (cv$Num 0) cv_ts (cv_fst (cv_snd cv2))
                                         (cv_snd (cv_snd cv2))) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                   (cv$Pair cv_ts (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))))) (cv$Num 0))
                             (cv_if (cv_bvi_tailrec_is_const (cv_fst (cv_snd cv_v)))
                                (cv$Pair cv_ts (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                (cv$Pair cv_ts (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))))))
                        (cv_if
                           (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv$Num 0))))
                              (cv_eq (cv_snd (cv_snd cv_v)) (cv$Num 0)) (cv$Num 0))
                           (cv$Pair cv_ts (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 0))))
                           (cv$Pair cv_ts (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))))))
                     (cv_if
                        (cv_ispair
                           (cv_bvi_tailrec_check_op cv_ts cv0 cv_loc
                              (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
                        (cv$Pair cv_ts (cv$Pair cv1 (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) cv0))))
                        (cv_if
                           (cv_bvi_tailrec_term_ok cv_ts cv1
                              (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                           (let
                              cv2 =
                                cv_bvi_tailrec_get_bin_args
                                  (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                            in
                              cv_if (cv_ispair cv2)
                                (cv_if (cv_ispair (cv_snd cv2))
                                   (cv$Pair
                                      (cv_bvi_tailrec_update_context cv1 cv_ts (cv_fst (cv_snd cv2))
                                         (cv_snd (cv_snd cv2))) (cv$Pair cv1 (cv$Pair (cv$Num 0) (cv$Num 0))))
                                   (cv$Num 0)) (cv$Pair cv_ts (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0)))))
                           (cv$Pair cv_ts (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0)))))))
                  (cv_if
                     (cv_ispair
                        (cv_bvi_tailrec_check_op cv_ts cv0 cv_loc
                           (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
                     (cv$Pair cv_ts (cv$Pair cv1 (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) cv0))))
                     (cv_if
                        (cv_bvi_tailrec_term_ok cv_ts cv1
                           (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                        (let
                           cv2 =
                             cv_bvi_tailrec_get_bin_args
                               (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                         in
                           cv_if (cv_ispair cv2)
                             (cv_if (cv_ispair (cv_snd cv2))
                                (cv$Pair
                                   (cv_bvi_tailrec_update_context cv1 cv_ts (cv_fst (cv_snd cv2)) (cv_snd (cv_snd cv2)))
                                   (cv$Pair cv1 (cv$Pair (cv$Num 0) (cv$Num 0)))) (cv$Num 0))
                             (cv$Pair cv_ts (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0)))))
                        (cv$Pair cv_ts (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))))))))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (let
                cv0 =
                  cv_if (cv_lt (cv_snd (cv_snd cv_v)) (cv_LENGTH cv_ts)) (cv_EL (cv_snd (cv_snd cv_v)) cv_ts) (cv$Num 2)
              in
                cv$Pair cv_ts (cv$Pair cv0 (cv$Pair (cv$Num 0) (cv$Num 0))))
             (cv$Pair cv_ts (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) (cv_bvi_tailrec_scan_expr_sing cv_ts cv_loc (cv_snd cv_v))
                (cv$Pair cv_ts (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0)))))
             (let
                cv0 = cv_bvi_tailrec_scan_expr_list cv_ts cv_loc (cv_fst (cv_snd cv_v));
                cv1 = cv_MAP_o_FST_SND cv0;
                cv2 = (let cv2 = cv_bvi_tailrec_LAST1 cv0 in cv_if (cv_ispair cv2) (cv_fst (cv_snd cv2)) cv_ts);
                cv3 = cv_bvi_tailrec_scan_expr_sing (cv_APPEND cv1 cv2) cv_loc (cv_snd (cv_snd cv_v))
              in
                cv_if (cv_ispair cv3)
                  (cv_if (cv_ispair (cv_snd cv3))
                     (cv_if (cv_ispair (cv_snd (cv_snd cv3)))
                        (cv$Pair (cv_DROP (cv_LENGTH cv0) (cv_fst cv3))
                           (cv$Pair (cv_fst (cv_snd cv3)) (cv$Pair (cv$Num 0) (cv_snd (cv_snd (cv_snd cv3))))))
                        (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (let
                cv0 = cv_bvi_tailrec_scan_expr_sing cv_ts cv_loc (cv_fst (cv_snd cv_v))
              in
                cv_if (cv_ispair cv0)
                  (cv_if (cv_ispair (cv_snd cv0))
                     (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                        (let
                           cv1 = cv_bvi_tailrec_scan_expr_sing (cv_fst cv0) cv_loc (cv_fst (cv_snd (cv_snd cv_v)))
                         in
                           cv_if (cv_ispair cv1)
                             (cv_if (cv_ispair (cv_snd cv1))
                                (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
                                   (let
                                      cv2 =
                                        cv_bvi_tailrec_scan_expr_sing (cv_fst cv0) cv_loc
                                          (cv_snd (cv_snd (cv_snd cv_v)))
                                    in
                                      cv_if (cv_ispair cv2)
                                        (cv_if (cv_ispair (cv_snd cv2))
                                           (cv_if (cv_ispair (cv_snd (cv_snd cv2)))
                                              (let
                                                 cv3 =
                                                   cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv1))))
                                                     (cv_snd (cv_snd (cv_snd cv1))) (cv_snd (cv_snd (cv_snd cv2)));
                                                 cv4 =
                                                   cv_if (cv_ispair cv3)
                                                     (cv_bvi_tailrec_decide_ty (cv_fst (cv_snd cv1))
                                                        (cv_bvi_tailrec_decide_ty (cv_fst (cv_snd cv2))
                                                           (cv_bvi_tailrec_op_type (cv_snd cv3))))
                                                     (cv_bvi_tailrec_decide_ty (cv_fst (cv_snd cv1))
                                                        (cv_fst (cv_snd cv2)))
                                               in
                                                 cv$Pair (cv_MAP2_decide_ty (cv_fst cv2) (cv_fst cv1))
                                                   (cv$Pair cv4 (cv$Pair (cv_ispair (cv_snd (cv_snd (cv_snd cv2)))) cv3)))
                                              (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                        (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
             (cv_if (cv_ispair cv_v)
                (let
                   cv0 = cv_if (cv_lt (cv_snd cv_v) (cv_LENGTH cv_ts)) (cv_EL (cv_snd cv_v) cv_ts) (cv$Num 2)
                 in
                   cv$Pair cv_ts (cv$Pair cv0 (cv$Pair (cv$Num 0) (cv$Num 0)))) (cv$Num 0))))) ∧
  ∀cv_v cv_ts cv_loc.
    cv_bvi_tailrec_scan_expr_list cv_ts cv_loc cv_v =
    cv_if (cv_ispair cv_v)
      (let
         cv0 = cv_bvi_tailrec_scan_expr_sing cv_ts cv_loc (cv_fst cv_v)
       in
         cv_if (cv_ispair cv0)
           (cv_if (cv_ispair (cv_snd cv0))
              (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                 (cv$Pair
                    (cv$Pair (cv_fst cv0)
                       (cv$Pair (cv_fst (cv_snd cv0))
                          (cv$Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0))))))
                    (cv_bvi_tailrec_scan_expr_list (cv_fst cv0) cv_loc (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0))
           (cv$Num 0)) (cv$Num 0) -/
mutual
def cv_bvi_tailrec_scan_expr_sing : cv → cv → cv → cv
  | cv_ts, cv_loc, cv_v =>
    if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
      cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v)) (cv.Pair cv_ts (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))))
          (let cv0 := cv_bvi_tailrec_from_op (cv_fst (cv_snd cv_v));
          let cv1 := cv_bvi_tailrec_op_type cv0;
          cv_if (cv_lt (cv.Num 1) cv0)
            (cv_if (cv_lt (cv.Num 2) cv0)
              (cv_if (cv_eq (cv_bvi_tailrec_arg_ty (cv_fst (cv_snd cv_v))) (cv.Num 0))
                (let cv2 :=
                  cv_bvi_tailrec_get_bin_args
                    (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))));
                cv_if (cv_ispair cv2)
                  (cv_if (cv_ispair (cv_snd cv2))
                    (cv_if (cv_sub (cv.Num 1) (cv_bvi_tailrec_is_const (cv_fst (cv_snd cv_v))))
                      (cv.Pair
                        (cv_bvi_tailrec_update_context (cv.Num 0) cv_ts (cv_fst (cv_snd cv2)) (cv_snd (cv_snd cv2)))
                        (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))))
                      (cv.Pair cv_ts (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0)))))
                    (cv.Num 0))
                  (cv_if (cv_bvi_tailrec_is_const (cv_fst (cv_snd cv_v)))
                    (cv.Pair cv_ts (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0))))
                    (cv.Pair cv_ts (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))))))
                (cv_if
                  (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv.Num 0))))
                    (cv_eq (cv_snd (cv_snd cv_v)) (cv.Num 0)) (cv.Num 0))
                  (cv.Pair cv_ts (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 0))))
                  (cv.Pair cv_ts (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))))))
              (cv_if
                (cv_ispair
                  (cv_bvi_tailrec_check_op cv_ts cv0 cv_loc
                    (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
                (cv.Pair cv_ts (cv.Pair cv1 (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) cv0))))
                (cv_if
                  (cv_bvi_tailrec_term_ok cv_ts cv1
                    (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                  (let cv2 :=
                    cv_bvi_tailrec_get_bin_args
                      (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))));
                  cv_if (cv_ispair cv2)
                    (cv_if (cv_ispair (cv_snd cv2))
                      (cv.Pair (cv_bvi_tailrec_update_context cv1 cv_ts (cv_fst (cv_snd cv2)) (cv_snd (cv_snd cv2)))
                        (cv.Pair cv1 (cv.Pair (cv.Num 0) (cv.Num 0))))
                      (cv.Num 0))
                    (cv.Pair cv_ts (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0)))))
                  (cv.Pair cv_ts (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0)))))))
            (cv_if
              (cv_ispair
                (cv_bvi_tailrec_check_op cv_ts cv0 cv_loc
                  (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
              (cv.Pair cv_ts (cv.Pair cv1 (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) cv0))))
              (cv_if
                (cv_bvi_tailrec_term_ok cv_ts cv1
                  (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                (let cv2 :=
                  cv_bvi_tailrec_get_bin_args
                    (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))));
                cv_if (cv_ispair cv2)
                  (cv_if (cv_ispair (cv_snd cv2))
                    (cv.Pair (cv_bvi_tailrec_update_context cv1 cv_ts (cv_fst (cv_snd cv2)) (cv_snd (cv_snd cv2)))
                      (cv.Pair cv1 (cv.Pair (cv.Num 0) (cv.Num 0))))
                    (cv.Num 0))
                  (cv.Pair cv_ts (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0)))))
                (cv.Pair cv_ts (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))))))))
        (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
          (let cv0 :=
            cv_if (cv_lt (cv_snd (cv_snd cv_v)) (cv_LENGTH cv_ts)) (cv_EL (cv_snd (cv_snd cv_v)) cv_ts) (cv.Num 2);
          cv.Pair cv_ts (cv.Pair cv0 (cv.Pair (cv.Num 0) (cv.Num 0))))
          (cv.Pair cv_ts (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0)))))
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then cv_bvi_tailrec_scan_expr_sing cv_ts cv_loc (cv_snd cv_v)
          else cv.Pair cv_ts (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0)))
        else
          let cv0 := cv_bvi_tailrec_scan_expr_list cv_ts cv_loc (cv_fst (cv_snd cv_v));
          let cv1 := cv_MAP_o_FST_SND cv0;
          let cv2 :=
            let cv2 := cv_bvi_tailrec_LAST1 cv0;
            cv_if (cv_ispair cv2) (cv_fst (cv_snd cv2)) cv_ts;
          let cv3 := cv_bvi_tailrec_scan_expr_sing (cv_APPEND cv1 cv2) cv_loc (cv_snd (cv_snd cv_v));
          cv_if (cv_ispair cv3)
            (cv_if (cv_ispair (cv_snd cv3))
              (cv_if (cv_ispair (cv_snd (cv_snd cv3)))
                (cv.Pair (cv_DROP (cv_LENGTH cv0) (cv_fst cv3))
                  (cv.Pair (cv_fst (cv_snd cv3)) (cv.Pair (cv.Num 0) (cv_snd (cv_snd (cv_snd cv3))))))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0)
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          let cv0 := cv_bvi_tailrec_scan_expr_sing cv_ts cv_loc (cv_fst (cv_snd cv_v));
          if h : c2b (cv_ispair cv0) then
            if h : c2b (cv_ispair (cv_snd cv0)) then
              if h : c2b (cv_ispair (cv_snd (cv_snd cv0))) then
                let cv1 := cv_bvi_tailrec_scan_expr_sing (cv_fst cv0) cv_loc (cv_fst (cv_snd (cv_snd cv_v)));
                if h : c2b (cv_ispair cv1) then
                  if h : c2b (cv_ispair (cv_snd cv1)) then
                    if h : c2b (cv_ispair (cv_snd (cv_snd cv1))) then
                      let cv2 := cv_bvi_tailrec_scan_expr_sing (cv_fst cv0) cv_loc (cv_snd (cv_snd (cv_snd cv_v)));
                      cv_if (cv_ispair cv2)
                        (cv_if (cv_ispair (cv_snd cv2))
                          (cv_if (cv_ispair (cv_snd (cv_snd cv2)))
                            (let cv3 :=
                              cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv1)))) (cv_snd (cv_snd (cv_snd cv1)))
                                (cv_snd (cv_snd (cv_snd cv2)));
                            let cv4 :=
                              cv_if (cv_ispair cv3)
                                (cv_bvi_tailrec_decide_ty (cv_fst (cv_snd cv1))
                                  (cv_bvi_tailrec_decide_ty (cv_fst (cv_snd cv2)) (cv_bvi_tailrec_op_type (cv_snd cv3))))
                                (cv_bvi_tailrec_decide_ty (cv_fst (cv_snd cv1)) (cv_fst (cv_snd cv2)));
                            cv.Pair (cv_MAP2_decide_ty (cv_fst cv2) (cv_fst cv1))
                              (cv.Pair cv4 (cv.Pair (cv_ispair (cv_snd (cv_snd (cv_snd cv2)))) cv3)))
                            (cv.Num 0))
                          (cv.Num 0))
                        (cv.Num 0)
                    else cv.Num 0
                  else cv.Num 0
                else cv.Num 0
              else cv.Num 0
            else cv.Num 0
          else cv.Num 0
        else
          cv_if (cv_ispair cv_v)
            (let cv0 := cv_if (cv_lt (cv_snd cv_v) (cv_LENGTH cv_ts)) (cv_EL (cv_snd cv_v) cv_ts) (cv.Num 2);
            cv.Pair cv_ts (cv.Pair cv0 (cv.Pair (cv.Num 0) (cv.Num 0))))
            (cv.Num 0)
  termination_by _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_bvi_tailrec_scan_expr_list : cv → cv → cv → cv
  | cv_ts, cv_loc, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      let cv0 := cv_bvi_tailrec_scan_expr_sing cv_ts cv_loc (cv_fst cv_v);
      if h : c2b (cv_ispair cv0) then
        if h : c2b (cv_ispair (cv_snd cv0)) then
          if h : c2b (cv_ispair (cv_snd (cv_snd cv0))) then
            cv.Pair
              (cv.Pair (cv_fst cv0)
                (cv.Pair (cv_fst (cv_snd cv0)) (cv.Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0))))))
              (cv_bvi_tailrec_scan_expr_list (cv_fst cv0) cv_loc (cv_snd cv_v))
          else cv.Num 0
        else cv.Num 0
      else cv.Num 0
    else cv.Num 0
  termination_by _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_loc cv_arity cv_exp.
    cv_bvi_tailrec_check_exp cv_loc cv_arity cv_exp =
    cv_if (cv_sub (cv$Num 1) (cv_bvi_tailrec_has_rec_sing cv_loc cv_exp)) (cv$Num 0)
      (let
         cv0 = cv_REPLICATE cv_arity (cv$Num 2);
         cv1 = cv_bvi_tailrec_scan_expr_sing cv0 cv_loc cv_exp
       in
         cv_if (cv_ispair cv1)
           (cv_if (cv_ispair (cv_snd cv1))
              (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
                 (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv1))))
                    (cv_if
                       (cv_sub (cv$Num 1)
                          (cv_eq (cv_fst (cv_snd cv1)) (cv_bvi_tailrec_op_type (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))
                       (cv$Num 0) (cv_snd (cv_snd (cv_snd cv1)))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) -/
def cv_bvi_tailrec_check_exp (cv_loc : cv) (cv_arity : cv) (cv_exp : cv) : cv :=
  cv_if (cv_sub (cv.Num 1) (cv_bvi_tailrec_has_rec_sing cv_loc cv_exp)) (cv.Num 0)
    (let cv0 := cv_REPLICATE cv_arity (cv.Num 2);
    let cv1 := cv_bvi_tailrec_scan_expr_sing cv0 cv_loc cv_exp;
    cv_if (cv_ispair cv1)
      (cv_if (cv_ispair (cv_snd cv1))
        (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv1))))
            (cv_if
              (cv_sub (cv.Num 1)
                (cv_eq (cv_fst (cv_snd cv1)) (cv_bvi_tailrec_op_type (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))
              (cv.Num 0) (cv_snd (cv_snd (cv_snd cv1))))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))

/- HOL4: ∀cv. cv_bvi_tailrec_dummy cv = cv$Pair (cv$Num 0) (cv$Num 1234567890) -/
def cv_bvi_tailrec_dummy (cv : HOL.cv) : HOL.cv := HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1234567890)

/- HOL4: ∀cv_v.
    cv_bvi_tailrec_id_from_op cv_v =
    cv_if (cv_lt (cv$Num 1) cv_v)
      (cv_if (cv_lt (cv$Num 2) cv_v) (cv_bvi_tailrec_dummy (cv$Num 0))
         (cv$Pair (cv$Num 7) (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0))))
      (cv_if (cv_lt (cv$Num 0) cv_v)
         (cv$Pair (cv$Num 7) (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 1))) (cv$Num 0)))
         (cv$Pair (cv$Num 7) (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))) -/
def cv_bvi_tailrec_id_from_op (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) cv_v)
    (cv_if (cv_lt (cv.Num 2) cv_v) (cv_bvi_tailrec_dummy (cv.Num 0))
      (cv.Pair (cv.Num 7) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0))))
    (cv_if (cv_lt (cv.Num 0) cv_v)
      (cv.Pair (cv.Num 7) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 1))) (cv.Num 0)))
      (cv.Pair (cv.Num 7) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0))))

/- HOL4: ∀cv_arity cv_id cv_exp.
    cv_bvi_tailrec_let_wrap cv_arity cv_id cv_exp =
    cv$Pair (cv$Num 2)
      (cv$Pair (cv_APPEND (cv_genlist_0_lam_Var cv_arity (cv$Num 0)) (cv$Pair cv_id (cv$Num 0))) cv_exp) -/
def cv_bvi_tailrec_let_wrap (cv_arity : cv) (cv_id : cv) (cv_exp : cv) : cv :=
  cv.Pair (cv.Num 2) (cv.Pair (cv_APPEND (cv_genlist_0_lam_Var cv_arity (cv.Num 0)) (cv.Pair cv_id (cv.Num 0))) cv_exp)

/- HOL4: ∀cv_v.
    cv_bvi_tailrec_args_from cv_v =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv_fst (cv_snd cv_v))
                     (cv$Pair (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))
                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
               (cv$Num 0)))) (cv$Num 0) -/
def cv_bvi_tailrec_args_from (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v)) (cv.Num 0)
        (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))
                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
          (cv.Num 0))))
    (cv.Num 0)

/- HOL4: ∀cv_n cv_op cv_acc cv_exp cv_v.
    cv_bvi_tailrec_push_call cv_n cv_op cv_acc cv_exp cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
               (cv$Pair (cv$Num 5)
                  (cv$Pair (cv_fst (cv_snd cv_v))
                     (cv$Pair (cv$Pair (cv$Num 1) cv_n)
                        (cv$Pair
                           (cv_APPEND (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                              (cv$Pair (cv_bvi_tailrec_apply_op cv_op (cv$Pair (cv$Num 0) cv_acc) cv_exp) (cv$Num 0)))
                           (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
      (cv_bvi_tailrec_dummy (cv$Num 0)) -/
def cv_bvi_tailrec_push_call (cv_n : cv) (cv_op : cv) (cv_acc : cv) (cv_exp : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
          (cv.Pair (cv.Num 5)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv.Pair (cv.Num 1) cv_n)
                (cv.Pair
                  (cv_APPEND (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_bvi_tailrec_apply_op cv_op (cv.Pair (cv.Num 0) cv_acc) cv_exp) (cv.Num 0)))
                  (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv_bvi_tailrec_dummy (cv.Num 0))

/- HOL4: ∀cv_v cv_ts cv_opr cv_next cv_loc cv_acc.
    cv_bvi_tailrec_rewrite cv_loc cv_next cv_opr cv_acc cv_ts cv_v =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
               (let
                  cv0 = cv_bvi_tailrec_check_op cv_ts cv_opr cv_loc (cv$Pair (cv$Num 9) (cv_snd cv_v))
                in
                  cv_if (cv_ispair cv0)
                    (let
                       cv1 = cv_bvi_tailrec_opbinargs cv_opr (cv_snd cv0)
                     in
                       cv_if (cv_ispair cv1)
                         (cv_if (cv_ispair (cv_snd cv1))
                            (cv$Pair (cv$Num 1)
                               (cv_bvi_tailrec_push_call cv_next cv_opr cv_acc (cv_fst (cv_snd cv1))
                                  (cv_bvi_tailrec_args_from (cv_snd (cv_snd cv1))))) (cv$Num 0))
                         (cv$Pair (cv$Num 0) (cv_bvi_tailrec_apply_op cv_opr (cv$Pair (cv$Num 0) cv_acc) (cv_snd cv0))))
                    (cv$Pair (cv$Num 0)
                       (cv_bvi_tailrec_apply_op cv_opr (cv$Pair (cv$Num 0) cv_acc) (cv$Pair (cv$Num 9) (cv_snd cv_v)))))
               (let
                  cv0 =
                    cv_bvi_tailrec_check_op cv_ts cv_opr cv_loc
                      (cv$Pair (cv$Num 8)
                         (cv$Pair (cv_fst (cv_snd cv_v))
                            (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                  (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                     (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                in
                  cv_if (cv_ispair cv0)
                    (let
                       cv1 = cv_bvi_tailrec_opbinargs cv_opr (cv_snd cv0)
                     in
                       cv_if (cv_ispair cv1)
                         (cv_if (cv_ispair (cv_snd cv1))
                            (cv$Pair (cv$Num 1)
                               (cv_bvi_tailrec_push_call cv_next cv_opr cv_acc (cv_fst (cv_snd cv1))
                                  (cv_bvi_tailrec_args_from (cv_snd (cv_snd cv1))))) (cv$Num 0))
                         (cv$Pair (cv$Num 0) (cv_bvi_tailrec_apply_op cv_opr (cv$Pair (cv$Num 0) cv_acc) (cv_snd cv0))))
                    (cv$Pair (cv$Num 0)
                       (cv_bvi_tailrec_apply_op cv_opr (cv$Pair (cv$Num 0) cv_acc)
                          (cv$Pair (cv$Num 8)
                             (cv$Pair (cv_fst (cv_snd cv_v))
                                (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                         (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
            (let
               cv0 =
                 cv_bvi_tailrec_check_op cv_ts cv_opr cv_loc
                   (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
             in
               cv_if (cv_ispair cv0)
                 (let
                    cv1 = cv_bvi_tailrec_opbinargs cv_opr (cv_snd cv0)
                  in
                    cv_if (cv_ispair cv1)
                      (cv_if (cv_ispair (cv_snd cv1))
                         (cv$Pair (cv$Num 1)
                            (cv_bvi_tailrec_push_call cv_next cv_opr cv_acc (cv_fst (cv_snd cv1))
                               (cv_bvi_tailrec_args_from (cv_snd (cv_snd cv1))))) (cv$Num 0))
                      (cv$Pair (cv$Num 0) (cv_bvi_tailrec_apply_op cv_opr (cv$Pair (cv$Num 0) cv_acc) (cv_snd cv0))))
                 (cv$Pair (cv$Num 0)
                    (cv_bvi_tailrec_apply_op cv_opr (cv$Pair (cv$Num 0) cv_acc)
                       (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
            (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 6) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
            (let
               cv0 =
                 cv_bvi_tailrec_check_op cv_ts cv_opr cv_loc
                   (cv$Pair (cv$Num 5)
                      (cv$Pair (cv_fst (cv_snd cv_v))
                         (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                            (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
             in
               cv_if (cv_ispair cv0)
                 (let
                    cv1 = cv_bvi_tailrec_opbinargs cv_opr (cv_snd cv0)
                  in
                    cv_if (cv_ispair cv1)
                      (cv_if (cv_ispair (cv_snd cv1))
                         (cv$Pair (cv$Num 1)
                            (cv_bvi_tailrec_push_call cv_next cv_opr cv_acc (cv_fst (cv_snd cv1))
                               (cv_bvi_tailrec_args_from (cv_snd (cv_snd cv1))))) (cv$Num 0))
                      (cv$Pair (cv$Num 0) (cv_bvi_tailrec_apply_op cv_opr (cv$Pair (cv$Num 0) cv_acc) (cv_snd cv0))))
                 (cv$Pair (cv$Num 0)
                    (cv_bvi_tailrec_apply_op cv_opr (cv$Pair (cv$Num 0) cv_acc)
                       (cv$Pair (cv$Num 5)
                          (cv$Pair (cv_fst (cv_snd cv_v))
                             (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                   (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
               (let
                  cv0 = cv_bvi_tailrec_rewrite cv_loc cv_next cv_opr cv_acc cv_ts (cv_snd cv_v)
                in
                  cv_if (cv_ispair cv0) (cv$Pair (cv_fst cv0) (cv$Pair (cv$Num 4) (cv_snd cv0))) (cv$Num 0))
               (let
                  cv0 = cv_bvi_tailrec_check_op cv_ts cv_opr cv_loc (cv$Pair (cv$Num 3) (cv_snd cv_v))
                in
                  cv_if (cv_ispair cv0)
                    (let
                       cv1 = cv_bvi_tailrec_opbinargs cv_opr (cv_snd cv0)
                     in
                       cv_if (cv_ispair cv1)
                         (cv_if (cv_ispair (cv_snd cv1))
                            (cv$Pair (cv$Num 1)
                               (cv_bvi_tailrec_push_call cv_next cv_opr cv_acc (cv_fst (cv_snd cv1))
                                  (cv_bvi_tailrec_args_from (cv_snd (cv_snd cv1))))) (cv$Num 0))
                         (cv$Pair (cv$Num 0) (cv_bvi_tailrec_apply_op cv_opr (cv$Pair (cv$Num 0) cv_acc) (cv_snd cv0))))
                    (cv$Pair (cv$Num 0)
                       (cv_bvi_tailrec_apply_op cv_opr (cv$Pair (cv$Num 0) cv_acc) (cv$Pair (cv$Num 3) (cv_snd cv_v))))))
            (let
               cv0 = cv_bvi_tailrec_scan_expr_list cv_ts cv_loc (cv_fst (cv_snd cv_v));
               cv1 = cv_MAP_o_FST_SND cv0;
               cv2 = (let cv2 = cv_bvi_tailrec_LAST1 cv0 in cv_if (cv_ispair cv2) (cv_fst (cv_snd cv2)) cv_ts);
               cv3 =
                 cv_bvi_tailrec_rewrite cv_loc cv_next cv_opr (cv_add cv_acc (cv_LENGTH (cv_fst (cv_snd cv_v))))
                   (cv_APPEND cv1 cv2) (cv_snd (cv_snd cv_v))
             in
               cv_if (cv_ispair cv3)
                 (cv$Pair (cv_fst cv3) (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd cv3)))) (cv$Num 0)))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
            (let
               cv0 = cv_fst (cv_bvi_tailrec_scan_expr_sing cv_ts cv_loc (cv_fst (cv_snd cv_v)));
               cv1 = cv_bvi_tailrec_rewrite cv_loc cv_next cv_opr cv_acc cv0 (cv_fst (cv_snd (cv_snd cv_v)))
             in
               cv_if (cv_ispair cv1)
                 (let
                    cv2 = cv_bvi_tailrec_rewrite cv_loc cv_next cv_opr cv_acc cv0 (cv_snd (cv_snd (cv_snd cv_v)))
                  in
                    cv_if (cv_ispair cv2)
                      (let
                         cv3 =
                           cv_if (cv_fst cv1) (cv_snd cv1)
                             (cv_bvi_tailrec_apply_op cv_opr (cv$Pair (cv$Num 0) cv_acc) (cv_fst (cv_snd (cv_snd cv_v))));
                         cv4 =
                           cv_if (cv_fst cv2) (cv_snd cv2)
                             (cv_bvi_tailrec_apply_op cv_opr (cv$Pair (cv$Num 0) cv_acc) (cv_snd (cv_snd (cv_snd cv_v))))
                       in
                         cv$Pair (cv_if (cv_fst cv1) (cv$Num 1) (cv_fst cv2))
                           (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair cv3 cv4)))) (cv$Num 0))
                 (cv$Num 0)) (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv_snd cv_v))) (cv$Num 0)))) -/
def cv_bvi_tailrec_rewrite : cv → cv → cv → cv → cv → cv → cv
  | cv_loc, cv_next, cv_opr, cv_acc, cv_ts, cv_v =>
    if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
      cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
          (cv_if (cv_lt (cv.Num 8) (cv_fst cv_v))
            (let cv0 := cv_bvi_tailrec_check_op cv_ts cv_opr cv_loc (cv.Pair (cv.Num 9) (cv_snd cv_v));
            cv_if (cv_ispair cv0)
              (let cv1 := cv_bvi_tailrec_opbinargs cv_opr (cv_snd cv0);
              cv_if (cv_ispair cv1)
                (cv_if (cv_ispair (cv_snd cv1))
                  (cv.Pair (cv.Num 1)
                    (cv_bvi_tailrec_push_call cv_next cv_opr cv_acc (cv_fst (cv_snd cv1))
                      (cv_bvi_tailrec_args_from (cv_snd (cv_snd cv1)))))
                  (cv.Num 0))
                (cv.Pair (cv.Num 0) (cv_bvi_tailrec_apply_op cv_opr (cv.Pair (cv.Num 0) cv_acc) (cv_snd cv0))))
              (cv.Pair (cv.Num 0)
                (cv_bvi_tailrec_apply_op cv_opr (cv.Pair (cv.Num 0) cv_acc) (cv.Pair (cv.Num 9) (cv_snd cv_v)))))
            (let cv0 :=
              cv_bvi_tailrec_check_op cv_ts cv_opr cv_loc
                (cv.Pair (cv.Num 8)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))));
            cv_if (cv_ispair cv0)
              (let cv1 := cv_bvi_tailrec_opbinargs cv_opr (cv_snd cv0);
              cv_if (cv_ispair cv1)
                (cv_if (cv_ispair (cv_snd cv1))
                  (cv.Pair (cv.Num 1)
                    (cv_bvi_tailrec_push_call cv_next cv_opr cv_acc (cv_fst (cv_snd cv1))
                      (cv_bvi_tailrec_args_from (cv_snd (cv_snd cv1)))))
                  (cv.Num 0))
                (cv.Pair (cv.Num 0) (cv_bvi_tailrec_apply_op cv_opr (cv.Pair (cv.Num 0) cv_acc) (cv_snd cv0))))
              (cv.Pair (cv.Num 0)
                (cv_bvi_tailrec_apply_op cv_opr (cv.Pair (cv.Num 0) cv_acc)
                  (cv.Pair (cv.Num 8)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
          (let cv0 :=
            cv_bvi_tailrec_check_op cv_ts cv_opr cv_loc
              (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))));
          cv_if (cv_ispair cv0)
            (let cv1 := cv_bvi_tailrec_opbinargs cv_opr (cv_snd cv0);
            cv_if (cv_ispair cv1)
              (cv_if (cv_ispair (cv_snd cv1))
                (cv.Pair (cv.Num 1)
                  (cv_bvi_tailrec_push_call cv_next cv_opr cv_acc (cv_fst (cv_snd cv1))
                    (cv_bvi_tailrec_args_from (cv_snd (cv_snd cv1)))))
                (cv.Num 0))
              (cv.Pair (cv.Num 0) (cv_bvi_tailrec_apply_op cv_opr (cv.Pair (cv.Num 0) cv_acc) (cv_snd cv0))))
            (cv.Pair (cv.Num 0)
              (cv_bvi_tailrec_apply_op cv_opr (cv.Pair (cv.Num 0) cv_acc)
                (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))))
        (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
          (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 6) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
          (let cv0 :=
            cv_bvi_tailrec_check_op cv_ts cv_opr cv_loc
              (cv.Pair (cv.Num 5)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))));
          cv_if (cv_ispair cv0)
            (let cv1 := cv_bvi_tailrec_opbinargs cv_opr (cv_snd cv0);
            cv_if (cv_ispair cv1)
              (cv_if (cv_ispair (cv_snd cv1))
                (cv.Pair (cv.Num 1)
                  (cv_bvi_tailrec_push_call cv_next cv_opr cv_acc (cv_fst (cv_snd cv1))
                    (cv_bvi_tailrec_args_from (cv_snd (cv_snd cv1)))))
                (cv.Num 0))
              (cv.Pair (cv.Num 0) (cv_bvi_tailrec_apply_op cv_opr (cv.Pair (cv.Num 0) cv_acc) (cv_snd cv0))))
            (cv.Pair (cv.Num 0)
              (cv_bvi_tailrec_apply_op cv_opr (cv.Pair (cv.Num 0) cv_acc)
                (cv.Pair (cv.Num 5)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
            let cv0 := cv_bvi_tailrec_rewrite cv_loc cv_next cv_opr cv_acc cv_ts (cv_snd cv_v);
            cv_if (cv_ispair cv0) (cv.Pair (cv_fst cv0) (cv.Pair (cv.Num 4) (cv_snd cv0))) (cv.Num 0)
          else
            let cv0 := cv_bvi_tailrec_check_op cv_ts cv_opr cv_loc (cv.Pair (cv.Num 3) (cv_snd cv_v));
            cv_if (cv_ispair cv0)
              (let cv1 := cv_bvi_tailrec_opbinargs cv_opr (cv_snd cv0);
              cv_if (cv_ispair cv1)
                (cv_if (cv_ispair (cv_snd cv1))
                  (cv.Pair (cv.Num 1)
                    (cv_bvi_tailrec_push_call cv_next cv_opr cv_acc (cv_fst (cv_snd cv1))
                      (cv_bvi_tailrec_args_from (cv_snd (cv_snd cv1)))))
                  (cv.Num 0))
                (cv.Pair (cv.Num 0) (cv_bvi_tailrec_apply_op cv_opr (cv.Pair (cv.Num 0) cv_acc) (cv_snd cv0))))
              (cv.Pair (cv.Num 0)
                (cv_bvi_tailrec_apply_op cv_opr (cv.Pair (cv.Num 0) cv_acc) (cv.Pair (cv.Num 3) (cv_snd cv_v))))
        else
          let cv0 := cv_bvi_tailrec_scan_expr_list cv_ts cv_loc (cv_fst (cv_snd cv_v));
          let cv1 := cv_MAP_o_FST_SND cv0;
          let cv2 :=
            let cv2 := cv_bvi_tailrec_LAST1 cv0;
            cv_if (cv_ispair cv2) (cv_fst (cv_snd cv2)) cv_ts;
          let cv3 :=
            cv_bvi_tailrec_rewrite cv_loc cv_next cv_opr (cv_add cv_acc (cv_LENGTH (cv_fst (cv_snd cv_v))))
              (cv_APPEND cv1 cv2) (cv_snd (cv_snd cv_v));
          cv_if (cv_ispair cv3) (cv.Pair (cv_fst cv3) (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd cv3))))
            (cv.Num 0)
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          let cv0 := cv_fst (cv_bvi_tailrec_scan_expr_sing cv_ts cv_loc (cv_fst (cv_snd cv_v)));
          let cv1 := cv_bvi_tailrec_rewrite cv_loc cv_next cv_opr cv_acc cv0 (cv_fst (cv_snd (cv_snd cv_v)));
          if h : c2b (cv_ispair cv1) then
            let cv2 := cv_bvi_tailrec_rewrite cv_loc cv_next cv_opr cv_acc cv0 (cv_snd (cv_snd (cv_snd cv_v)));
            cv_if (cv_ispair cv2)
              (let cv3 :=
                cv_if (cv_fst cv1) (cv_snd cv1)
                  (cv_bvi_tailrec_apply_op cv_opr (cv.Pair (cv.Num 0) cv_acc) (cv_fst (cv_snd (cv_snd cv_v))));
              let cv4 :=
                cv_if (cv_fst cv2) (cv_snd cv2)
                  (cv_bvi_tailrec_apply_op cv_opr (cv.Pair (cv.Num 0) cv_acc) (cv_snd (cv_snd (cv_snd cv_v))));
              cv.Pair (cv_if (cv_fst cv1) (cv.Num 1) (cv_fst cv2))
                (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair cv3 cv4))))
              (cv.Num 0)
          else cv.Num 0
        else cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv_snd cv_v))) (cv.Num 0)
  termination_by _ _ _ _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_loc cv_next cv_arity cv_exp.
    cv_bvi_tailrec_compile_exp cv_loc cv_next cv_arity cv_exp =
    (let
       cv0 = cv_bvi_tailrec_check_exp cv_loc cv_arity cv_exp
     in
       cv_if (cv_ispair cv0)
         (let
            cv1 = cv_REPLICATE cv_arity (cv$Num 2);
            cv2 = cv_bvi_tailrec_rewrite cv_loc cv_next (cv_snd cv0) cv_arity cv1 cv_exp
          in
            cv_if (cv_ispair cv2)
              (let
                 cv3 = cv_bvi_tailrec_let_wrap cv_arity (cv_bvi_tailrec_id_from_op (cv_snd cv0)) (cv_snd cv2)
               in
                 cv$Pair (cv$Num 1) (cv$Pair cv3 (cv_snd cv2))) (cv$Num 0)) (cv$Num 0)) -/
def cv_bvi_tailrec_compile_exp (cv_loc : cv) (cv_next : cv) (cv_arity : cv) (cv_exp : cv) : cv :=
  let cv0 := cv_bvi_tailrec_check_exp cv_loc cv_arity cv_exp;
  cv_if (cv_ispair cv0)
    (let cv1 := cv_REPLICATE cv_arity (cv.Num 2);
    let cv2 := cv_bvi_tailrec_rewrite cv_loc cv_next (cv_snd cv0) cv_arity cv1 cv_exp;
    cv_if (cv_ispair cv2)
      (let cv3 := cv_bvi_tailrec_let_wrap cv_arity (cv_bvi_tailrec_id_from_op (cv_snd cv0)) (cv_snd cv2);
      cv.Pair (cv.Num 1) (cv.Pair cv3 (cv_snd cv2)))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_next.
    cv_bvi_tailrec_compile_each cv_next cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_ispair (cv_snd (cv_fst cv_v)))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_v))))
               (let
                  cv0 =
                    cv_bvi_tailrec_compile_exp (cv_fst (cv_fst cv_v)) cv_next (cv_fst (cv_snd (cv_fst cv_v)))
                      (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                in
                  cv_if (cv_ispair cv0)
                    (cv_if (cv_ispair (cv_snd cv0))
                       (let
                          cv1 = cv_bvi_tailrec_compile_each (cv_add cv_next (cv$Num 4)) (cv_snd cv_v)
                        in
                          cv_if (cv_ispair cv1)
                            (cv$Pair (cv_fst cv1)
                               (cv$Pair
                                  (cv$Pair (cv_fst (cv_fst cv_v))
                                     (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                                        (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                                  (cv$Pair
                                     (cv$Pair cv_next
                                        (cv$Pair (cv_add (cv_fst (cv_snd (cv_fst cv_v))) (cv$Num 1))
                                           (cv$Pair (cv_snd (cv_snd cv0))
                                              (cv_backend_common_add_annotation (cv$Num 2)
                                                 (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))) (cv_snd cv1)))) (cv$Num 0))
                       (cv$Num 0))
                    (let
                       cv1 = cv_bvi_tailrec_compile_each cv_next (cv_snd cv_v)
                     in
                       cv_if (cv_ispair cv1)
                         (cv$Pair (cv_fst cv1)
                            (cv$Pair
                               (cv$Pair (cv_fst (cv_fst cv_v))
                                  (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                                     (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                                        (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))) (cv_snd cv1))) (cv$Num 0)))
               (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Pair cv_next (cv$Num 0)) -/
def cv_bvi_tailrec_compile_each (cv_next : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv_if (cv_ispair (cv_snd (cv_fst cv_v)))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_v))))
          (let cv0 :=
            cv_bvi_tailrec_compile_exp (cv_fst (cv_fst cv_v)) cv_next (cv_fst (cv_snd (cv_fst cv_v)))
              (cv_fst (cv_snd (cv_snd (cv_fst cv_v))));
          cv_if (cv_ispair cv0)
            (cv_if (cv_ispair (cv_snd cv0))
              (let cv1 := cv_bvi_tailrec_compile_each (cv_add cv_next (cv.Num 4)) (cv_snd cv_v);
              cv_if (cv_ispair cv1)
                (cv.Pair (cv_fst cv1)
                  (cv.Pair
                    (cv.Pair (cv_fst (cv_fst cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_fst cv_v)))
                        (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                    (cv.Pair
                      (cv.Pair cv_next
                        (cv.Pair (cv_add (cv_fst (cv_snd (cv_fst cv_v))) (cv.Num 1))
                          (cv.Pair (cv_snd (cv_snd cv0))
                            (cv_backend_common_add_annotation (cv.Num 2) (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))))
                      (cv_snd cv1))))
                (cv.Num 0))
              (cv.Num 0))
            (let cv1 := cv_bvi_tailrec_compile_each cv_next (cv_snd cv_v);
            cv_if (cv_ispair cv1)
              (cv.Pair (cv_fst cv1)
                (cv.Pair
                  (cv.Pair (cv_fst (cv_fst cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_fst cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                  (cv_snd cv1)))
              (cv.Num 0)))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Pair cv_next (cv.Num 0))

/- HOL4: ∀cv_do_it cv_next cv_xs.
    cv_bvi_tailrec_compile_prog cv_do_it cv_next cv_xs =
    cv_if cv_do_it (cv_bvi_tailrec_compile_each cv_next cv_xs) (cv$Pair cv_next cv_xs) -/
def cv_bvi_tailrec_compile_prog (cv_do_it : cv) (cv_next : cv) (cv_xs : cv) : cv :=
  cv_if cv_do_it (cv_bvi_tailrec_compile_each cv_next cv_xs) (cv.Pair cv_next cv_xs)

/- HOL4: ∀cv_v cv_n.
    cv_bvi_tmc_bind cv_n cv_v =
    cv_if (cv_ispair cv_v)
      (let
         cv0 = cv_bvi_tmc_bind (cv_add cv_n (cv$Num 1)) (cv_snd cv_v)
       in
         cv_if (cv_ispair cv0) (cv$Pair (cv$Pair cv_n (cv_fst cv0)) (cv_snd cv0)) (cv$Num 0)) (cv$Pair (cv$Num 0) cv_n) -/
def cv_bvi_tmc_bind (cv_n : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (let cv0 := cv_bvi_tmc_bind (cv_add cv_n (cv.Num 1)) (cv_snd cv_v);
    cv_if (cv_ispair cv0) (cv.Pair (cv.Pair cv_n (cv_fst cv0)) (cv_snd cv0)) (cv.Num 0))
    (cv.Pair (cv.Num 0) cv_n)

/- HOL4: ∀cv_loc cv_call_ts cv_call_loc cv_call_args cv_call_h.
    cv_bvi_tmc_call_to_cb cv_loc cv_call_ts cv_call_loc cv_call_args cv_call_h =
    cv_if (cv_if (cv_eq cv_call_loc (cv$Pair (cv$Num 1) cv_loc)) (cv_eq cv_call_h (cv$Num 0)) (cv$Num 0))
      (let
         cv0 = cv_bvi_tmc_bind (cv$Num 0) cv_call_args
       in
         cv_if (cv_ispair cv0)
           (cv$Pair (cv$Num 1) (cv$Pair cv_call_args (cv$Pair (cv$Num 1) (cv$Pair cv_call_ts (cv_fst cv0))))) (cv$Num 0))
      (cv$Num 0) -/
def cv_bvi_tmc_call_to_cb (cv_loc : cv) (cv_call_ts : cv) (cv_call_loc : cv) (cv_call_args : cv) (cv_call_h : cv) : cv :=
  cv_if (cv_if (cv_eq cv_call_loc (cv.Pair (cv.Num 1) cv_loc)) (cv_eq cv_call_h (cv.Num 0)) (cv.Num 0))
    (let cv0 := cv_bvi_tmc_bind (cv.Num 0) cv_call_args;
    cv_if (cv_ispair cv0)
      (cv.Pair (cv.Num 1) (cv.Pair cv_call_args (cv.Pair (cv.Num 1) (cv.Pair cv_call_ts (cv_fst cv0))))) (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_bvi_tmc_dest_Cons cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv$Num 0)
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                     (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                        (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                           (cv$Pair (cv$Num 1) (cv_snd (cv_snd cv_v)))))) (cv$Num 0)))) (cv$Num 0)) (cv$Num 0) -/
def cv_bvi_tmc_dest_Cons (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v)) (cv.Num 0)
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv.Num 0)
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v))) (cv.Num 0)
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v))) (cv.Num 0)
                (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v))) (cv.Num 0)
                  (cv.Pair (cv.Num 1) (cv_snd (cv_snd cv_v))))))
            (cv.Num 0))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_n.
    cv_bvi_tmc_shift_vars cv_n cv_v =
    cv_if (cv_ispair cv_v) (cv$Pair (cv_add (cv_fst cv_v) cv_n) (cv_bvi_tmc_shift_vars cv_n (cv_snd cv_v))) (cv$Num 0) -/
def cv_bvi_tmc_shift_vars (cv_n : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv.Pair (cv_add (cv_fst cv_v) cv_n) (cv_bvi_tmc_shift_vars cv_n (cv_snd cv_v))) (cv.Num 0)

/- HOL4: ∀cv_v cv_n.
    cv_bvi_tmc_shift_cb cv_n cv_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
      (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_bvi_tmc_shift_vars cv_n (cv_snd (cv_snd cv_v)))))
      (cv_if (cv_ispair cv_v)
         (let
            cv0 = cv_bvi_tmc_shift_vars cv_n (cv_fst (cv_snd (cv_snd cv_v)));
            cv1 = cv_bvi_tmc_shift_cb cv_n (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
            cv2 = cv_bvi_tmc_shift_vars cv_n (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
          in
            cv$Pair (cv$Num 0) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair cv0 (cv$Pair cv1 cv2)))) (cv$Num 0)) -/
def cv_bvi_tmc_shift_cb (cv_n : cv) (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
    (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_bvi_tmc_shift_vars cv_n (cv_snd (cv_snd cv_v)))))
    (cv_if (cv_ispair cv_v)
      (let cv0 := cv_bvi_tmc_shift_vars cv_n (cv_fst (cv_snd (cv_snd cv_v)));
      let cv1 := cv_bvi_tmc_shift_cb cv_n (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
      let cv2 := cv_bvi_tmc_shift_vars cv_n (cv_snd (cv_snd (cv_snd (cv_snd cv_v))));
      cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair cv0 (cv.Pair cv1 cv2))))
      (cv.Num 0))

/- HOL4: (∀cv_v cv_tag cv_n cv_loc.
     cv_bvi_tmc_bvi_to_cb_aux_sing cv_n cv_loc cv_tag cv_v =
     cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                (cv_if (cv_bvi_tmc_pure_exp cv_n (cv$Pair (cv$Num 9) (cv_snd cv_v)))
                   (cv$Pair (cv$Num 1)
                      (cv$Pair (cv$Pair (cv$Pair (cv$Num 9) (cv_snd cv_v)) (cv$Num 0))
                         (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))))) (cv$Num 0))
                (cv_if
                   (cv_bvi_tmc_pure_exp cv_n
                      (cv$Pair (cv$Num 8)
                         (cv$Pair (cv_fst (cv_snd cv_v))
                            (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                  (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                     (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                   (cv$Pair (cv$Num 1)
                      (cv$Pair
                         (cv$Pair
                            (cv$Pair (cv$Num 8)
                               (cv$Pair (cv_fst (cv_snd cv_v))
                                  (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                     (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                           (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))) (cv$Num 0))
                         (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))))) (cv$Num 0)))
             (let
                cv0 = cv_bvi_tmc_dest_Cons (cv_fst (cv_snd cv_v))
              in
                cv_if (cv_ispair cv0)
                  (let
                     cv1 = cv_bvi_tmc_bvi_to_cb_aux cv_n cv_loc (cv_snd cv0) (cv_snd (cv_snd cv_v))
                   in
                     cv_if (cv_ispair cv1)
                       (cv_if (cv_ispair (cv_snd cv1))
                          (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv1))))
                             (cv$Pair (cv$Num 1)
                                (cv$Pair (cv_fst (cv_snd cv1))
                                   (cv$Pair (cv$Num 1)
                                      (cv$Pair (cv$Num 0)
                                         (cv$Pair cv_tag
                                            (cv$Pair (cv$Num 0) (cv$Pair (cv_snd (cv_snd (cv_snd cv1))) (cv$Num 0))))))))
                             (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
                                (cv_if
                                   (cv_bvi_tmc_pure_exp cv_n
                                      (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                                   (cv$Pair (cv$Num 1)
                                      (cv$Pair
                                         (cv$Pair
                                            (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                                            (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)))))
                                   (cv$Num 0)) (cv$Num 0))) (cv$Num 0)) (cv$Num 0))
                  (cv_if
                     (cv_bvi_tmc_pure_exp cv_n
                        (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                     (cv$Pair (cv$Num 1)
                        (cv$Pair
                           (cv$Pair (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                              (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))))) (cv$Num 0))))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (cv_if
                (cv_bvi_tmc_pure_exp cv_n (cv$Pair (cv$Num 6) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                (cv$Pair (cv$Num 1)
                   (cv$Pair
                      (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) (cv$Num 0))
                      (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))))) (cv$Num 0))
             (let
                cv0 =
                  cv_bvi_tmc_call_to_cb cv_loc (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
              in
                cv_if (cv_ispair cv0)
                  (cv_if (cv_ispair (cv_snd cv0))
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv_fst (cv_snd cv0))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair cv_tag (cv$Pair (cv$Num 0) (cv$Pair (cv_snd (cv_snd cv0)) (cv$Num 0))))))))
                     (cv$Num 0)) (cv$Num 0))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
                (cv_if (cv_bvi_tmc_pure_exp cv_n (cv$Pair (cv$Num 4) (cv_snd cv_v)))
                   (cv$Pair (cv$Num 1)
                      (cv$Pair (cv$Pair (cv$Pair (cv$Num 4) (cv_snd cv_v)) (cv$Num 0))
                         (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))))) (cv$Num 0))
                (cv_if (cv_bvi_tmc_pure_exp cv_n (cv$Pair (cv$Num 3) (cv_snd cv_v)))
                   (cv$Pair (cv$Num 1)
                      (cv$Pair (cv$Pair (cv$Pair (cv$Num 3) (cv_snd cv_v)) (cv$Num 0))
                         (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))))) (cv$Num 0)))
             (cv_if
                (cv_bvi_tmc_pure_exp cv_n (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                (cv$Pair (cv$Num 1)
                   (cv$Pair
                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) (cv$Num 0))
                      (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))))) (cv$Num 0)))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv_if
                (cv_bvi_tmc_pure_exp cv_n
                   (cv$Pair (cv$Num 1)
                      (cv$Pair (cv_fst (cv_snd cv_v))
                         (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                (cv$Pair (cv$Num 1)
                   (cv$Pair
                      (cv$Pair
                         (cv$Pair (cv$Num 1)
                            (cv$Pair (cv_fst (cv_snd cv_v))
                               (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0))
                      (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))))) (cv$Num 0))
             (cv_if (cv_ispair cv_v)
                (cv_if (cv_bvi_tmc_pure_exp cv_n (cv$Pair (cv$Num 0) (cv_snd cv_v)))
                   (cv$Pair (cv$Num 1)
                      (cv$Pair (cv$Pair (cv$Pair (cv$Num 0) (cv_snd cv_v)) (cv$Num 0))
                         (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))))) (cv$Num 0)) (cv$Num 0))))) ∧
  ∀cv_v4 cv_v3 cv_v2 cv_v.
    cv_bvi_tmc_bvi_to_cb_aux cv_v2 cv_v3 cv_v4 cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (let
            cv0 = cv_bvi_tmc_bvi_to_cb_aux cv_v2 cv_v3 cv_v4 (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))
          in
            cv_if (cv_ispair cv0)
              (cv_if (cv_ispair (cv_snd cv0))
                 (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv0))))
                    (let
                       cv1 = cv_bvi_tmc_shift_cb (cv$Num 1) (cv_snd (cv_snd (cv_snd cv0)))
                     in
                       cv_if (cv_lt (cv$Num 0) (cv_fst cv1)) (cv$Num 0)
                         (cv_if (cv_ispair cv1)
                            (let
                               cv2 =
                                 cv$Pair (cv$Num 0)
                                   (cv$Pair (cv_fst (cv_snd cv1))
                                      (cv$Pair (cv$Pair (cv$Num 0) (cv_fst (cv_snd (cv_snd cv1))))
                                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv1))))
                                            (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))
                             in
                               cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Pair (cv_fst cv_v) (cv_fst (cv_snd cv0))) (cv$Pair (cv$Num 1) cv2)))
                            (cv$Num 0)))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                       (let
                          cv1 = cv_bvi_tmc_bvi_to_cb_aux_sing cv_v2 cv_v3 cv_v4 (cv_fst cv_v)
                        in
                          cv_if (cv_ispair cv1)
                            (cv_if (cv_ispair (cv_snd cv1))
                               (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv1))))
                                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv1))))) (cv$Num 0)
                                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv1))))
                                        (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))
                                           (cv$Num 0)
                                           (cv_if
                                              (cv_ispair
                                                 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1))))))))
                                              (cv$Num 0)
                                              (let
                                                 cv2 =
                                                   cv_bvi_tmc_shift_vars (cv_LENGTH (cv_fst (cv_snd cv1)))
                                                     (cv_snd (cv_snd (cv_snd cv0)))
                                               in
                                                 cv$Pair (cv$Num 1)
                                                   (cv$Pair (cv_APPEND (cv_fst (cv_snd cv1)) (cv_fst (cv_snd cv0)))
                                                      (cv$Pair (cv$Num 1)
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair cv_v4
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv$Pair
                                                                     (cv_fst
                                                                        (cv_snd
                                                                           (cv_snd
                                                                              (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))
                                                                     cv2))))))))) (cv$Num 0)))
                                  (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
                                     (cv_if
                                        (cv_backend_common_small_enough_int
                                           (cv_add (cv_LENGTH (cv_snd (cv_snd (cv_snd cv1))))
                                              (cv_LENGTH (cv_snd (cv_snd (cv_snd cv0))))))
                                        (let
                                           cv2 =
                                             cv_bvi_tmc_shift_vars (cv_LENGTH (cv_fst (cv_snd cv1)))
                                               (cv_snd (cv_snd (cv_snd cv0)))
                                         in
                                           cv$Pair (cv$Num 1)
                                             (cv$Pair (cv_APPEND (cv_fst (cv_snd cv1)) (cv_fst (cv_snd cv0)))
                                                (cv$Pair (cv$Num 0) (cv_APPEND (cv_snd (cv_snd (cv_snd cv1))) cv2))))
                                        (cv$Num 0)) (cv$Num 0))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))) (cv$Num 0))
              (cv$Num 0)) (cv_bvi_tmc_bvi_to_cb_aux_sing cv_v2 cv_v3 cv_v4 (cv_fst cv_v)))
      (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)))) -/
mutual
def cv_bvi_tmc_bvi_to_cb_aux_sing : cv → cv → cv → cv → cv
  | cv_n, cv_loc, cv_tag, cv_v =>
    if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
          cv_if (cv_lt (cv.Num 8) (cv_fst cv_v))
            (cv_if (cv_bvi_tmc_pure_exp cv_n (cv.Pair (cv.Num 9) (cv_snd cv_v)))
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Pair (cv.Pair (cv.Num 9) (cv_snd cv_v)) (cv.Num 0))
                  (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
              (cv.Num 0))
            (cv_if
              (cv_bvi_tmc_pure_exp cv_n
                (cv.Pair (cv.Num 8)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
              (cv.Pair (cv.Num 1)
                (cv.Pair
                  (cv.Pair
                    (cv.Pair (cv.Num 8)
                      (cv.Pair (cv_fst (cv_snd cv_v))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                    (cv.Num 0))
                  (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
              (cv.Num 0))
        else
          let cv0 := cv_bvi_tmc_dest_Cons (cv_fst (cv_snd cv_v));
          if h : c2b (cv_ispair cv0) then
            let cv1 := cv_bvi_tmc_bvi_to_cb_aux cv_n cv_loc (cv_snd cv0) (cv_snd (cv_snd cv_v));
            cv_if (cv_ispair cv1)
              (cv_if (cv_ispair (cv_snd cv1))
                (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv1))))
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv_fst (cv_snd cv1))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair cv_tag (cv.Pair (cv.Num 0) (cv.Pair (cv_snd (cv_snd (cv_snd cv1))) (cv.Num 0))))))))
                  (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
                    (cv_if
                      (cv_bvi_tmc_pure_exp cv_n
                        (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair
                          (cv.Pair (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                            (cv.Num 0))
                          (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
                      (cv.Num 0))
                    (cv.Num 0)))
                (cv.Num 0))
              (cv.Num 0)
          else
            cv_if (cv_bvi_tmc_pure_exp cv_n (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Pair (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) (cv.Num 0))
                  (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
              (cv.Num 0)
      else
        cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
          (cv_if (cv_bvi_tmc_pure_exp cv_n (cv.Pair (cv.Num 6) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) (cv.Num 0))
                (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
            (cv.Num 0))
          (let cv0 :=
            cv_bvi_tmc_call_to_cb cv_loc (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v)))
              (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))));
          cv_if (cv_ispair cv0)
            (cv_if (cv_ispair (cv_snd cv0))
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv_fst (cv_snd cv0))
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair cv_tag (cv.Pair (cv.Num 0) (cv.Pair (cv_snd (cv_snd cv0)) (cv.Num 0))))))))
              (cv.Num 0))
            (cv.Num 0))
    else
      cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
          (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
            (cv_if (cv_bvi_tmc_pure_exp cv_n (cv.Pair (cv.Num 4) (cv_snd cv_v)))
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Pair (cv.Pair (cv.Num 4) (cv_snd cv_v)) (cv.Num 0))
                  (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
              (cv.Num 0))
            (cv_if (cv_bvi_tmc_pure_exp cv_n (cv.Pair (cv.Num 3) (cv_snd cv_v)))
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Pair (cv.Pair (cv.Num 3) (cv_snd cv_v)) (cv.Num 0))
                  (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
              (cv.Num 0)))
          (cv_if (cv_bvi_tmc_pure_exp cv_n (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) (cv.Num 0))
                (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
            (cv.Num 0)))
        (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
          (cv_if
            (cv_bvi_tmc_pure_exp cv_n
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
            (cv.Pair (cv.Num 1)
              (cv.Pair
                (cv.Pair
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                  (cv.Num 0))
                (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
            (cv.Num 0))
          (cv_if (cv_ispair cv_v)
            (cv_if (cv_bvi_tmc_pure_exp cv_n (cv.Pair (cv.Num 0) (cv_snd cv_v)))
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Pair (cv.Pair (cv.Num 0) (cv_snd cv_v)) (cv.Num 0))
                  (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
              (cv.Num 0))
            (cv.Num 0)))
  termination_by _ _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_bvi_tmc_bvi_to_cb_aux : cv → cv → cv → cv → cv
  | cv_v2, cv_v3, cv_v4, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_snd cv_v)) then
        let cv0 := cv_bvi_tmc_bvi_to_cb_aux cv_v2 cv_v3 cv_v4 (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)));
        if h : c2b (cv_ispair cv0) then
          if h : c2b (cv_ispair (cv_snd cv0)) then
            if h : c2b (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv0)))) then
              let cv1 := cv_bvi_tmc_shift_cb (cv.Num 1) (cv_snd (cv_snd (cv_snd cv0)));
              cv_if (cv_lt (cv.Num 0) (cv_fst cv1)) (cv.Num 0)
                (cv_if (cv_ispair cv1)
                  (let cv2 :=
                    cv.Pair (cv.Num 0)
                      (cv.Pair (cv_fst (cv_snd cv1))
                        (cv.Pair (cv.Pair (cv.Num 0) (cv_fst (cv_snd (cv_snd cv1))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv1)))) (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))));
                  cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv_fst cv_v) (cv_fst (cv_snd cv0))) (cv.Pair (cv.Num 1) cv2)))
                  (cv.Num 0))
            else
              if h : c2b (cv_ispair (cv_snd (cv_snd cv0))) then
                let cv1 := cv_bvi_tmc_bvi_to_cb_aux_sing cv_v2 cv_v3 cv_v4 (cv_fst cv_v);
                cv_if (cv_ispair cv1)
                  (cv_if (cv_ispair (cv_snd cv1))
                    (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv1))))
                      (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv1))))) (cv.Num 0)
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv1))))
                          (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1))))))) (cv.Num 0)
                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1))))))))
                              (cv.Num 0)
                              (let cv2 :=
                                cv_bvi_tmc_shift_vars (cv_LENGTH (cv_fst (cv_snd cv1))) (cv_snd (cv_snd (cv_snd cv0)));
                              cv.Pair (cv.Num 1)
                                (cv.Pair (cv_APPEND (cv_fst (cv_snd cv1)) (cv_fst (cv_snd cv0)))
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair cv_v4
                                        (cv.Pair (cv.Num 0)
                                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))
                                            cv2)))))))))
                          (cv.Num 0)))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
                        (cv_if
                          (cv_backend_common_small_enough_int
                            (cv_add (cv_LENGTH (cv_snd (cv_snd (cv_snd cv1))))
                              (cv_LENGTH (cv_snd (cv_snd (cv_snd cv0))))))
                          (let cv2 :=
                            cv_bvi_tmc_shift_vars (cv_LENGTH (cv_fst (cv_snd cv1))) (cv_snd (cv_snd (cv_snd cv0)));
                          cv.Pair (cv.Num 1)
                            (cv.Pair (cv_APPEND (cv_fst (cv_snd cv1)) (cv_fst (cv_snd cv0)))
                              (cv.Pair (cv.Num 0) (cv_APPEND (cv_snd (cv_snd (cv_snd cv1))) cv2))))
                          (cv.Num 0))
                        (cv.Num 0)))
                    (cv.Num 0))
                  (cv.Num 0)
              else cv.Num 0
          else cv.Num 0
        else cv.Num 0
      else cv_bvi_tmc_bvi_to_cb_aux_sing cv_v2 cv_v3 cv_v4 (cv_fst cv_v)
    else cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))
  termination_by _ _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_n cv_loc cv_v.
    cv_bvi_tmc_bvi_to_cb cv_n cv_loc cv_v =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v)) (cv$Num 0)
            (let
               cv0 = cv_bvi_tmc_dest_Cons (cv_fst (cv_snd cv_v))
             in
               cv_if (cv_ispair cv0)
                 (let
                    cv1 = cv_bvi_tmc_bvi_to_cb_aux cv_n cv_loc (cv_snd cv0) (cv_snd (cv_snd cv_v))
                  in
                    cv_if (cv_ispair cv1)
                      (cv_if (cv_ispair (cv_snd cv1))
                         (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv1))))
                            (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd (cv_snd cv1)))))
                            (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v)) (cv$Num 0)
            (cv_bvi_tmc_call_to_cb cv_loc (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v)))
               (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) (cv$Num 0) -/
def cv_bvi_tmc_bvi_to_cb (cv_n : cv) (cv_loc : cv) (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v)) (cv.Num 0)
        (let cv0 := cv_bvi_tmc_dest_Cons (cv_fst (cv_snd cv_v));
        cv_if (cv_ispair cv0)
          (let cv1 := cv_bvi_tmc_bvi_to_cb_aux cv_n cv_loc (cv_snd cv0) (cv_snd (cv_snd cv_v));
          cv_if (cv_ispair cv1)
            (cv_if (cv_ispair (cv_snd cv1))
              (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv1))))
                (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd (cv_snd cv1))))) (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0)))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v)) (cv.Num 0)
        (cv_bvi_tmc_call_to_cb cv_loc (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v)))
          (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
    (cv.Num 0)

/- HOL4: ∀cv_t cv_l cv_r.
    cv_bvi_tmc_mut_cons cv_t cv_l cv_r =
    (let
       cv0 = cv_MAP_lam_Var cv_l;
       cv1 = cv$Pair (cv$Num 7) (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0));
       cv2 = cv_MAP_lam_Var cv_r;
       cv3 = cv_LENGTH cv_r
     in
       cv$Pair (cv$Num 7)
         (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 24) (cv$Pair cv_t cv3)))
            (cv_APPEND (cv_APPEND cv0 (cv$Pair cv1 (cv$Num 0))) cv2))) -/
def cv_bvi_tmc_mut_cons (cv_t : cv) (cv_l : cv) (cv_r : cv) : cv :=
  let cv0 := cv_MAP_lam_Var cv_l;
  let cv1 := cv.Pair (cv.Num 7) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0));
  let cv2 := cv_MAP_lam_Var cv_r;
  let cv3 := cv_LENGTH cv_r;
  cv.Pair (cv.Num 7)
    (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 24) (cv.Pair cv_t cv3)))
      (cv_APPEND (cv_APPEND cv0 (cv.Pair cv1 (cv.Num 0))) cv2))

/- HOL4: ∀cv_call_ts cv_loc_opt cv_call_args cv_exp_ptr cv_exp_idx.
    cv_bvi_tmc_optimise_call cv_call_ts cv_loc_opt cv_call_args cv_exp_ptr cv_exp_idx =
    (let
       cv0 = cv_APPEND (cv_MAP_lam_Var cv_call_args) (cv$Pair cv_exp_ptr (cv$Pair cv_exp_idx (cv$Num 0)))
     in
       cv$Pair (cv$Num 5) (cv$Pair cv_call_ts (cv$Pair (cv$Pair (cv$Num 1) cv_loc_opt) (cv$Pair cv0 (cv$Num 0))))) -/
def cv_bvi_tmc_optimise_call (cv_call_ts : cv) (cv_loc_opt : cv) (cv_call_args : cv) (cv_exp_ptr : cv) (cv_exp_idx : cv) : cv :=
  let cv0 := cv_APPEND (cv_MAP_lam_Var cv_call_args) (cv.Pair cv_exp_ptr (cv.Pair cv_exp_idx (cv.Num 0)));
  cv.Pair (cv.Num 5) (cv.Pair cv_call_ts (cv.Pair (cv.Pair (cv.Num 1) cv_loc_opt) (cv.Pair cv0 (cv.Num 0))))

/- HOL4: ∀cv_exp_ptr cv_exp_idx cv_exp_val.
    cv_bvi_tmc_update_cons cv_exp_ptr cv_exp_idx cv_exp_val =
    cv$Pair (cv$Num 7)
      (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 25))
         (cv$Pair cv_exp_val (cv$Pair cv_exp_idx (cv$Pair cv_exp_ptr (cv$Num 0))))) -/
def cv_bvi_tmc_update_cons (cv_exp_ptr : cv) (cv_exp_idx : cv) (cv_exp_val : cv) : cv :=
  cv.Pair (cv.Num 7)
    (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 25)) (cv.Pair cv_exp_val (cv.Pair cv_exp_idx (cv.Pair cv_exp_ptr (cv.Num 0)))))

/- HOL4: ∀cv_v cv_sh cv_ptr cv_loc_opt cv_idx.
    cv_bvi_tmc_cb_to_bvi_worker_aux_alt cv_sh cv_v cv_loc_opt cv_ptr cv_idx =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
      (cv_bvi_tmc_optimise_call (cv_fst (cv_snd cv_v)) cv_loc_opt (cv_bvi_tmc_shift_vars cv_sh (cv_snd (cv_snd cv_v)))
         (cv$Pair (cv$Num 0) cv_ptr)
         (cv$Pair (cv$Num 7) (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) cv_idx)) (cv$Num 0))))
      (cv_if (cv_ispair cv_v)
         (cv$Pair (cv$Num 2)
            (cv$Pair
               (cv$Pair
                  (cv_bvi_tmc_mut_cons (cv_fst (cv_snd cv_v))
                     (cv_bvi_tmc_shift_vars cv_sh (cv_fst (cv_snd (cv_snd cv_v))))
                     (cv_bvi_tmc_shift_vars cv_sh (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0))
               (cv$Pair (cv$Num 2)
                  (cv$Pair
                     (cv$Pair
                        (cv_bvi_tmc_update_cons (cv$Pair (cv$Num 0) (cv_add cv_ptr (cv$Num 1)))
                           (cv$Pair (cv$Num 7) (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) cv_idx)) (cv$Num 0)))
                           (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0))
                     (cv_bvi_tmc_cb_to_bvi_worker_aux_alt (cv_add cv_sh (cv$Num 2))
                        (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_loc_opt (cv$Num 1)
                        (cv_LENGTH (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))) (cv$Num 0)) -/
def cv_bvi_tmc_cb_to_bvi_worker_aux_alt (cv_sh : cv) (cv_v : cv) (cv_loc_opt : cv) (cv_ptr : cv) (cv_idx : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
    (cv_bvi_tmc_optimise_call (cv_fst (cv_snd cv_v)) cv_loc_opt (cv_bvi_tmc_shift_vars cv_sh (cv_snd (cv_snd cv_v)))
      (cv.Pair (cv.Num 0) cv_ptr)
      (cv.Pair (cv.Num 7) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) cv_idx)) (cv.Num 0))))
    (cv_if (cv_ispair cv_v)
      (cv.Pair (cv.Num 2)
        (cv.Pair
          (cv.Pair
            (cv_bvi_tmc_mut_cons (cv_fst (cv_snd cv_v)) (cv_bvi_tmc_shift_vars cv_sh (cv_fst (cv_snd (cv_snd cv_v))))
              (cv_bvi_tmc_shift_vars cv_sh (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
            (cv.Num 0))
          (cv.Pair (cv.Num 2)
            (cv.Pair
              (cv.Pair
                (cv_bvi_tmc_update_cons (cv.Pair (cv.Num 0) (cv_add cv_ptr (cv.Num 1)))
                  (cv.Pair (cv.Num 7) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) cv_idx)) (cv.Num 0)))
                  (cv.Pair (cv.Num 0) (cv.Num 0)))
                (cv.Num 0))
              (cv_bvi_tmc_cb_to_bvi_worker_aux_alt (cv_add cv_sh (cv.Num 2)) (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                cv_loc_opt (cv.Num 1) (cv_LENGTH (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
      (cv.Num 0))

/- HOL4: ∀cv_cb cv_loc_opt cv_ptr cv_idx.
    cv_bvi_tmc_cb_to_bvi_worker_aux cv_cb cv_loc_opt cv_ptr cv_idx =
    cv_bvi_tmc_cb_to_bvi_worker_aux_alt (cv$Num 0) cv_cb cv_loc_opt cv_ptr cv_idx -/
def cv_bvi_tmc_cb_to_bvi_worker_aux (cv_cb : cv) (cv_loc_opt : cv) (cv_ptr : cv) (cv_idx : cv) : cv :=
  cv_bvi_tmc_cb_to_bvi_worker_aux_alt (cv.Num 0) cv_cb cv_loc_opt cv_ptr cv_idx

end to_data_cv
