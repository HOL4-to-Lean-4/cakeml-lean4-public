import CakeML.CvTranslator.Generated.ToDataCv2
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


/- HOL4: ∀cv_op.
    cv_presLang_flat_op_to_display cv_op =
    cv_if (cv_ispair cv_op)
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_op))
         (cv_if (cv_lt (cv$Num 4) (cv_fst cv_op))
            (cv_if (cv_lt (cv$Num 5) (cv_fst cv_op))
               (cv_presLang_item_with_num (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 69) (cv$Pair (cv$Num 108) (cv$Num 0))))
                  (cv_snd cv_op))
               (cv_presLang_item_with_nums
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 76)
                        (cv$Pair (cv$Num 101)
                           (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 69) (cv$Pair (cv$Num 113) (cv$Num 0)))))))
                  (cv$Pair (cv_snd cv_op) (cv$Num 0))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_op))
               (cv_presLang_item_with_nums
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 84)
                        (cv$Pair (cv$Num 97)
                           (cv$Pair (cv$Num 103)
                              (cv$Pair (cv$Num 76)
                                 (cv$Pair (cv$Num 101)
                                    (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 69) (cv$Pair (cv$Num 113) (cv$Num 0))))))))))
                  (cv$Pair (cv_fst (cv_snd cv_op)) (cv$Pair (cv_snd (cv_snd cv_op)) (cv$Num 0))))
               (cv_presLang_item_with_num
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 71)
                        (cv$Pair (cv$Num 108)
                           (cv$Pair (cv$Num 111)
                              (cv$Pair (cv$Num 98)
                                 (cv$Pair (cv$Num 97)
                                    (cv$Pair (cv$Num 108)
                                       (cv$Pair (cv$Num 86)
                                          (cv$Pair (cv$Num 97)
                                             (cv$Pair (cv$Num 114)
                                                (cv$Pair (cv$Num 76)
                                                   (cv$Pair (cv$Num 111)
                                                      (cv$Pair (cv$Num 111)
                                                         (cv$Pair (cv$Num 107)
                                                            (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 112) (cv$Num 0)))))))))))))))))
                  (cv_snd cv_op))))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_op))
            (cv_if (cv_lt (cv$Num 1) (cv_fst cv_op))
               (cv_presLang_item_with_num
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 71)
                        (cv$Pair (cv$Num 108)
                           (cv$Pair (cv$Num 111)
                              (cv$Pair (cv$Num 98)
                                 (cv$Pair (cv$Num 97)
                                    (cv$Pair (cv$Num 108)
                                       (cv$Pair (cv$Num 86)
                                          (cv$Pair (cv$Num 97)
                                             (cv$Pair (cv$Num 114)
                                                (cv$Pair (cv$Num 73)
                                                   (cv$Pair (cv$Num 110)
                                                      (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 116) (cv$Num 0)))))))))))))))
                  (cv_snd cv_op))
               (cv_presLang_item_with_num
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 71)
                        (cv$Pair (cv$Num 108)
                           (cv$Pair (cv$Num 111)
                              (cv$Pair (cv$Num 98)
                                 (cv$Pair (cv$Num 97)
                                    (cv$Pair (cv$Num 108)
                                       (cv$Pair (cv$Num 86)
                                          (cv$Pair (cv$Num 97)
                                             (cv$Pair (cv$Num 114)
                                                (cv$Pair (cv$Num 65)
                                                   (cv$Pair (cv$Num 108)
                                                      (cv$Pair (cv$Num 108)
                                                         (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 99) (cv$Num 0))))))))))))))))
                  (cv_snd cv_op))) (cv_presLang_op_to_display (cv_snd cv_op))))
      (cv_presLang_empty_item (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 73) (cv$Pair (cv$Num 100) (cv$Num 0))))) -/
def cv_presLang_flat_op_to_display (cv_op : cv) : cv :=
  cv_if (cv_ispair cv_op)
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_op))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_op))
        (cv_if (cv_lt (cv.Num 5) (cv_fst cv_op))
          (cv_presLang_item_with_num (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 69) (cv.Pair (cv.Num 108) (cv.Num 0))))
            (cv_snd cv_op))
          (cv_presLang_item_with_nums
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 76)
                (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 69) (cv.Pair (cv.Num 113) (cv.Num 0)))))))
            (cv.Pair (cv_snd cv_op) (cv.Num 0))))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_op))
          (cv_presLang_item_with_nums
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 84)
                (cv.Pair (cv.Num 97)
                  (cv.Pair (cv.Num 103)
                    (cv.Pair (cv.Num 76)
                      (cv.Pair (cv.Num 101)
                        (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 69) (cv.Pair (cv.Num 113) (cv.Num 0))))))))))
            (cv.Pair (cv_fst (cv_snd cv_op)) (cv.Pair (cv_snd (cv_snd cv_op)) (cv.Num 0))))
          (cv_presLang_item_with_num
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 71)
                (cv.Pair (cv.Num 108)
                  (cv.Pair (cv.Num 111)
                    (cv.Pair (cv.Num 98)
                      (cv.Pair (cv.Num 97)
                        (cv.Pair (cv.Num 108)
                          (cv.Pair (cv.Num 86)
                            (cv.Pair (cv.Num 97)
                              (cv.Pair (cv.Num 114)
                                (cv.Pair (cv.Num 76)
                                  (cv.Pair (cv.Num 111)
                                    (cv.Pair (cv.Num 111)
                                      (cv.Pair (cv.Num 107)
                                        (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 112) (cv.Num 0)))))))))))))))))
            (cv_snd cv_op))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_op))
        (cv_if (cv_lt (cv.Num 1) (cv_fst cv_op))
          (cv_presLang_item_with_num
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 71)
                (cv.Pair (cv.Num 108)
                  (cv.Pair (cv.Num 111)
                    (cv.Pair (cv.Num 98)
                      (cv.Pair (cv.Num 97)
                        (cv.Pair (cv.Num 108)
                          (cv.Pair (cv.Num 86)
                            (cv.Pair (cv.Num 97)
                              (cv.Pair (cv.Num 114)
                                (cv.Pair (cv.Num 73)
                                  (cv.Pair (cv.Num 110)
                                    (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 116) (cv.Num 0)))))))))))))))
            (cv_snd cv_op))
          (cv_presLang_item_with_num
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 71)
                (cv.Pair (cv.Num 108)
                  (cv.Pair (cv.Num 111)
                    (cv.Pair (cv.Num 98)
                      (cv.Pair (cv.Num 97)
                        (cv.Pair (cv.Num 108)
                          (cv.Pair (cv.Num 86)
                            (cv.Pair (cv.Num 97)
                              (cv.Pair (cv.Num 114)
                                (cv.Pair (cv.Num 65)
                                  (cv.Pair (cv.Num 108)
                                    (cv.Pair (cv.Num 108)
                                      (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 99) (cv.Num 0))))))))))))))))
            (cv_snd cv_op)))
        (cv_presLang_op_to_display (cv_snd cv_op))))
    (cv_presLang_empty_item (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 73) (cv.Pair (cv.Num 100) (cv.Num 0)))))

/- HOL4: (∀cv_p.
     cv_presLang_flat_pat_to_display cv_p =
     cv_if (cv_ispair cv_p)
       (cv_if (cv_lt (cv$Num 2) (cv_fst cv_p))
          (cv_if (cv_lt (cv$Num 3) (cv_fst cv_p))
             (cv_if (cv_lt (cv$Num 4) (cv_fst cv_p))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 80)
                               (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 102) (cv$Num 0))))))
                         (cv$Pair (cv_presLang_flat_pat_to_display (cv_snd cv_p)) (cv$Num 0)))))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 80) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 115) (cv$Num 0)))))
                         (cv$Pair (cv_presLang_flat_pat_to_display (cv_fst (cv_snd cv_p)))
                            (cv$Pair (cv_presLang_string_imp (cv_snd (cv_snd cv_p))) (cv$Num 0)))))))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Num 0)
                   (cv$Pair
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv$Num 80)
                            (cv$Pair (cv$Num 99) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 110) (cv$Num 0))))))
                      (cv_presLang_flat_pat_to_display_list (cv_snd (cv_snd cv_p)))))))
          (cv_if (cv_lt (cv$Num 1) (cv_fst cv_p))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Num 0)
                   (cv$Pair
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv$Num 80)
                            (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 116) (cv$Num 0))))))
                      (cv$Pair (cv_presLang_lit_to_display (cv_snd cv_p)) (cv$Num 0)))))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Num 0)
                   (cv$Pair
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv$Num 80)
                            (cv$Pair (cv$Num 118) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 114) (cv$Num 0))))))
                      (cv$Pair (cv_presLang_string_imp (cv_snd cv_p)) (cv$Num 0)))))))
       (cv_presLang_empty_item
          (cv$Pair (cv$Num 0)
             (cv$Pair (cv$Num 80) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 121) (cv$Num 0)))))))) ∧
  ∀cv_v.
    cv_presLang_flat_pat_to_display_list cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair (cv_presLang_flat_pat_to_display (cv_fst cv_v)) (cv_presLang_flat_pat_to_display_list (cv_snd cv_v)))
      (cv$Num 0) -/
mutual
def cv_presLang_flat_pat_to_display (cv_p : cv) : cv :=
  cv_if (cv_ispair cv_p)
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_p))
      (cv_if (cv_lt (cv.Num 3) (cv_fst cv_p))
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_p))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 80) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 102) (cv.Num 0))))))
                (cv.Pair (cv_presLang_flat_pat_to_display (cv_snd cv_p)) (cv.Num 0)))))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 80) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 115) (cv.Num 0)))))
                (cv.Pair (cv_presLang_flat_pat_to_display (cv_fst (cv_snd cv_p)))
                  (cv.Pair (cv_presLang_string_imp (cv_snd (cv_snd cv_p))) (cv.Num 0)))))))
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 80) (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 110) (cv.Num 0))))))
              (cv_presLang_flat_pat_to_display_list (cv_snd (cv_snd cv_p)))))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_p))
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 80) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 116) (cv.Num 0))))))
              (cv.Pair (cv_presLang_lit_to_display (cv_snd cv_p)) (cv.Num 0)))))
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 80) (cv.Pair (cv.Num 118) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 114) (cv.Num 0))))))
              (cv.Pair (cv_presLang_string_imp (cv_snd cv_p)) (cv.Num 0)))))))
    (cv_presLang_empty_item
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 80) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 121) (cv.Num 0)))))))
def cv_presLang_flat_pat_to_display_list (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv.Pair (cv_presLang_flat_pat_to_display (cv_fst cv_v)) (cv_presLang_flat_pat_to_display_list (cv_snd cv_v)))
    (cv.Num 0)
end

/- HOL4: (∀cv_v.
     cv_presLang_flat_to_display cv_v =
     cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_v)))
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 116)
                               (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 99) (cv$Pair (cv$Num 107) (cv$Num 0))))))
                         (cv$Pair (cv_presLang_flat_to_display (cv_snd (cv_snd cv_v))) (cv$Num 0)))))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3))
                      (cv$Pair
                         (cv_presLang_add_name_hint
                            (cv$Pair (cv$Num 0)
                               (cv$Pair (cv$Num 108)
                                  (cv$Pair (cv$Num 101)
                                     (cv$Pair (cv$Num 116)
                                        (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 99) (cv$Num 0))))))))
                            (cv_fst (cv_snd cv_v)))
                         (cv$Pair
                            (cv$Pair (cv$Num 2) (cv_presLang_fun_flat_to_display_list (cv_fst (cv_snd (cv_snd cv_v)))))
                            (cv$Pair (cv_presLang_flat_to_display (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)))))))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_v)))
                   (cv$Pair
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 116) (cv$Num 0)))))
                      (cv$Pair
                         (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                            (cv$Pair (cv$Num 0)
                               (cv$Pair (cv$Num 0)
                                  (cv$Pair
                                     (cv$Pair (cv$Num 0)
                                        (cv$Pair (cv$Num 115)
                                           (cv$Pair (cv$Num 111)
                                              (cv$Pair (cv$Num 109) (cv$Pair (cv$Num 101) (cv$Num 0))))))
                                     (cv$Pair (cv_presLang_string_imp (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))
                                        (cv$Num 0)))))
                            (cv_presLang_empty_item
                               (cv$Pair (cv$Num 0)
                                  (cv$Pair (cv$Num 110)
                                     (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 101) (cv$Num 0))))))))
                         (cv$Pair (cv_presLang_flat_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv$Pair (cv_presLang_flat_to_display (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0))))))))
          (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_v)))
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 109) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 116) (cv$Num 0)))))
                         (cv$Pair (cv_presLang_flat_to_display (cv_fst (cv_snd (cv_snd cv_v))))
                            (cv_presLang_pat_flat_to_display_list (cv_snd (cv_snd (cv_snd cv_v))))))))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_v)))
                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 102) (cv$Num 0))))
                         (cv$Pair (cv_presLang_flat_to_display (cv_fst (cv_snd (cv_snd cv_v))))
                            (cv$Pair (cv_presLang_flat_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                               (cv$Pair (cv_presLang_flat_to_display (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                  (cv$Num 0))))))))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_v)))
                   (cv$Pair
                      (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 112) (cv$Pair (cv$Num 112) (cv$Num 0)))))
                      (cv$Pair (cv_presLang_flat_op_to_display (cv_fst (cv_snd (cv_snd cv_v))))
                         (cv_presLang_flat_to_display_list (cv_snd (cv_snd (cv_snd cv_v))))))))))
       (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3))
                      (cv$Pair
                         (cv_presLang_add_name_hint
                            (cv$Pair (cv$Num 0)
                               (cv$Pair (cv$Num 102) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 110) (cv$Num 0)))))
                            (cv_fst (cv_snd cv_v)))
                         (cv$Pair (cv_presLang_string_imp (cv_fst (cv_snd (cv_snd cv_v))))
                            (cv$Pair (cv_presLang_flat_to_display (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))))))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_v)))
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 118)
                               (cv$Pair (cv$Num 97)
                                  (cv$Pair (cv$Num 114)
                                     (cv$Pair (cv$Num 95)
                                        (cv$Pair (cv$Num 108)
                                           (cv$Pair (cv$Num 111)
                                              (cv$Pair (cv$Num 99)
                                                 (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Num 0)))))))))))
                         (cv$Pair (cv_presLang_string_imp (cv_snd (cv_snd cv_v))) (cv$Num 0))))))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_v)))
                   (cv$Pair
                      (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 99) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 110) (cv$Num 0)))))
                      (cv$Pair (cv_presLang_opt_con_to_display (cv_fst (cv_snd (cv_snd cv_v))))
                         (cv_presLang_flat_to_display_list (cv_snd (cv_snd (cv_snd cv_v)))))))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_v)))
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 116) (cv$Num 0))))) (cv$Num 0))))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_v)))
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 104)
                               (cv$Pair (cv$Num 97)
                                  (cv$Pair (cv$Num 110)
                                     (cv$Pair (cv$Num 100) (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 101) (cv$Num 0))))))))
                         (cv$Pair (cv_presLang_flat_to_display (cv_fst (cv_snd (cv_snd cv_v))))
                            (cv_presLang_pat_flat_to_display_list (cv_snd (cv_snd (cv_snd cv_v)))))))))
             (cv_if (cv_ispair cv_v)
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_v)))
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 114)
                               (cv$Pair (cv$Num 97)
                                  (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 101) (cv$Num 0)))))))
                         (cv$Pair (cv_presLang_flat_to_display (cv_snd (cv_snd cv_v))) (cv$Num 0))))) (cv$Num 0))))) ∧
  (∀cv_v.
     cv_presLang_flat_to_display_list cv_v =
     cv_if (cv_ispair cv_v)
       (cv$Pair (cv_presLang_flat_to_display (cv_fst cv_v)) (cv_presLang_flat_to_display_list (cv_snd cv_v))) (cv$Num 0)) ∧
  (∀cv_v.
     cv_presLang_pat_flat_to_display_list cv_v =
     cv_if (cv_ispair cv_v)
       (cv_if (cv_ispair (cv_fst cv_v))
          (cv$Pair
             (cv$Pair (cv$Num 2)
                (cv$Pair (cv_presLang_flat_pat_to_display (cv_fst (cv_fst cv_v)))
                   (cv$Pair (cv_presLang_flat_to_display (cv_snd (cv_fst cv_v))) (cv$Num 0))))
             (cv_presLang_pat_flat_to_display_list (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0)) ∧
  ∀cv_v.
    cv_presLang_fun_flat_to_display_list cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_ispair (cv_snd (cv_fst cv_v)))
            (cv$Pair
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv_presLang_string_imp (cv_fst (cv_fst cv_v)))
                     (cv$Pair (cv_presLang_string_imp (cv_fst (cv_snd (cv_fst cv_v))))
                        (cv$Pair (cv_presLang_flat_to_display (cv_snd (cv_snd (cv_fst cv_v)))) (cv$Num 0)))))
               (cv_presLang_fun_flat_to_display_list (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
mutual
def cv_presLang_flat_to_display : cv → cv
  | cv_v =>
    if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 10) (cv_fst cv_v)) then
            cv.Pair (cv.Num 0)
              (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_v)))
                (cv.Pair
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 107) (cv.Num 0))))))
                  (cv.Pair (cv_presLang_flat_to_display (cv_snd (cv_snd cv_v))) (cv.Num 0))))
          else
            cv.Pair (cv.Num 0)
              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3))
                (cv.Pair
                  (cv_presLang_add_name_hint
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 108)
                        (cv.Pair (cv.Num 101)
                          (cv.Pair (cv.Num 116)
                            (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 99) (cv.Num 0))))))))
                    (cv_fst (cv_snd cv_v)))
                  (cv.Pair (cv.Pair (cv.Num 2) (cv_presLang_fun_flat_to_display_list (cv_fst (cv_snd (cv_snd cv_v)))))
                    (cv.Pair (cv_presLang_flat_to_display (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)))))
        else
          cv.Pair (cv.Num 0)
            (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_v)))
              (cv.Pair
                (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 116) (cv.Num 0)))))
                (cv.Pair
                  (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 115)
                              (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 101) (cv.Num 0))))))
                          (cv.Pair (cv_presLang_string_imp (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))) (cv.Num 0)))))
                    (cv_presLang_empty_item
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 110)
                          (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 101) (cv.Num 0))))))))
                  (cv.Pair (cv_presLang_flat_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv.Pair (cv_presLang_flat_to_display (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0))))))
      else
        if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
            cv.Pair (cv.Num 0)
              (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_v)))
                (cv.Pair
                  (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 116) (cv.Num 0)))))
                  (cv.Pair (cv_presLang_flat_to_display (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv_presLang_pat_flat_to_display_list (cv_snd (cv_snd (cv_snd cv_v)))))))
          else
            cv.Pair (cv.Num 0)
              (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 102) (cv.Num 0))))
                  (cv.Pair (cv_presLang_flat_to_display (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_presLang_flat_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv.Pair (cv_presLang_flat_to_display (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0))))))
        else
          cv.Pair (cv.Num 0)
            (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 112) (cv.Pair (cv.Num 112) (cv.Num 0)))))
                (cv.Pair (cv_presLang_flat_op_to_display (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv_presLang_flat_to_display_list (cv_snd (cv_snd (cv_snd cv_v)))))))
    else
      if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
            cv.Pair (cv.Num 0)
              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3))
                (cv.Pair
                  (cv_presLang_add_name_hint
                    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 102) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 110) (cv.Num 0)))))
                    (cv_fst (cv_snd cv_v)))
                  (cv.Pair (cv_presLang_string_imp (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_presLang_flat_to_display (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)))))
          else
            cv.Pair (cv.Num 0)
              (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_v)))
                (cv.Pair
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 118)
                      (cv.Pair (cv.Num 97)
                        (cv.Pair (cv.Num 114)
                          (cv.Pair (cv.Num 95)
                            (cv.Pair (cv.Num 108)
                              (cv.Pair (cv.Num 111)
                                (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Num 0)))))))))))
                  (cv.Pair (cv_presLang_string_imp (cv_snd (cv_snd cv_v))) (cv.Num 0))))
        else
          cv.Pair (cv.Num 0)
            (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 110) (cv.Num 0)))))
                (cv.Pair (cv_presLang_opt_con_to_display (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv_presLang_flat_to_display_list (cv_snd (cv_snd (cv_snd cv_v)))))))
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
            cv.Pair (cv.Num 0)
              (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_v)))
                (cv.Pair
                  (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 116) (cv.Num 0)))))
                  (cv.Num 0)))
          else
            cv.Pair (cv.Num 0)
              (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_v)))
                (cv.Pair
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 104)
                      (cv.Pair (cv.Num 97)
                        (cv.Pair (cv.Num 110)
                          (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 101) (cv.Num 0))))))))
                  (cv.Pair (cv_presLang_flat_to_display (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv_presLang_pat_flat_to_display_list (cv_snd (cv_snd (cv_snd cv_v)))))))
        else
          if h : c2b (cv_ispair cv_v) then
            cv.Pair (cv.Num 0)
              (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_v)))
                (cv.Pair
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 114)
                      (cv.Pair (cv.Num 97)
                        (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 101) (cv.Num 0)))))))
                  (cv.Pair (cv_presLang_flat_to_display (cv_snd (cv_snd cv_v))) (cv.Num 0))))
          else cv.Num 0
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_presLang_flat_to_display_list : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      cv.Pair (cv_presLang_flat_to_display (cv_fst cv_v)) (cv_presLang_flat_to_display_list (cv_snd cv_v))
    else cv.Num 0
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_presLang_pat_flat_to_display_list : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        cv.Pair
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv_presLang_flat_pat_to_display (cv_fst (cv_fst cv_v)))
              (cv.Pair (cv_presLang_flat_to_display (cv_snd (cv_fst cv_v))) (cv.Num 0))))
          (cv_presLang_pat_flat_to_display_list (cv_snd cv_v))
      else cv.Num 0
    else cv.Num 0
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_presLang_fun_flat_to_display_list : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        if h : c2b (cv_ispair (cv_snd (cv_fst cv_v))) then
          cv.Pair
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv_presLang_string_imp (cv_fst (cv_fst cv_v)))
                (cv.Pair (cv_presLang_string_imp (cv_fst (cv_snd (cv_fst cv_v))))
                  (cv.Pair (cv_presLang_flat_to_display (cv_snd (cv_snd (cv_fst cv_v)))) (cv.Num 0)))))
            (cv_presLang_fun_flat_to_display_list (cv_snd cv_v))
        else cv.Num 0
      else cv.Num 0
    else cv.Num 0
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_z.
    cv_presLang_data_seqs cv_z =
    cv_if (cv_ispair cv_z)
      (cv_if (cv_lt (cv$Num 4) (cv_fst cv_z)) (cv$Pair (cv$Num 0) (cv$Pair cv_z (cv$Num 0)))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_z))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_z))
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv_presLang_data_seqs (cv_fst (cv_snd cv_z))) (cv_presLang_data_seqs (cv_snd (cv_snd cv_z)))))
               (cv$Pair (cv$Num 0) (cv$Pair cv_z (cv$Num 0)))) (cv$Pair (cv$Num 0) (cv$Pair cv_z (cv$Num 0)))))
      (cv$Pair (cv$Num 0) (cv$Pair cv_z (cv$Num 0))) -/
def cv_presLang_data_seqs (cv_z : cv) : cv :=
  cv_if (cv_ispair cv_z)
    (cv_if (cv_lt (cv.Num 4) (cv_fst cv_z)) (cv.Pair (cv.Num 0) (cv.Pair cv_z (cv.Num 0)))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_z))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_z))
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv_presLang_data_seqs (cv_fst (cv_snd cv_z))) (cv_presLang_data_seqs (cv_snd (cv_snd cv_z)))))
          (cv.Pair (cv.Num 0) (cv.Pair cv_z (cv.Num 0))))
        (cv.Pair (cv.Num 0) (cv.Pair cv_z (cv.Num 0)))))
    (cv.Pair (cv.Num 0) (cv.Pair cv_z (cv.Num 0)))

/- HOL4: (∀cv_v.
     cv_presLang_const_to_display cv_v =
     cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
          (cv$Pair (cv$Num 0)
             (cv$Pair (cv$Num 0)
                (cv$Pair
                   (cv$Pair (cv$Num 0)
                      (cv$Pair (cv$Num 67)
                         (cv$Pair (cv$Num 111)
                            (cv$Pair (cv$Num 110)
                               (cv$Pair (cv$Num 115)
                                  (cv$Pair (cv$Num 116)
                                     (cv$Pair (cv$Num 87)
                                        (cv$Pair (cv$Num 111)
                                           (cv$Pair (cv$Num 114)
                                              (cv$Pair (cv$Num 100)
                                                 (cv$Pair (cv$Num 54) (cv$Pair (cv$Num 52) (cv$Num 0)))))))))))))
                   (cv$Pair (cv_presLang_word_to_display (cv_snd cv_v)) (cv$Num 0)))))
          (cv$Pair (cv$Num 0)
             (cv$Pair (cv$Num 0)
                (cv$Pair
                   (cv$Pair (cv$Num 0)
                      (cv$Pair (cv$Num 67)
                         (cv$Pair (cv$Num 111)
                            (cv$Pair (cv$Num 110)
                               (cv$Pair (cv$Num 115)
                                  (cv$Pair (cv$Num 116)
                                     (cv$Pair (cv$Num 83) (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 114) (cv$Num 0))))))))))
                   (cv$Pair
                      (cv$Pair (cv$Num 1)
                         (cv_mlstring_concat
                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 34) (cv$Num 0)))
                               (cv$Pair (cv_snd cv_v)
                                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 34) (cv$Num 0))) (cv$Num 0))))))
                      (cv$Num 0))))))
       (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
          (cv$Pair (cv$Num 0)
             (cv$Pair (cv$Num 0)
                (cv$Pair
                   (cv$Pair (cv$Num 0)
                      (cv$Pair (cv$Num 67)
                         (cv$Pair (cv$Num 111)
                            (cv$Pair (cv$Num 110)
                               (cv$Pair (cv$Num 115)
                                  (cv$Pair (cv$Num 116)
                                     (cv$Pair (cv$Num 73) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 116) (cv$Num 0))))))))))
                   (cv$Pair (cv_presLang_int_to_display (cv_snd cv_v)) (cv$Num 0)))))
          (cv_if (cv_ispair cv_v)
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Num 0)
                   (cv$Pair
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv$Num 67)
                            (cv$Pair (cv$Num 111)
                               (cv$Pair (cv$Num 110)
                                  (cv$Pair (cv$Num 115)
                                     (cv$Pair (cv$Num 116)
                                        (cv$Pair (cv$Num 67)
                                           (cv$Pair (cv$Num 111)
                                              (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 115) (cv$Num 0)))))))))))
                      (cv$Pair (cv_presLang_num_to_display (cv_fst (cv_snd cv_v)))
                         (cv$Pair (cv$Pair (cv$Num 2) (cv_presLang_const_to_display_list (cv_snd (cv_snd cv_v))))
                            (cv$Num 0)))))) (cv$Num 0)))) ∧
  ∀cv_v.
    cv_presLang_const_to_display_list cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair (cv_presLang_const_to_display (cv_fst cv_v)) (cv_presLang_const_to_display_list (cv_snd cv_v)))
      (cv$Num 0) -/
mutual
def cv_presLang_const_to_display : cv → cv
  | cv_v =>
    if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
      cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 67)
                  (cv.Pair (cv.Num 111)
                    (cv.Pair (cv.Num 110)
                      (cv.Pair (cv.Num 115)
                        (cv.Pair (cv.Num 116)
                          (cv.Pair (cv.Num 87)
                            (cv.Pair (cv.Num 111)
                              (cv.Pair (cv.Num 114)
                                (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 54) (cv.Pair (cv.Num 52) (cv.Num 0)))))))))))))
              (cv.Pair (cv_presLang_word_to_display (cv_snd cv_v)) (cv.Num 0)))))
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 67)
                  (cv.Pair (cv.Num 111)
                    (cv.Pair (cv.Num 110)
                      (cv.Pair (cv.Num 115)
                        (cv.Pair (cv.Num 116)
                          (cv.Pair (cv.Num 83) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 114) (cv.Num 0))))))))))
              (cv.Pair
                (cv.Pair (cv.Num 1)
                  (cv_mlstring_concat
                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 34) (cv.Num 0)))
                      (cv.Pair (cv_snd cv_v)
                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 34) (cv.Num 0))) (cv.Num 0))))))
                (cv.Num 0)))))
    else
      if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
        cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 67)
                  (cv.Pair (cv.Num 111)
                    (cv.Pair (cv.Num 110)
                      (cv.Pair (cv.Num 115)
                        (cv.Pair (cv.Num 116)
                          (cv.Pair (cv.Num 73) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 116) (cv.Num 0))))))))))
              (cv.Pair (cv_presLang_int_to_display (cv_snd cv_v)) (cv.Num 0))))
      else
        if h : c2b (cv_ispair cv_v) then
          cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 67)
                    (cv.Pair (cv.Num 111)
                      (cv.Pair (cv.Num 110)
                        (cv.Pair (cv.Num 115)
                          (cv.Pair (cv.Num 116)
                            (cv.Pair (cv.Num 67)
                              (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 115) (cv.Num 0)))))))))))
                (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd cv_v)))
                  (cv.Pair (cv.Pair (cv.Num 2) (cv_presLang_const_to_display_list (cv_snd (cv_snd cv_v)))) (cv.Num 0)))))
        else cv.Num 0
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_presLang_const_to_display_list : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      cv.Pair (cv_presLang_const_to_display (cv_fst cv_v)) (cv_presLang_const_to_display_list (cv_snd cv_v))
    else cv.Num 0
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_ns cv_op.
    cv_presLang_clos_op_to_display cv_ns cv_op =
    cv_if (cv_ispair cv_op)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_op))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_op))
            (cv_if (cv_lt (cv$Num 6) (cv_fst cv_op)) (cv_presLang_thunk_op_to_display (cv_snd cv_op))
               (cv_if (cv_ispair (cv_snd cv_op))
                  (cv_if (cv_lt (cv$Num 13) (cv_fst (cv_snd cv_op)))
                     (cv_if (cv_lt (cv$Num 19) (cv_fst (cv_snd cv_op)))
                        (cv_if (cv_lt (cv$Num 23) (cv_fst (cv_snd cv_op)))
                           (cv_presLang_item_with_nums
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 77)
                                    (cv$Pair (cv$Num 117)
                                       (cv$Pair (cv$Num 116)
                                          (cv$Pair (cv$Num 67)
                                             (cv$Pair (cv$Num 111)
                                                (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 115) (cv$Num 0)))))))))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_op)))
                                 (cv$Pair (cv_snd (cv_snd (cv_snd cv_op))) (cv$Num 0))))
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 66)
                                          (cv$Pair (cv$Num 111)
                                             (cv$Pair (cv$Num 117)
                                                (cv$Pair (cv$Num 110)
                                                   (cv$Pair (cv$Num 100)
                                                      (cv$Pair (cv$Num 115)
                                                         (cv$Pair (cv$Num 67)
                                                            (cv$Pair (cv$Num 104)
                                                               (cv$Pair (cv$Num 101)
                                                                  (cv$Pair (cv$Num 99)
                                                                     (cv$Pair (cv$Num 107)
                                                                        (cv$Pair (cv$Num 66)
                                                                           (cv$Pair (cv$Num 121)
                                                                              (cv$Pair (cv$Num 116)
                                                                                 (cv$Pair (cv$Num 101) (cv$Num 0)))))))))))))))))
                                    (cv$Pair (cv_presLang_bool_to_display (cv_snd (cv_snd cv_op))) (cv$Num 0))))))
                        (cv_if (cv_lt (cv$Num 14) (cv_fst (cv_snd cv_op)))
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 83)
                                          (cv$Pair (cv$Num 116)
                                             (cv$Pair (cv$Num 114)
                                                (cv$Pair (cv$Num 105)
                                                   (cv$Pair (cv$Num 110)
                                                      (cv$Pair (cv$Num 103)
                                                         (cv$Pair (cv$Num 67)
                                                            (cv$Pair (cv$Num 109) (cv$Pair (cv$Num 112) (cv$Num 0)))))))))))
                                    (cv$Pair (cv_presLang_bool_to_display (cv_fst (cv_snd (cv_snd cv_op))))
                                       (cv$Pair (cv_presLang_opb_to_display (cv_snd (cv_snd (cv_snd cv_op)))) (cv$Num 0))))))
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 67)
                                          (cv$Pair (cv$Num 111)
                                             (cv$Pair (cv$Num 112)
                                                (cv$Pair (cv$Num 121)
                                                   (cv$Pair (cv$Num 66)
                                                      (cv$Pair (cv$Num 121)
                                                         (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 101) (cv$Num 0))))))))))
                                    (cv$Pair (cv_presLang_bool_to_display (cv_snd (cv_snd cv_op))) (cv$Num 0)))))))
                     (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_op)))
                        (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_op)))
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 67)
                                          (cv$Pair (cv$Num 111)
                                             (cv$Pair (cv$Num 112)
                                                (cv$Pair (cv$Num 121)
                                                   (cv$Pair (cv$Num 87)
                                                      (cv$Pair (cv$Num 111)
                                                         (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 100) (cv$Num 0))))))))))
                                    (cv$Pair (cv_presLang_bool_to_display (cv_snd (cv_snd cv_op))) (cv$Num 0)))))
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 83)
                                          (cv$Pair (cv$Num 99)
                                             (cv$Pair (cv$Num 97)
                                                (cv$Pair (cv$Num 110)
                                                   (cv$Pair (cv$Num 66)
                                                      (cv$Pair (cv$Num 121)
                                                         (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 101) (cv$Num 0))))))))))
                                    (cv$Pair (cv_presLang_bool_to_display (cv_snd (cv_snd cv_op))) (cv$Num 0))))))
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 82)
                                       (cv$Pair (cv$Num 101)
                                          (cv$Pair (cv$Num 102)
                                             (cv$Pair (cv$Num 66)
                                                (cv$Pair (cv$Num 121)
                                                   (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 101) (cv$Num 0)))))))))
                                 (cv$Pair (cv_presLang_bool_to_display (cv_snd (cv_snd cv_op))) (cv$Num 0)))))))
                  (cv_if (cv_lt (cv$Num 11) (cv_snd cv_op))
                     (cv_if (cv_lt (cv$Num 18) (cv_snd cv_op))
                        (cv_if (cv_lt (cv$Num 22) (cv_snd cv_op))
                           (cv_if (cv_lt (cv$Num 25) (cv_snd cv_op))
                              (cv_if (cv_lt (cv$Num 26) (cv_snd cv_op))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 67)
                                          (cv$Pair (cv$Num 111)
                                             (cv$Pair (cv$Num 110)
                                                (cv$Pair (cv$Num 102)
                                                   (cv$Pair (cv$Num 105)
                                                      (cv$Pair (cv$Num 103)
                                                         (cv$Pair (cv$Num 71) (cv$Pair (cv$Num 67) (cv$Num 0)))))))))))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 70)
                                          (cv$Pair (cv$Num 105)
                                             (cv$Pair (cv$Num 110)
                                                (cv$Pair (cv$Num 97)
                                                   (cv$Pair (cv$Num 108)
                                                      (cv$Pair (cv$Num 105)
                                                         (cv$Pair (cv$Num 115)
                                                            (cv$Pair (cv$Num 101)
                                                               (cv$Pair (cv$Num 67)
                                                                  (cv$Pair (cv$Num 111)
                                                                     (cv$Pair (cv$Num 110)
                                                                        (cv$Pair (cv$Num 115) (cv$Num 0))))))))))))))))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 85)
                                       (cv$Pair (cv$Num 112)
                                          (cv$Pair (cv$Num 100)
                                             (cv$Pair (cv$Num 97)
                                                (cv$Pair (cv$Num 116)
                                                   (cv$Pair (cv$Num 101)
                                                      (cv$Pair (cv$Num 67)
                                                         (cv$Pair (cv$Num 111)
                                                            (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 115) (cv$Num 0))))))))))))))
                           (cv_if (cv_lt (cv$Num 20) (cv_snd cv_op))
                              (cv_if (cv_lt (cv$Num 21) (cv_snd cv_op))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 66)
                                          (cv$Pair (cv$Num 111)
                                             (cv$Pair (cv$Num 117)
                                                (cv$Pair (cv$Num 110)
                                                   (cv$Pair (cv$Num 100)
                                                      (cv$Pair (cv$Num 115)
                                                         (cv$Pair (cv$Num 67)
                                                            (cv$Pair (cv$Num 104)
                                                               (cv$Pair (cv$Num 101)
                                                                  (cv$Pair (cv$Num 99)
                                                                     (cv$Pair (cv$Num 107)
                                                                        (cv$Pair (cv$Num 66)
                                                                           (cv$Pair (cv$Num 105)
                                                                              (cv$Pair (cv$Num 116) (cv$Num 0)))))))))))))))))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 66)
                                          (cv$Pair (cv$Num 111)
                                             (cv$Pair (cv$Num 117)
                                                (cv$Pair (cv$Num 110)
                                                   (cv$Pair (cv$Num 100)
                                                      (cv$Pair (cv$Num 115)
                                                         (cv$Pair (cv$Num 67)
                                                            (cv$Pair (cv$Num 104)
                                                               (cv$Pair (cv$Num 101)
                                                                  (cv$Pair (cv$Num 99)
                                                                     (cv$Pair (cv$Num 107)
                                                                        (cv$Pair (cv$Num 65)
                                                                           (cv$Pair (cv$Num 114)
                                                                              (cv$Pair (cv$Num 114)
                                                                                 (cv$Pair (cv$Num 97)
                                                                                    (cv$Pair (cv$Num 121) (cv$Num 0))))))))))))))))))))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 88)
                                       (cv$Pair (cv$Num 111)
                                          (cv$Pair (cv$Num 114)
                                             (cv$Pair (cv$Num 66)
                                                (cv$Pair (cv$Num 121)
                                                   (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 101) (cv$Num 0))))))))))))
                        (cv_if (cv_lt (cv$Num 15) (cv_snd cv_op))
                           (cv_if (cv_lt (cv$Num 16) (cv_snd cv_op))
                              (cv_if (cv_lt (cv$Num 17) (cv_snd cv_op))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 68)
                                          (cv$Pair (cv$Num 101)
                                             (cv$Pair (cv$Num 114)
                                                (cv$Pair (cv$Num 101)
                                                   (cv$Pair (cv$Num 102)
                                                      (cv$Pair (cv$Num 66)
                                                         (cv$Pair (cv$Num 121)
                                                            (cv$Pair (cv$Num 116)
                                                               (cv$Pair (cv$Num 101)
                                                                  (cv$Pair (cv$Num 86)
                                                                     (cv$Pair (cv$Num 101)
                                                                        (cv$Pair (cv$Num 99) (cv$Num 0)))))))))))))))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 76)
                                          (cv$Pair (cv$Num 101)
                                             (cv$Pair (cv$Num 110)
                                                (cv$Pair (cv$Num 103)
                                                   (cv$Pair (cv$Num 116)
                                                      (cv$Pair (cv$Num 104)
                                                         (cv$Pair (cv$Num 66)
                                                            (cv$Pair (cv$Num 121)
                                                               (cv$Pair (cv$Num 116)
                                                                  (cv$Pair (cv$Num 101)
                                                                     (cv$Pair (cv$Num 86)
                                                                        (cv$Pair (cv$Num 101)
                                                                           (cv$Pair (cv$Num 99) (cv$Num 0)))))))))))))))))
                              (cv$Pair (cv$Num 1)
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
                           (cv_if (cv_lt (cv$Num 12) (cv_snd cv_op))
                              (cv$Pair (cv$Num 1)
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
                                                                  (cv$Pair (cv$Num 116)
                                                                     (cv$Pair (cv$Num 101) (cv$Num 0)))))))))))))))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 67)
                                       (cv$Pair (cv$Num 111)
                                          (cv$Pair (cv$Num 110)
                                             (cv$Pair (cv$Num 99)
                                                (cv$Pair (cv$Num 97)
                                                   (cv$Pair (cv$Num 116)
                                                      (cv$Pair (cv$Num 66)
                                                         (cv$Pair (cv$Num 121)
                                                            (cv$Pair (cv$Num 116)
                                                               (cv$Pair (cv$Num 101)
                                                                  (cv$Pair (cv$Num 86)
                                                                     (cv$Pair (cv$Num 101)
                                                                        (cv$Pair (cv$Num 99) (cv$Num 0)))))))))))))))))))
                     (cv_if (cv_lt (cv$Num 4) (cv_snd cv_op))
                        (cv_if (cv_lt (cv$Num 8) (cv_snd cv_op))
                           (cv_if (cv_lt (cv$Num 9) (cv_snd cv_op))
                              (cv_if (cv_lt (cv$Num 10) (cv_snd cv_op))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 85)
                                          (cv$Pair (cv$Num 112)
                                             (cv$Pair (cv$Num 100)
                                                (cv$Pair (cv$Num 97)
                                                   (cv$Pair (cv$Num 116)
                                                      (cv$Pair (cv$Num 101)
                                                         (cv$Pair (cv$Num 66)
                                                            (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 116) (cv$Num 0))))))))))))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 68)
                                          (cv$Pair (cv$Num 101)
                                             (cv$Pair (cv$Num 114)
                                                (cv$Pair (cv$Num 101)
                                                   (cv$Pair (cv$Num 102)
                                                      (cv$Pair (cv$Num 66)
                                                         (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 116) (cv$Num 0))))))))))))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 85)
                                       (cv$Pair (cv$Num 112)
                                          (cv$Pair (cv$Num 100)
                                             (cv$Pair (cv$Num 97)
                                                (cv$Pair (cv$Num 116)
                                                   (cv$Pair (cv$Num 101)
                                                      (cv$Pair (cv$Num 66)
                                                         (cv$Pair (cv$Num 121)
                                                            (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 101) (cv$Num 0))))))))))))))
                           (cv_if (cv_lt (cv$Num 6) (cv_snd cv_op))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 68)
                                       (cv$Pair (cv$Num 101)
                                          (cv$Pair (cv$Num 114)
                                             (cv$Pair (cv$Num 101)
                                                (cv$Pair (cv$Num 102)
                                                   (cv$Pair (cv$Num 66)
                                                      (cv$Pair (cv$Num 121)
                                                         (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 101) (cv$Num 0))))))))))))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 82)
                                       (cv$Pair (cv$Num 101)
                                          (cv$Pair (cv$Num 102)
                                             (cv$Pair (cv$Num 65)
                                                (cv$Pair (cv$Num 114)
                                                   (cv$Pair (cv$Num 114)
                                                      (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 121) (cv$Num 0)))))))))))))
                        (cv_if (cv_lt (cv$Num 1) (cv_snd cv_op))
                           (cv_if (cv_lt (cv$Num 2) (cv_snd cv_op))
                              (cv_if (cv_lt (cv$Num 3) (cv_snd cv_op))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 76)
                                          (cv$Pair (cv$Num 101)
                                             (cv$Pair (cv$Num 110)
                                                (cv$Pair (cv$Num 103)
                                                   (cv$Pair (cv$Num 116)
                                                      (cv$Pair (cv$Num 104)
                                                         (cv$Pair (cv$Num 66)
                                                            (cv$Pair (cv$Num 121)
                                                               (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 101) (cv$Num 0)))))))))))))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 76)
                                          (cv$Pair (cv$Num 101)
                                             (cv$Pair (cv$Num 110)
                                                (cv$Pair (cv$Num 103)
                                                   (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 104) (cv$Num 0))))))))))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 69) (cv$Pair (cv$Num 108) (cv$Num 0))))))
                           (cv_if (cv_lt (cv$Num 0) (cv_snd cv_op))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 85)
                                       (cv$Pair (cv$Num 112)
                                          (cv$Pair (cv$Num 100)
                                             (cv$Pair (cv$Num 97)
                                                (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 101) (cv$Num 0)))))))))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 82) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 102) (cv$Num 0))))))))))))
            (cv_if (cv_lt (cv$Num 4) (cv_fst cv_op))
               (cv_if (cv_ispair (cv_snd cv_op))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_op)))
                     (cv_presLang_item_with_num
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 83)
                              (cv$Pair (cv$Num 101)
                                 (cv$Pair (cv$Num 116)
                                    (cv$Pair (cv$Num 71)
                                       (cv$Pair (cv$Num 108)
                                          (cv$Pair (cv$Num 111)
                                             (cv$Pair (cv$Num 98)
                                                (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Num 0)))))))))))
                        (cv_snd (cv_snd cv_op)))
                     (cv_presLang_item_with_num
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 71)
                              (cv$Pair (cv$Num 108)
                                 (cv$Pair (cv$Num 111)
                                    (cv$Pair (cv$Num 98) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Num 0))))))))
                        (cv_snd (cv_snd cv_op))))
                  (cv_if (cv_lt (cv$Num 2) (cv_snd cv_op))
                     (cv_if (cv_lt (cv$Num 3) (cv_snd cv_op))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 83)
                                 (cv$Pair (cv$Num 101)
                                    (cv$Pair (cv$Num 116)
                                       (cv$Pair (cv$Num 71)
                                          (cv$Pair (cv$Num 108)
                                             (cv$Pair (cv$Num 111)
                                                (cv$Pair (cv$Num 98)
                                                   (cv$Pair (cv$Num 97)
                                                      (cv$Pair (cv$Num 108)
                                                         (cv$Pair (cv$Num 115)
                                                            (cv$Pair (cv$Num 80)
                                                               (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 114) (cv$Num 0))))))))))))))))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 71)
                                 (cv$Pair (cv$Num 108)
                                    (cv$Pair (cv$Num 111)
                                       (cv$Pair (cv$Num 98)
                                          (cv$Pair (cv$Num 97)
                                             (cv$Pair (cv$Num 108)
                                                (cv$Pair (cv$Num 115)
                                                   (cv$Pair (cv$Num 80)
                                                      (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 114) (cv$Num 0))))))))))))))
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 65)
                              (cv$Pair (cv$Num 108)
                                 (cv$Pair (cv$Num 108)
                                    (cv$Pair (cv$Num 111)
                                       (cv$Pair (cv$Num 99)
                                          (cv$Pair (cv$Num 71)
                                             (cv$Pair (cv$Num 108)
                                                (cv$Pair (cv$Num 111)
                                                   (cv$Pair (cv$Num 98)
                                                      (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Num 0))))))))))))))))
               (cv_if (cv_ispair (cv_snd cv_op))
                  (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_op)))
                     (cv_if (cv_lt (cv$Num 10) (cv_fst (cv_snd cv_op)))
                        (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_snd cv_op)))
                           (cv_if (cv_lt (cv$Num 16) (cv_fst (cv_snd cv_op)))
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 66)
                                             (cv$Pair (cv$Num 117)
                                                (cv$Pair (cv$Num 105)
                                                   (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 100) (cv$Num 0)))))))
                                       (cv_MAP_const_part_to_display (cv_snd (cv_snd cv_op))))))
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 69)
                                             (cv$Pair (cv$Num 113)
                                                (cv$Pair (cv$Num 117)
                                                   (cv$Pair (cv$Num 97)
                                                      (cv$Pair (cv$Num 108)
                                                         (cv$Pair (cv$Num 67)
                                                            (cv$Pair (cv$Num 111)
                                                               (cv$Pair (cv$Num 110)
                                                                  (cv$Pair (cv$Num 115)
                                                                     (cv$Pair (cv$Num 116) (cv$Num 0))))))))))))
                                       (cv$Pair (cv_presLang_const_part_to_display (cv_snd (cv_snd cv_op))) (cv$Num 0))))))
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 67)
                                          (cv$Pair (cv$Num 111)
                                             (cv$Pair (cv$Num 110)
                                                (cv$Pair (cv$Num 115)
                                                   (cv$Pair (cv$Num 116)
                                                      (cv$Pair (cv$Num 97)
                                                         (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 116) (cv$Num 0))))))))))
                                    (cv$Pair (cv_presLang_const_to_display (cv_snd (cv_snd cv_op))) (cv$Num 0))))))
                        (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_op)))
                           (cv_if (cv_lt (cv$Num 9) (cv_fst (cv_snd cv_op)))
                              (cv_presLang_item_with_num
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 70)
                                       (cv$Pair (cv$Num 114)
                                          (cv$Pair (cv$Num 111)
                                             (cv$Pair (cv$Num 109)
                                                (cv$Pair (cv$Num 76)
                                                   (cv$Pair (cv$Num 105)
                                                      (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 116) (cv$Num 0))))))))))
                                 (cv_snd (cv_snd cv_op)))
                              (cv_presLang_item_with_num
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 67)
                                       (cv$Pair (cv$Num 111)
                                          (cv$Pair (cv$Num 110)
                                             (cv$Pair (cv$Num 115)
                                                (cv$Pair (cv$Num 69)
                                                   (cv$Pair (cv$Num 120)
                                                      (cv$Pair (cv$Num 116)
                                                         (cv$Pair (cv$Num 101)
                                                            (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 100) (cv$Num 0))))))))))))
                                 (cv_snd (cv_snd cv_op))))
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 66)
                                          (cv$Pair (cv$Num 111)
                                             (cv$Pair (cv$Num 111)
                                                (cv$Pair (cv$Num 108)
                                                   (cv$Pair (cv$Num 84)
                                                      (cv$Pair (cv$Num 101)
                                                         (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 116) (cv$Num 0))))))))))
                                    (cv$Pair (cv_presLang_test_to_display (cv_snd (cv_snd cv_op))) (cv$Num 0)))))))
                     (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_op)))
                        (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_op)))
                           (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_op)))
                              (cv_presLang_item_with_num
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 84)
                                       (cv$Pair (cv$Num 97)
                                          (cv$Pair (cv$Num 103) (cv$Pair (cv$Num 69) (cv$Pair (cv$Num 113) (cv$Num 0)))))))
                                 (cv_snd (cv_snd cv_op)))
                              (cv_presLang_item_with_num
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 76)
                                       (cv$Pair (cv$Num 101)
                                          (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 69) (cv$Pair (cv$Num 113) (cv$Num 0)))))))
                                 (cv_snd (cv_snd cv_op))))
                           (cv_presLang_item_with_nums
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 84)
                                    (cv$Pair (cv$Num 97)
                                       (cv$Pair (cv$Num 103)
                                          (cv$Pair (cv$Num 76)
                                             (cv$Pair (cv$Num 101)
                                                (cv$Pair (cv$Num 110)
                                                   (cv$Pair (cv$Num 69) (cv$Pair (cv$Num 113) (cv$Num 0))))))))))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_op)))
                                 (cv$Pair (cv_snd (cv_snd (cv_snd cv_op))) (cv$Num 0)))))
                        (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_op)))
                           (cv_presLang_item_with_num
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 69)
                                    (cv$Pair (cv$Num 108)
                                       (cv$Pair (cv$Num 101)
                                          (cv$Pair (cv$Num 109) (cv$Pair (cv$Num 65) (cv$Pair (cv$Num 116) (cv$Num 0))))))))
                              (cv_snd (cv_snd cv_op)))
                           (cv_presLang_item_with_num
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 67)
                                    (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 115) (cv$Num 0))))))
                              (cv_snd (cv_snd cv_op))))))
                  (cv_if (cv_lt (cv$Num 8) (cv_snd cv_op))
                     (cv_if (cv_lt (cv$Num 13) (cv_snd cv_op))
                        (cv_if (cv_lt (cv$Num 14) (cv_snd cv_op))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 80)
                                    (cv$Pair (cv$Num 116)
                                       (cv$Pair (cv$Num 114)
                                          (cv$Pair (cv$Num 69)
                                             (cv$Pair (cv$Num 113)
                                                (cv$Pair (cv$Num 117)
                                                   (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Num 0)))))))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 80)
                                    (cv$Pair (cv$Num 111)
                                       (cv$Pair (cv$Num 108)
                                          (cv$Pair (cv$Num 121)
                                             (cv$Pair (cv$Num 67)
                                                (cv$Pair (cv$Num 111)
                                                   (cv$Pair (cv$Num 109)
                                                      (cv$Pair (cv$Num 112)
                                                         (cv$Pair (cv$Num 97)
                                                            (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 101) (cv$Num 0)))))))))))))))
                        (cv_if (cv_lt (cv$Num 11) (cv_snd cv_op))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 69)
                                    (cv$Pair (cv$Num 113)
                                       (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Num 0))))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 76)
                                    (cv$Pair (cv$Num 105)
                                       (cv$Pair (cv$Num 115)
                                          (cv$Pair (cv$Num 116)
                                             (cv$Pair (cv$Num 65)
                                                (cv$Pair (cv$Num 112)
                                                   (cv$Pair (cv$Num 112)
                                                      (cv$Pair (cv$Num 101)
                                                         (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 100) (cv$Num 0)))))))))))))))
                     (cv_if (cv_lt (cv$Num 5) (cv_snd cv_op))
                        (cv_if (cv_lt (cv$Num 7) (cv_snd cv_op))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 66)
                                    (cv$Pair (cv$Num 111)
                                       (cv$Pair (cv$Num 117)
                                          (cv$Pair (cv$Num 110)
                                             (cv$Pair (cv$Num 100)
                                                (cv$Pair (cv$Num 115)
                                                   (cv$Pair (cv$Num 67)
                                                      (cv$Pair (cv$Num 104)
                                                         (cv$Pair (cv$Num 101)
                                                            (cv$Pair (cv$Num 99)
                                                               (cv$Pair (cv$Num 107)
                                                                  (cv$Pair (cv$Num 66)
                                                                     (cv$Pair (cv$Num 108)
                                                                        (cv$Pair (cv$Num 111)
                                                                           (cv$Pair (cv$Num 99)
                                                                              (cv$Pair (cv$Num 107) (cv$Num 0)))))))))))))))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 66)
                                    (cv$Pair (cv$Num 111)
                                       (cv$Pair (cv$Num 111)
                                          (cv$Pair (cv$Num 108)
                                             (cv$Pair (cv$Num 78)
                                                (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 116) (cv$Num 0)))))))))))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 76)
                                 (cv$Pair (cv$Num 101)
                                    (cv$Pair (cv$Num 110)
                                       (cv$Pair (cv$Num 103)
                                          (cv$Pair (cv$Num 116)
                                             (cv$Pair (cv$Num 104)
                                                (cv$Pair (cv$Num 66)
                                                   (cv$Pair (cv$Num 108)
                                                      (cv$Pair (cv$Num 111)
                                                         (cv$Pair (cv$Num 99) (cv$Pair (cv$Num 107) (cv$Num 0)))))))))))))))))))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_op))
            (cv_if (cv_lt (cv$Num 2) (cv_fst cv_op))
               (cv_if (cv_ispair (cv_snd cv_op))
                  (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_op)))
                     (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_op)))
                        (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_snd cv_op)))
                           (cv_if (cv_lt (cv$Num 9) (cv_fst (cv_snd cv_op)))
                              (cv_presLang_fp_top_to_display (cv_snd (cv_snd cv_op)))
                              (cv_presLang_fp_bop_to_display (cv_snd (cv_snd cv_op))))
                           (cv_presLang_fp_uop_to_display (cv_snd (cv_snd cv_op))))
                        (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_op)))
                           (cv_presLang_fp_cmp_to_display (cv_snd (cv_snd cv_op)))
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 87)
                                          (cv$Pair (cv$Num 111)
                                             (cv$Pair (cv$Num 114)
                                                (cv$Pair (cv$Num 100)
                                                   (cv$Pair (cv$Num 70)
                                                      (cv$Pair (cv$Num 114)
                                                         (cv$Pair (cv$Num 111)
                                                            (cv$Pair (cv$Num 109)
                                                               (cv$Pair (cv$Num 87)
                                                                  (cv$Pair (cv$Num 111)
                                                                     (cv$Pair (cv$Num 114)
                                                                        (cv$Pair (cv$Num 100) (cv$Num 0))))))))))))))
                                    (cv$Pair (cv_presLang_bool_to_display (cv_snd (cv_snd cv_op))) (cv$Num 0)))))))
                     (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_op)))
                        (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_op)))
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 87)
                                          (cv$Pair (cv$Num 111)
                                             (cv$Pair (cv$Num 114)
                                                (cv$Pair (cv$Num 100)
                                                   (cv$Pair (cv$Num 84)
                                                      (cv$Pair (cv$Num 101)
                                                         (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 116) (cv$Num 0))))))))))
                                    (cv$Pair (cv_presLang_word_size_to_display (cv_fst (cv_snd (cv_snd cv_op))))
                                       (cv$Pair (cv_presLang_test_to_display (cv_snd (cv_snd (cv_snd cv_op))))
                                          (cv$Num 0))))))
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 87)
                                          (cv$Pair (cv$Num 111)
                                             (cv$Pair (cv$Num 114)
                                                (cv$Pair (cv$Num 100)
                                                   (cv$Pair (cv$Num 83)
                                                      (cv$Pair (cv$Num 104)
                                                         (cv$Pair (cv$Num 105)
                                                            (cv$Pair (cv$Num 102)
                                                               (cv$Pair (cv$Num 116)
                                                                  (cv$Pair (cv$Num 86)
                                                                     (cv$Pair (cv$Num 97)
                                                                        (cv$Pair (cv$Num 114) (cv$Num 0))))))))))))))
                                    (cv$Pair (cv_presLang_word_size_to_display (cv_fst (cv_snd (cv_snd cv_op))))
                                       (cv$Pair (cv_presLang_shift_to_display (cv_snd (cv_snd (cv_snd cv_op))))
                                          (cv$Num 0)))))))
                        (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_op)))
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 87)
                                          (cv$Pair (cv$Num 111)
                                             (cv$Pair (cv$Num 114)
                                                (cv$Pair (cv$Num 100)
                                                   (cv$Pair (cv$Num 83)
                                                      (cv$Pair (cv$Num 104)
                                                         (cv$Pair (cv$Num 105)
                                                            (cv$Pair (cv$Num 102) (cv$Pair (cv$Num 116) (cv$Num 0)))))))))))
                                    (cv$Pair (cv_presLang_word_size_to_display (cv_fst (cv_snd (cv_snd cv_op))))
                                       (cv$Pair (cv_presLang_shift_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv_op)))))
                                          (cv$Pair
                                             (cv_presLang_num_to_display (cv_snd (cv_snd (cv_snd (cv_snd cv_op)))))
                                             (cv$Num 0)))))))
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 87)
                                          (cv$Pair (cv$Num 111)
                                             (cv$Pair (cv$Num 114)
                                                (cv$Pair (cv$Num 100)
                                                   (cv$Pair (cv$Num 79) (cv$Pair (cv$Num 112) (cv$Num 0))))))))
                                    (cv$Pair (cv_presLang_word_size_to_display (cv_fst (cv_snd (cv_snd cv_op))))
                                       (cv$Pair (cv_presLang_opw_to_display (cv_snd (cv_snd (cv_snd cv_op)))) (cv$Num 0)))))))))
                  (cv_if (cv_lt (cv$Num 4) (cv_snd cv_op))
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 87)
                              (cv$Pair (cv$Num 111)
                                 (cv$Pair (cv$Num 114)
                                    (cv$Pair (cv$Num 100)
                                       (cv$Pair (cv$Num 84)
                                          (cv$Pair (cv$Num 111)
                                             (cv$Pair (cv$Num 73)
                                                (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 116) (cv$Num 0))))))))))))
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 87)
                              (cv$Pair (cv$Num 111)
                                 (cv$Pair (cv$Num 114)
                                    (cv$Pair (cv$Num 100)
                                       (cv$Pair (cv$Num 70)
                                          (cv$Pair (cv$Num 114)
                                             (cv$Pair (cv$Num 111)
                                                (cv$Pair (cv$Num 109)
                                                   (cv$Pair (cv$Num 73)
                                                      (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 116) (cv$Num 0))))))))))))))))
               (cv_if (cv_ispair (cv_snd cv_op))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_op)))
                     (cv_if (cv_lt (cv$Num 10) (cv_fst (cv_snd cv_op)))
                        (cv_if (cv_lt (cv$Num 4) (cv_snd (cv_snd cv_op)))
                           (cv_if (cv_lt (cv$Num 6) (cv_snd (cv_snd cv_op)))
                              (cv_if (cv_lt (cv$Num 7) (cv_snd (cv_snd cv_op)))
                                 (cv_if (cv_lt (cv$Num 8) (cv_snd (cv_snd cv_op)))
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 83)
                                             (cv$Pair (cv$Num 109)
                                                (cv$Pair (cv$Num 97)
                                                   (cv$Pair (cv$Num 108)
                                                      (cv$Pair (cv$Num 108)
                                                         (cv$Pair (cv$Num 69)
                                                            (cv$Pair (cv$Num 113)
                                                               (cv$Pair (cv$Num 117)
                                                                  (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Num 0)))))))))))))
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 83)
                                             (cv$Pair (cv$Num 109)
                                                (cv$Pair (cv$Num 97)
                                                   (cv$Pair (cv$Num 108)
                                                      (cv$Pair (cv$Num 108)
                                                         (cv$Pair (cv$Num 71)
                                                            (cv$Pair (cv$Num 114)
                                                               (cv$Pair (cv$Num 101)
                                                                  (cv$Pair (cv$Num 97)
                                                                     (cv$Pair (cv$Num 116)
                                                                        (cv$Pair (cv$Num 101)
                                                                           (cv$Pair (cv$Num 114)
                                                                              (cv$Pair (cv$Num 69)
                                                                                 (cv$Pair (cv$Num 113) (cv$Num 0))))))))))))))))))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 83)
                                          (cv$Pair (cv$Num 109)
                                             (cv$Pair (cv$Num 97)
                                                (cv$Pair (cv$Num 108)
                                                   (cv$Pair (cv$Num 108)
                                                      (cv$Pair (cv$Num 71)
                                                         (cv$Pair (cv$Num 114)
                                                            (cv$Pair (cv$Num 101)
                                                               (cv$Pair (cv$Num 97)
                                                                  (cv$Pair (cv$Num 116)
                                                                     (cv$Pair (cv$Num 101)
                                                                        (cv$Pair (cv$Num 114) (cv$Num 0))))))))))))))))
                              (cv_if (cv_lt (cv$Num 5) (cv_snd (cv_snd cv_op)))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 83)
                                          (cv$Pair (cv$Num 109)
                                             (cv$Pair (cv$Num 97)
                                                (cv$Pair (cv$Num 108)
                                                   (cv$Pair (cv$Num 108)
                                                      (cv$Pair (cv$Num 76)
                                                         (cv$Pair (cv$Num 101)
                                                            (cv$Pair (cv$Num 115)
                                                               (cv$Pair (cv$Num 115)
                                                                  (cv$Pair (cv$Num 69) (cv$Pair (cv$Num 113) (cv$Num 0))))))))))))))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 83)
                                          (cv$Pair (cv$Num 109)
                                             (cv$Pair (cv$Num 97)
                                                (cv$Pair (cv$Num 108)
                                                   (cv$Pair (cv$Num 108)
                                                      (cv$Pair (cv$Num 76)
                                                         (cv$Pair (cv$Num 101)
                                                            (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 115) (cv$Num 0))))))))))))))
                           (cv_if (cv_lt (cv$Num 1) (cv_snd (cv_snd cv_op)))
                              (cv_if (cv_lt (cv$Num 2) (cv_snd (cv_snd cv_op)))
                                 (cv_if (cv_lt (cv$Num 3) (cv_snd (cv_snd cv_op)))
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 83)
                                             (cv$Pair (cv$Num 109)
                                                (cv$Pair (cv$Num 97)
                                                   (cv$Pair (cv$Num 108)
                                                      (cv$Pair (cv$Num 108)
                                                         (cv$Pair (cv$Num 77)
                                                            (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 100) (cv$Num 0)))))))))))
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 83)
                                             (cv$Pair (cv$Num 109)
                                                (cv$Pair (cv$Num 97)
                                                   (cv$Pair (cv$Num 108)
                                                      (cv$Pair (cv$Num 108)
                                                         (cv$Pair (cv$Num 68)
                                                            (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 118) (cv$Num 0))))))))))))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 83)
                                          (cv$Pair (cv$Num 109)
                                             (cv$Pair (cv$Num 97)
                                                (cv$Pair (cv$Num 108)
                                                   (cv$Pair (cv$Num 108)
                                                      (cv$Pair (cv$Num 77)
                                                         (cv$Pair (cv$Num 117)
                                                            (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 116) (cv$Num 0)))))))))))))
                              (cv_if (cv_lt (cv$Num 0) (cv_snd (cv_snd cv_op)))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 83)
                                          (cv$Pair (cv$Num 109)
                                             (cv$Pair (cv$Num 97)
                                                (cv$Pair (cv$Num 108)
                                                   (cv$Pair (cv$Num 108)
                                                      (cv$Pair (cv$Num 83)
                                                         (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 98) (cv$Num 0)))))))))))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 83)
                                          (cv$Pair (cv$Num 109)
                                             (cv$Pair (cv$Num 97)
                                                (cv$Pair (cv$Num 108)
                                                   (cv$Pair (cv$Num 108)
                                                      (cv$Pair (cv$Num 65)
                                                         (cv$Pair (cv$Num 100) (cv$Pair (cv$Num 100) (cv$Num 0))))))))))))))
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 73)
                                       (cv$Pair (cv$Num 115)
                                          (cv$Pair (cv$Num 83)
                                             (cv$Pair (cv$Num 109)
                                                (cv$Pair (cv$Num 97)
                                                   (cv$Pair (cv$Num 108)
                                                      (cv$Pair (cv$Num 108)
                                                         (cv$Pair (cv$Num 110)
                                                            (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 109) (cv$Num 0))))))))))))
                                 (cv$Pair (cv_presLang_bool_to_display (cv_snd (cv_snd cv_op))) (cv$Num 0))))))
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 67)
                                    (cv$Pair (cv$Num 111)
                                       (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 116) (cv$Num 0)))))))
                              (cv$Pair (cv_presLang_int_to_display (cv_snd (cv_snd cv_op))) (cv$Num 0))))))
                  (cv_if (cv_lt (cv$Num 4) (cv_snd cv_op))
                     (cv_if (cv_lt (cv$Num 6) (cv_snd cv_op))
                        (cv_if (cv_lt (cv$Num 7) (cv_snd cv_op))
                           (cv_if (cv_lt (cv$Num 8) (cv_snd cv_op))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 71)
                                       (cv$Pair (cv$Num 114)
                                          (cv$Pair (cv$Num 101)
                                             (cv$Pair (cv$Num 97)
                                                (cv$Pair (cv$Num 116)
                                                   (cv$Pair (cv$Num 101)
                                                      (cv$Pair (cv$Num 114)
                                                         (cv$Pair (cv$Num 69) (cv$Pair (cv$Num 113) (cv$Num 0))))))))))))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 71)
                                       (cv$Pair (cv$Num 114)
                                          (cv$Pair (cv$Num 101)
                                             (cv$Pair (cv$Num 97)
                                                (cv$Pair (cv$Num 116)
                                                   (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 114) (cv$Num 0)))))))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 76)
                                    (cv$Pair (cv$Num 101)
                                       (cv$Pair (cv$Num 115)
                                          (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 69) (cv$Pair (cv$Num 113) (cv$Num 0))))))))))
                        (cv_if (cv_lt (cv$Num 5) (cv_snd cv_op))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 76)
                                    (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 115) (cv$Num 0)))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 77) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 100) (cv$Num 0))))))))
                     (cv_if (cv_lt (cv$Num 2) (cv_snd cv_op))
                        (cv_if (cv_lt (cv$Num 3) (cv_snd cv_op))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 68) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 118) (cv$Num 0))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 77)
                                    (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 116) (cv$Num 0))))))))
                        (cv_if (cv_lt (cv$Num 1) (cv_snd cv_op))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 83) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 98) (cv$Num 0))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 65) (cv$Pair (cv$Num 100) (cv$Pair (cv$Num 100) (cv$Num 0)))))))))))
            (cv_if (cv_lt (cv$Num 0) (cv_fst cv_op))
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 0)
                     (cv$Pair
                        (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 70) (cv$Pair (cv$Num 70) (cv$Pair (cv$Num 73) (cv$Num 0)))))
                        (cv$Pair (cv_presLang_string_imp (cv_snd cv_op)) (cv$Num 0)))))
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 0)
                     (cv$Pair
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 76)
                              (cv$Pair (cv$Num 97)
                                 (cv$Pair (cv$Num 98) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 108) (cv$Num 0)))))))
                        (cv$Pair
                           (cv$Pair (cv$Num 1) (cv_presLang_attach_name cv_ns (cv$Pair (cv$Num 1) (cv_snd cv_op))))
                           (cv$Num 0))))))))
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 73)
               (cv$Pair (cv$Num 110)
                  (cv$Pair (cv$Num 115)
                     (cv$Pair (cv$Num 116)
                        (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 108) (cv$Num 0)))))))))) -/
def cv_presLang_clos_op_to_display (cv_ns : cv) (cv_op : cv) : cv :=
  cv_if (cv_ispair cv_op)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_op))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_op))
        (cv_if (cv_lt (cv.Num 6) (cv_fst cv_op)) (cv_presLang_thunk_op_to_display (cv_snd cv_op))
          (cv_if (cv_ispair (cv_snd cv_op))
            (cv_if (cv_lt (cv.Num 13) (cv_fst (cv_snd cv_op)))
              (cv_if (cv_lt (cv.Num 19) (cv_fst (cv_snd cv_op)))
                (cv_if (cv_lt (cv.Num 23) (cv_fst (cv_snd cv_op)))
                  (cv_presLang_item_with_nums
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 77)
                        (cv.Pair (cv.Num 117)
                          (cv.Pair (cv.Num 116)
                            (cv.Pair (cv.Num 67)
                              (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 115) (cv.Num 0)))))))))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_op))) (cv.Pair (cv_snd (cv_snd (cv_snd cv_op))) (cv.Num 0))))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 66)
                            (cv.Pair (cv.Num 111)
                              (cv.Pair (cv.Num 117)
                                (cv.Pair (cv.Num 110)
                                  (cv.Pair (cv.Num 100)
                                    (cv.Pair (cv.Num 115)
                                      (cv.Pair (cv.Num 67)
                                        (cv.Pair (cv.Num 104)
                                          (cv.Pair (cv.Num 101)
                                            (cv.Pair (cv.Num 99)
                                              (cv.Pair (cv.Num 107)
                                                (cv.Pair (cv.Num 66)
                                                  (cv.Pair (cv.Num 121)
                                                    (cv.Pair (cv.Num 116)
                                                      (cv.Pair (cv.Num 101) (cv.Num 0)))))))))))))))))
                        (cv.Pair (cv_presLang_bool_to_display (cv_snd (cv_snd cv_op))) (cv.Num 0))))))
                (cv_if (cv_lt (cv.Num 14) (cv_fst (cv_snd cv_op)))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 83)
                            (cv.Pair (cv.Num 116)
                              (cv.Pair (cv.Num 114)
                                (cv.Pair (cv.Num 105)
                                  (cv.Pair (cv.Num 110)
                                    (cv.Pair (cv.Num 103)
                                      (cv.Pair (cv.Num 67)
                                        (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 112) (cv.Num 0)))))))))))
                        (cv.Pair (cv_presLang_bool_to_display (cv_fst (cv_snd (cv_snd cv_op))))
                          (cv.Pair (cv_presLang_opb_to_display (cv_snd (cv_snd (cv_snd cv_op)))) (cv.Num 0))))))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 67)
                            (cv.Pair (cv.Num 111)
                              (cv.Pair (cv.Num 112)
                                (cv.Pair (cv.Num 121)
                                  (cv.Pair (cv.Num 66)
                                    (cv.Pair (cv.Num 121)
                                      (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))
                        (cv.Pair (cv_presLang_bool_to_display (cv_snd (cv_snd cv_op))) (cv.Num 0)))))))
              (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_op)))
                (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_op)))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 67)
                            (cv.Pair (cv.Num 111)
                              (cv.Pair (cv.Num 112)
                                (cv.Pair (cv.Num 121)
                                  (cv.Pair (cv.Num 87)
                                    (cv.Pair (cv.Num 111)
                                      (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 100) (cv.Num 0))))))))))
                        (cv.Pair (cv_presLang_bool_to_display (cv_snd (cv_snd cv_op))) (cv.Num 0)))))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 83)
                            (cv.Pair (cv.Num 99)
                              (cv.Pair (cv.Num 97)
                                (cv.Pair (cv.Num 110)
                                  (cv.Pair (cv.Num 66)
                                    (cv.Pair (cv.Num 121)
                                      (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))
                        (cv.Pair (cv_presLang_bool_to_display (cv_snd (cv_snd cv_op))) (cv.Num 0))))))
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 82)
                          (cv.Pair (cv.Num 101)
                            (cv.Pair (cv.Num 102)
                              (cv.Pair (cv.Num 66)
                                (cv.Pair (cv.Num 121) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 101) (cv.Num 0)))))))))
                      (cv.Pair (cv_presLang_bool_to_display (cv_snd (cv_snd cv_op))) (cv.Num 0)))))))
            (cv_if (cv_lt (cv.Num 11) (cv_snd cv_op))
              (cv_if (cv_lt (cv.Num 18) (cv_snd cv_op))
                (cv_if (cv_lt (cv.Num 22) (cv_snd cv_op))
                  (cv_if (cv_lt (cv.Num 25) (cv_snd cv_op))
                    (cv_if (cv_lt (cv.Num 26) (cv_snd cv_op))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 67)
                            (cv.Pair (cv.Num 111)
                              (cv.Pair (cv.Num 110)
                                (cv.Pair (cv.Num 102)
                                  (cv.Pair (cv.Num 105)
                                    (cv.Pair (cv.Num 103) (cv.Pair (cv.Num 71) (cv.Pair (cv.Num 67) (cv.Num 0)))))))))))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 70)
                            (cv.Pair (cv.Num 105)
                              (cv.Pair (cv.Num 110)
                                (cv.Pair (cv.Num 97)
                                  (cv.Pair (cv.Num 108)
                                    (cv.Pair (cv.Num 105)
                                      (cv.Pair (cv.Num 115)
                                        (cv.Pair (cv.Num 101)
                                          (cv.Pair (cv.Num 67)
                                            (cv.Pair (cv.Num 111)
                                              (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 115) (cv.Num 0))))))))))))))))
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 85)
                          (cv.Pair (cv.Num 112)
                            (cv.Pair (cv.Num 100)
                              (cv.Pair (cv.Num 97)
                                (cv.Pair (cv.Num 116)
                                  (cv.Pair (cv.Num 101)
                                    (cv.Pair (cv.Num 67)
                                      (cv.Pair (cv.Num 111)
                                        (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 115) (cv.Num 0))))))))))))))
                  (cv_if (cv_lt (cv.Num 20) (cv_snd cv_op))
                    (cv_if (cv_lt (cv.Num 21) (cv_snd cv_op))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 66)
                            (cv.Pair (cv.Num 111)
                              (cv.Pair (cv.Num 117)
                                (cv.Pair (cv.Num 110)
                                  (cv.Pair (cv.Num 100)
                                    (cv.Pair (cv.Num 115)
                                      (cv.Pair (cv.Num 67)
                                        (cv.Pair (cv.Num 104)
                                          (cv.Pair (cv.Num 101)
                                            (cv.Pair (cv.Num 99)
                                              (cv.Pair (cv.Num 107)
                                                (cv.Pair (cv.Num 66)
                                                  (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 116) (cv.Num 0)))))))))))))))))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 66)
                            (cv.Pair (cv.Num 111)
                              (cv.Pair (cv.Num 117)
                                (cv.Pair (cv.Num 110)
                                  (cv.Pair (cv.Num 100)
                                    (cv.Pair (cv.Num 115)
                                      (cv.Pair (cv.Num 67)
                                        (cv.Pair (cv.Num 104)
                                          (cv.Pair (cv.Num 101)
                                            (cv.Pair (cv.Num 99)
                                              (cv.Pair (cv.Num 107)
                                                (cv.Pair (cv.Num 65)
                                                  (cv.Pair (cv.Num 114)
                                                    (cv.Pair (cv.Num 114)
                                                      (cv.Pair (cv.Num 97)
                                                        (cv.Pair (cv.Num 121) (cv.Num 0))))))))))))))))))))
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 88)
                          (cv.Pair (cv.Num 111)
                            (cv.Pair (cv.Num 114)
                              (cv.Pair (cv.Num 66)
                                (cv.Pair (cv.Num 121) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))))
                (cv_if (cv_lt (cv.Num 15) (cv_snd cv_op))
                  (cv_if (cv_lt (cv.Num 16) (cv_snd cv_op))
                    (cv_if (cv_lt (cv.Num 17) (cv_snd cv_op))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 68)
                            (cv.Pair (cv.Num 101)
                              (cv.Pair (cv.Num 114)
                                (cv.Pair (cv.Num 101)
                                  (cv.Pair (cv.Num 102)
                                    (cv.Pair (cv.Num 66)
                                      (cv.Pair (cv.Num 121)
                                        (cv.Pair (cv.Num 116)
                                          (cv.Pair (cv.Num 101)
                                            (cv.Pair (cv.Num 86)
                                              (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 99) (cv.Num 0)))))))))))))))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 76)
                            (cv.Pair (cv.Num 101)
                              (cv.Pair (cv.Num 110)
                                (cv.Pair (cv.Num 103)
                                  (cv.Pair (cv.Num 116)
                                    (cv.Pair (cv.Num 104)
                                      (cv.Pair (cv.Num 66)
                                        (cv.Pair (cv.Num 121)
                                          (cv.Pair (cv.Num 116)
                                            (cv.Pair (cv.Num 101)
                                              (cv.Pair (cv.Num 86)
                                                (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 99) (cv.Num 0)))))))))))))))))
                    (cv.Pair (cv.Num 1)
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
                  (cv_if (cv_lt (cv.Num 12) (cv_snd cv_op))
                    (cv.Pair (cv.Num 1)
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
                                            (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 101) (cv.Num 0)))))))))))))))
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 67)
                          (cv.Pair (cv.Num 111)
                            (cv.Pair (cv.Num 110)
                              (cv.Pair (cv.Num 99)
                                (cv.Pair (cv.Num 97)
                                  (cv.Pair (cv.Num 116)
                                    (cv.Pair (cv.Num 66)
                                      (cv.Pair (cv.Num 121)
                                        (cv.Pair (cv.Num 116)
                                          (cv.Pair (cv.Num 101)
                                            (cv.Pair (cv.Num 86)
                                              (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 99) (cv.Num 0)))))))))))))))))))
              (cv_if (cv_lt (cv.Num 4) (cv_snd cv_op))
                (cv_if (cv_lt (cv.Num 8) (cv_snd cv_op))
                  (cv_if (cv_lt (cv.Num 9) (cv_snd cv_op))
                    (cv_if (cv_lt (cv.Num 10) (cv_snd cv_op))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 85)
                            (cv.Pair (cv.Num 112)
                              (cv.Pair (cv.Num 100)
                                (cv.Pair (cv.Num 97)
                                  (cv.Pair (cv.Num 116)
                                    (cv.Pair (cv.Num 101)
                                      (cv.Pair (cv.Num 66)
                                        (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 116) (cv.Num 0))))))))))))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 68)
                            (cv.Pair (cv.Num 101)
                              (cv.Pair (cv.Num 114)
                                (cv.Pair (cv.Num 101)
                                  (cv.Pair (cv.Num 102)
                                    (cv.Pair (cv.Num 66)
                                      (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 116) (cv.Num 0))))))))))))
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 85)
                          (cv.Pair (cv.Num 112)
                            (cv.Pair (cv.Num 100)
                              (cv.Pair (cv.Num 97)
                                (cv.Pair (cv.Num 116)
                                  (cv.Pair (cv.Num 101)
                                    (cv.Pair (cv.Num 66)
                                      (cv.Pair (cv.Num 121)
                                        (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))))))
                  (cv_if (cv_lt (cv.Num 6) (cv_snd cv_op))
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 68)
                          (cv.Pair (cv.Num 101)
                            (cv.Pair (cv.Num 114)
                              (cv.Pair (cv.Num 101)
                                (cv.Pair (cv.Num 102)
                                  (cv.Pair (cv.Num 66)
                                    (cv.Pair (cv.Num 121)
                                      (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))))
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 82)
                          (cv.Pair (cv.Num 101)
                            (cv.Pair (cv.Num 102)
                              (cv.Pair (cv.Num 65)
                                (cv.Pair (cv.Num 114)
                                  (cv.Pair (cv.Num 114)
                                    (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 121) (cv.Num 0)))))))))))))
                (cv_if (cv_lt (cv.Num 1) (cv_snd cv_op))
                  (cv_if (cv_lt (cv.Num 2) (cv_snd cv_op))
                    (cv_if (cv_lt (cv.Num 3) (cv_snd cv_op))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 76)
                            (cv.Pair (cv.Num 101)
                              (cv.Pair (cv.Num 110)
                                (cv.Pair (cv.Num 103)
                                  (cv.Pair (cv.Num 116)
                                    (cv.Pair (cv.Num 104)
                                      (cv.Pair (cv.Num 66)
                                        (cv.Pair (cv.Num 121)
                                          (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 101) (cv.Num 0)))))))))))))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 76)
                            (cv.Pair (cv.Num 101)
                              (cv.Pair (cv.Num 110)
                                (cv.Pair (cv.Num 103) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 104) (cv.Num 0))))))))))
                    (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 69) (cv.Pair (cv.Num 108) (cv.Num 0))))))
                  (cv_if (cv_lt (cv.Num 0) (cv_snd cv_op))
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 85)
                          (cv.Pair (cv.Num 112)
                            (cv.Pair (cv.Num 100)
                              (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 101) (cv.Num 0)))))))))
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 82) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 102) (cv.Num 0))))))))))))
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_op))
          (cv_if (cv_ispair (cv_snd cv_op))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_op)))
              (cv_presLang_item_with_num
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 83)
                    (cv.Pair (cv.Num 101)
                      (cv.Pair (cv.Num 116)
                        (cv.Pair (cv.Num 71)
                          (cv.Pair (cv.Num 108)
                            (cv.Pair (cv.Num 111)
                              (cv.Pair (cv.Num 98) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Num 0)))))))))))
                (cv_snd (cv_snd cv_op)))
              (cv_presLang_item_with_num
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 71)
                    (cv.Pair (cv.Num 108)
                      (cv.Pair (cv.Num 111)
                        (cv.Pair (cv.Num 98) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Num 0))))))))
                (cv_snd (cv_snd cv_op))))
            (cv_if (cv_lt (cv.Num 2) (cv_snd cv_op))
              (cv_if (cv_lt (cv.Num 3) (cv_snd cv_op))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 83)
                      (cv.Pair (cv.Num 101)
                        (cv.Pair (cv.Num 116)
                          (cv.Pair (cv.Num 71)
                            (cv.Pair (cv.Num 108)
                              (cv.Pair (cv.Num 111)
                                (cv.Pair (cv.Num 98)
                                  (cv.Pair (cv.Num 97)
                                    (cv.Pair (cv.Num 108)
                                      (cv.Pair (cv.Num 115)
                                        (cv.Pair (cv.Num 80)
                                          (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 114) (cv.Num 0))))))))))))))))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 71)
                      (cv.Pair (cv.Num 108)
                        (cv.Pair (cv.Num 111)
                          (cv.Pair (cv.Num 98)
                            (cv.Pair (cv.Num 97)
                              (cv.Pair (cv.Num 108)
                                (cv.Pair (cv.Num 115)
                                  (cv.Pair (cv.Num 80)
                                    (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 114) (cv.Num 0))))))))))))))
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 65)
                    (cv.Pair (cv.Num 108)
                      (cv.Pair (cv.Num 108)
                        (cv.Pair (cv.Num 111)
                          (cv.Pair (cv.Num 99)
                            (cv.Pair (cv.Num 71)
                              (cv.Pair (cv.Num 108)
                                (cv.Pair (cv.Num 111)
                                  (cv.Pair (cv.Num 98)
                                    (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Num 0))))))))))))))))
          (cv_if (cv_ispair (cv_snd cv_op))
            (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_op)))
              (cv_if (cv_lt (cv.Num 10) (cv_fst (cv_snd cv_op)))
                (cv_if (cv_lt (cv.Num 12) (cv_fst (cv_snd cv_op)))
                  (cv_if (cv_lt (cv.Num 16) (cv_fst (cv_snd cv_op)))
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 66)
                              (cv.Pair (cv.Num 117)
                                (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 100) (cv.Num 0)))))))
                          (cv_MAP_const_part_to_display (cv_snd (cv_snd cv_op))))))
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 69)
                              (cv.Pair (cv.Num 113)
                                (cv.Pair (cv.Num 117)
                                  (cv.Pair (cv.Num 97)
                                    (cv.Pair (cv.Num 108)
                                      (cv.Pair (cv.Num 67)
                                        (cv.Pair (cv.Num 111)
                                          (cv.Pair (cv.Num 110)
                                            (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 116) (cv.Num 0))))))))))))
                          (cv.Pair (cv_presLang_const_part_to_display (cv_snd (cv_snd cv_op))) (cv.Num 0))))))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 67)
                            (cv.Pair (cv.Num 111)
                              (cv.Pair (cv.Num 110)
                                (cv.Pair (cv.Num 115)
                                  (cv.Pair (cv.Num 116)
                                    (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 116) (cv.Num 0))))))))))
                        (cv.Pair (cv_presLang_const_to_display (cv_snd (cv_snd cv_op))) (cv.Num 0))))))
                (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_op)))
                  (cv_if (cv_lt (cv.Num 9) (cv_fst (cv_snd cv_op)))
                    (cv_presLang_item_with_num
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 70)
                          (cv.Pair (cv.Num 114)
                            (cv.Pair (cv.Num 111)
                              (cv.Pair (cv.Num 109)
                                (cv.Pair (cv.Num 76)
                                  (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 116) (cv.Num 0))))))))))
                      (cv_snd (cv_snd cv_op)))
                    (cv_presLang_item_with_num
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 67)
                          (cv.Pair (cv.Num 111)
                            (cv.Pair (cv.Num 110)
                              (cv.Pair (cv.Num 115)
                                (cv.Pair (cv.Num 69)
                                  (cv.Pair (cv.Num 120)
                                    (cv.Pair (cv.Num 116)
                                      (cv.Pair (cv.Num 101)
                                        (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 100) (cv.Num 0))))))))))))
                      (cv_snd (cv_snd cv_op))))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 66)
                            (cv.Pair (cv.Num 111)
                              (cv.Pair (cv.Num 111)
                                (cv.Pair (cv.Num 108)
                                  (cv.Pair (cv.Num 84)
                                    (cv.Pair (cv.Num 101)
                                      (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 116) (cv.Num 0))))))))))
                        (cv.Pair (cv_presLang_test_to_display (cv_snd (cv_snd cv_op))) (cv.Num 0)))))))
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_op)))
                (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_op)))
                  (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_op)))
                    (cv_presLang_item_with_num
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 84)
                          (cv.Pair (cv.Num 97)
                            (cv.Pair (cv.Num 103) (cv.Pair (cv.Num 69) (cv.Pair (cv.Num 113) (cv.Num 0)))))))
                      (cv_snd (cv_snd cv_op)))
                    (cv_presLang_item_with_num
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 76)
                          (cv.Pair (cv.Num 101)
                            (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 69) (cv.Pair (cv.Num 113) (cv.Num 0)))))))
                      (cv_snd (cv_snd cv_op))))
                  (cv_presLang_item_with_nums
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 84)
                        (cv.Pair (cv.Num 97)
                          (cv.Pair (cv.Num 103)
                            (cv.Pair (cv.Num 76)
                              (cv.Pair (cv.Num 101)
                                (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 69) (cv.Pair (cv.Num 113) (cv.Num 0))))))))))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_op))) (cv.Pair (cv_snd (cv_snd (cv_snd cv_op))) (cv.Num 0)))))
                (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_op)))
                  (cv_presLang_item_with_num
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 69)
                        (cv.Pair (cv.Num 108)
                          (cv.Pair (cv.Num 101)
                            (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 65) (cv.Pair (cv.Num 116) (cv.Num 0))))))))
                    (cv_snd (cv_snd cv_op)))
                  (cv_presLang_item_with_num
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 67)
                        (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 115) (cv.Num 0))))))
                    (cv_snd (cv_snd cv_op))))))
            (cv_if (cv_lt (cv.Num 8) (cv_snd cv_op))
              (cv_if (cv_lt (cv.Num 13) (cv_snd cv_op))
                (cv_if (cv_lt (cv.Num 14) (cv_snd cv_op))
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 80)
                        (cv.Pair (cv.Num 116)
                          (cv.Pair (cv.Num 114)
                            (cv.Pair (cv.Num 69)
                              (cv.Pair (cv.Num 113)
                                (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Num 0)))))))))))
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 80)
                        (cv.Pair (cv.Num 111)
                          (cv.Pair (cv.Num 108)
                            (cv.Pair (cv.Num 121)
                              (cv.Pair (cv.Num 67)
                                (cv.Pair (cv.Num 111)
                                  (cv.Pair (cv.Num 109)
                                    (cv.Pair (cv.Num 112)
                                      (cv.Pair (cv.Num 97)
                                        (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 101) (cv.Num 0)))))))))))))))
                (cv_if (cv_lt (cv.Num 11) (cv_snd cv_op))
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 69)
                        (cv.Pair (cv.Num 113)
                          (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Num 0))))))))
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 76)
                        (cv.Pair (cv.Num 105)
                          (cv.Pair (cv.Num 115)
                            (cv.Pair (cv.Num 116)
                              (cv.Pair (cv.Num 65)
                                (cv.Pair (cv.Num 112)
                                  (cv.Pair (cv.Num 112)
                                    (cv.Pair (cv.Num 101)
                                      (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 100) (cv.Num 0)))))))))))))))
              (cv_if (cv_lt (cv.Num 5) (cv_snd cv_op))
                (cv_if (cv_lt (cv.Num 7) (cv_snd cv_op))
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 66)
                        (cv.Pair (cv.Num 111)
                          (cv.Pair (cv.Num 117)
                            (cv.Pair (cv.Num 110)
                              (cv.Pair (cv.Num 100)
                                (cv.Pair (cv.Num 115)
                                  (cv.Pair (cv.Num 67)
                                    (cv.Pair (cv.Num 104)
                                      (cv.Pair (cv.Num 101)
                                        (cv.Pair (cv.Num 99)
                                          (cv.Pair (cv.Num 107)
                                            (cv.Pair (cv.Num 66)
                                              (cv.Pair (cv.Num 108)
                                                (cv.Pair (cv.Num 111)
                                                  (cv.Pair (cv.Num 99)
                                                    (cv.Pair (cv.Num 107) (cv.Num 0)))))))))))))))))))
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 66)
                        (cv.Pair (cv.Num 111)
                          (cv.Pair (cv.Num 111)
                            (cv.Pair (cv.Num 108)
                              (cv.Pair (cv.Num 78) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 116) (cv.Num 0)))))))))))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 76)
                      (cv.Pair (cv.Num 101)
                        (cv.Pair (cv.Num 110)
                          (cv.Pair (cv.Num 103)
                            (cv.Pair (cv.Num 116)
                              (cv.Pair (cv.Num 104)
                                (cv.Pair (cv.Num 66)
                                  (cv.Pair (cv.Num 108)
                                    (cv.Pair (cv.Num 111)
                                      (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 107) (cv.Num 0)))))))))))))))))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_op))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_op))
          (cv_if (cv_ispair (cv_snd cv_op))
            (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_op)))
              (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_op)))
                (cv_if (cv_lt (cv.Num 8) (cv_fst (cv_snd cv_op)))
                  (cv_if (cv_lt (cv.Num 9) (cv_fst (cv_snd cv_op)))
                    (cv_presLang_fp_top_to_display (cv_snd (cv_snd cv_op)))
                    (cv_presLang_fp_bop_to_display (cv_snd (cv_snd cv_op))))
                  (cv_presLang_fp_uop_to_display (cv_snd (cv_snd cv_op))))
                (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_op)))
                  (cv_presLang_fp_cmp_to_display (cv_snd (cv_snd cv_op)))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 87)
                            (cv.Pair (cv.Num 111)
                              (cv.Pair (cv.Num 114)
                                (cv.Pair (cv.Num 100)
                                  (cv.Pair (cv.Num 70)
                                    (cv.Pair (cv.Num 114)
                                      (cv.Pair (cv.Num 111)
                                        (cv.Pair (cv.Num 109)
                                          (cv.Pair (cv.Num 87)
                                            (cv.Pair (cv.Num 111)
                                              (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 100) (cv.Num 0))))))))))))))
                        (cv.Pair (cv_presLang_bool_to_display (cv_snd (cv_snd cv_op))) (cv.Num 0)))))))
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_op)))
                (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_op)))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 87)
                            (cv.Pair (cv.Num 111)
                              (cv.Pair (cv.Num 114)
                                (cv.Pair (cv.Num 100)
                                  (cv.Pair (cv.Num 84)
                                    (cv.Pair (cv.Num 101)
                                      (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 116) (cv.Num 0))))))))))
                        (cv.Pair (cv_presLang_word_size_to_display (cv_fst (cv_snd (cv_snd cv_op))))
                          (cv.Pair (cv_presLang_test_to_display (cv_snd (cv_snd (cv_snd cv_op)))) (cv.Num 0))))))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 87)
                            (cv.Pair (cv.Num 111)
                              (cv.Pair (cv.Num 114)
                                (cv.Pair (cv.Num 100)
                                  (cv.Pair (cv.Num 83)
                                    (cv.Pair (cv.Num 104)
                                      (cv.Pair (cv.Num 105)
                                        (cv.Pair (cv.Num 102)
                                          (cv.Pair (cv.Num 116)
                                            (cv.Pair (cv.Num 86)
                                              (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 114) (cv.Num 0))))))))))))))
                        (cv.Pair (cv_presLang_word_size_to_display (cv_fst (cv_snd (cv_snd cv_op))))
                          (cv.Pair (cv_presLang_shift_to_display (cv_snd (cv_snd (cv_snd cv_op)))) (cv.Num 0)))))))
                (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_op)))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 87)
                            (cv.Pair (cv.Num 111)
                              (cv.Pair (cv.Num 114)
                                (cv.Pair (cv.Num 100)
                                  (cv.Pair (cv.Num 83)
                                    (cv.Pair (cv.Num 104)
                                      (cv.Pair (cv.Num 105)
                                        (cv.Pair (cv.Num 102) (cv.Pair (cv.Num 116) (cv.Num 0)))))))))))
                        (cv.Pair (cv_presLang_word_size_to_display (cv_fst (cv_snd (cv_snd cv_op))))
                          (cv.Pair (cv_presLang_shift_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv_op)))))
                            (cv.Pair (cv_presLang_num_to_display (cv_snd (cv_snd (cv_snd (cv_snd cv_op)))))
                              (cv.Num 0)))))))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 87)
                            (cv.Pair (cv.Num 111)
                              (cv.Pair (cv.Num 114)
                                (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 79) (cv.Pair (cv.Num 112) (cv.Num 0))))))))
                        (cv.Pair (cv_presLang_word_size_to_display (cv_fst (cv_snd (cv_snd cv_op))))
                          (cv.Pair (cv_presLang_opw_to_display (cv_snd (cv_snd (cv_snd cv_op)))) (cv.Num 0)))))))))
            (cv_if (cv_lt (cv.Num 4) (cv_snd cv_op))
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 87)
                    (cv.Pair (cv.Num 111)
                      (cv.Pair (cv.Num 114)
                        (cv.Pair (cv.Num 100)
                          (cv.Pair (cv.Num 84)
                            (cv.Pair (cv.Num 111)
                              (cv.Pair (cv.Num 73) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 116) (cv.Num 0))))))))))))
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 87)
                    (cv.Pair (cv.Num 111)
                      (cv.Pair (cv.Num 114)
                        (cv.Pair (cv.Num 100)
                          (cv.Pair (cv.Num 70)
                            (cv.Pair (cv.Num 114)
                              (cv.Pair (cv.Num 111)
                                (cv.Pair (cv.Num 109)
                                  (cv.Pair (cv.Num 73)
                                    (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 116) (cv.Num 0))))))))))))))))
          (cv_if (cv_ispair (cv_snd cv_op))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_op)))
              (cv_if (cv_lt (cv.Num 10) (cv_fst (cv_snd cv_op)))
                (cv_if (cv_lt (cv.Num 4) (cv_snd (cv_snd cv_op)))
                  (cv_if (cv_lt (cv.Num 6) (cv_snd (cv_snd cv_op)))
                    (cv_if (cv_lt (cv.Num 7) (cv_snd (cv_snd cv_op)))
                      (cv_if (cv_lt (cv.Num 8) (cv_snd (cv_snd cv_op)))
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 83)
                              (cv.Pair (cv.Num 109)
                                (cv.Pair (cv.Num 97)
                                  (cv.Pair (cv.Num 108)
                                    (cv.Pair (cv.Num 108)
                                      (cv.Pair (cv.Num 69)
                                        (cv.Pair (cv.Num 113)
                                          (cv.Pair (cv.Num 117)
                                            (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Num 0)))))))))))))
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 83)
                              (cv.Pair (cv.Num 109)
                                (cv.Pair (cv.Num 97)
                                  (cv.Pair (cv.Num 108)
                                    (cv.Pair (cv.Num 108)
                                      (cv.Pair (cv.Num 71)
                                        (cv.Pair (cv.Num 114)
                                          (cv.Pair (cv.Num 101)
                                            (cv.Pair (cv.Num 97)
                                              (cv.Pair (cv.Num 116)
                                                (cv.Pair (cv.Num 101)
                                                  (cv.Pair (cv.Num 114)
                                                    (cv.Pair (cv.Num 69)
                                                      (cv.Pair (cv.Num 113) (cv.Num 0))))))))))))))))))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 83)
                            (cv.Pair (cv.Num 109)
                              (cv.Pair (cv.Num 97)
                                (cv.Pair (cv.Num 108)
                                  (cv.Pair (cv.Num 108)
                                    (cv.Pair (cv.Num 71)
                                      (cv.Pair (cv.Num 114)
                                        (cv.Pair (cv.Num 101)
                                          (cv.Pair (cv.Num 97)
                                            (cv.Pair (cv.Num 116)
                                              (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 114) (cv.Num 0))))))))))))))))
                    (cv_if (cv_lt (cv.Num 5) (cv_snd (cv_snd cv_op)))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 83)
                            (cv.Pair (cv.Num 109)
                              (cv.Pair (cv.Num 97)
                                (cv.Pair (cv.Num 108)
                                  (cv.Pair (cv.Num 108)
                                    (cv.Pair (cv.Num 76)
                                      (cv.Pair (cv.Num 101)
                                        (cv.Pair (cv.Num 115)
                                          (cv.Pair (cv.Num 115)
                                            (cv.Pair (cv.Num 69) (cv.Pair (cv.Num 113) (cv.Num 0))))))))))))))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 83)
                            (cv.Pair (cv.Num 109)
                              (cv.Pair (cv.Num 97)
                                (cv.Pair (cv.Num 108)
                                  (cv.Pair (cv.Num 108)
                                    (cv.Pair (cv.Num 76)
                                      (cv.Pair (cv.Num 101)
                                        (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 115) (cv.Num 0))))))))))))))
                  (cv_if (cv_lt (cv.Num 1) (cv_snd (cv_snd cv_op)))
                    (cv_if (cv_lt (cv.Num 2) (cv_snd (cv_snd cv_op)))
                      (cv_if (cv_lt (cv.Num 3) (cv_snd (cv_snd cv_op)))
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 83)
                              (cv.Pair (cv.Num 109)
                                (cv.Pair (cv.Num 97)
                                  (cv.Pair (cv.Num 108)
                                    (cv.Pair (cv.Num 108)
                                      (cv.Pair (cv.Num 77)
                                        (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 100) (cv.Num 0)))))))))))
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 83)
                              (cv.Pair (cv.Num 109)
                                (cv.Pair (cv.Num 97)
                                  (cv.Pair (cv.Num 108)
                                    (cv.Pair (cv.Num 108)
                                      (cv.Pair (cv.Num 68)
                                        (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 118) (cv.Num 0))))))))))))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 83)
                            (cv.Pair (cv.Num 109)
                              (cv.Pair (cv.Num 97)
                                (cv.Pair (cv.Num 108)
                                  (cv.Pair (cv.Num 108)
                                    (cv.Pair (cv.Num 77)
                                      (cv.Pair (cv.Num 117)
                                        (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 116) (cv.Num 0)))))))))))))
                    (cv_if (cv_lt (cv.Num 0) (cv_snd (cv_snd cv_op)))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 83)
                            (cv.Pair (cv.Num 109)
                              (cv.Pair (cv.Num 97)
                                (cv.Pair (cv.Num 108)
                                  (cv.Pair (cv.Num 108)
                                    (cv.Pair (cv.Num 83) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 98) (cv.Num 0)))))))))))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 83)
                            (cv.Pair (cv.Num 109)
                              (cv.Pair (cv.Num 97)
                                (cv.Pair (cv.Num 108)
                                  (cv.Pair (cv.Num 108)
                                    (cv.Pair (cv.Num 65)
                                      (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 100) (cv.Num 0))))))))))))))
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 73)
                          (cv.Pair (cv.Num 115)
                            (cv.Pair (cv.Num 83)
                              (cv.Pair (cv.Num 109)
                                (cv.Pair (cv.Num 97)
                                  (cv.Pair (cv.Num 108)
                                    (cv.Pair (cv.Num 108)
                                      (cv.Pair (cv.Num 110)
                                        (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 109) (cv.Num 0))))))))))))
                      (cv.Pair (cv_presLang_bool_to_display (cv_snd (cv_snd cv_op))) (cv.Num 0))))))
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 0)
                  (cv.Pair
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 67)
                        (cv.Pair (cv.Num 111)
                          (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 116) (cv.Num 0)))))))
                    (cv.Pair (cv_presLang_int_to_display (cv_snd (cv_snd cv_op))) (cv.Num 0))))))
            (cv_if (cv_lt (cv.Num 4) (cv_snd cv_op))
              (cv_if (cv_lt (cv.Num 6) (cv_snd cv_op))
                (cv_if (cv_lt (cv.Num 7) (cv_snd cv_op))
                  (cv_if (cv_lt (cv.Num 8) (cv_snd cv_op))
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 71)
                          (cv.Pair (cv.Num 114)
                            (cv.Pair (cv.Num 101)
                              (cv.Pair (cv.Num 97)
                                (cv.Pair (cv.Num 116)
                                  (cv.Pair (cv.Num 101)
                                    (cv.Pair (cv.Num 114)
                                      (cv.Pair (cv.Num 69) (cv.Pair (cv.Num 113) (cv.Num 0))))))))))))
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 71)
                          (cv.Pair (cv.Num 114)
                            (cv.Pair (cv.Num 101)
                              (cv.Pair (cv.Num 97)
                                (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 114) (cv.Num 0)))))))))))
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 76)
                        (cv.Pair (cv.Num 101)
                          (cv.Pair (cv.Num 115)
                            (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 69) (cv.Pair (cv.Num 113) (cv.Num 0))))))))))
                (cv_if (cv_lt (cv.Num 5) (cv_snd cv_op))
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 76)
                        (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 115) (cv.Num 0)))))))
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 77) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 100) (cv.Num 0))))))))
              (cv_if (cv_lt (cv.Num 2) (cv_snd cv_op))
                (cv_if (cv_lt (cv.Num 3) (cv_snd cv_op))
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 68) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 118) (cv.Num 0))))))
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 77)
                        (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 116) (cv.Num 0))))))))
                (cv_if (cv_lt (cv.Num 1) (cv_snd cv_op))
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 83) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 98) (cv.Num 0))))))
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 65) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 100) (cv.Num 0)))))))))))
        (cv_if (cv_lt (cv.Num 0) (cv_fst cv_op))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 70) (cv.Pair (cv.Num 70) (cv.Pair (cv.Num 73) (cv.Num 0)))))
                (cv.Pair (cv_presLang_string_imp (cv_snd cv_op)) (cv.Num 0)))))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 76)
                    (cv.Pair (cv.Num 97)
                      (cv.Pair (cv.Num 98) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 108) (cv.Num 0)))))))
                (cv.Pair (cv.Pair (cv.Num 1) (cv_presLang_attach_name cv_ns (cv.Pair (cv.Num 1) (cv_snd cv_op))))
                  (cv.Num 0))))))))
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 73)
          (cv.Pair (cv.Num 110)
            (cv.Pair (cv.Num 115)
              (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 108) (cv.Num 0))))))))))

/- HOL4: (∀cv_v cv_prog cv_ns.
     cv_presLang_data_prog_to_display cv_v cv_ns cv_prog =
     cv_if (cv_lt (cv$Num 0) cv_v)
       (let
          cv0 = cv_sub cv_v (cv$Num 1)
        in
          cv_if (cv_ispair cv_prog)
            (cv_if (cv_lt (cv$Num 4) (cv_fst cv_prog))
               (cv_if (cv_lt (cv$Num 6) (cv_fst cv_prog))
                  (cv_if (cv_lt (cv$Num 7) (cv_fst cv_prog))
                     (cv_if (cv_lt (cv$Num 8) (cv_fst cv_prog))
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 102)
                                       (cv$Pair (cv$Num 111)
                                          (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 99) (cv$Pair (cv$Num 101) (cv$Num 0)))))))
                                 (cv$Pair
                                    (cv_if (cv_ispair (cv_fst (cv_snd cv_prog)))
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 115)
                                                      (cv$Pair (cv$Num 111)
                                                         (cv$Pair (cv$Num 109) (cv$Pair (cv$Num 101) (cv$Num 0))))))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair
                                                         (cv_presLang_num_to_display
                                                            (cv_fst (cv_snd (cv_fst (cv_snd cv_prog)))))
                                                         (cv$Pair
                                                            (cv_presLang_num_set_to_display
                                                               (cv_snd (cv_snd (cv_fst (cv_snd cv_prog))))) (cv$Num 0))))
                                                   (cv$Num 0)))))
                                       (cv_presLang_empty_item
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 110)
                                                (cv$Pair (cv$Num 111)
                                                   (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 101) (cv$Num 0))))))))
                                    (cv$Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd cv_prog))))
                                       (cv$Pair (cv_presLang_num_to_display (cv_snd (cv_snd (cv_snd cv_prog))))
                                          (cv$Num 0)))))))
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 114)
                                       (cv$Pair (cv$Num 101)
                                          (cv$Pair (cv$Num 116)
                                             (cv$Pair (cv$Num 117)
                                                (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 110) (cv$Num 0))))))))
                                 (cv$Pair (cv$Pair (cv$Num 2) (cv_MAP_num_to_display (cv_snd cv_prog))) (cv$Num 0))))))
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 114)
                                    (cv$Pair (cv$Num 97)
                                       (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 101) (cv$Num 0)))))))
                              (cv$Pair (cv_presLang_num_to_display (cv_snd cv_prog)) (cv$Num 0))))))
                  (cv_if (cv_lt (cv$Num 5) (cv_fst cv_prog))
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 109)
                                    (cv$Pair (cv$Num 97)
                                       (cv$Pair (cv$Num 107)
                                          (cv$Pair (cv$Num 101)
                                             (cv$Pair (cv$Num 95)
                                                (cv$Pair (cv$Num 115)
                                                   (cv$Pair (cv$Num 112)
                                                      (cv$Pair (cv$Num 97)
                                                         (cv$Pair (cv$Num 99) (cv$Pair (cv$Num 101) (cv$Num 0))))))))))))
                              (cv$Pair (cv_presLang_num_to_display (cv_fst (cv_snd cv_prog)))
                                 (cv$Pair (cv_presLang_num_set_to_display (cv_snd (cv_snd cv_prog))) (cv$Num 0))))))
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 102) (cv$Num 0))))
                              (cv$Pair (cv_presLang_num_to_display (cv_fst (cv_snd cv_prog)))
                                 (cv$Pair
                                    (cv_presLang_data_prog_to_display cv0 cv_ns (cv_fst (cv_snd (cv_snd cv_prog))))
                                    (cv$Pair
                                       (cv_presLang_data_prog_to_display cv0 cv_ns (cv_snd (cv_snd (cv_snd cv_prog))))
                                       (cv$Num 0)))))))))
               (cv_if (cv_lt (cv$Num 2) (cv_fst cv_prog))
                  (cv_if (cv_lt (cv$Num 3) (cv_fst cv_prog))
                     (let
                        cv1 =
                          cv_misc_append
                            (cv$Pair (cv$Num 1)
                               (cv$Pair (cv_presLang_data_seqs (cv_fst (cv_snd cv_prog)))
                                  (cv_presLang_data_seqs (cv_snd (cv_snd cv_prog)))))
                      in
                        cv_presLang_separate_lines
                          (cv$Pair (cv$Num 0)
                             (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 113) (cv$Num 0)))))
                          (cv_presLang_data_prog_to_display_list cv0 cv_ns cv1))
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv_presLang_num_to_display (cv_fst (cv_snd cv_prog)))
                           (cv$Pair
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 58) (cv$Pair (cv$Num 61) (cv$Num 0)))))
                              (cv$Pair (cv_presLang_clos_op_to_display cv_ns (cv_fst (cv_snd (cv_snd cv_prog))))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 2)
                                       (cv_MAP_num_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv_prog))))))
                                    (cv$Pair
                                       (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_prog)))))
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Num 115)
                                                         (cv$Pair (cv$Num 111)
                                                            (cv$Pair (cv$Num 109) (cv$Pair (cv$Num 101) (cv$Num 0))))))
                                                   (cv$Pair
                                                      (cv_presLang_num_set_to_display
                                                         (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_prog))))))
                                                      (cv$Num 0)))))
                                          (cv_presLang_empty_item
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Num 110)
                                                   (cv$Pair (cv$Num 111)
                                                      (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 101) (cv$Num 0))))))))
                                       (cv$Num 0))))))))
                  (cv_if (cv_lt (cv$Num 1) (cv_fst cv_prog))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_prog)))))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_prog))))))
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 99)
                                          (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 108) (cv$Num 0))))))
                                    (cv$Pair
                                       (cv_if (cv_ispair (cv_fst (cv_snd cv_prog)))
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Num 115)
                                                         (cv$Pair (cv$Num 111)
                                                            (cv$Pair (cv$Num 109) (cv$Pair (cv$Num 101) (cv$Num 0))))))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 2)
                                                               (cv_MAP_num_to_display
                                                                  (cv_fst (cv_snd (cv_fst (cv_snd cv_prog))))))
                                                            (cv$Pair
                                                               (cv_presLang_num_set_to_display
                                                                  (cv_snd (cv_snd (cv_fst (cv_snd cv_prog)))))
                                                               (cv$Num 0)))) (cv$Num 0)))))
                                          (cv_presLang_empty_item
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Num 110)
                                                   (cv$Pair (cv$Num 111)
                                                      (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 101) (cv$Num 0))))))))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 1)
                                             (cv_presLang_attach_name cv_ns (cv_fst (cv_snd (cv_snd cv_prog)))))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 2)
                                                (cv_MAP_num_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv_prog))))))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair (cv$Num 115)
                                                               (cv$Pair (cv$Num 111)
                                                                  (cv$Pair (cv$Num 109)
                                                                     (cv$Pair (cv$Num 101) (cv$Num 0))))))
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 2)
                                                               (cv$Pair
                                                                  (cv_presLang_num_to_display
                                                                     (cv_fst
                                                                        (cv_snd
                                                                           (cv_snd (cv_snd (cv_snd (cv_snd cv_prog)))))))
                                                                  (cv$Pair
                                                                     (cv_presLang_data_prog_to_display cv0 cv_ns
                                                                        (cv_snd
                                                                           (cv_snd
                                                                              (cv_snd (cv_snd (cv_snd (cv_snd cv_prog)))))))
                                                                     (cv$Num 0)))) (cv$Num 0))))) (cv$Num 0))))))))
                           (cv$Num 0))
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 99)
                                       (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 108) (cv$Num 0))))))
                                 (cv$Pair
                                    (cv_if (cv_ispair (cv_fst (cv_snd cv_prog)))
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 115)
                                                      (cv$Pair (cv$Num 111)
                                                         (cv$Pair (cv$Num 109) (cv$Pair (cv$Num 101) (cv$Num 0))))))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 2)
                                                            (cv_MAP_num_to_display
                                                               (cv_fst (cv_snd (cv_fst (cv_snd cv_prog))))))
                                                         (cv$Pair
                                                            (cv_presLang_num_set_to_display
                                                               (cv_snd (cv_snd (cv_fst (cv_snd cv_prog))))) (cv$Num 0))))
                                                   (cv$Num 0)))))
                                       (cv_presLang_empty_item
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 110)
                                                (cv$Pair (cv$Num 111)
                                                   (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 101) (cv$Num 0))))))))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 1)
                                          (cv_presLang_attach_name cv_ns (cv_fst (cv_snd (cv_snd cv_prog)))))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 2)
                                             (cv_MAP_num_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv_prog))))))
                                          (cv$Pair
                                             (cv_presLang_empty_item
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 110)
                                                      (cv$Pair (cv$Num 111)
                                                         (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 101) (cv$Num 0)))))))
                                             (cv$Num 0)))))))))
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv_presLang_num_to_display (cv_fst (cv_snd cv_prog)))
                           (cv$Pair
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 58) (cv$Pair (cv$Num 61) (cv$Num 0)))))
                              (cv$Pair (cv_presLang_num_to_display (cv_snd (cv_snd cv_prog))) (cv$Num 0))))))))
            (cv_if (cv_lt (cv$Num 0) cv_prog)
               (cv_presLang_empty_item
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 116)
                        (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 99) (cv$Pair (cv$Num 107) (cv$Num 0)))))))
               (cv_presLang_empty_item
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 115)
                        (cv$Pair (cv$Num 107) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 112) (cv$Num 0)))))))))
       (cv_presLang_empty_item
          (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 46) (cv$Pair (cv$Num 46) (cv$Pair (cv$Num 46) (cv$Num 0))))))) ∧
  ∀cv_v cv_ns cv_k.
    cv_presLang_data_prog_to_display_list cv_k cv_ns cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 0) cv_k)
         (let
            cv0 = cv_sub cv_k (cv$Num 1)
          in
            cv$Pair (cv_presLang_data_prog_to_display cv0 cv_ns (cv_fst cv_v))
              (cv_presLang_data_prog_to_display_list cv0 cv_ns (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0) -/
mutual
def cv_presLang_data_prog_to_display (cv_v : cv) (cv_ns : cv) (cv_prog : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_v)
    (let cv0 := cv_sub cv_v (cv.Num 1);
    cv_if (cv_ispair cv_prog)
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_prog))
        (cv_if (cv_lt (cv.Num 6) (cv_fst cv_prog))
          (cv_if (cv_lt (cv.Num 7) (cv_fst cv_prog))
            (cv_if (cv_lt (cv.Num 8) (cv_fst cv_prog))
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 0)
                  (cv.Pair
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 102)
                        (cv.Pair (cv.Num 111)
                          (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 101) (cv.Num 0)))))))
                    (cv.Pair
                      (cv_if (cv_ispair (cv_fst (cv_snd cv_prog)))
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 115)
                                  (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 101) (cv.Num 0))))))
                              (cv.Pair
                                (cv.Pair (cv.Num 2)
                                  (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_fst (cv_snd cv_prog)))))
                                    (cv.Pair
                                      (cv_presLang_num_set_to_display (cv_snd (cv_snd (cv_fst (cv_snd cv_prog)))))
                                      (cv.Num 0))))
                                (cv.Num 0)))))
                        (cv_presLang_empty_item
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 110)
                              (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 101) (cv.Num 0))))))))
                      (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd cv_prog))))
                        (cv.Pair (cv_presLang_num_to_display (cv_snd (cv_snd (cv_snd cv_prog)))) (cv.Num 0)))))))
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 0)
                  (cv.Pair
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 114)
                        (cv.Pair (cv.Num 101)
                          (cv.Pair (cv.Num 116)
                            (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 110) (cv.Num 0))))))))
                    (cv.Pair (cv.Pair (cv.Num 2) (cv_MAP_num_to_display (cv_snd cv_prog))) (cv.Num 0))))))
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 0)
                (cv.Pair
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 114)
                      (cv.Pair (cv.Num 97)
                        (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 101) (cv.Num 0)))))))
                  (cv.Pair (cv_presLang_num_to_display (cv_snd cv_prog)) (cv.Num 0))))))
          (cv_if (cv_lt (cv.Num 5) (cv_fst cv_prog))
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 0)
                (cv.Pair
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 109)
                      (cv.Pair (cv.Num 97)
                        (cv.Pair (cv.Num 107)
                          (cv.Pair (cv.Num 101)
                            (cv.Pair (cv.Num 95)
                              (cv.Pair (cv.Num 115)
                                (cv.Pair (cv.Num 112)
                                  (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))))
                  (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd cv_prog)))
                    (cv.Pair (cv_presLang_num_set_to_display (cv_snd (cv_snd cv_prog))) (cv.Num 0))))))
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 102) (cv.Num 0))))
                  (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd cv_prog)))
                    (cv.Pair (cv_presLang_data_prog_to_display cv0 cv_ns (cv_fst (cv_snd (cv_snd cv_prog))))
                      (cv.Pair (cv_presLang_data_prog_to_display cv0 cv_ns (cv_snd (cv_snd (cv_snd cv_prog))))
                        (cv.Num 0)))))))))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_prog))
          (cv_if (cv_lt (cv.Num 3) (cv_fst cv_prog))
            (let cv1 :=
              cv_misc_append
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv_presLang_data_seqs (cv_fst (cv_snd cv_prog)))
                    (cv_presLang_data_seqs (cv_snd (cv_snd cv_prog)))));
            cv_presLang_separate_lines
              (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 113) (cv.Num 0)))))
              (cv_presLang_data_prog_to_display_list cv0 cv_ns cv1))
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd cv_prog)))
                (cv.Pair
                  (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 58) (cv.Pair (cv.Num 61) (cv.Num 0)))))
                  (cv.Pair (cv_presLang_clos_op_to_display cv_ns (cv_fst (cv_snd (cv_snd cv_prog))))
                    (cv.Pair (cv.Pair (cv.Num 2) (cv_MAP_num_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv_prog))))))
                      (cv.Pair
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_prog)))))
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair (cv.Num 115)
                                    (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 101) (cv.Num 0))))))
                                (cv.Pair
                                  (cv_presLang_num_set_to_display (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_prog))))))
                                  (cv.Num 0)))))
                          (cv_presLang_empty_item
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Num 110)
                                (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 101) (cv.Num 0))))))))
                        (cv.Num 0))))))))
          (cv_if (cv_lt (cv.Num 1) (cv_fst cv_prog))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_prog)))))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_prog))))))
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 99)
                          (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 108) (cv.Num 0))))))
                      (cv.Pair
                        (cv_if (cv_ispair (cv_fst (cv_snd cv_prog)))
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair (cv.Num 115)
                                    (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 101) (cv.Num 0))))))
                                (cv.Pair
                                  (cv.Pair (cv.Num 2)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 2)
                                        (cv_MAP_num_to_display (cv_fst (cv_snd (cv_fst (cv_snd cv_prog))))))
                                      (cv.Pair
                                        (cv_presLang_num_set_to_display (cv_snd (cv_snd (cv_fst (cv_snd cv_prog)))))
                                        (cv.Num 0))))
                                  (cv.Num 0)))))
                          (cv_presLang_empty_item
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Num 110)
                                (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 101) (cv.Num 0))))))))
                        (cv.Pair (cv.Pair (cv.Num 1) (cv_presLang_attach_name cv_ns (cv_fst (cv_snd (cv_snd cv_prog)))))
                          (cv.Pair
                            (cv.Pair (cv.Num 2) (cv_MAP_num_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv_prog))))))
                            (cv.Pair
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair (cv.Num 115)
                                        (cv.Pair (cv.Num 111)
                                          (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 101) (cv.Num 0))))))
                                    (cv.Pair
                                      (cv.Pair (cv.Num 2)
                                        (cv.Pair
                                          (cv_presLang_num_to_display
                                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_prog)))))))
                                          (cv.Pair
                                            (cv_presLang_data_prog_to_display cv0 cv_ns
                                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_prog)))))))
                                            (cv.Num 0))))
                                      (cv.Num 0)))))
                              (cv.Num 0))))))))
                (cv.Num 0))
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 0)
                  (cv.Pair
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 99)
                        (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 108) (cv.Num 0))))))
                    (cv.Pair
                      (cv_if (cv_ispair (cv_fst (cv_snd cv_prog)))
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 115)
                                  (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 101) (cv.Num 0))))))
                              (cv.Pair
                                (cv.Pair (cv.Num 2)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 2)
                                      (cv_MAP_num_to_display (cv_fst (cv_snd (cv_fst (cv_snd cv_prog))))))
                                    (cv.Pair
                                      (cv_presLang_num_set_to_display (cv_snd (cv_snd (cv_fst (cv_snd cv_prog)))))
                                      (cv.Num 0))))
                                (cv.Num 0)))))
                        (cv_presLang_empty_item
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 110)
                              (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 101) (cv.Num 0))))))))
                      (cv.Pair (cv.Pair (cv.Num 1) (cv_presLang_attach_name cv_ns (cv_fst (cv_snd (cv_snd cv_prog)))))
                        (cv.Pair
                          (cv.Pair (cv.Num 2) (cv_MAP_num_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv_prog))))))
                          (cv.Pair
                            (cv_presLang_empty_item
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 110)
                                  (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 101) (cv.Num 0)))))))
                            (cv.Num 0)))))))))
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd cv_prog)))
                (cv.Pair
                  (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 58) (cv.Pair (cv.Num 61) (cv.Num 0)))))
                  (cv.Pair (cv_presLang_num_to_display (cv_snd (cv_snd cv_prog))) (cv.Num 0))))))))
      (cv_if (cv_lt (cv.Num 0) cv_prog)
        (cv_presLang_empty_item
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 107) (cv.Num 0)))))))
        (cv_presLang_empty_item
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 107) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 112) (cv.Num 0)))))))))
    (cv_presLang_empty_item
      (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 46) (cv.Pair (cv.Num 46) (cv.Pair (cv.Num 46) (cv.Num 0))))))
def cv_presLang_data_prog_to_display_list (cv_k : cv) (cv_ns : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 0) cv_k)
      (let cv0 := cv_sub cv_k (cv.Num 1);
      cv.Pair (cv_presLang_data_prog_to_display cv0 cv_ns (cv_fst cv_v))
        (cv_presLang_data_prog_to_display_list cv0 cv_ns (cv_snd cv_v)))
      (cv.Num 0))
    (cv.Num 0)
end

/- HOL4: (∀cv_v cv_ns cv_h.
     cv_presLang_clos_to_display cv_ns cv_h cv_v =
     cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_v)))
                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 112) (cv$Num 0))))
                         (cv$Pair (cv_presLang_clos_op_to_display (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_v))))
                            (cv_presLang_clos_to_display_list cv_ns cv_h (cv_snd (cv_snd (cv_snd cv_v))))))))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3))
                      (cv$Pair
                         (cv_presLang_add_name_hint
                            (cv$Pair (cv$Num 0)
                               (cv$Pair (cv$Num 108)
                                  (cv$Pair (cv$Num 101)
                                     (cv$Pair (cv$Num 116)
                                        (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 99) (cv$Num 0))))))))
                            (cv_presLang_commas (cv_fst (cv_snd cv_v))))
                         (cv$Pair
                            (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                               (cv$Pair (cv$Num 0)
                                  (cv$Pair (cv$Num 0)
                                     (cv$Pair
                                        (cv$Pair (cv$Num 0)
                                           (cv$Pair (cv$Num 115)
                                              (cv$Pair (cv$Num 111)
                                                 (cv$Pair (cv$Num 109) (cv$Pair (cv$Num 101) (cv$Num 0))))))
                                        (cv$Pair (cv_presLang_num_to_display (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))
                                           (cv$Num 0)))))
                               (cv_presLang_empty_item
                                  (cv$Pair (cv$Num 0)
                                     (cv$Pair (cv$Num 110)
                                        (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 101) (cv$Num 0))))))))
                            (cv$Pair
                               (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                  (cv$Pair (cv$Num 0)
                                     (cv$Pair (cv$Num 0)
                                        (cv$Pair
                                           (cv$Pair (cv$Num 0)
                                              (cv$Pair (cv$Num 115)
                                                 (cv$Pair (cv$Num 111)
                                                    (cv$Pair (cv$Num 109) (cv$Pair (cv$Num 101) (cv$Num 0))))))
                                           (cv$Pair
                                              (cv$Pair (cv$Num 2)
                                                 (cv_MAP_num_to_display
                                                    (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))) (cv$Num 0)))))
                                  (cv_presLang_empty_item
                                     (cv$Pair (cv$Num 0)
                                        (cv$Pair (cv$Num 110)
                                           (cv$Pair (cv$Num 111)
                                              (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 101) (cv$Num 0))))))))
                               (cv$Pair
                                  (cv$Pair (cv$Num 2)
                                     (cv_presLang_clos_to_display_letrecs cv_ns cv_h
                                        (cv_sub (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 1))
                                        (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                  (cv$Pair
                                     (cv_presLang_clos_to_display cv_ns cv_h
                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)))))))))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3))
                   (cv$Pair
                      (cv_presLang_add_name_hint
                         (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 102) (cv$Pair (cv$Num 110) (cv$Num 0))))
                         (cv_fst (cv_snd cv_v)))
                      (cv$Pair
                         (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                            (cv$Pair (cv$Num 0)
                               (cv$Pair (cv$Num 0)
                                  (cv$Pair
                                     (cv$Pair (cv$Num 0)
                                        (cv$Pair (cv$Num 115)
                                           (cv$Pair (cv$Num 111)
                                              (cv$Pair (cv$Num 109) (cv$Pair (cv$Num 101) (cv$Num 0))))))
                                     (cv$Pair (cv_presLang_num_to_display (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))
                                        (cv$Num 0)))))
                            (cv_presLang_empty_item
                               (cv$Pair (cv$Num 0)
                                  (cv$Pair (cv$Num 110)
                                     (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 101) (cv$Num 0))))))))
                         (cv$Pair
                            (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                               (cv$Pair (cv$Num 0)
                                  (cv$Pair (cv$Num 0)
                                     (cv$Pair
                                        (cv$Pair (cv$Num 0)
                                           (cv$Pair (cv$Num 115)
                                              (cv$Pair (cv$Num 111)
                                                 (cv$Pair (cv$Num 109) (cv$Pair (cv$Num 101) (cv$Num 0))))))
                                        (cv$Pair
                                           (cv$Pair (cv$Num 2)
                                              (cv_MAP_num_to_display (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))
                                           (cv$Num 0)))))
                               (cv_presLang_empty_item
                                  (cv$Pair (cv$Num 0)
                                     (cv$Pair (cv$Num 110)
                                        (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 101) (cv$Num 0))))))))
                            (cv$Pair
                               (cv$Pair (cv$Num 2)
                                  (cv_MAP_string_imp_num_to_varn_lis
                                     (cv_presLang_num_to_varn_list cv_h
                                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                               (cv$Pair
                                  (cv_presLang_clos_to_display cv_ns cv_h
                                     (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)))))))))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_v)))
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 112) (cv$Pair (cv$Num 112) (cv$Num 0)))))
                         (cv_APPEND
                            (cv$Pair
                               (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                                  (cv$Pair (cv$Num 0)
                                     (cv$Pair (cv$Num 0)
                                        (cv$Pair
                                           (cv$Pair (cv$Num 0)
                                              (cv$Pair (cv$Num 115)
                                                 (cv$Pair (cv$Num 111)
                                                    (cv$Pair (cv$Num 109) (cv$Pair (cv$Num 101) (cv$Num 0))))))
                                           (cv$Pair
                                              (cv_presLang_num_to_display (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))
                                              (cv$Num 0)))))
                                  (cv_presLang_empty_item
                                     (cv$Pair (cv$Num 0)
                                        (cv$Pair (cv$Num 110)
                                           (cv$Pair (cv$Num 111)
                                              (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 101) (cv$Num 0))))))))
                               (cv$Pair
                                  (cv_presLang_clos_to_display cv_ns cv_h (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                  (cv$Num 0)))
                            (cv_presLang_clos_to_display_list cv_ns cv_h (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_v)))
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 99)
                               (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 108) (cv$Num 0))))))
                         (cv_APPEND
                            (cv$Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd cv_v))))
                               (cv$Pair
                                  (cv$Pair (cv$Num 1)
                                     (cv_presLang_attach_name cv_ns
                                        (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))) (cv$Num 0)))
                            (cv_presLang_clos_to_display_list cv_ns cv_h (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_v)))
                   (cv$Pair
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv$Num 116)
                            (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 99) (cv$Pair (cv$Num 107) (cv$Num 0))))))
                      (cv$Pair (cv_presLang_clos_to_display cv_ns cv_h (cv_snd (cv_snd cv_v))) (cv$Num 0)))))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_v)))
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 104)
                               (cv$Pair (cv$Num 97)
                                  (cv$Pair (cv$Num 110)
                                     (cv$Pair (cv$Num 100) (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 101) (cv$Num 0))))))))
                         (cv$Pair (cv_presLang_clos_to_display cv_ns cv_h (cv_fst (cv_snd (cv_snd cv_v))))
                            (cv$Pair (cv_presLang_display_num_as_varn cv_h)
                               (cv$Pair
                                  (cv_presLang_clos_to_display cv_ns (cv_add cv_h (cv$Num 1))
                                     (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)))))))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_v)))
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 114)
                               (cv$Pair (cv$Num 97)
                                  (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 101) (cv$Num 0)))))))
                         (cv$Pair (cv_presLang_clos_to_display cv_ns cv_h (cv_snd (cv_snd cv_v))) (cv$Num 0))))))
             (cv_presLang_separate_lines
                (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 116) (cv$Num 0)))))
                (cv$Pair
                   (cv$Pair (cv$Num 2)
                      (cv_presLang_clos_to_display_lets cv_ns cv_h
                         (cv_sub (cv_LENGTH (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 1)) (cv_fst (cv_snd (cv_snd cv_v)))))
                   (cv$Pair
                      (cv_presLang_clos_to_display cv_ns (cv_add cv_h (cv_LENGTH (cv_fst (cv_snd (cv_snd cv_v)))))
                         (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_v)))
                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 102) (cv$Num 0))))
                      (cv$Pair (cv_presLang_clos_to_display cv_ns cv_h (cv_fst (cv_snd (cv_snd cv_v))))
                         (cv$Pair (cv_presLang_clos_to_display cv_ns cv_h (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv$Pair (cv_presLang_clos_to_display cv_ns cv_h (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                               (cv$Num 0)))))))
             (cv_if (cv_ispair cv_v)
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_v)))
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 118) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 114) (cv$Num 0)))))
                         (cv$Pair
                            (cv_presLang_display_num_as_varn (cv_sub (cv_sub cv_h (cv_snd (cv_snd cv_v))) (cv$Num 1)))
                            (cv$Num 0))))) (cv$Num 0))))) ∧
  (∀cv_v cv_ns cv_h.
     cv_presLang_clos_to_display_list cv_ns cv_h cv_v =
     cv_if (cv_ispair cv_v)
       (cv$Pair (cv_presLang_clos_to_display cv_ns cv_h (cv_fst cv_v))
          (cv_presLang_clos_to_display_list cv_ns cv_h (cv_snd cv_v))) (cv$Num 0)) ∧
  (∀cv_v cv_ns cv_i cv_h.
     cv_presLang_clos_to_display_lets cv_ns cv_h cv_i cv_v =
     cv_if (cv_ispair cv_v)
       (cv$Pair
          (cv$Pair (cv$Num 2)
             (cv$Pair (cv_presLang_display_num_as_varn (cv_add cv_h cv_i))
                (cv$Pair
                   (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 60) (cv$Pair (cv$Num 45) (cv$Num 0)))))
                   (cv$Pair (cv_presLang_clos_to_display cv_ns cv_h (cv_fst cv_v)) (cv$Num 0)))))
          (cv_presLang_clos_to_display_lets cv_ns cv_h (cv_sub cv_i (cv$Num 1)) (cv_snd cv_v))) (cv$Num 0)) ∧
  ∀cv_v cv_ns cv_len cv_i cv_h.
    cv_presLang_clos_to_display_letrecs cv_ns cv_h cv_i cv_len cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv$Pair
            (cv$Pair (cv$Num 2)
               (cv$Pair (cv_presLang_display_num_as_varn (cv_add cv_h cv_i))
                  (cv$Pair
                     (cv$Pair (cv$Num 2)
                        (cv_MAP_string_imp_num_to_varn_lis
                           (cv_presLang_num_to_varn_list (cv_sub (cv_add cv_h cv_len) (cv$Num 1)) (cv_fst (cv_fst cv_v)))))
                     (cv$Pair
                        (cv_presLang_clos_to_display cv_ns (cv_add (cv_add cv_h cv_len) (cv_fst (cv_fst cv_v)))
                           (cv_snd (cv_fst cv_v))) (cv$Num 0)))))
            (cv_presLang_clos_to_display_letrecs cv_ns cv_h (cv_sub cv_i (cv$Num 1)) cv_len (cv_snd cv_v))) (cv$Num 0))
      (cv$Num 0) -/
mutual
def cv_presLang_clos_to_display : cv → cv → cv → cv
  | cv_ns, cv_h, cv_v =>
    if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
            cv.Pair (cv.Num 0)
              (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 112) (cv.Num 0))))
                  (cv.Pair (cv_presLang_clos_op_to_display (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv_presLang_clos_to_display_list cv_ns cv_h (cv_snd (cv_snd (cv_snd cv_v)))))))
          else
            cv.Pair (cv.Num 0)
              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3))
                (cv.Pair
                  (cv_presLang_add_name_hint
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 108)
                        (cv.Pair (cv.Num 101)
                          (cv.Pair (cv.Num 116)
                            (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 99) (cv.Num 0))))))))
                    (cv_presLang_commas (cv_fst (cv_snd cv_v))))
                  (cv.Pair
                    (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Num 115)
                                (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 101) (cv.Num 0))))))
                            (cv.Pair (cv_presLang_num_to_display (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))) (cv.Num 0)))))
                      (cv_presLang_empty_item
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 110)
                            (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 101) (cv.Num 0))))))))
                    (cv.Pair
                      (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 115)
                                  (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 101) (cv.Num 0))))))
                              (cv.Pair
                                (cv.Pair (cv.Num 2)
                                  (cv_MAP_num_to_display (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))
                                (cv.Num 0)))))
                        (cv_presLang_empty_item
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 110)
                              (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 101) (cv.Num 0))))))))
                      (cv.Pair
                        (cv.Pair (cv.Num 2)
                          (cv_presLang_clos_to_display_letrecs cv_ns cv_h
                            (cv_sub (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 1))
                            (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                        (cv.Pair
                          (cv_presLang_clos_to_display cv_ns cv_h (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                          (cv.Num 0)))))))
        else
          cv.Pair (cv.Num 0)
            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3))
              (cv.Pair
                (cv_presLang_add_name_hint (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 102) (cv.Pair (cv.Num 110) (cv.Num 0))))
                  (cv_fst (cv_snd cv_v)))
                (cv.Pair
                  (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 115)
                              (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 101) (cv.Num 0))))))
                          (cv.Pair (cv_presLang_num_to_display (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))) (cv.Num 0)))))
                    (cv_presLang_empty_item
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 110)
                          (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 101) (cv.Num 0))))))))
                  (cv.Pair
                    (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Num 115)
                                (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 101) (cv.Num 0))))))
                            (cv.Pair
                              (cv.Pair (cv.Num 2)
                                (cv_MAP_num_to_display (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))
                              (cv.Num 0)))))
                      (cv_presLang_empty_item
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 110)
                            (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 101) (cv.Num 0))))))))
                    (cv.Pair
                      (cv.Pair (cv.Num 2)
                        (cv_MAP_string_imp_num_to_varn_lis
                          (cv_presLang_num_to_varn_list cv_h (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                      (cv.Pair (cv_presLang_clos_to_display cv_ns cv_h (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv.Num 0)))))))
      else
        if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
            cv.Pair (cv.Num 0)
              (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_v)))
                (cv.Pair
                  (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 112) (cv.Pair (cv.Num 112) (cv.Num 0)))))
                  (cv_APPEND
                    (cv.Pair
                      (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 115)
                                  (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 101) (cv.Num 0))))))
                              (cv.Pair (cv_presLang_num_to_display (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))
                                (cv.Num 0)))))
                        (cv_presLang_empty_item
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 110)
                              (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 101) (cv.Num 0))))))))
                      (cv.Pair (cv_presLang_clos_to_display cv_ns cv_h (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv.Num 0)))
                    (cv_presLang_clos_to_display_list cv_ns cv_h (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
          else
            cv.Pair (cv.Num 0)
              (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_v)))
                (cv.Pair
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 108) (cv.Num 0))))))
                  (cv_APPEND
                    (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair
                        (cv.Pair (cv.Num 1)
                          (cv_presLang_attach_name cv_ns (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))
                        (cv.Num 0)))
                    (cv_presLang_clos_to_display_list cv_ns cv_h (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
        else
          cv.Pair (cv.Num 0)
            (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_v)))
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 107) (cv.Num 0))))))
                (cv.Pair (cv_presLang_clos_to_display cv_ns cv_h (cv_snd (cv_snd cv_v))) (cv.Num 0))))
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
            cv.Pair (cv.Num 0)
              (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_v)))
                (cv.Pair
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 104)
                      (cv.Pair (cv.Num 97)
                        (cv.Pair (cv.Num 110)
                          (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 101) (cv.Num 0))))))))
                  (cv.Pair (cv_presLang_clos_to_display cv_ns cv_h (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_presLang_display_num_as_varn cv_h)
                      (cv.Pair
                        (cv_presLang_clos_to_display cv_ns (cv_add cv_h (cv.Num 1)) (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv.Num 0))))))
          else
            cv.Pair (cv.Num 0)
              (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_v)))
                (cv.Pair
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 114)
                      (cv.Pair (cv.Num 97)
                        (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 101) (cv.Num 0)))))))
                  (cv.Pair (cv_presLang_clos_to_display cv_ns cv_h (cv_snd (cv_snd cv_v))) (cv.Num 0))))
        else
          cv_presLang_separate_lines
            (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 116) (cv.Num 0)))))
            (cv.Pair
              (cv.Pair (cv.Num 2)
                (cv_presLang_clos_to_display_lets cv_ns cv_h
                  (cv_sub (cv_LENGTH (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 1)) (cv_fst (cv_snd (cv_snd cv_v)))))
              (cv.Pair
                (cv_presLang_clos_to_display cv_ns (cv_add cv_h (cv_LENGTH (cv_fst (cv_snd (cv_snd cv_v)))))
                  (cv_snd (cv_snd (cv_snd cv_v))))
                (cv.Num 0)))
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          cv.Pair (cv.Num 0)
            (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 102) (cv.Num 0))))
                (cv.Pair (cv_presLang_clos_to_display cv_ns cv_h (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv.Pair (cv_presLang_clos_to_display cv_ns cv_h (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv.Pair (cv_presLang_clos_to_display cv_ns cv_h (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv.Num 0))))))
        else
          cv_if (cv_ispair cv_v)
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_v)))
                (cv.Pair
                  (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 118) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 114) (cv.Num 0)))))
                  (cv.Pair (cv_presLang_display_num_as_varn (cv_sub (cv_sub cv_h (cv_snd (cv_snd cv_v))) (cv.Num 1)))
                    (cv.Num 0)))))
            (cv.Num 0)
  termination_by _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_presLang_clos_to_display_list : cv → cv → cv → cv
  | cv_ns, cv_h, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      cv.Pair (cv_presLang_clos_to_display cv_ns cv_h (cv_fst cv_v))
        (cv_presLang_clos_to_display_list cv_ns cv_h (cv_snd cv_v))
    else cv.Num 0
  termination_by _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_presLang_clos_to_display_lets : cv → cv → cv → cv → cv
  | cv_ns, cv_h, cv_i, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      cv.Pair
        (cv.Pair (cv.Num 2)
          (cv.Pair (cv_presLang_display_num_as_varn (cv_add cv_h cv_i))
            (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 60) (cv.Pair (cv.Num 45) (cv.Num 0)))))
              (cv.Pair (cv_presLang_clos_to_display cv_ns cv_h (cv_fst cv_v)) (cv.Num 0)))))
        (cv_presLang_clos_to_display_lets cv_ns cv_h (cv_sub cv_i (cv.Num 1)) (cv_snd cv_v))
    else cv.Num 0
  termination_by _ _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_presLang_clos_to_display_letrecs : cv → cv → cv → cv → cv → cv
  | cv_ns, cv_h, cv_i, cv_len, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        cv.Pair
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv_presLang_display_num_as_varn (cv_add cv_h cv_i))
              (cv.Pair
                (cv.Pair (cv.Num 2)
                  (cv_MAP_string_imp_num_to_varn_lis
                    (cv_presLang_num_to_varn_list (cv_sub (cv_add cv_h cv_len) (cv.Num 1)) (cv_fst (cv_fst cv_v)))))
                (cv.Pair
                  (cv_presLang_clos_to_display cv_ns (cv_add (cv_add cv_h cv_len) (cv_fst (cv_fst cv_v)))
                    (cv_snd (cv_fst cv_v)))
                  (cv.Num 0)))))
          (cv_presLang_clos_to_display_letrecs cv_ns cv_h (cv_sub cv_i (cv.Num 1)) cv_len (cv_snd cv_v))
      else cv.Num 0
    else cv.Num 0
  termination_by _ _ _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: (∀cv_v cv_ns cv_h.
     cv_presLang_bvl_to_display cv_ns cv_h cv_v =
     cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 112) (cv$Num 0))))
                         (cv$Pair (cv_presLang_clos_op_to_display cv_ns (cv_fst (cv_snd cv_v)))
                            (cv_presLang_bvl_to_display_list cv_ns cv_h (cv_snd (cv_snd cv_v)))))))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 102)
                               (cv$Pair (cv$Num 111)
                                  (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 99) (cv$Pair (cv$Num 101) (cv$Num 0)))))))
                         (cv$Pair
                            (cv_presLang_display_num_as_varn (cv_sub (cv_sub cv_h (cv_snd (cv_snd cv_v))) (cv$Num 1)))
                            (cv$Pair
                               (cv$Pair (cv$Num 1)
                                  (cv_presLang_attach_name cv_ns (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_v)))))
                               (cv$Num 0)))))))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Num 0)
                   (cv$Pair
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv$Num 99)
                            (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 108) (cv$Num 0))))))
                      (cv$Pair (cv$Pair (cv$Num 1) (cv_presLang_attach_name cv_ns (cv_fst (cv_snd (cv_snd cv_v)))))
                         (cv_presLang_bvl_to_display_list cv_ns cv_h (cv_snd (cv_snd (cv_snd cv_v)))))))))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Num 0)
                   (cv$Pair
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv$Num 116)
                            (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 99) (cv$Pair (cv$Num 107) (cv$Num 0))))))
                      (cv$Pair (cv_presLang_bvl_to_display cv_ns cv_h (cv_snd cv_v)) (cv$Num 0)))))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Num 0)
                   (cv$Pair
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv$Num 104)
                            (cv$Pair (cv$Num 97)
                               (cv$Pair (cv$Num 110)
                                  (cv$Pair (cv$Num 100) (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 101) (cv$Num 0))))))))
                      (cv$Pair (cv_presLang_bvl_to_display cv_ns cv_h (cv_fst (cv_snd cv_v)))
                         (cv$Pair (cv_presLang_display_num_as_varn cv_h)
                            (cv$Pair (cv_presLang_bvl_to_display cv_ns (cv_add cv_h (cv$Num 1)) (cv_snd (cv_snd cv_v)))
                               (cv$Num 0)))))))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Num 0)
                   (cv$Pair
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv$Num 114)
                            (cv$Pair (cv$Num 97)
                               (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 101) (cv$Num 0)))))))
                      (cv$Pair (cv_presLang_bvl_to_display cv_ns cv_h (cv_snd cv_v)) (cv$Num 0)))))
             (cv_presLang_separate_lines
                (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 116) (cv$Num 0)))))
                (cv_APPEND
                   (cv_presLang_bvl_to_display_lets cv_ns cv_h (cv_sub (cv_LENGTH (cv_fst (cv_snd cv_v))) (cv$Num 1))
                      (cv_fst (cv_snd cv_v)))
                   (cv$Pair
                      (cv_presLang_bvl_to_display cv_ns (cv_add cv_h (cv_LENGTH (cv_fst (cv_snd cv_v))))
                         (cv_snd (cv_snd cv_v))) (cv$Num 0)))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 102) (cv$Num 0))))
                      (cv$Pair (cv_presLang_bvl_to_display cv_ns cv_h (cv_fst (cv_snd cv_v)))
                         (cv$Pair (cv_presLang_bvl_to_display cv_ns cv_h (cv_fst (cv_snd (cv_snd cv_v))))
                            (cv$Pair (cv_presLang_bvl_to_display cv_ns cv_h (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)))))))
             (cv_if (cv_ispair cv_v)
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 118) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 114) (cv$Num 0)))))
                         (cv$Pair (cv_presLang_display_num_as_varn (cv_sub (cv_sub cv_h (cv_snd cv_v)) (cv$Num 1)))
                            (cv$Num 0))))) (cv$Num 0))))) ∧
  (∀cv_v cv_ns cv_h.
     cv_presLang_bvl_to_display_list cv_ns cv_h cv_v =
     cv_if (cv_ispair cv_v)
       (cv$Pair (cv_presLang_bvl_to_display cv_ns cv_h (cv_fst cv_v))
          (cv_presLang_bvl_to_display_list cv_ns cv_h (cv_snd cv_v))) (cv$Num 0)) ∧
  ∀cv_v cv_ns cv_i cv_h.
    cv_presLang_bvl_to_display_lets cv_ns cv_h cv_i cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair
         (cv$Pair (cv$Num 2)
            (cv$Pair (cv_presLang_display_num_as_varn (cv_add cv_h cv_i))
               (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 60) (cv$Pair (cv$Num 45) (cv$Num 0)))))
                  (cv$Pair (cv_presLang_bvl_to_display cv_ns cv_h (cv_fst cv_v)) (cv$Num 0)))))
         (cv_presLang_bvl_to_display_lets cv_ns cv_h (cv_sub cv_i (cv$Num 1)) (cv_snd cv_v))) (cv$Num 0) -/
mutual
def cv_presLang_bvl_to_display : cv → cv → cv → cv
  | cv_ns, cv_h, cv_v =>
    if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
            cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 112) (cv.Num 0))))
                  (cv.Pair (cv_presLang_clos_op_to_display cv_ns (cv_fst (cv_snd cv_v)))
                    (cv_presLang_bvl_to_display_list cv_ns cv_h (cv_snd (cv_snd cv_v))))))
          else
            cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 0)
                (cv.Pair
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 102)
                      (cv.Pair (cv.Num 111)
                        (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 101) (cv.Num 0)))))))
                  (cv.Pair (cv_presLang_display_num_as_varn (cv_sub (cv_sub cv_h (cv_snd (cv_snd cv_v))) (cv.Num 1)))
                    (cv.Pair
                      (cv.Pair (cv.Num 1) (cv_presLang_attach_name cv_ns (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_v)))))
                      (cv.Num 0)))))
        else
          cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 108) (cv.Num 0))))))
                (cv.Pair (cv.Pair (cv.Num 1) (cv_presLang_attach_name cv_ns (cv_fst (cv_snd (cv_snd cv_v)))))
                  (cv_presLang_bvl_to_display_list cv_ns cv_h (cv_snd (cv_snd (cv_snd cv_v)))))))
      else
        if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
          cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 107) (cv.Num 0))))))
                (cv.Pair (cv_presLang_bvl_to_display cv_ns cv_h (cv_snd cv_v)) (cv.Num 0))))
        else
          cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 104)
                    (cv.Pair (cv.Num 97)
                      (cv.Pair (cv.Num 110)
                        (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 101) (cv.Num 0))))))))
                (cv.Pair (cv_presLang_bvl_to_display cv_ns cv_h (cv_fst (cv_snd cv_v)))
                  (cv.Pair (cv_presLang_display_num_as_varn cv_h)
                    (cv.Pair (cv_presLang_bvl_to_display cv_ns (cv_add cv_h (cv.Num 1)) (cv_snd (cv_snd cv_v)))
                      (cv.Num 0))))))
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 114)
                    (cv.Pair (cv.Num 97)
                      (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 101) (cv.Num 0)))))))
                (cv.Pair (cv_presLang_bvl_to_display cv_ns cv_h (cv_snd cv_v)) (cv.Num 0))))
        else
          cv_presLang_separate_lines
            (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 116) (cv.Num 0)))))
            (cv_APPEND
              (cv_presLang_bvl_to_display_lets cv_ns cv_h (cv_sub (cv_LENGTH (cv_fst (cv_snd cv_v))) (cv.Num 1))
                (cv_fst (cv_snd cv_v)))
              (cv.Pair
                (cv_presLang_bvl_to_display cv_ns (cv_add cv_h (cv_LENGTH (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v)))
                (cv.Num 0)))
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 102) (cv.Num 0))))
                (cv.Pair (cv_presLang_bvl_to_display cv_ns cv_h (cv_fst (cv_snd cv_v)))
                  (cv.Pair (cv_presLang_bvl_to_display cv_ns cv_h (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_presLang_bvl_to_display cv_ns cv_h (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))))))
        else
          cv_if (cv_ispair cv_v)
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 0)
                (cv.Pair
                  (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 118) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 114) (cv.Num 0)))))
                  (cv.Pair (cv_presLang_display_num_as_varn (cv_sub (cv_sub cv_h (cv_snd cv_v)) (cv.Num 1)))
                    (cv.Num 0)))))
            (cv.Num 0)
  termination_by _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_presLang_bvl_to_display_list : cv → cv → cv → cv
  | cv_ns, cv_h, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      cv.Pair (cv_presLang_bvl_to_display cv_ns cv_h (cv_fst cv_v))
        (cv_presLang_bvl_to_display_list cv_ns cv_h (cv_snd cv_v))
    else cv.Num 0
  termination_by _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_presLang_bvl_to_display_lets : cv → cv → cv → cv → cv
  | cv_ns, cv_h, cv_i, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      cv.Pair
        (cv.Pair (cv.Num 2)
          (cv.Pair (cv_presLang_display_num_as_varn (cv_add cv_h cv_i))
            (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 60) (cv.Pair (cv.Num 45) (cv.Num 0)))))
              (cv.Pair (cv_presLang_bvl_to_display cv_ns cv_h (cv_fst cv_v)) (cv.Num 0)))))
        (cv_presLang_bvl_to_display_lets cv_ns cv_h (cv_sub cv_i (cv.Num 1)) (cv_snd cv_v))
    else cv.Num 0
  termination_by _ _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: (∀cv_v cv_ns cv_h.
     cv_presLang_bvi_to_display cv_ns cv_h cv_v =
     cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 114)
                               (cv$Pair (cv$Num 101)
                                  (cv$Pair (cv$Num 116)
                                     (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 110) (cv$Num 0))))))))
                         (cv_presLang_bvi_to_display_list cv_ns cv_h (cv_snd cv_v)))))
                (cv_presLang_separate_lines
                   (cv$Pair (cv$Num 0)
                      (cv$Pair (cv$Num 108)
                         (cv$Pair (cv$Num 101)
                            (cv$Pair (cv$Num 116)
                               (cv$Pair (cv$Num 99)
                                  (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 108) (cv$Num 0)))))))))
                   (cv$Pair
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv$Num 0)
                            (cv$Pair
                               (cv$Pair (cv$Num 0)
                                  (cv$Pair (cv$Num 99)
                                     (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 108) (cv$Num 0))))))
                               (cv$Pair
                                  (cv$Pair (cv$Num 1)
                                     (cv_presLang_attach_name cv_ns
                                        (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))
                                  (cv_presLang_bvi_to_display_list cv_ns cv_h
                                     (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                      (cv$Pair
                         (cv$Pair (cv$Num 2)
                            (cv_REVERSE (cv_genlist_0_lam_display_num_as_v (cv_fst (cv_snd cv_v)) cv_h (cv$Num 0))))
                         (cv$Pair
                            (cv_presLang_bvi_to_display cv_ns (cv_add cv_h (cv_fst (cv_snd cv_v)))
                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0))))))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 112) (cv$Num 0))))
                      (cv$Pair (cv_presLang_clos_op_to_display cv_ns (cv_fst (cv_snd cv_v)))
                         (cv_presLang_bvi_to_display_list cv_ns cv_h (cv_snd (cv_snd cv_v))))))))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Num 0)
                   (cv$Pair
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv$Num 102)
                            (cv$Pair (cv$Num 111)
                               (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 99) (cv$Pair (cv$Num 101) (cv$Num 0)))))))
                      (cv$Pair
                         (cv_presLang_display_num_as_varn (cv_sub (cv_sub cv_h (cv_snd (cv_snd cv_v))) (cv$Num 1)))
                         (cv$Pair
                            (cv$Pair (cv$Num 1)
                               (cv_presLang_attach_name cv_ns (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_v))))) (cv$Num 0))))))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Num 0)
                   (cv$Pair
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv$Num 99)
                            (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 108) (cv$Num 0))))))
                      (cv_APPEND
                         (cv$Pair (cv$Pair (cv$Num 1) (cv_presLang_attach_name cv_ns (cv_fst (cv_snd (cv_snd cv_v)))))
                            (cv_presLang_bvi_to_display_list cv_ns cv_h (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                         (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv$Pair
                               (cv$Pair (cv$Num 0)
                                  (cv$Pair (cv$Num 0)
                                     (cv$Pair
                                        (cv$Pair (cv$Num 0)
                                           (cv$Pair (cv$Num 104)
                                              (cv$Pair (cv$Num 97)
                                                 (cv$Pair (cv$Num 110)
                                                    (cv$Pair (cv$Num 100)
                                                       (cv$Pair (cv$Num 108)
                                                          (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 114) (cv$Num 0)))))))))
                                        (cv$Pair (cv_presLang_display_num_as_varn cv_h)
                                           (cv$Pair
                                              (cv_presLang_empty_item
                                                 (cv$Pair (cv$Num 0)
                                                    (cv$Pair (cv$Num 45) (cv$Pair (cv$Num 62) (cv$Num 0)))))
                                              (cv$Pair
                                                 (cv_presLang_bvi_to_display cv_ns (cv_add cv_h (cv$Num 1))
                                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)))))))
                               (cv$Num 0)) (cv$Num 0))))))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 116)
                               (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 99) (cv$Pair (cv$Num 107) (cv$Num 0))))))
                         (cv$Pair (cv_presLang_bvi_to_display cv_ns cv_h (cv_snd cv_v)) (cv$Num 0)))))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 114)
                               (cv$Pair (cv$Num 97)
                                  (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 101) (cv$Num 0)))))))
                         (cv$Pair (cv_presLang_bvi_to_display cv_ns cv_h (cv_snd cv_v)) (cv$Num 0))))))
             (cv_presLang_separate_lines
                (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 116) (cv$Num 0)))))
                (cv_APPEND
                   (cv_presLang_bvi_to_display_lets cv_ns cv_h (cv_sub (cv_LENGTH (cv_fst (cv_snd cv_v))) (cv$Num 1))
                      (cv_fst (cv_snd cv_v)))
                   (cv$Pair
                      (cv_presLang_bvi_to_display cv_ns (cv_add cv_h (cv_LENGTH (cv_fst (cv_snd cv_v))))
                         (cv_snd (cv_snd cv_v))) (cv$Num 0)))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 102) (cv$Num 0))))
                      (cv$Pair (cv_presLang_bvi_to_display cv_ns cv_h (cv_fst (cv_snd cv_v)))
                         (cv$Pair (cv_presLang_bvi_to_display cv_ns cv_h (cv_fst (cv_snd (cv_snd cv_v))))
                            (cv$Pair (cv_presLang_bvi_to_display cv_ns cv_h (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)))))))
             (cv_if (cv_ispair cv_v)
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 118) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 114) (cv$Num 0)))))
                         (cv$Pair (cv_presLang_display_num_as_varn (cv_sub (cv_sub cv_h (cv_snd cv_v)) (cv$Num 1)))
                            (cv$Num 0))))) (cv$Num 0))))) ∧
  (∀cv_v cv_ns cv_h.
     cv_presLang_bvi_to_display_list cv_ns cv_h cv_v =
     cv_if (cv_ispair cv_v)
       (cv$Pair (cv_presLang_bvi_to_display cv_ns cv_h (cv_fst cv_v))
          (cv_presLang_bvi_to_display_list cv_ns cv_h (cv_snd cv_v))) (cv$Num 0)) ∧
  ∀cv_v cv_ns cv_i cv_h.
    cv_presLang_bvi_to_display_lets cv_ns cv_h cv_i cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair
         (cv$Pair (cv$Num 2)
            (cv$Pair (cv_presLang_display_num_as_varn (cv_add cv_h cv_i))
               (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 60) (cv$Pair (cv$Num 45) (cv$Num 0)))))
                  (cv$Pair (cv_presLang_bvi_to_display cv_ns cv_h (cv_fst cv_v)) (cv$Num 0)))))
         (cv_presLang_bvi_to_display_lets cv_ns cv_h (cv_sub cv_i (cv$Num 1)) (cv_snd cv_v))) (cv$Num 0) -/
mutual
def cv_presLang_bvi_to_display : cv → cv → cv → cv
  | cv_ns, cv_h, cv_v =>
    if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
            cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 0)
                (cv.Pair
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 114)
                      (cv.Pair (cv.Num 101)
                        (cv.Pair (cv.Num 116)
                          (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 110) (cv.Num 0))))))))
                  (cv_presLang_bvi_to_display_list cv_ns cv_h (cv_snd cv_v))))
          else
            cv_presLang_separate_lines
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 108)
                  (cv.Pair (cv.Num 101)
                    (cv.Pair (cv.Num 116)
                      (cv.Pair (cv.Num 99)
                        (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 108) (cv.Num 0)))))))))
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 99)
                          (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 108) (cv.Num 0))))))
                      (cv.Pair
                        (cv.Pair (cv.Num 1)
                          (cv_presLang_attach_name cv_ns (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))
                        (cv_presLang_bvi_to_display_list cv_ns cv_h (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                (cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv_REVERSE (cv_genlist_0_lam_display_num_as_v (cv_fst (cv_snd cv_v)) cv_h (cv.Num 0))))
                  (cv.Pair
                    (cv_presLang_bvi_to_display cv_ns (cv_add cv_h (cv_fst (cv_snd cv_v)))
                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                    (cv.Num 0))))
        else
          cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 112) (cv.Num 0))))
                (cv.Pair (cv_presLang_clos_op_to_display cv_ns (cv_fst (cv_snd cv_v)))
                  (cv_presLang_bvi_to_display_list cv_ns cv_h (cv_snd (cv_snd cv_v))))))
      else
        if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
          cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 102)
                    (cv.Pair (cv.Num 111)
                      (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 101) (cv.Num 0)))))))
                (cv.Pair (cv_presLang_display_num_as_varn (cv_sub (cv_sub cv_h (cv_snd (cv_snd cv_v))) (cv.Num 1)))
                  (cv.Pair
                    (cv.Pair (cv.Num 1) (cv_presLang_attach_name cv_ns (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_v)))))
                    (cv.Num 0)))))
        else
          cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 108) (cv.Num 0))))))
                (cv_APPEND
                  (cv.Pair (cv.Pair (cv.Num 1) (cv_presLang_attach_name cv_ns (cv_fst (cv_snd (cv_snd cv_v)))))
                    (cv_presLang_bvi_to_display_list cv_ns cv_h (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                  (if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
                    cv.Pair
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Num 104)
                                (cv.Pair (cv.Num 97)
                                  (cv.Pair (cv.Num 110)
                                    (cv.Pair (cv.Num 100)
                                      (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 114) (cv.Num 0)))))))))
                            (cv.Pair (cv_presLang_display_num_as_varn cv_h)
                              (cv.Pair
                                (cv_presLang_empty_item
                                  (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 45) (cv.Pair (cv.Num 62) (cv.Num 0)))))
                                (cv.Pair
                                  (cv_presLang_bvi_to_display cv_ns (cv_add cv_h (cv.Num 1))
                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                  (cv.Num 0)))))))
                      (cv.Num 0)
                  else cv.Num 0))))
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
            cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 0)
                (cv.Pair
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 107) (cv.Num 0))))))
                  (cv.Pair (cv_presLang_bvi_to_display cv_ns cv_h (cv_snd cv_v)) (cv.Num 0))))
          else
            cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 0)
                (cv.Pair
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 114)
                      (cv.Pair (cv.Num 97)
                        (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 101) (cv.Num 0)))))))
                  (cv.Pair (cv_presLang_bvi_to_display cv_ns cv_h (cv_snd cv_v)) (cv.Num 0))))
        else
          cv_presLang_separate_lines
            (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 116) (cv.Num 0)))))
            (cv_APPEND
              (cv_presLang_bvi_to_display_lets cv_ns cv_h (cv_sub (cv_LENGTH (cv_fst (cv_snd cv_v))) (cv.Num 1))
                (cv_fst (cv_snd cv_v)))
              (cv.Pair
                (cv_presLang_bvi_to_display cv_ns (cv_add cv_h (cv_LENGTH (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v)))
                (cv.Num 0)))
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 102) (cv.Num 0))))
                (cv.Pair (cv_presLang_bvi_to_display cv_ns cv_h (cv_fst (cv_snd cv_v)))
                  (cv.Pair (cv_presLang_bvi_to_display cv_ns cv_h (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_presLang_bvi_to_display cv_ns cv_h (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))))))
        else
          cv_if (cv_ispair cv_v)
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 0)
                (cv.Pair
                  (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 118) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 114) (cv.Num 0)))))
                  (cv.Pair (cv_presLang_display_num_as_varn (cv_sub (cv_sub cv_h (cv_snd cv_v)) (cv.Num 1)))
                    (cv.Num 0)))))
            (cv.Num 0)
  termination_by _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_presLang_bvi_to_display_list : cv → cv → cv → cv
  | cv_ns, cv_h, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      cv.Pair (cv_presLang_bvi_to_display cv_ns cv_h (cv_fst cv_v))
        (cv_presLang_bvi_to_display_list cv_ns cv_h (cv_snd cv_v))
    else cv.Num 0
  termination_by _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_presLang_bvi_to_display_lets : cv → cv → cv → cv → cv
  | cv_ns, cv_h, cv_i, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      cv.Pair
        (cv.Pair (cv.Num 2)
          (cv.Pair (cv_presLang_display_num_as_varn (cv_add cv_h cv_i))
            (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 60) (cv.Pair (cv.Num 45) (cv.Num 0)))))
              (cv.Pair (cv_presLang_bvi_to_display cv_ns cv_h (cv_fst cv_v)) (cv.Num 0)))))
        (cv_presLang_bvi_to_display_lets cv_ns cv_h (cv_sub cv_i (cv.Num 1)) (cv_snd cv_v))
    else cv.Num 0
  termination_by _ _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: from_source_lift_consts_source_lift_consts_lift_mode KeepValue = cv$Num 0 ∧
  from_source_lift_consts_source_lift_consts_lift_mode LiftValues = cv$Num 1 ∧
  from_source_lift_consts_source_lift_consts_lift_mode LiftFunctions = cv$Num 2 -/
def from_source_lift_consts_source_lift_consts_lift_mode : lift_mode → cv
  | KeepValue => cv.Num 0
  | LiftValues => cv.Num 1
  | LiftFunctions => cv.Num 2

/- HOL4: (∀v0 v1. from_pattern_exh_pattern_exh_ctor (TagC v0 v1) = cv$Pair (cv$Num 0) (cv$Pair (cv$Num v0) (cv$Num v1))) ∧
  (∀v0. from_pattern_exh_pattern_exh_ctor (TupC v0) = cv$Pair (cv$Num 1) (cv$Num v0)) ∧
  from_pattern_exh_pattern_exh_ctor RefC = cv$Num 2 -/
def from_pattern_exh_pattern_exh_ctor : ctor → cv
  | TagC v0 v1 => cv.Pair (cv.Num 0) (cv.Pair (cv.Num v0) (cv.Num v1))
  | TupC v0 => cv.Pair (cv.Num 1) (cv.Num v0)
  | RefC => cv.Num 2

/- HOL4: from_pattern_common_pattern_common_position EmptyPos = cv$Num 0 ∧
  ∀v0 v1.
    from_pattern_common_pattern_common_position (Pos v0 v1) =
    cv$Pair (cv$Num v0) (from_pattern_common_pattern_common_position v1) -/
def from_pattern_common_pattern_common_position : position → cv
  | EmptyPos => cv.Num 0
  | Pos v0 v1 => cv.Pair (cv.Num v0) (from_pattern_common_pattern_common_position v1)

/- HOL4: (∀v0 v1.
     from_pattern_semantics_pattern_semantics_dTest (TagLenEq v0 v1) =
     cv$Pair (cv$Num 0) (cv$Pair (cv$Num v0) (cv$Num v1))) ∧
  ∀v0. from_pattern_semantics_pattern_semantics_dTest (LitEq v0) = cv$Pair (cv$Num 1) (from_ast_ast_lit v0) -/
def from_pattern_semantics_pattern_semantics_dTest : dTest → cv
  | pattern_semantics.TagLenEq v0 v1 => cv.Pair (cv.Num 0) (cv.Pair (cv.Num v0) (cv.Num v1))
  | LitEq v0 => cv.Pair (cv.Num 1) (from_ast_ast_lit v0)

/- HOL4: (∀v0 v1.
     from_pattern_semantics_pattern_semantics_dGuard (PosTest v0 v1) =
     cv$Pair (cv$Num 0)
       (cv$Pair (from_pattern_common_pattern_common_position v0) (from_pattern_semantics_pattern_semantics_dTest v1))) ∧
  (∀v0.
     from_pattern_semantics_pattern_semantics_dGuard (Not v0) =
     cv$Pair (cv$Num 1) (from_pattern_semantics_pattern_semantics_dGuard v0)) ∧
  (∀v0 v1.
     from_pattern_semantics_pattern_semantics_dGuard (Conj v0 v1) =
     cv$Pair (cv$Num 2)
       (cv$Pair (from_pattern_semantics_pattern_semantics_dGuard v0)
          (from_pattern_semantics_pattern_semantics_dGuard v1))) ∧
  (∀v0 v1.
     from_pattern_semantics_pattern_semantics_dGuard (Disj v0 v1) =
     cv$Pair (cv$Num 3)
       (cv$Pair (from_pattern_semantics_pattern_semantics_dGuard v0)
          (from_pattern_semantics_pattern_semantics_dGuard v1))) ∧
  from_pattern_semantics_pattern_semantics_dGuard True = cv$Num 4 -/
def from_pattern_semantics_pattern_semantics_dGuard : dGuard → cv
  | PosTest v0 v1 =>
    cv.Pair (cv.Num 0)
      (cv.Pair (from_pattern_common_pattern_common_position v0) (from_pattern_semantics_pattern_semantics_dTest v1))
  | dGuard.Not v0 => cv.Pair (cv.Num 1) (from_pattern_semantics_pattern_semantics_dGuard v0)
  | Conj v0 v1 =>
    cv.Pair (cv.Num 2)
      (cv.Pair (from_pattern_semantics_pattern_semantics_dGuard v0) (from_pattern_semantics_pattern_semantics_dGuard v1))
  | Disj v0 v1 =>
    cv.Pair (cv.Num 3)
      (cv.Pair (from_pattern_semantics_pattern_semantics_dGuard v0) (from_pattern_semantics_pattern_semantics_dGuard v1))
  | dGuard.True => cv.Num 4

/- HOL4: (∀v0. from_pattern_semantics_pattern_semantics_dTree (Leaf v0) = cv$Pair (cv$Num 0) (cv$Num v0)) ∧
  from_pattern_semantics_pattern_semantics_dTree Fail = cv$Num 1 ∧
  from_pattern_semantics_pattern_semantics_dTree TypeFail = cv$Num 2 ∧
  ∀v0 v1 v2.
    from_pattern_semantics_pattern_semantics_dTree (If v0 v1 v2) =
    cv$Pair (cv$Num 3)
      (cv$Pair (from_pattern_semantics_pattern_semantics_dGuard v0)
         (cv$Pair (from_pattern_semantics_pattern_semantics_dTree v1)
            (from_pattern_semantics_pattern_semantics_dTree v2))) -/
def from_pattern_semantics_pattern_semantics_dTree : dTree → cv
  | Leaf v0 => cv.Pair (cv.Num 0) (cv.Num v0)
  | Fail => cv.Num 1
  | TypeFail => cv.Num 2
  | dTree.If v0 v1 v2 =>
    cv.Pair (cv.Num 3)
      (cv.Pair (from_pattern_semantics_pattern_semantics_dGuard v0)
        (cv.Pair (from_pattern_semantics_pattern_semantics_dTree v1) (from_pattern_semantics_pattern_semantics_dTree v2)))

/- HOL4: ∀x_v.
    pair_size_lam_option_size_pair x_v =
    pair_size (λv1. v1) (option_size (pair_size (λv1. v1) (list_size (pair_size (λv1. v1) (λv1. v1))))) x_v -/
def pair_size_lam_option_size_pair (x_v : Nat × Option (Nat × List (Nat × Nat))) : Nat :=
  pair_size (fun v1 => v1) (option_size (pair_size (fun v1 => v1) (list_size (pair_size (fun v1 => v1) fun v1 => v1))))
    x_v

/- HOL4: ∀x_v. pair_size_lam_list_size_pair_s x_v = pair_size (λv1. v1) (list_size (pair_size (λv1. v1) (λv1. v1))) x_v -/
def pair_size_lam_list_size_pair_s (x_v : Nat × List (Nat × Nat)) : Nat :=
  pair_size (fun v1 => v1) (list_size (pair_size (fun v1 => v1) fun v1 => v1)) x_v

/- HOL4: ∀x_v. pair_size_lam_lam x_v = pair_size (λv2. v2) (λv2. v2) x_v -/
def pair_size_lam_lam (x_v : Nat × Nat) : Nat := pair_size (fun v2 => v2) (fun v2 => v2) x_v

/- HOL4: ∀x_v.
    option_size_pair_size_lam_opti x_v =
    option_size (pair_size (λv2. v2) (option_size (pair_size (λv2. v2) (list_size (pair_size (λv2. v2) (λv2. v2))))))
      x_v -/
def option_size_pair_size_lam_opti (x_v : Option (Nat × Option (Nat × List (Nat × Nat)))) : Nat :=
  option_size
    (pair_size (fun v2 => v2)
      (option_size (pair_size (fun v2 => v2) (list_size (pair_size (fun v2 => v2) fun v2 => v2)))))
    x_v

/- HOL4: ∀x_v.
    option_size_pair_size_lam_list x_v =
    option_size (pair_size (λv2. v2) (list_size (pair_size (λv2. v2) (λv2. v2)))) x_v -/
def option_size_pair_size_lam_list (x_v : Option (Nat × List (Nat × Nat))) : Nat :=
  option_size (pair_size (fun v2 => v2) (list_size (pair_size (fun v2 => v2) fun v2 => v2))) x_v

/- HOL4: ∀x_v. OPTION_MAP_Tick_rewrite_wrappe x_v = OPTION_MAP Tick x_v -/
def OPTION_MAP_Tick_rewrite_wrappe (x_v : Option bvi.exp) : Option bvi.exp := OPTION_MAP bvi.Tick x_v

/- HOL4: ∀x_v. OPTION_MAP_FST_SND x_v = OPTION_MAP FST x_v -/
def OPTION_MAP_FST_SND (x_v : Option (Nat × List (Nat × Nat))) : Option Nat := OPTION_MAP Prod.fst x_v

/- HOL4: ∀cv_x1 cv_x2.
    cv_mk_sub cv_x1 cv_x2 =
    (let
       cv0 = cv$Pair (cv$Num 8) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 2)) (cv$Pair cv_x1 (cv$Pair cv_x2 (cv$Num 0))));
       cv1 = cv_bvl_const_dest_simple cv_x2
     in
       cv_if (cv_ispair cv1)
         (let
            cv2 = cv_bvl_const_case_op_const cv_x1
          in
            cv_if (cv_ispair cv2)
              (cv_if (cv_ispair (cv_snd cv2))
                 (cv_if (cv_ispair (cv_snd (cv_snd cv2)))
                    (cv_if (cv_ispair (cv_fst (cv_snd cv2)))
                       (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst (cv_snd cv2)))) cv0
                          (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_snd cv2))))
                             (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_snd cv2)))) cv0
                                (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv2)))) cv0
                                   (cv_if (cv_lt (cv$Num 4) (cv_snd (cv_fst (cv_snd cv2)))) cv0
                                      (cv_if (cv_lt (cv$Num 2) (cv_snd (cv_fst (cv_snd cv2)))) cv0
                                         (cv_if (cv_lt (cv$Num 1) (cv_snd (cv_fst (cv_snd cv2))))
                                            (cv_mk_add_const (cv_fst (cv_snd (cv_snd cv2)))
                                               (cv_int_add (cv_snd cv1) (cv_int_neg (cv_snd (cv_snd (cv_snd cv2))))))
                                            (cv$Pair (cv$Num 8)
                                               (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 2))
                                                  (cv$Pair (cv_fst (cv_snd (cv_snd cv2)))
                                                     (cv$Pair
                                                        (cv$Pair (cv$Num 8)
                                                           (cv$Pair
                                                              (cv$Pair (cv$Num 2)
                                                                 (cv$Pair (cv$Num 0)
                                                                    (cv_int_add (cv_snd cv1)
                                                                       (cv_int_neg (cv_snd (cv_snd (cv_snd cv2)))))))
                                                              (cv$Num 0))) (cv$Num 0)))))))))) cv0)) cv0) (cv$Num 0))
                 (cv$Num 0))
              (let
                 cv3 = cv_bvl_const_dest_simple cv_x1
               in
                 cv_if (cv_ispair cv3)
                   (cv$Pair (cv$Num 8)
                      (cv$Pair
                         (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv_int_add (cv_snd cv1) (cv_int_neg (cv_snd cv3)))))
                         (cv$Num 0))) cv0))
         (let
            cv2 = cv_bvl_const_case_op_const cv_x1
          in
            cv_if (cv_ispair cv2)
              (let
                 cv3 = cv_bvl_const_case_op_const cv_x2
               in
                 cv_if (cv_ispair cv3)
                   (cv_if (cv_ispair (cv_snd cv3))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv3)))
                         (cv_if (cv_ispair (cv_snd cv2))
                            (cv_if (cv_ispair (cv_snd (cv_snd cv2)))
                               (cv_if
                                  (cv_if (cv_eq (cv_fst (cv_snd cv2)) (cv$Pair (cv$Num 2) (cv$Num 1)))
                                     (cv_eq (cv_fst (cv_snd cv3)) (cv$Pair (cv$Num 2) (cv$Num 1))) (cv$Num 0))
                                  (cv$Pair (cv$Num 8)
                                     (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 1))
                                        (cv$Pair
                                           (cv$Pair (cv$Num 8)
                                              (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 2))
                                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv2)))
                                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv3))) (cv$Num 0)))))
                                           (cv$Pair
                                              (cv$Pair (cv$Num 8)
                                                 (cv$Pair
                                                    (cv$Pair (cv$Num 2)
                                                       (cv$Pair (cv$Num 0)
                                                          (cv_int_add (cv_snd (cv_snd (cv_snd cv3)))
                                                             (cv_int_neg (cv_snd (cv_snd (cv_snd cv2))))))) (cv$Num 0)))
                                              (cv$Num 0)))))
                                  (cv_if
                                     (cv_if (cv_eq (cv_fst (cv_snd cv2)) (cv$Pair (cv$Num 2) (cv$Num 1)))
                                        (cv_eq (cv_fst (cv_snd cv3)) (cv$Pair (cv$Num 2) (cv$Num 2))) (cv$Num 0))
                                     (cv$Pair (cv$Num 8)
                                        (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 2))
                                           (cv$Pair
                                              (cv$Pair (cv$Num 8)
                                                 (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 1))
                                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv2)))
                                                       (cv$Pair (cv_fst (cv_snd (cv_snd cv3))) (cv$Num 0)))))
                                              (cv$Pair
                                                 (cv$Pair (cv$Num 8)
                                                    (cv$Pair
                                                       (cv$Pair (cv$Num 2)
                                                          (cv$Pair (cv$Num 0)
                                                             (cv_int_add (cv_snd (cv_snd (cv_snd cv3)))
                                                                (cv_int_neg (cv_snd (cv_snd (cv_snd cv2)))))))
                                                       (cv$Num 0))) (cv$Num 0)))))
                                     (cv_if
                                        (cv_if (cv_eq (cv_fst (cv_snd cv2)) (cv$Pair (cv$Num 2) (cv$Num 2)))
                                           (cv_eq (cv_fst (cv_snd cv3)) (cv$Pair (cv$Num 2) (cv$Num 1))) (cv$Num 0))
                                        (cv_mk_add_const
                                           (cv$Pair (cv$Num 8)
                                              (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 1))
                                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv2)))
                                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv3))) (cv$Num 0)))))
                                           (cv_int_add (cv_snd (cv_snd (cv_snd cv3)))
                                              (cv_int_neg (cv_snd (cv_snd (cv_snd cv2)))))) cv0))) (cv$Num 0))
                            (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) cv0) cv0)) -/
def cv_mk_sub (cv_x1 : cv) (cv_x2 : cv) : cv :=
  let cv0 := cv.Pair (cv.Num 8) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 2)) (cv.Pair cv_x1 (cv.Pair cv_x2 (cv.Num 0))));
  let cv1 := cv_bvl_const_dest_simple cv_x2;
  cv_if (cv_ispair cv1)
    (let cv2 := cv_bvl_const_case_op_const cv_x1;
    cv_if (cv_ispair cv2)
      (cv_if (cv_ispair (cv_snd cv2))
        (cv_if (cv_ispair (cv_snd (cv_snd cv2)))
          (cv_if (cv_ispair (cv_fst (cv_snd cv2)))
            (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_snd cv2)))) cv0
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_snd cv2))))
                (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_snd cv2)))) cv0
                  (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv2)))) cv0
                    (cv_if (cv_lt (cv.Num 4) (cv_snd (cv_fst (cv_snd cv2)))) cv0
                      (cv_if (cv_lt (cv.Num 2) (cv_snd (cv_fst (cv_snd cv2)))) cv0
                        (cv_if (cv_lt (cv.Num 1) (cv_snd (cv_fst (cv_snd cv2))))
                          (cv_mk_add_const (cv_fst (cv_snd (cv_snd cv2)))
                            (cv_int_add (cv_snd cv1) (cv_int_neg (cv_snd (cv_snd (cv_snd cv2))))))
                          (cv.Pair (cv.Num 8)
                            (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 2))
                              (cv.Pair (cv_fst (cv_snd (cv_snd cv2)))
                                (cv.Pair
                                  (cv.Pair (cv.Num 8)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 2)
                                        (cv.Pair (cv.Num 0)
                                          (cv_int_add (cv_snd cv1) (cv_int_neg (cv_snd (cv_snd (cv_snd cv2)))))))
                                      (cv.Num 0)))
                                  (cv.Num 0))))))))))
                cv0))
            cv0)
          (cv.Num 0))
        (cv.Num 0))
      (let cv3 := cv_bvl_const_dest_simple cv_x1;
      cv_if (cv_ispair cv3)
        (cv.Pair (cv.Num 8)
          (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv_int_add (cv_snd cv1) (cv_int_neg (cv_snd cv3)))))
            (cv.Num 0)))
        cv0))
    (let cv2 := cv_bvl_const_case_op_const cv_x1;
    cv_if (cv_ispair cv2)
      (let cv3 := cv_bvl_const_case_op_const cv_x2;
      cv_if (cv_ispair cv3)
        (cv_if (cv_ispair (cv_snd cv3))
          (cv_if (cv_ispair (cv_snd (cv_snd cv3)))
            (cv_if (cv_ispair (cv_snd cv2))
              (cv_if (cv_ispair (cv_snd (cv_snd cv2)))
                (cv_if
                  (cv_if (cv_eq (cv_fst (cv_snd cv2)) (cv.Pair (cv.Num 2) (cv.Num 1)))
                    (cv_eq (cv_fst (cv_snd cv3)) (cv.Pair (cv.Num 2) (cv.Num 1))) (cv.Num 0))
                  (cv.Pair (cv.Num 8)
                    (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 1))
                      (cv.Pair
                        (cv.Pair (cv.Num 8)
                          (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 2))
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv2)))
                              (cv.Pair (cv_fst (cv_snd (cv_snd cv3))) (cv.Num 0)))))
                        (cv.Pair
                          (cv.Pair (cv.Num 8)
                            (cv.Pair
                              (cv.Pair (cv.Num 2)
                                (cv.Pair (cv.Num 0)
                                  (cv_int_add (cv_snd (cv_snd (cv_snd cv3)))
                                    (cv_int_neg (cv_snd (cv_snd (cv_snd cv2)))))))
                              (cv.Num 0)))
                          (cv.Num 0)))))
                  (cv_if
                    (cv_if (cv_eq (cv_fst (cv_snd cv2)) (cv.Pair (cv.Num 2) (cv.Num 1)))
                      (cv_eq (cv_fst (cv_snd cv3)) (cv.Pair (cv.Num 2) (cv.Num 2))) (cv.Num 0))
                    (cv.Pair (cv.Num 8)
                      (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 2))
                        (cv.Pair
                          (cv.Pair (cv.Num 8)
                            (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 1))
                              (cv.Pair (cv_fst (cv_snd (cv_snd cv2)))
                                (cv.Pair (cv_fst (cv_snd (cv_snd cv3))) (cv.Num 0)))))
                          (cv.Pair
                            (cv.Pair (cv.Num 8)
                              (cv.Pair
                                (cv.Pair (cv.Num 2)
                                  (cv.Pair (cv.Num 0)
                                    (cv_int_add (cv_snd (cv_snd (cv_snd cv3)))
                                      (cv_int_neg (cv_snd (cv_snd (cv_snd cv2)))))))
                                (cv.Num 0)))
                            (cv.Num 0)))))
                    (cv_if
                      (cv_if (cv_eq (cv_fst (cv_snd cv2)) (cv.Pair (cv.Num 2) (cv.Num 2)))
                        (cv_eq (cv_fst (cv_snd cv3)) (cv.Pair (cv.Num 2) (cv.Num 1))) (cv.Num 0))
                      (cv_mk_add_const
                        (cv.Pair (cv.Num 8)
                          (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 1))
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv2)))
                              (cv.Pair (cv_fst (cv_snd (cv_snd cv3))) (cv.Num 0)))))
                        (cv_int_add (cv_snd (cv_snd (cv_snd cv3))) (cv_int_neg (cv_snd (cv_snd (cv_snd cv2))))))
                      cv0)))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0))
        cv0)
      cv0)

/- HOL4: ∀cv_x1 cv_x2.
    cv_mk_mul cv_x1 cv_x2 =
    (let
       cv0 = cv$Pair (cv$Num 8) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 3)) (cv$Pair cv_x1 (cv$Pair cv_x2 (cv$Num 0))));
       cv1 = cv_bvl_const_dest_simple cv_x2
     in
       cv_if (cv_ispair cv1)
         (let
            cv2 = cv_bvl_const_case_op_const cv_x1
          in
            cv_if (cv_ispair cv2)
              (cv_if (cv_ispair (cv_snd cv2))
                 (cv_if (cv_ispair (cv_fst (cv_snd cv2)))
                    (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst (cv_snd cv2)))) cv0
                       (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_snd cv2))))
                          (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_snd cv2)))) cv0
                             (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv2)))) cv0
                                (cv_if (cv_lt (cv$Num 4) (cv_snd (cv_fst (cv_snd cv2)))) cv0
                                   (cv_if (cv_lt (cv$Num 2) (cv_snd (cv_fst (cv_snd cv2))))
                                      (cv_if (cv_lt (cv$Num 3) (cv_snd (cv_fst (cv_snd cv2)))) cv0
                                         (cv_if (cv_ispair (cv_snd (cv_snd cv2)))
                                            (cv$Pair (cv$Num 8)
                                               (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 3))
                                                  (cv$Pair (cv_fst (cv_snd (cv_snd cv2)))
                                                     (cv$Pair
                                                        (cv$Pair (cv$Num 8)
                                                           (cv$Pair
                                                              (cv$Pair (cv$Num 2)
                                                                 (cv$Pair (cv$Num 0)
                                                                    (cv_int_mul (cv_snd cv1)
                                                                       (cv_snd (cv_snd (cv_snd cv2)))))) (cv$Num 0)))
                                                        (cv$Num 0))))) (cv$Num 0))) cv0)))) cv0)) cv0) (cv$Num 0))
              (let
                 cv3 = cv_bvl_const_dest_simple cv_x1
               in
                 cv_if (cv_ispair cv3)
                   (cv$Pair (cv$Num 8)
                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv_int_mul (cv_snd cv1) (cv_snd cv3))))
                         (cv$Num 0)))
                   (cv_if (cv_eq (cv_snd cv1) (cv$Num 1)) cv_x1
                      (cv_if (cv_eq (cv_snd cv1) (cv_int_neg (cv$Num 1)))
                         (let
                            cv4 =
                              cv$Pair (cv$Num 8)
                                (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 2))
                                   (cv$Pair cv_x1
                                      (cv$Pair
                                         (cv$Pair (cv$Num 8)
                                            (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))
                                         (cv$Num 0))))
                          in
                            cv_if (cv_ispair cv2)
                              (cv_if (cv_ispair (cv_snd cv2))
                                 (cv_if (cv_ispair (cv_snd (cv_snd cv2)))
                                    (cv_if (cv_ispair (cv_fst (cv_snd cv2)))
                                       (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst (cv_snd cv2)))) cv4
                                          (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_snd cv2))))
                                             (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_snd cv2)))) cv4
                                                (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv2)))) cv4
                                                   (cv_if (cv_lt (cv$Num 4) (cv_snd (cv_fst (cv_snd cv2)))) cv4
                                                      (cv_if (cv_lt (cv$Num 2) (cv_snd (cv_fst (cv_snd cv2)))) cv4
                                                         (cv_if (cv_lt (cv$Num 1) (cv_snd (cv_fst (cv_snd cv2))))
                                                            (cv_mk_add_const (cv_fst (cv_snd (cv_snd cv2)))
                                                               (cv_int_neg (cv_snd (cv_snd (cv_snd cv2)))))
                                                            (cv$Pair (cv$Num 8)
                                                               (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 2))
                                                                  (cv$Pair (cv_fst (cv_snd (cv_snd cv2)))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 8)
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 2)
                                                                                 (cv$Pair (cv$Num 0)
                                                                                    (cv_int_neg
                                                                                       (cv_snd (cv_snd (cv_snd cv2))))))
                                                                              (cv$Num 0))) (cv$Num 0)))))))))) cv4)) cv4)
                                    (cv$Num 0)) (cv$Num 0))
                              (cv_if (cv_ispair cv3)
                                 (cv$Pair (cv$Num 8)
                                    (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv_int_neg (cv_snd cv3))))
                                       (cv$Num 0))) cv4)) cv0))))
         (let
            cv2 = cv_bvl_const_case_op_const cv_x1
          in
            cv_if (cv_ispair cv2)
              (let
                 cv3 = cv_bvl_const_case_op_const cv_x2
               in
                 cv_if (cv_ispair cv3)
                   (cv_if (cv_ispair (cv_snd cv3))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv3)))
                         (cv_if (cv_ispair (cv_snd cv2))
                            (cv_if (cv_ispair (cv_snd (cv_snd cv2)))
                               (cv_if
                                  (cv_if (cv_eq (cv_fst (cv_snd cv2)) (cv$Pair (cv$Num 2) (cv$Num 3)))
                                     (cv_eq (cv_fst (cv_snd cv3)) (cv$Pair (cv$Num 2) (cv$Num 3))) (cv$Num 0))
                                  (cv$Pair (cv$Num 8)
                                     (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 3))
                                        (cv$Pair
                                           (cv$Pair (cv$Num 8)
                                              (cv$Pair
                                                 (cv$Pair (cv$Num 2)
                                                    (cv$Pair (cv$Num 0)
                                                       (cv_int_mul (cv_snd (cv_snd (cv_snd cv3)))
                                                          (cv_snd (cv_snd (cv_snd cv2)))))) (cv$Num 0)))
                                           (cv$Pair
                                              (cv$Pair (cv$Num 8)
                                                 (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 3))
                                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv2)))
                                                       (cv$Pair (cv_fst (cv_snd (cv_snd cv3))) (cv$Num 0))))) (cv$Num 0)))))
                                  cv0) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) cv0) cv0)) -/
def cv_mk_mul (cv_x1 : cv) (cv_x2 : cv) : cv :=
  let cv0 := cv.Pair (cv.Num 8) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 3)) (cv.Pair cv_x1 (cv.Pair cv_x2 (cv.Num 0))));
  let cv1 := cv_bvl_const_dest_simple cv_x2;
  cv_if (cv_ispair cv1)
    (let cv2 := cv_bvl_const_case_op_const cv_x1;
    cv_if (cv_ispair cv2)
      (cv_if (cv_ispair (cv_snd cv2))
        (cv_if (cv_ispair (cv_fst (cv_snd cv2)))
          (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_snd cv2)))) cv0
            (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_snd cv2))))
              (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_snd cv2)))) cv0
                (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv2)))) cv0
                  (cv_if (cv_lt (cv.Num 4) (cv_snd (cv_fst (cv_snd cv2)))) cv0
                    (cv_if (cv_lt (cv.Num 2) (cv_snd (cv_fst (cv_snd cv2))))
                      (cv_if (cv_lt (cv.Num 3) (cv_snd (cv_fst (cv_snd cv2)))) cv0
                        (cv_if (cv_ispair (cv_snd (cv_snd cv2)))
                          (cv.Pair (cv.Num 8)
                            (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 3))
                              (cv.Pair (cv_fst (cv_snd (cv_snd cv2)))
                                (cv.Pair
                                  (cv.Pair (cv.Num 8)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 2)
                                        (cv.Pair (cv.Num 0) (cv_int_mul (cv_snd cv1) (cv_snd (cv_snd (cv_snd cv2))))))
                                      (cv.Num 0)))
                                  (cv.Num 0)))))
                          (cv.Num 0)))
                      cv0))))
              cv0))
          cv0)
        (cv.Num 0))
      (let cv3 := cv_bvl_const_dest_simple cv_x1;
      cv_if (cv_ispair cv3)
        (cv.Pair (cv.Num 8)
          (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv_int_mul (cv_snd cv1) (cv_snd cv3)))) (cv.Num 0)))
        (cv_if (cv_eq (cv_snd cv1) (cv.Num 1)) cv_x1
          (cv_if (cv_eq (cv_snd cv1) (cv_int_neg (cv.Num 1)))
            (let cv4 :=
              cv.Pair (cv.Num 8)
                (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 2))
                  (cv.Pair cv_x1
                    (cv.Pair
                      (cv.Pair (cv.Num 8) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0)))
                      (cv.Num 0))));
            cv_if (cv_ispair cv2)
              (cv_if (cv_ispair (cv_snd cv2))
                (cv_if (cv_ispair (cv_snd (cv_snd cv2)))
                  (cv_if (cv_ispair (cv_fst (cv_snd cv2)))
                    (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_snd cv2)))) cv4
                      (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_snd cv2))))
                        (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_snd cv2)))) cv4
                          (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv2)))) cv4
                            (cv_if (cv_lt (cv.Num 4) (cv_snd (cv_fst (cv_snd cv2)))) cv4
                              (cv_if (cv_lt (cv.Num 2) (cv_snd (cv_fst (cv_snd cv2)))) cv4
                                (cv_if (cv_lt (cv.Num 1) (cv_snd (cv_fst (cv_snd cv2))))
                                  (cv_mk_add_const (cv_fst (cv_snd (cv_snd cv2)))
                                    (cv_int_neg (cv_snd (cv_snd (cv_snd cv2)))))
                                  (cv.Pair (cv.Num 8)
                                    (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 2))
                                      (cv.Pair (cv_fst (cv_snd (cv_snd cv2)))
                                        (cv.Pair
                                          (cv.Pair (cv.Num 8)
                                            (cv.Pair
                                              (cv.Pair (cv.Num 2)
                                                (cv.Pair (cv.Num 0) (cv_int_neg (cv_snd (cv_snd (cv_snd cv2))))))
                                              (cv.Num 0)))
                                          (cv.Num 0))))))))))
                        cv4))
                    cv4)
                  (cv.Num 0))
                (cv.Num 0))
              (cv_if (cv_ispair cv3)
                (cv.Pair (cv.Num 8)
                  (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv_int_neg (cv_snd cv3)))) (cv.Num 0)))
                cv4))
            cv0))))
    (let cv2 := cv_bvl_const_case_op_const cv_x1;
    cv_if (cv_ispair cv2)
      (let cv3 := cv_bvl_const_case_op_const cv_x2;
      cv_if (cv_ispair cv3)
        (cv_if (cv_ispair (cv_snd cv3))
          (cv_if (cv_ispair (cv_snd (cv_snd cv3)))
            (cv_if (cv_ispair (cv_snd cv2))
              (cv_if (cv_ispair (cv_snd (cv_snd cv2)))
                (cv_if
                  (cv_if (cv_eq (cv_fst (cv_snd cv2)) (cv.Pair (cv.Num 2) (cv.Num 3)))
                    (cv_eq (cv_fst (cv_snd cv3)) (cv.Pair (cv.Num 2) (cv.Num 3))) (cv.Num 0))
                  (cv.Pair (cv.Num 8)
                    (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 3))
                      (cv.Pair
                        (cv.Pair (cv.Num 8)
                          (cv.Pair
                            (cv.Pair (cv.Num 2)
                              (cv.Pair (cv.Num 0)
                                (cv_int_mul (cv_snd (cv_snd (cv_snd cv3))) (cv_snd (cv_snd (cv_snd cv2))))))
                            (cv.Num 0)))
                        (cv.Pair
                          (cv.Pair (cv.Num 8)
                            (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 3))
                              (cv.Pair (cv_fst (cv_snd (cv_snd cv2)))
                                (cv.Pair (cv_fst (cv_snd (cv_snd cv3))) (cv.Num 0)))))
                          (cv.Num 0)))))
                  cv0)
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0))
        cv0)
      cv0)

/- HOL4: ∀cv_x1 cv_x2.
    cv_mk_add cv_x1 cv_x2 =
    (let
       cv0 = cv$Pair (cv$Num 8) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 1)) (cv$Pair cv_x1 (cv$Pair cv_x2 (cv$Num 0))));
       cv1 = cv_bvl_const_dest_simple cv_x2
     in
       cv_if (cv_ispair cv1)
         (let
            cv2 = cv_bvl_const_case_op_const cv_x1
          in
            cv_if (cv_ispair cv2)
              (cv_if (cv_ispair (cv_snd cv2))
                 (cv_if (cv_ispair (cv_snd (cv_snd cv2)))
                    (cv_if (cv_ispair (cv_fst (cv_snd cv2)))
                       (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst (cv_snd cv2)))) cv0
                          (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_snd cv2))))
                             (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_snd cv2)))) cv0
                                (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv2)))) cv0
                                   (cv_if (cv_lt (cv$Num 4) (cv_snd (cv_fst (cv_snd cv2)))) cv0
                                      (cv_if (cv_lt (cv$Num 2) (cv_snd (cv_fst (cv_snd cv2)))) cv0
                                         (cv_if (cv_lt (cv$Num 1) (cv_snd (cv_fst (cv_snd cv2))))
                                            (cv$Pair (cv$Num 8)
                                               (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 2))
                                                  (cv$Pair (cv_fst (cv_snd (cv_snd cv2)))
                                                     (cv$Pair
                                                        (cv$Pair (cv$Num 8)
                                                           (cv$Pair
                                                              (cv$Pair (cv$Num 2)
                                                                 (cv$Pair (cv$Num 0)
                                                                    (cv_int_add (cv_snd cv1)
                                                                       (cv_snd (cv_snd (cv_snd cv2)))))) (cv$Num 0)))
                                                        (cv$Num 0)))))
                                            (cv_mk_add_const (cv_fst (cv_snd (cv_snd cv2)))
                                               (cv_int_add (cv_snd cv1) (cv_snd (cv_snd (cv_snd cv2)))))))))) cv0)) cv0)
                    (cv$Num 0)) (cv$Num 0))
              (let
                 cv3 = cv_bvl_const_dest_simple cv_x1
               in
                 cv_if (cv_ispair cv3)
                   (cv$Pair (cv$Num 8)
                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv_int_add (cv_snd cv1) (cv_snd cv3))))
                         (cv$Num 0))) (cv_mk_add_const cv_x1 (cv_snd cv1))))
         (let
            cv2 = cv_bvl_const_case_op_const cv_x1
          in
            cv_if (cv_ispair cv2)
              (let
                 cv3 = cv_bvl_const_case_op_const cv_x2
               in
                 cv_if (cv_ispair cv3)
                   (cv_if (cv_ispair (cv_snd cv3))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv3)))
                         (cv_if (cv_ispair (cv_snd cv2))
                            (cv_if (cv_ispair (cv_snd (cv_snd cv2)))
                               (cv_if
                                  (cv_if (cv_eq (cv_fst (cv_snd cv2)) (cv$Pair (cv$Num 2) (cv$Num 1)))
                                     (cv_eq (cv_fst (cv_snd cv3)) (cv$Pair (cv$Num 2) (cv$Num 1))) (cv$Num 0))
                                  (cv_mk_add_const
                                     (cv$Pair (cv$Num 8)
                                        (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 1))
                                           (cv$Pair (cv_fst (cv_snd (cv_snd cv2)))
                                              (cv$Pair (cv_fst (cv_snd (cv_snd cv3))) (cv$Num 0)))))
                                     (cv_int_add (cv_snd (cv_snd (cv_snd cv3))) (cv_snd (cv_snd (cv_snd cv2)))))
                                  (cv_if
                                     (cv_if (cv_eq (cv_fst (cv_snd cv2)) (cv$Pair (cv$Num 2) (cv$Num 1)))
                                        (cv_eq (cv_fst (cv_snd cv3)) (cv$Pair (cv$Num 2) (cv$Num 2))) (cv$Num 0))
                                     (cv$Pair (cv$Num 8)
                                        (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 2))
                                           (cv$Pair
                                              (cv$Pair (cv$Num 8)
                                                 (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 2))
                                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv2)))
                                                       (cv$Pair (cv_fst (cv_snd (cv_snd cv3))) (cv$Num 0)))))
                                              (cv$Pair
                                                 (cv$Pair (cv$Num 8)
                                                    (cv$Pair
                                                       (cv$Pair (cv$Num 2)
                                                          (cv$Pair (cv$Num 0)
                                                             (cv_int_add (cv_snd (cv_snd (cv_snd cv3)))
                                                                (cv_snd (cv_snd (cv_snd cv2)))))) (cv$Num 0)))
                                                 (cv$Num 0)))))
                                     (cv_if
                                        (cv_if (cv_eq (cv_fst (cv_snd cv2)) (cv$Pair (cv$Num 2) (cv$Num 2)))
                                           (cv_eq (cv_fst (cv_snd cv3)) (cv$Pair (cv$Num 2) (cv$Num 1))) (cv$Num 0))
                                        (cv_mk_add_const
                                           (cv$Pair (cv$Num 8)
                                              (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 2))
                                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv2)))
                                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv3))) (cv$Num 0)))))
                                           (cv_int_add (cv_snd (cv_snd (cv_snd cv3))) (cv_snd (cv_snd (cv_snd cv2)))))
                                        cv0))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) cv0) cv0)) -/
def cv_mk_add (cv_x1 : cv) (cv_x2 : cv) : cv :=
  let cv0 := cv.Pair (cv.Num 8) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 1)) (cv.Pair cv_x1 (cv.Pair cv_x2 (cv.Num 0))));
  let cv1 := cv_bvl_const_dest_simple cv_x2;
  cv_if (cv_ispair cv1)
    (let cv2 := cv_bvl_const_case_op_const cv_x1;
    cv_if (cv_ispair cv2)
      (cv_if (cv_ispair (cv_snd cv2))
        (cv_if (cv_ispair (cv_snd (cv_snd cv2)))
          (cv_if (cv_ispair (cv_fst (cv_snd cv2)))
            (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_snd cv2)))) cv0
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_snd cv2))))
                (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_snd cv2)))) cv0
                  (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv2)))) cv0
                    (cv_if (cv_lt (cv.Num 4) (cv_snd (cv_fst (cv_snd cv2)))) cv0
                      (cv_if (cv_lt (cv.Num 2) (cv_snd (cv_fst (cv_snd cv2)))) cv0
                        (cv_if (cv_lt (cv.Num 1) (cv_snd (cv_fst (cv_snd cv2))))
                          (cv.Pair (cv.Num 8)
                            (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 2))
                              (cv.Pair (cv_fst (cv_snd (cv_snd cv2)))
                                (cv.Pair
                                  (cv.Pair (cv.Num 8)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 2)
                                        (cv.Pair (cv.Num 0) (cv_int_add (cv_snd cv1) (cv_snd (cv_snd (cv_snd cv2))))))
                                      (cv.Num 0)))
                                  (cv.Num 0)))))
                          (cv_mk_add_const (cv_fst (cv_snd (cv_snd cv2)))
                            (cv_int_add (cv_snd cv1) (cv_snd (cv_snd (cv_snd cv2))))))))))
                cv0))
            cv0)
          (cv.Num 0))
        (cv.Num 0))
      (let cv3 := cv_bvl_const_dest_simple cv_x1;
      cv_if (cv_ispair cv3)
        (cv.Pair (cv.Num 8)
          (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv_int_add (cv_snd cv1) (cv_snd cv3)))) (cv.Num 0)))
        (cv_mk_add_const cv_x1 (cv_snd cv1))))
    (let cv2 := cv_bvl_const_case_op_const cv_x1;
    cv_if (cv_ispair cv2)
      (let cv3 := cv_bvl_const_case_op_const cv_x2;
      cv_if (cv_ispair cv3)
        (cv_if (cv_ispair (cv_snd cv3))
          (cv_if (cv_ispair (cv_snd (cv_snd cv3)))
            (cv_if (cv_ispair (cv_snd cv2))
              (cv_if (cv_ispair (cv_snd (cv_snd cv2)))
                (cv_if
                  (cv_if (cv_eq (cv_fst (cv_snd cv2)) (cv.Pair (cv.Num 2) (cv.Num 1)))
                    (cv_eq (cv_fst (cv_snd cv3)) (cv.Pair (cv.Num 2) (cv.Num 1))) (cv.Num 0))
                  (cv_mk_add_const
                    (cv.Pair (cv.Num 8)
                      (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 1))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv2))) (cv.Pair (cv_fst (cv_snd (cv_snd cv3))) (cv.Num 0)))))
                    (cv_int_add (cv_snd (cv_snd (cv_snd cv3))) (cv_snd (cv_snd (cv_snd cv2)))))
                  (cv_if
                    (cv_if (cv_eq (cv_fst (cv_snd cv2)) (cv.Pair (cv.Num 2) (cv.Num 1)))
                      (cv_eq (cv_fst (cv_snd cv3)) (cv.Pair (cv.Num 2) (cv.Num 2))) (cv.Num 0))
                    (cv.Pair (cv.Num 8)
                      (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 2))
                        (cv.Pair
                          (cv.Pair (cv.Num 8)
                            (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 2))
                              (cv.Pair (cv_fst (cv_snd (cv_snd cv2)))
                                (cv.Pair (cv_fst (cv_snd (cv_snd cv3))) (cv.Num 0)))))
                          (cv.Pair
                            (cv.Pair (cv.Num 8)
                              (cv.Pair
                                (cv.Pair (cv.Num 2)
                                  (cv.Pair (cv.Num 0)
                                    (cv_int_add (cv_snd (cv_snd (cv_snd cv3))) (cv_snd (cv_snd (cv_snd cv2))))))
                                (cv.Num 0)))
                            (cv.Num 0)))))
                    (cv_if
                      (cv_if (cv_eq (cv_fst (cv_snd cv2)) (cv.Pair (cv.Num 2) (cv.Num 2)))
                        (cv_eq (cv_fst (cv_snd cv3)) (cv.Pair (cv.Num 2) (cv.Num 1))) (cv.Num 0))
                      (cv_mk_add_const
                        (cv.Pair (cv.Num 8)
                          (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 2))
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv2)))
                              (cv.Pair (cv_fst (cv_snd (cv_snd cv3))) (cv.Num 0)))))
                        (cv_int_add (cv_snd (cv_snd (cv_snd cv3))) (cv_snd (cv_snd (cv_snd cv2)))))
                      cv0)))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0))
        cv0)
      cv0)

/- HOL4: (∀cv_v0 cv_v.
     cv_merge_alt cv_v0 cv_v =
     (let
        cv0 = cv$Pair cv_v0 cv_v
      in
        cv_if (cv_ispair cv0)
          (cv_if (cv_ispair (cv_fst cv0))
             (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst cv0)))
                (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst cv0)))
                   (cv_if (cv_ispair (cv_snd cv0))
                      (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv0)))
                         (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv0)))
                            (cv_if (cv_eq (cv_snd (cv_fst cv0)) (cv_snd (cv_snd cv0)))
                               (cv$Pair (cv$Num 3) (cv_snd (cv_fst cv0))) (cv$Num 4)) (cv$Num 4)) (cv$Num 4))
                      (cv_if (cv_lt (cv$Num 4) (cv_snd cv0)) (cv$Pair (cv$Num 3) (cv_snd (cv_fst cv0))) (cv$Num 4)))
                   (cv_if (cv_ispair (cv_snd cv0))
                      (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv0)))
                         (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv0))) (cv$Num 4)
                            (cv_if
                               (cv_if
                                  (cv_eq (cv_LENGTH (cv_snd (cv_snd (cv_fst cv0))))
                                     (cv_LENGTH (cv_snd (cv_snd (cv_snd cv0)))))
                                  (cv_eq (cv_fst (cv_snd (cv_fst cv0))) (cv_fst (cv_snd (cv_snd cv0)))) (cv$Num 0))
                               (cv$Pair (cv$Num 2)
                                  (cv$Pair (cv_fst (cv_snd (cv_fst cv0)))
                                     (cv_merge_alts (cv_snd (cv_snd (cv_fst cv0))) (cv_snd (cv_snd (cv_snd cv0))))))
                               (cv$Num 4))) (cv$Num 4))
                      (cv_if (cv_lt (cv$Num 4) (cv_snd cv0))
                         (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd (cv_fst cv0))) (cv_snd (cv_snd (cv_fst cv0)))))
                         (cv$Num 4))))
                (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst cv0)))
                   (cv_if (cv_ispair (cv_snd cv0))
                      (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv0))) (cv$Num 4)
                         (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv0)))
                            (cv_if
                               (cv_if (cv_eq (cv_fst (cv_snd (cv_fst cv0))) (cv_fst (cv_snd (cv_snd cv0))))
                                  (cv_if
                                     (cv_eq (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                        (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                                     (cv_if
                                        (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))
                                           (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                        (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))
                                           (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))) (cv$Num 0)) (cv$Num 0))
                                  (cv$Num 0))
                               (cv$Pair (cv$Num 1)
                                  (cv$Pair (cv_fst (cv_snd (cv_fst cv0)))
                                     (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))
                                           (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))) (cv$Num 4)) (cv$Num 4)))
                      (cv_if (cv_lt (cv$Num 4) (cv_snd cv0))
                         (cv$Pair (cv$Num 1)
                            (cv$Pair (cv_fst (cv_snd (cv_fst cv0)))
                               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                  (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))
                                     (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))) (cv$Num 4)))
                   (cv_if (cv_ispair (cv_snd cv0))
                      (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv0))) (cv$Num 4)
                         (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv0))) (cv$Num 4)
                            (cv_if
                               (cv_if (cv_eq (cv_fst (cv_snd (cv_fst cv0))) (cv_fst (cv_snd (cv_snd cv0))))
                                  (cv_eq (cv_snd (cv_snd (cv_fst cv0))) (cv_snd (cv_snd (cv_snd cv0)))) (cv$Num 0))
                               (cv$Pair (cv$Num 0)
                                  (cv$Pair (cv_fst (cv_snd (cv_fst cv0))) (cv_snd (cv_snd (cv_fst cv0))))) (cv$Num 4))))
                      (cv_if (cv_lt (cv$Num 4) (cv_snd cv0))
                         (cv$Pair (cv$Num 0) (cv$Pair (cv_fst (cv_snd (cv_fst cv0))) (cv_snd (cv_snd (cv_fst cv0)))))
                         (cv$Num 4))))) (cv_if (cv_lt (cv$Num 4) (cv_fst cv0)) (cv_snd cv0) (cv$Num 4))) (cv$Num 0))) ∧
  ∀cv_v0 cv_v.
    cv_merge_alts cv_v0 cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_ispair (cv_snd cv0))
               (cv$Pair (cv_merge_alt (cv_fst (cv_fst cv0)) (cv_fst (cv_snd cv0)))
                  (cv_merge_alts (cv_snd (cv_fst cv0)) (cv_snd (cv_snd cv0)))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) -/
mutual
def cv_merge_alt : cv → cv → cv
  | cv_v0, cv_v =>
    let cv0 := cv.Pair cv_v0 cv_v;
    if h : c2b (cv_ispair cv0) then
      if h : c2b (cv_ispair (cv_fst cv0)) then
        if h : c2b (cv_lt (cv.Num 1) (cv_fst (cv_fst cv0))) then
          if h : c2b (cv_lt (cv.Num 2) (cv_fst (cv_fst cv0))) then
            cv_if (cv_ispair (cv_snd cv0))
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv0)))
                (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv0)))
                  (cv_if (cv_eq (cv_snd (cv_fst cv0)) (cv_snd (cv_snd cv0))) (cv.Pair (cv.Num 3) (cv_snd (cv_fst cv0)))
                    (cv.Num 4))
                  (cv.Num 4))
                (cv.Num 4))
              (cv_if (cv_lt (cv.Num 4) (cv_snd cv0)) (cv.Pair (cv.Num 3) (cv_snd (cv_fst cv0))) (cv.Num 4))
          else
            if h : c2b (cv_ispair (cv_snd cv0)) then
              if h : c2b (cv_lt (cv.Num 1) (cv_fst (cv_snd cv0))) then
                if h : c2b (cv_lt (cv.Num 2) (cv_fst (cv_snd cv0))) then cv.Num 4
                else
                  if h :
                      c2b
                        (cv_if
                          (cv_eq (cv_LENGTH (cv_snd (cv_snd (cv_fst cv0)))) (cv_LENGTH (cv_snd (cv_snd (cv_snd cv0)))))
                          (cv_eq (cv_fst (cv_snd (cv_fst cv0))) (cv_fst (cv_snd (cv_snd cv0)))) (cv.Num 0)) then
                    cv.Pair (cv.Num 2)
                      (cv.Pair (cv_fst (cv_snd (cv_fst cv0)))
                        (cv_merge_alts (cv_snd (cv_snd (cv_fst cv0))) (cv_snd (cv_snd (cv_snd cv0)))))
                  else cv.Num 4
              else cv.Num 4
            else
              cv_if (cv_lt (cv.Num 4) (cv_snd cv0))
                (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd (cv_fst cv0))) (cv_snd (cv_snd (cv_fst cv0))))) (cv.Num 4)
        else
          cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst cv0)))
            (cv_if (cv_ispair (cv_snd cv0))
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv0))) (cv.Num 4)
                (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv0)))
                  (cv_if
                    (cv_if (cv_eq (cv_fst (cv_snd (cv_fst cv0))) (cv_fst (cv_snd (cv_snd cv0))))
                      (cv_if (cv_eq (cv_fst (cv_snd (cv_snd (cv_fst cv0)))) (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                        (cv_if
                          (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))
                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                          (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                          (cv.Num 0))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv_fst (cv_snd (cv_fst cv0)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                    (cv.Num 4))
                  (cv.Num 4)))
              (cv_if (cv_lt (cv.Num 4) (cv_snd cv0))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv_fst (cv_snd (cv_fst cv0)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))
                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                (cv.Num 4)))
            (cv_if (cv_ispair (cv_snd cv0))
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv0))) (cv.Num 4)
                (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv0))) (cv.Num 4)
                  (cv_if
                    (cv_if (cv_eq (cv_fst (cv_snd (cv_fst cv0))) (cv_fst (cv_snd (cv_snd cv0))))
                      (cv_eq (cv_snd (cv_snd (cv_fst cv0))) (cv_snd (cv_snd (cv_snd cv0)))) (cv.Num 0))
                    (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd (cv_fst cv0))) (cv_snd (cv_snd (cv_fst cv0)))))
                    (cv.Num 4))))
              (cv_if (cv_lt (cv.Num 4) (cv_snd cv0))
                (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd (cv_fst cv0))) (cv_snd (cv_snd (cv_fst cv0))))) (cv.Num 4)))
      else cv_if (cv_lt (cv.Num 4) (cv_fst cv0)) (cv_snd cv0) (cv.Num 4)
    else cv.Num 0
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_merge_alts : cv → cv → cv
  | cv_v0, cv_v =>
    let cv0 := cv.Pair cv_v0 cv_v;
    if h : c2b (cv_ispair cv0) then
      if h : c2b (cv_ispair (cv_fst cv0)) then
        if h : c2b (cv_ispair (cv_snd cv0)) then
          cv.Pair (cv_merge_alt (cv_fst (cv_fst cv0)) (cv_fst (cv_snd cv0)))
            (cv_merge_alts (cv_snd (cv_fst cv0)) (cv_snd (cv_snd cv0)))
        else cv.Num 0
      else cv.Num 0
    else cv.Num 0
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: from_clos_known_clos_known_val_approx (ClosNoInline v0 v1) = cv$Pair (cv$Num 0) (cv$Pair (cv$Num v0) (cv$Num v1)) ∧
  from_clos_known_clos_known_val_approx (Clos v0 v1 v2 v3) =
  cv$Pair (cv$Num 1) (cv$Pair (cv$Num v0) (cv$Pair (cv$Num v1) (cv$Pair (from_closLang_closLang_exp v2) (cv$Num v3)))) ∧
  from_clos_known_clos_known_val_approx (Tuple v0 v1) =
  cv$Pair (cv$Num 2) (cv$Pair (cv$Num v0) (from_list from_clos_known_clos_known_val_approx v1)) ∧
  from_clos_known_clos_known_val_approx (Int v0) = cv$Pair (cv$Num 3) (from_int v0) ∧
  from_clos_known_clos_known_val_approx Other = cv$Num 4 ∧ from_clos_known_clos_known_val_approx Impossible = cv$Num 5 -/
def from_clos_known_clos_known_val_approx : val_approx → cv
  | ClosNoInline v0 v1 => cv.Pair (cv.Num 0) (cv.Pair (cv.Num v0) (cv.Num v1))
  | clos_known.Clos v0 v1 v2 v3 =>
    cv.Pair (cv.Num 1) (cv.Pair (cv.Num v0) (cv.Pair (cv.Num v1) (cv.Pair (from_closLang_closLang_exp v2) (cv.Num v3))))
  | clos_known.Tuple v0 v1 =>
    cv.Pair (cv.Num 2) (cv.Pair (cv.Num v0) (from_list from_clos_known_clos_known_val_approx v1))
  | val_approx.Int v0 => cv.Pair (cv.Num 3) (from_int v0)
  | Other => cv.Num 4
  | Impossible => cv.Num 5

/- HOL4: ∀x_v. MAP_Var x_v = MAP Var x_v -/
def MAP_Var (x_v : List Nat) : List bvl.exp := MAP bvl.Var x_v

/- HOL4: ∀x_v. MAP_Var_local_None_CONS_implod x_v = MAP (Var_local None) x_v -/
def MAP_Var_local_None_CONS_implod (x_v : List mlstring) : List flatLang.exp :=
  MAP (Var_local backend_common.None) x_v

/- HOL4: ∀x_v. MAP_UNCURRY_lam_UNCURRY_lam_la x_v = MAP (λ(v0,v1,v2). case v1 of (v3,v4) => (v0,v3,v4,Metadata v2 [Stub])) x_v -/
def MAP_UNCURRY_lam_UNCURRY_lam_la (x_v : List (Nat × (Nat × bvi.exp) × mlstring)) : List (Nat × Nat × bvi.exp × metadata) :=
  MAP
    (fun (v0, (v1, v2)) =>
      match v1 with
      | (v3, v4) => (v0, v3, v4, Metadata v2 [Stub]))
    x_v

/- HOL4: ∀x_v. MAP_String x_v = MAP String x_v -/
def MAP_String (x_v : List mlstring) : List sExp := MAP displayLang.String x_v

/- HOL4: ∀x_v. MAP_string_imp_num_to_varn_lis x_v = MAP string_imp x_v -/
def MAP_string_imp_num_to_varn_lis (x_v : List mlstring) : List sExp := MAP string_imp x_v

/- HOL4: ∀x_v. MAP_part_space_req x_v = MAP part_space_req x_v -/
def MAP_part_space_req (x_v : List const_part) : List Nat := MAP part_space_req x_v

/- HOL4: ∀x_v. MAP_ORD_explode x_v = MAP ORD x_v -/
def MAP_ORD_explode (x_v : List char) : List Nat := MAP ORD x_v

/- HOL4: ∀x_v y_cut_size y_split_seq. MAP_optimise x_v y_cut_size y_split_seq = MAP (optimise y_split_seq y_cut_size) x_v -/
def MAP_optimise {α : Type} (x_v : List (Nat × Nat × bvl.exp × α)) (y_cut_size : Nat) (y_split_seq : Prop) : List (Nat × Nat × bvl.exp × α) :=
  MAP (optimise y_split_seq y_cut_size) x_v

/- HOL4: ∀x_v. MAP_o_pat_size_FST x_v = MAP (pat_size ∘ FST) x_v -/
def MAP_o_pat_size_FST (x_v : List (flatLang.pat × Nat × flatLang.exp)) : List Nat :=
  MAP (pat_size ∘ Prod.fst) x_v

/- HOL4: ∀x_v. MAP_o_pat_size_FST_1 x_v = MAP (pat_size ∘ FST) x_v -/
def MAP_o_pat_size_FST_1 (x_v : List (flatLang.pat × flatLang.exp)) : List Nat :=
  MAP (pat_size ∘ Prod.fst) x_v

/- HOL4: ∀x_v. MAP_o_FST_SND x_v = MAP (FST ∘ SND) x_v -/
def MAP_o_FST_SND (x_v : List (List v_ty × v_ty × Prop × Option assoc_op)) : List v_ty :=
  MAP (Prod.fst ∘ Prod.snd) x_v

/- HOL4: ∀x_v. MAP_o_FST_o_SND_SND x_v = MAP (FST ∘ SND ∘ SND) x_v -/
def MAP_o_FST_o_SND_SND (x_v : List (Nat × Nat × closLang.exp × metadata)) : List closLang.exp :=
  MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) x_v

/- HOL4: ∀x_v. MAP_num_to_str_MAP_FST_toSorte x_v = MAP toString x_v -/
def MAP_num_to_str_MAP_FST_toSorte (x_v : List Nat) : List mlstring := MAP num_to_str x_v

/- HOL4: ∀x_v. MAP_num_to_display x_v = MAP num_to_display x_v -/
def MAP_num_to_display (x_v : List Nat) : List sExp := MAP num_to_display x_v

/- HOL4: ∀x_v. MAP_lam_Var x_v = MAP (λv0. Var v0) x_v -/
def MAP_lam_Var (x_v : List Nat) : List bvi.exp := MAP (fun v0 => bvi.Var v0) x_v

/- HOL4: ∀x_v. MAP_lam_SOME_FST x_v = MAP (λv3. SOME (FST v3)) x_v -/
def MAP_lam_SOME_FST (x_v : List (mlstring × mlstring × flatLang.exp)) : List (Option mlstring) :=
  MAP (fun v3 => some (Prod.fst v3)) x_v

/- HOL4: ∀x_v.
    MAP_lam_pair_CASE_lam_lam_Tupl x_v =
    MAP (λv6. case v6 of (v7,v8) => Tuple [String v7; list_to_display ast_t_to_display v8]) x_v -/
def MAP_lam_pair_CASE_lam_lam_Tupl (x_v : List (mlstring × List ast_t)) : List sExp :=
  MAP
    (fun v6 =>
      match v6 with
      | (v7, v8) => displayLang.Tuple [displayLang.String v7, displayLang.Tuple (MAP ast_t_to_display v8)])
    x_v

/- HOL4: ∀x_v.
    MAP_lam_pair_CASE_lam_lam_Tupl_1 x_v =
    MAP (λv6. case v6 of (v7,v8) => Tuple [num_to_display v7; String «:=»; num_to_display v8]) x_v -/
def MAP_lam_pair_CASE_lam_lam_Tupl_1 (x_v : List (Nat × Nat)) : List sExp :=
  MAP
    (fun v6 =>
      match v6 with
      | (v7, v8) => displayLang.Tuple [num_to_display v7, displayLang.String (implode (lit ":=")), num_to_display v8])
    x_v

/- HOL4: ∀x_v. MAP_lam_pair_CASE_lam_lam_pair x_v = MAP (λv9. case v9 of (v10,v12,v14,v16,v17) => v14) x_v -/
def MAP_lam_pair_CASE_lam_lam_pair (x_v : List (mlstring × mlstring × Nat × Prop × flatLang.exp)) : List Nat :=
  MAP
    (fun v9 =>
      match v9 with
      | (_, v11) =>
        match v11 with
        | (_, v13) =>
          match v13 with
          | (v14, v15) =>
            match v15 with
            | (_, _) => v14)
    x_v

/- HOL4: ∀x_v y_v'⁴' y_v'³'.
    MAP_lam_pair_CASE_lam_lam_pair_9 x_v y_v'⁴' y_v'³' =
    MAP (λv17. case v17 of (v18,v20,v22,v23) => (v18,v20,compile_any y_v'³' y_v'⁴' v20 v22,v23)) x_v -/
def MAP_lam_pair_CASE_lam_lam_pair_9 (x_v : List (Nat × Nat × bvl.exp × metadata)) (y_v'''' : Nat) (y_v''' : Prop) : List (Nat × Nat × bvl.exp × metadata) :=
  MAP
    (fun v17 =>
      match v17 with
      | (v18, v19) =>
        match v19 with
        | (v20, v21) =>
          match v21 with
          | (v22, v23) => (v18, v20, compile_any y_v''' y_v'''' v20 v22, v23))
    x_v

/- HOL4: ∀x_v.
    MAP_lam_pair_CASE_lam_lam_pair_8 x_v =
    MAP (λv15. case v15 of (v16,v18,v20,v21) => (v16,v18,let_op_sing v20,v21)) x_v -/
def MAP_lam_pair_CASE_lam_lam_pair_8 (x_v : List (Nat × Nat × bvl.exp × metadata)) : List (Nat × Nat × bvl.exp × metadata) :=
  MAP
    (fun v15 =>
      match v15 with
      | (v16, v17) =>
        match v17 with
        | (v18, v19) =>
          match v19 with
          | (v20, v21) => (v16, v18, let_op_sing v20, v21))
    x_v

/- HOL4: ∀x_v.
    MAP_lam_pair_CASE_lam_lam_pair_7 x_v =
    MAP (λv13. case v13 of (v14,v16,v18,v19) => (v14,v16,remove_ticks_sing v18,v19)) x_v -/
def MAP_lam_pair_CASE_lam_lam_pair_7 (x_v : List (Nat × Nat × bvl.exp × metadata)) : List (Nat × Nat × bvl.exp × metadata) :=
  MAP
    (fun v13 =>
      match v13 with
      | (v14, v15) =>
        match v15 with
        | (v16, v17) =>
          match v17 with
          | (v18, v19) => (v14, v16, remove_ticks_sing v18, v19))
    x_v

/- HOL4: ∀x_v. MAP_lam_pair_CASE_lam_lam_pair_6 x_v = MAP (λv0. case v0 of (v1,v3,v5,v6) => v5) x_v -/
def MAP_lam_pair_CASE_lam_lam_pair_6 (x_v : List (Nat × Nat × bvl.exp × metadata)) : List bvl.exp :=
  MAP
    (fun v0 =>
      match v0 with
      | (_, v2) =>
        match v2 with
        | (_, v4) =>
          match v4 with
          | (v5, _) => v5)
    x_v

/- HOL4: ∀x_v. MAP_lam_pair_CASE_lam_lam_pair_5 x_v = MAP (λv3. case v3 of (v4,v6,v8,v9) => (v4,v6,remove_ticks_exp v8,v9)) x_v -/
def MAP_lam_pair_CASE_lam_lam_pair_5 {α : Type} (x_v : List (Nat × Nat × bvi.exp × α)) : List (Nat × Nat × bvi.exp × α) :=
  MAP
    (fun v3 =>
      match v3 with
      | (v4, v5) =>
        match v5 with
        | (v6, v7) =>
          match v7 with
          | (v8, v9) => (v4, v6, remove_ticks_exp v8, v9))
    x_v

/- HOL4: ∀x_v y_v y_max_app.
    MAP_lam_pair_CASE_lam_lam_pair_4 x_v y_v y_max_app =
    MAP
      (λv4.
         case v4 of (v5,v7,v8) => (v5,v7,v8,Metadata (lookup_any (v5 − num_stubs y_max_app) y_v «unknown_clos_fun») []))
      x_v -/
def MAP_lam_pair_CASE_lam_lam_pair_4 (x_v : List (Nat × Nat × bvl.exp)) (y_v : spt mlstring) (y_max_app : Nat) : List (Nat × Nat × bvl.exp × metadata) :=
  MAP
    (fun v4 =>
      match v4 with
      | (v5, v6) =>
        match v6 with
        | (v7, v8) =>
          (v5, v7, v8, Metadata (lookup_any (v5 - num_stubs y_max_app) y_v (implode (lit "unknown_clos_fun"))) []))
    x_v

/- HOL4: ∀x_v y_md. MAP_lam_pair_CASE_lam_lam_pair_3 x_v y_md = MAP (λv0. case v0 of (v1,v3,v4) => (v1,v3,v4,y_md)) x_v -/
def MAP_lam_pair_CASE_lam_lam_pair_3 {α β γ δ : Type} (x_v : List (α × β × γ)) (y_md : δ) : List (α × β × γ × δ) :=
  MAP
    (fun v0 =>
      match v0 with
      | (v1, v2) =>
        match v2 with
        | (v3, v4) => (v1, v3, v4, y_md))
    x_v

/- HOL4: ∀x_v. MAP_lam_pair_CASE_lam_lam_pair_2 x_v = MAP (λv0. case v0 of (v1,v3,v5,v6) => (v1,v3,annotate_sing v3 v5,v6)) x_v -/
def MAP_lam_pair_CASE_lam_lam_pair_2 {α β : Type} (x_v : List (α × Nat × closLang.exp × β)) : List (α × Nat × closLang.exp × β) :=
  MAP
    (fun v0 =>
      match v0 with
      | (v1, v2) =>
        match v2 with
        | (v3, v4) =>
          match v4 with
          | (v5, v6) => (v1, v3, annotate_sing v3 v5, v6))
    x_v

/- HOL4: ∀x_v. MAP_lam_pair_CASE_lam_lam_pair_1 x_v = MAP (λv11. case v11 of (v12,v14,v16,v18,v19) => (v12,v14,v19)) x_v -/
def MAP_lam_pair_CASE_lam_lam_pair_1 (x_v : List (mlstring × mlstring × Nat × Prop × flatLang.exp)) : List (mlstring × mlstring × flatLang.exp) :=
  MAP
    (fun v11 =>
      match v11 with
      | (v12, v13) =>
        match v13 with
        | (v14, v15) =>
          match v15 with
          | (_, v17) =>
            match v17 with
            | (_, v19) => (v12, v14, v19))
    x_v

/- HOL4: ∀x_v.
    MAP_lam_pair_CASE_lam_lam_pair_15 x_v =
    MAP
      (λv2.
         case v2 of
           (v3,v5,v6) =>
             Tuple
               [list_to_display String v3; String v5;
                list_to_display (λv7. case v7 of (v8,v9) => Tuple [String v8; list_to_display ast_t_to_display v9]) v6])
      x_v -/
def MAP_lam_pair_CASE_lam_lam_pair_15 (x_v : List (List mlstring × mlstring × List (mlstring × List ast_t))) : List sExp :=
  MAP
    (fun v2 =>
      match v2 with
      | (v3, v4) =>
        match v4 with
        | (v5, v6) =>
          displayLang.Tuple
            [displayLang.Tuple (MAP displayLang.String v3), displayLang.String v5,
              displayLang.Tuple
                (MAP
                  (fun v7 =>
                    match v7 with
                    | (v8, v9) =>
                      displayLang.Tuple [displayLang.String v8, displayLang.Tuple (MAP ast_t_to_display v9)])
                  v6)])
    x_v

/- HOL4: ∀x_v.
    MAP_lam_pair_CASE_lam_lam_pair_14 x_v =
    MAP (λv2. case v2 of (v3,v5,v6) => Tuple [String v3; String v5; exp_to_display v6]) x_v -/
def MAP_lam_pair_CASE_lam_lam_pair_14 (x_v : List (mlstring × mlstring × ast.exp)) : List sExp :=
  MAP
    (fun v2 =>
      match v2 with
      | (v3, v4) =>
        match v4 with
        | (v5, v6) => displayLang.Tuple [displayLang.String v3, displayLang.String v5, exp_to_display v6])
    x_v

/- HOL4: ∀x_v.
    MAP_lam_pair_CASE_lam_lam_pair_13 x_v = MAP (λv11. case v11 of (v12,v14,v16,v17) => (v12,v14,compile v16,v17)) x_v -/
def MAP_lam_pair_CASE_lam_lam_pair_13 (x_v : List (Nat × Nat × dataLang.prog × metadata)) : List (Nat × Nat × dataLang.prog × metadata) :=
  MAP
    (fun v11 =>
      match v11 with
      | (v12, v13) =>
        match v13 with
        | (v14, v15) =>
          match v15 with
          | (v16, v17) => (v12, v14, data_space.compile v16, v17))
    x_v

/- HOL4: ∀x_v.
    MAP_lam_pair_CASE_lam_lam_pair_12 x_v = MAP (λv9. case v9 of (v10,v12,v14,v15) => (v10,v12,simp v14 Skip,v15)) x_v -/
def MAP_lam_pair_CASE_lam_lam_pair_12 (x_v : List (Nat × Nat × dataLang.prog × metadata)) : List (Nat × Nat × dataLang.prog × metadata) :=
  MAP
    (fun v9 =>
      match v9 with
      | (v10, v11) =>
        match v11 with
        | (v12, v13) =>
          match v13 with
          | (v14, v15) => (v10, v12, simp v14 dataLang.Skip, v15))
    x_v

/- HOL4: ∀x_v.
    MAP_lam_pair_CASE_lam_lam_pair_11 x_v =
    MAP (λv7. case v7 of (v8,v10,v12,v13) => (v8,v10,FST (compile v12 LN),v13)) x_v -/
def MAP_lam_pair_CASE_lam_lam_pair_11 (x_v : List (Nat × Nat × dataLang.prog × metadata)) : List (Nat × Nat × dataLang.prog × metadata) :=
  MAP
    (fun v7 =>
      match v7 with
      | (v8, v9) =>
        match v9 with
        | (v10, v11) =>
          match v11 with
          | (v12, v13) => (v8, v10, Prod.fst (data_live.compile v12 LN), v13))
    x_v

/- HOL4: ∀x_v.
    MAP_lam_pair_CASE_lam_lam_pair_10 x_v =
    MAP (λv5. case v5 of (v6,v8,v10,v11) => (v6,v8,FST (compile_sing v8 (count_loop v8 0) T [] v10),v11)) x_v -/
def MAP_lam_pair_CASE_lam_lam_pair_10 (x_v : List (Nat × Nat × bvi.exp × metadata)) : List (Nat × Nat × dataLang.prog × metadata) :=
  MAP
    (fun v5 =>
      match v5 with
      | (v6, v7) =>
        match v7 with
        | (v8, v9) =>
          match v9 with
          | (v10, v11) => (v6, v8, Prod.fst (compile_sing v8 (count_loop v8 0) True [] v10), v11))
    x_v

/- HOL4: ∀x_v y_v0'.
    MAP_lam_pair_CASE_lam_lam___en x_v y_v0' =
    MAP (λv8. case v8 of (v9,v10) => (encode_ctor_tag v9 (SOME y_v0'),v10)) x_v -/
def MAP_lam_pair_CASE_lam_lam___en (x_v : List (Nat × Nat)) (y_v0' : Nat) : List (Nat × Nat) :=
  MAP
    (fun v8 =>
      match v8 with
      | (v9, v10) => (encode_ctor_tag v9 (some y_v0'), v10))
    x_v

/- HOL4: ∀x_v y_data. MAP_lam_pair_CASE_lam_lam____ x_v y_data = MAP (λv2. case v2 of (v3,v4) => (v3,v4,y_data)) x_v -/
def MAP_lam_pair_CASE_lam_lam____ {β γ δ : Type} (x_v : List (β × γ)) (y_data : δ) : List (β × γ × δ) :=
  MAP
    (fun v2 =>
      match v2 with
      | (v3, v4) => (v3, v4, y_data))
    x_v

/- HOL4: ∀x_v.
    MAP_lam_pair_CASE_lam_lam_____ x_v =
    MAP
      (λv0.
         case v0 of
           (v1,v2) =>
             1 + cons_measure_alt v1 + cons_measure_alt v2 + if cons_measure_alt v1 < cons_measure_alt v2 then 1 else 0)
      x_v -/
def MAP_lam_pair_CASE_lam_lam_____ (x_v : List (closLang.exp × closLang.exp)) : List Nat :=
  MAP
    (fun v0 =>
      match v0 with
      | (v1, v2) =>
        1 + cons_measure_alt v1 + cons_measure_alt v2 + if cons_measure_alt v1 < cons_measure_alt v2 then 1 else 0)
    x_v

/- HOL4: ∀x_v y_v2 y_v1.
    MAP_lam_LET_lam_LET_lam_____FS x_v y_v2 y_v1 =
    MAP
      (λv12. (let v15 = y_v2 + 1 + FST v12; v16 = enc_num_to_name v15 in ((FST v12,v16),SND v12,v15,Var_local y_v1 v16)))
      x_v -/
def MAP_lam_LET_lam_LET_lam_____FS (x_v : List (Nat × flatLang.pat)) (y_v2 : Nat) (y_v1 : tra) : List ((Nat × mlstring) × flatLang.pat × Nat × flatLang.exp) :=
  MAP
    (fun v12 =>
      let v15 := y_v2 + 1 + Prod.fst v12;
      let v16 := enc_num_to_name v15;
      ((Prod.fst v12, v16), Prod.snd v12, v15, Var_local y_v1 v16))
    x_v

/- HOL4: ∀x_v y_v0. MAP_lam_join_strings_FST x_v y_v0 = MAP (λv4. join_strings y_v0 (FST v4)) x_v -/
def MAP_lam_join_strings_FST (x_v : List (mlstring × mlstring × flatLang.exp)) (y_v0 : mlstring) : List mlstring :=
  MAP (fun v4 => join_strings y_v0 (Prod.fst v4)) x_v

/- HOL4: ∀x_v. MAP_lam___Local_None x_v = MAP (λv3. (v3,Local None v3)) x_v -/
def MAP_lam___Local_None (x_v : List mlstring) : List (mlstring × var_name) :=
  MAP (fun v3 => (v3, Local backend_common.None v3)) x_v

/- HOL4: ∀x_v. MAP_K_mk_const_0 x_v = MAP (K (mk_const 0)) x_v -/
def MAP_K_mk_const_0 (x_v : List Nat) : List bvl.exp := MAP (K (mk_const 0)) x_v

/- HOL4: ∀x_v. MAP_GrabLine_display_to_str_tr x_v = MAP GrabLine x_v -/
def MAP_GrabLine_display_to_str_tr (x_v : List str_tree) : List str_tree := MAP GrabLine x_v

/- HOL4: ∀x_v y_i y_l y_m. MAP_get_var x_v y_i y_l y_m = MAP (get_var y_m y_l y_i) x_v -/
def MAP_get_var (x_v : List Nat) (y_i : spt Nat) (y_l : Nat) (y_m : Nat) : List Nat :=
  MAP (get_var y_m y_l y_i) x_v

/- HOL4: ∀x_v. MAP_delete_var x_v = MAP delete_var x_v -/
def MAP_delete_var (x_v : List bvl.exp) : List bvl.exp := MAP bvl_const.delete_var x_v

/- HOL4: ∀x_v. MAP_delete_var_1 x_v = MAP delete_var x_v -/
def MAP_delete_var_1 (x_v : List bvi.exp) : List bvi.exp := MAP bvi_let.delete_var x_v

/- HOL4: ∀x_v. MAP_const_part_to_display x_v = MAP const_part_to_display x_v -/
def MAP_const_part_to_display (x_v : List const_part) : List sExp := MAP const_part_to_display x_v

/- HOL4: ∀x_v y_v y_i y_t. MAP_compile_pat_rhs x_v y_v y_i y_t = MAP (compile_pat_rhs y_t y_i y_v) x_v -/
def MAP_compile_pat_rhs (x_v : List (flatLang.pat × flatLang.exp)) (y_v : flatLang.exp) (y_i : Nat) (y_t : tra) : List flatLang.exp :=
  MAP (compile_pat_rhs y_t y_i y_v) x_v

/- HOL4: ∀x_v. MAP_compile_part x_v = MAP compile_part x_v -/
def MAP_compile_part {α : Type} (x_v : List (Nat × Nat × bvi.exp × α)) : List (Nat × Nat × dataLang.prog × α) :=
  MAP compile_part x_v

/- HOL4: ∀x_v y_pcfg. MAP_compile_dec_remove_ticks_d x_v y_pcfg = MAP (compile_dec y_pcfg) x_v -/
def MAP_compile_dec_remove_ticks_d (x_v : List flatLang.exp) (y_pcfg : flat_pattern.config) : List flatLang.exp :=
  MAP (compile_dec y_pcfg) x_v

/- HOL4: ∀x_v. MAP_ast_t_to_display x_v = MAP ast_t_to_display x_v -/
def MAP_ast_t_to_display (x_v : List ast_t) : List sExp := MAP ast_t_to_display x_v

/- HOL4: ∀x_v y_v. MAP__ x_v y_v = MAP ($+ y_v) x_v -/
def MAP__ (x_v : List Nat) (y_v : Nat) : List Nat := MAP (HAdd.hAdd y_v) x_v

/- HOL4: ∀x_v x_v0 y_v y_max_app.
    MAP2_lam_lam_pair_CASE_lam_lam x_v x_v0 y_v y_max_app =
    MAP2
      (λv4 v5.
         case v4 of
           (v6,v8,v10,v11) =>
             (v6 + num_stubs y_max_app,v8,v5,
              case v11 of
                Metadata v12 v13 => Metadata (if v12 = «» then lookup_any v6 y_v «unknown_clos_fun» else v12) v13)) x_v0
      x_v -/
def MAP2_lam_lam_pair_CASE_lam_lam (x_v : List bvl.exp) (x_v0 : List (Nat × Nat × closLang.exp × metadata)) (y_v : spt mlstring) (y_max_app : Nat) : List (Nat × Nat × bvl.exp × metadata) :=
  MAP2
    (fun v4 v5 =>
      match v4 with
      | (v6, v7) =>
        match v7 with
        | (v8, v9) =>
          match v9 with
          | (_, v11) =>
            (v6 + num_stubs y_max_app, v8, v5,
              match v11 with
              | .Metadata v12 v13 =>
                Metadata (if v12 = implode [] then lookup_any v6 y_v (implode (lit "unknown_clos_fun")) else v12) v13))
    x_v0 x_v

/- HOL4: ∀x_v x_v0. MAP2_decide_ty x_v x_v0 = MAP2 decide_ty x_v0 x_v -/
def MAP2_decide_ty (x_v : List v_ty) (x_v0 : List v_ty) : List v_ty := MAP2 decide_ty x_v0 x_v

/- HOL4: ∀x_v x_v0 y_v'³'. MAP2_code_for_recc_case_MAP_FS x_v x_v0 y_v'³' = MAP2 (code_for_recc_case y_v'³') x_v0 x_v -/
def MAP2_code_for_recc_case_MAP_FS (x_v : List bvl.exp) (x_v0 : List Nat) (y_v''' : Nat) : List (Nat × bvl.exp) :=
  MAP2 (code_for_recc_case y_v''') x_v0 x_v

/- HOL4: ∀x_v. list_size_pair_size_lam_lam x_v = list_size (pair_size (λv2. v2) (λv2. v2)) x_v -/
def list_size_pair_size_lam_lam (x_v : List (Nat × Nat)) : Nat :=
  list_size (pair_size (fun v2 => v2) fun v2 => v2) x_v

/- HOL4: ∀x_v. list_size_char_size x_v = string_size x_v -/
def list_size_char_size (x_v : List char) : Nat := list_size char_size x_v

/- HOL4: ∀x_v y_next x_i.
    list_mapi_0_lam_lam_pair_CASE_ x_v y_next x_i =
    list_mapi x_i (λv2 v3. case v3 of (v4,v6,v7) => alloc_tags (y_next.tidx + v2) v7) x_v -/
def list_mapi_0_lam_lam_pair_CASE_ (x_v : List (List mlstring × mlstring × List (mlstring × List ast_t))) (y_next : next_indices) (x_i : Nat) : List («namespace».namespace mlstring mlstring (Nat × Option (Nat × List (Nat × Nat))) × spt Nat) :=
  list_mapi x_i
    (fun v2 v3 =>
      match v3 with
      | (_, v5) =>
        match v5 with
        | (_, v7) => alloc_tags (next_indices.tidx y_next + v2) v7)
    x_v

/- HOL4: ∀x_v x_i.
    list_mapi_0_lam_lam_pair_CASE__1 x_v x_i = list_mapi x_i (λv1 v2. case v2 of (v3,v4) => (encode_pat v3,v1)) x_v -/
def list_mapi_0_lam_lam_pair_CASE__1 (x_v : List (flatLang.pat × flatLang.exp)) (x_i : Nat) : List (pattern_semantics.pat × Nat) :=
  list_mapi x_i
    (fun v1 v2 =>
      match v2 with
      | (v3, _) => (encode_pat v3, v1))
    x_v

/- HOL4: ∀x_v x_i. list_mapi_0_lam_lam__ x_v x_i = list_mapi x_i (λv2 v3. (v3,v2)) x_v -/
def list_mapi_0_lam_lam__ (x_v : List Nat) (x_i : Nat) : List (Nat × Nat) :=
  list_mapi x_i (fun v2 v3 => (v3, v2)) x_v

/- HOL4: ∀x_v y_v1' x_i.
    list_mapi_0_lam_lam___Op_None_ x_v y_v1' x_i =
    list_mapi x_i (λv15 v16. (v16,Op None (BlockOp (ElemAt v15)) [y_v1'])) x_v -/
def list_mapi_0_lam_lam___Op_None_ (x_v : List closLang.exp) (y_v1' : closLang.exp) (x_i : Nat) : List (closLang.exp × closLang.exp) :=
  list_mapi x_i (fun v15 v16 => (v16, closLang.Op backend_common.None (BlockOp (ElemAt v15)) [y_v1'])) x_v

/- HOL4: ∀x_v y_v1' y_t x_i.
    list_mapi_0_lam_lam___App_El_C x_v y_v1' y_t x_i = list_mapi x_i (λv10 v11. (v11,App y_t (El v10) [y_v1'])) x_v -/
def list_mapi_0_lam_lam___App_El_C (x_v : List flatLang.pat) (y_v1' : flatLang.exp) (y_t : tra) (x_i : Nat) : List (flatLang.pat × flatLang.exp) :=
  list_mapi x_i (fun v10 v11 => (v11, flatLang.App y_t (flatLang.El v10) [y_v1'])) x_v

/- HOL4: (∀cv_v cv_n.
     cv_get_size_sc_aux_alt cv_n cv_v =
     cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
                (let
                   cv0 = cv_sub cv_n (cv$Num 1)
                 in
                   cv_if (cv_lt (cv$Num 0) cv0) (cv_get_size_sc_aux_alts cv0 (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))
                (let
                   cv0 = cv_sub cv_n (cv$Num 1)
                 in
                   cv_if (cv_lt (cv$Num 0) cv0)
                     (let
                        cv1 = cv_get_size_sc_aux_alts cv0 (cv_map_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                      in
                        cv_if (cv_lt (cv$Num 0) cv1)
                          (cv_get_size_sc_aux_alt cv1 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0))
                     (cv$Num 0)))
             (let
                cv0 = cv_sub cv_n (cv$Num 1)
              in
                cv_if (cv_lt (cv$Num 0) cv0)
                  (cv_get_size_sc_aux_alt cv0 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
                (let
                   cv0 = cv_sub cv_n (cv$Num 1)
                 in
                   cv_if (cv_lt (cv$Num 0) cv0)
                     (let
                        cv1 = cv_get_size_sc_aux_alt cv0 (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                      in
                        cv_if (cv_lt (cv$Num 0) cv1)
                          (cv_get_size_sc_aux_alts cv1 (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)) (cv$Num 0))
                (let
                   cv0 = cv_sub cv_n (cv$Num 1)
                 in
                   cv_if (cv_lt (cv$Num 0) cv0) (cv_get_size_sc_aux_alts cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                     (cv$Num 0))) (cv_get_size_sc_aux_alt cv_n (cv_snd (cv_snd cv_v)))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
                (let
                   cv0 = cv_sub cv_n (cv$Num 1)
                 in
                   cv_if (cv_lt (cv$Num 0) cv0)
                     (let
                        cv1 = cv_get_size_sc_aux_alt cv0 (cv_fst (cv_snd (cv_snd cv_v)))
                      in
                        cv_if (cv_lt (cv$Num 0) cv1) (cv_get_size_sc_aux_alt cv1 (cv_snd (cv_snd (cv_snd cv_v))))
                          (cv$Num 0)) (cv$Num 0))
                (let
                   cv0 = cv_sub cv_n (cv$Num 1)
                 in
                   cv_if (cv_lt (cv$Num 0) cv0) (cv_get_size_sc_aux_alt cv0 (cv_snd (cv_snd cv_v))) (cv$Num 0)))
             (let
                cv0 = cv_sub cv_n (cv$Num 1)
              in
                cv_if (cv_lt (cv$Num 0) cv0)
                  (let
                     cv1 = cv_get_size_sc_aux_alts cv0 (cv_fst (cv_snd (cv_snd cv_v)))
                   in
                     cv_if (cv_lt (cv$Num 0) cv1) (cv_get_size_sc_aux_alt cv1 (cv_snd (cv_snd (cv_snd cv_v))))
                       (cv$Num 0)) (cv$Num 0)))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (let
                cv0 = cv_sub cv_n (cv$Num 1)
              in
                cv_if (cv_lt (cv$Num 0) cv0)
                  (let
                     cv1 = cv_get_size_sc_aux_alt cv0 (cv_fst (cv_snd (cv_snd cv_v)))
                   in
                     cv_if (cv_lt (cv$Num 0) cv1)
                       (let
                          cv2 = cv_get_size_sc_aux_alt cv1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        in
                          cv_if (cv_lt (cv$Num 0) cv2)
                            (cv_get_size_sc_aux_alt cv2 (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)) (cv$Num 0))
                  (cv$Num 0)) (cv_if (cv_ispair cv_v) (cv_sub cv_n (cv$Num 1)) (cv$Num 0))))) ∧
  ∀cv_v cv_n.
    cv_get_size_sc_aux_alts cv_n cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 0) cv_n)
         (let
            cv0 = cv_get_size_sc_aux_alt cv_n (cv_fst cv_v)
          in
            cv_if (cv_lt (cv$Num 0) cv0) (cv_get_size_sc_aux_alts cv0 (cv_snd cv_v)) cv0) cv_n) cv_n -/
mutual
def cv_get_size_sc_aux_alt : cv → cv → cv
  | cv_n, cv_v =>
    if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
            let cv0 := cv_sub cv_n (cv.Num 1);
            if h : c2b (cv_lt (cv.Num 0) cv0) then cv_get_size_sc_aux_alts cv0 (cv_snd (cv_snd (cv_snd cv_v)))
            else cv.Num 0
          else
            let cv0 := cv_sub cv_n (cv.Num 1);
            if h : c2b (cv_lt (cv.Num 0) cv0) then
              let cv1 := cv_get_size_sc_aux_alts cv0 (cv_map_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))));
              if h : c2b (cv_lt (cv.Num 0) cv1) then
                cv_get_size_sc_aux_alt cv1 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
              else cv.Num 0
            else cv.Num 0
        else
          let cv0 := cv_sub cv_n (cv.Num 1);
          if h : c2b (cv_lt (cv.Num 0) cv0) then
            cv_get_size_sc_aux_alt cv0 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
          else cv.Num 0
      else
        if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
            let cv0 := cv_sub cv_n (cv.Num 1);
            if h : c2b (cv_lt (cv.Num 0) cv0) then
              let cv1 := cv_get_size_sc_aux_alt cv0 (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
              if h : c2b (cv_lt (cv.Num 0) cv1) then cv_get_size_sc_aux_alts cv1 (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
              else cv.Num 0
            else cv.Num 0
          else
            let cv0 := cv_sub cv_n (cv.Num 1);
            if h : c2b (cv_lt (cv.Num 0) cv0) then cv_get_size_sc_aux_alts cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
            else cv.Num 0
        else cv_get_size_sc_aux_alt cv_n (cv_snd (cv_snd cv_v))
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
            let cv0 := cv_sub cv_n (cv.Num 1);
            if h : c2b (cv_lt (cv.Num 0) cv0) then
              let cv1 := cv_get_size_sc_aux_alt cv0 (cv_fst (cv_snd (cv_snd cv_v)));
              if h : c2b (cv_lt (cv.Num 0) cv1) then cv_get_size_sc_aux_alt cv1 (cv_snd (cv_snd (cv_snd cv_v)))
              else cv.Num 0
            else cv.Num 0
          else
            let cv0 := cv_sub cv_n (cv.Num 1);
            if h : c2b (cv_lt (cv.Num 0) cv0) then cv_get_size_sc_aux_alt cv0 (cv_snd (cv_snd cv_v)) else cv.Num 0
        else
          let cv0 := cv_sub cv_n (cv.Num 1);
          if h : c2b (cv_lt (cv.Num 0) cv0) then
            let cv1 := cv_get_size_sc_aux_alts cv0 (cv_fst (cv_snd (cv_snd cv_v)));
            if h : c2b (cv_lt (cv.Num 0) cv1) then cv_get_size_sc_aux_alt cv1 (cv_snd (cv_snd (cv_snd cv_v)))
            else cv.Num 0
          else cv.Num 0
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          let cv0 := cv_sub cv_n (cv.Num 1);
          if h : c2b (cv_lt (cv.Num 0) cv0) then
            let cv1 := cv_get_size_sc_aux_alt cv0 (cv_fst (cv_snd (cv_snd cv_v)));
            if h : c2b (cv_lt (cv.Num 0) cv1) then
              let cv2 := cv_get_size_sc_aux_alt cv1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
              if h : c2b (cv_lt (cv.Num 0) cv2) then cv_get_size_sc_aux_alt cv2 (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
              else cv.Num 0
            else cv.Num 0
          else cv.Num 0
        else cv_if (cv_ispair cv_v) (cv_sub cv_n (cv.Num 1)) (cv.Num 0)
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_get_size_sc_aux_alts : cv → cv → cv
  | cv_n, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_lt (cv.Num 0) cv_n) then
        let cv0 := cv_get_size_sc_aux_alt cv_n (cv_fst cv_v);
        if h : c2b (cv_lt (cv.Num 0) cv0) then cv_get_size_sc_aux_alts cv0 (cv_snd cv_v) else cv0
      else cv_n
    else cv_n
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_n cv_vs. cv_clos_known_get_size_sc_aux cv_n cv_vs = cv_get_size_sc_aux_alts cv_n cv_vs -/
def cv_clos_known_get_size_sc_aux (cv_n : cv) (cv_vs : cv) : cv := cv_get_size_sc_aux_alts cv_n cv_vs

/- HOL4: ∀cv_limit cv_e.
    cv_clos_known_get_size_sc cv_limit cv_e =
    (let
       cv0 = cv_clos_known_get_size_sc_aux (cv_add cv_limit (cv$Num 1)) (cv$Pair cv_e (cv$Num 0))
     in
       cv_if (cv_lt (cv$Num 0) cv0) (cv$Pair (cv$Num 1) (cv_sub (cv_add cv_limit (cv$Num 1)) cv0)) (cv$Num 0)) -/
def cv_clos_known_get_size_sc (cv_limit : cv) (cv_e : cv) : cv :=
  let cv0 := cv_clos_known_get_size_sc_aux (cv_add cv_limit (cv.Num 1)) (cv.Pair cv_e (cv.Num 0));
  cv_if (cv_lt (cv.Num 0) cv0) (cv.Pair (cv.Num 1) (cv_sub (cv_add cv_limit (cv.Num 1)) cv0)) (cv.Num 0)

/- HOL4: ∀cv_max_size cv_loc cv_num_args cv_body.
    cv_clos_known_clos_approx cv_max_size cv_loc cv_num_args cv_body =
    (let
       cv0 = cv_clos_known_get_size_sc cv_max_size cv_body
     in
       cv_if (cv_ispair cv0) (cv$Pair (cv$Num 1) (cv$Pair cv_loc (cv$Pair cv_num_args (cv$Pair cv_body (cv_snd cv0)))))
         (cv$Pair (cv$Num 0) (cv$Pair cv_loc cv_num_args))) -/
def cv_clos_known_clos_approx (cv_max_size : cv) (cv_loc : cv) (cv_num_args : cv) (cv_body : cv) : cv :=
  let cv0 := cv_clos_known_get_size_sc cv_max_size cv_body;
  cv_if (cv_ispair cv0) (cv.Pair (cv.Num 1) (cv.Pair cv_loc (cv.Pair cv_num_args (cv.Pair cv_body (cv_snd cv0)))))
    (cv.Pair (cv.Num 0) (cv.Pair cv_loc cv_num_args))

/- HOL4: ∀cv_v cv_n cv_i.
    cv_clos_known_clos_gen_noinline cv_n cv_i cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv_add cv_n (cv_mul (cv$Num 2) cv_i)) (cv_fst (cv_fst cv_v))))
            (cv_clos_known_clos_gen_noinline cv_n (cv_add cv_i (cv$Num 1)) (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0) -/
def cv_clos_known_clos_gen_noinline (cv_n : cv) (cv_i : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv_add cv_n (cv_mul (cv.Num 2) cv_i)) (cv_fst (cv_fst cv_v))))
        (cv_clos_known_clos_gen_noinline cv_n (cv_add cv_i (cv.Num 1)) (cv_snd cv_v)))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_clos_known_gO_destApx cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Pair (cv$Num 0) (cv_snd cv_v))
            (cv_if (cv_NULL (cv_snd (cv_snd cv_v))) (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_v))) (cv$Num 2))) (cv$Num 2))
      (cv$Num 2) -/
def cv_clos_known_gO_destApx (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Pair (cv.Num 0) (cv_snd cv_v))
        (cv_if (cv_NULL (cv_snd (cv_snd cv_v))) (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_v))) (cv.Num 2)))
      (cv.Num 2))
    (cv.Num 2)

/- HOL4: ∀cv_v.
    cv_clos_known_isGlobal cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
               (cv_if (cv_ispair (cv_snd cv_v)) (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v))) (cv$Num 0) (cv$Num 1))
                  (cv$Num 0)) (cv$Num 0))) (cv$Num 0)) (cv$Num 0) -/
def cv_clos_known_isGlobal (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v)) (cv.Num 0)
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
          (cv_if (cv_ispair (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v))) (cv.Num 0) (cv.Num 1))
            (cv.Num 0))
          (cv.Num 0)))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v0 cv_v. cv_clos_known_merge cv_v0 cv_v = cv_merge_alt cv_v0 cv_v -/
def cv_clos_known_merge (cv_v0 : cv) (cv_v : cv) : cv := cv_merge_alt cv_v0 cv_v

/- HOL4: ∀cv_v cv_as cv_g.
    cv_clos_known_known_op cv_v cv_as cv_g =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v)) (cv$Pair (cv$Num 4) cv_g)
               (cv_if (cv_ispair (cv_snd cv_v)) (cv$Pair (cv$Num 4) cv_g)
                  (cv_if (cv_lt (cv$Num 11) (cv_snd cv_v)) (cv$Pair (cv$Num 4) cv_g)
                     (cv_if (cv_lt (cv$Num 4) (cv_snd cv_v)) (cv$Pair (cv$Num 4) cv_g)
                        (cv_if (cv_lt (cv$Num 1) (cv_snd cv_v))
                           (cv_if (cv_lt (cv$Num 2) (cv_snd cv_v)) (cv$Pair (cv$Num 4) cv_g)
                              (cv_if (cv_ispair cv_as)
                                 (cv_if (cv_ispair (cv_fst cv_as))
                                    (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst cv_as)))
                                       (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst cv_as)))
                                          (cv_if (cv_ispair (cv_snd cv_as))
                                             (cv_if (cv_ispair (cv_fst (cv_snd cv_as))) (cv$Pair (cv$Num 4) cv_g)
                                                (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_as)))
                                                   (cv$Pair (cv$Num 5) cv_g) (cv$Pair (cv$Num 4) cv_g)))
                                             (cv$Pair (cv$Num 4) cv_g))
                                          (cv_if (cv_ispair (cv_snd cv_as))
                                             (cv_if (cv_ispair (cv_fst (cv_snd cv_as)))
                                                (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_snd cv_as))))
                                                   (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_snd cv_as))))
                                                      (cv_if (cv_ispair (cv_snd (cv_snd cv_as)))
                                                         (cv$Pair (cv$Num 4) cv_g)
                                                         (cv_if
                                                            (cv_if
                                                               (cv_if
                                                                  (cv_int_lt (cv_snd (cv_fst (cv_snd cv_as))) (cv$Num 0))
                                                                  (cv$Num 0) (cv$Num 1))
                                                               (cv_int_lt (cv_snd (cv_fst (cv_snd cv_as)))
                                                                  (cv_LENGTH (cv_snd (cv_snd (cv_fst cv_as)))))
                                                               (cv$Num 0))
                                                            (cv$Pair
                                                               (cv_EL (cv_abs (cv_snd (cv_fst (cv_snd cv_as))))
                                                                  (cv_snd (cv_snd (cv_fst cv_as)))) cv_g)
                                                            (cv$Pair (cv$Num 4) cv_g))) (cv$Pair (cv$Num 4) cv_g))
                                                   (cv$Pair (cv$Num 4) cv_g))
                                                (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_as)))
                                                   (cv$Pair (cv$Num 5) cv_g) (cv$Pair (cv$Num 4) cv_g)))
                                             (cv$Pair (cv$Num 4) cv_g)))
                                       (cv_if (cv_ispair (cv_snd cv_as))
                                          (cv_if (cv_ispair (cv_fst (cv_snd cv_as))) (cv$Pair (cv$Num 4) cv_g)
                                             (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_as))) (cv$Pair (cv$Num 5) cv_g)
                                                (cv$Pair (cv$Num 4) cv_g))) (cv$Pair (cv$Num 4) cv_g)))
                                    (cv_if (cv_lt (cv$Num 4) (cv_fst cv_as)) (cv$Pair (cv$Num 5) cv_g)
                                       (cv_if (cv_ispair (cv_snd cv_as))
                                          (cv_if (cv_ispair (cv_fst (cv_snd cv_as))) (cv$Pair (cv$Num 4) cv_g)
                                             (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_as))) (cv$Pair (cv$Num 5) cv_g)
                                                (cv$Pair (cv$Num 4) cv_g))) (cv$Pair (cv$Num 4) cv_g))))
                                 (cv$Pair (cv$Num 4) cv_g))) (cv$Pair (cv$Num 4) cv_g))))))
            (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_ispair cv_as)
                        (let
                           cv0 = cv_lookup (cv_snd (cv_snd cv_v)) cv_g
                         in
                           cv_if (cv_ispair cv0)
                             (cv$Pair (cv$Num 4)
                                (cv_insert (cv_snd (cv_snd cv_v)) (cv_clos_known_merge (cv_snd cv0) (cv_fst cv_as)) cv_g))
                             (cv$Pair (cv$Num 4) (cv_insert (cv_snd (cv_snd cv_v)) (cv_fst cv_as) cv_g)))
                        (cv$Pair (cv$Num 4) cv_g))
                     (cv_if (cv_NULL cv_as)
                        (let
                           cv0 = cv_lookup (cv_snd (cv_snd cv_v)) cv_g
                         in
                           cv_if (cv_ispair cv0) (cv$Pair (cv_snd cv0) cv_g) (cv$Pair (cv$Num 4) cv_g))
                        (cv$Pair (cv$Num 4) cv_g))) (cv$Pair (cv$Num 4) cv_g))
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v))) (cv$Pair (cv$Num 4) cv_g)
                     (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v))) (cv$Pair (cv$Num 4) cv_g)
                        (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v))) (cv$Pair (cv$Num 4) cv_g)
                           (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv_snd (cv_snd cv_v)) cv_as)) cv_g))))
                  (cv$Pair (cv$Num 4) cv_g))))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Pair (cv$Num 4) cv_g)
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v))) (cv$Pair (cv$Num 4) cv_g)
                     (cv$Pair (cv$Pair (cv$Num 3) (cv_snd (cv_snd cv_v))) cv_g)) (cv$Pair (cv$Num 4) cv_g)))
            (cv$Pair (cv$Num 4) cv_g))) (cv$Pair (cv$Num 4) cv_g) -/
def cv_clos_known_known_op (cv_v : cv) (cv_as : cv) (cv_g : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v)) (cv.Pair (cv.Num 4) cv_g)
          (cv_if (cv_ispair (cv_snd cv_v)) (cv.Pair (cv.Num 4) cv_g)
            (cv_if (cv_lt (cv.Num 11) (cv_snd cv_v)) (cv.Pair (cv.Num 4) cv_g)
              (cv_if (cv_lt (cv.Num 4) (cv_snd cv_v)) (cv.Pair (cv.Num 4) cv_g)
                (cv_if (cv_lt (cv.Num 1) (cv_snd cv_v))
                  (cv_if (cv_lt (cv.Num 2) (cv_snd cv_v)) (cv.Pair (cv.Num 4) cv_g)
                    (cv_if (cv_ispair cv_as)
                      (cv_if (cv_ispair (cv_fst cv_as))
                        (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst cv_as)))
                          (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst cv_as)))
                            (cv_if (cv_ispair (cv_snd cv_as))
                              (cv_if (cv_ispair (cv_fst (cv_snd cv_as))) (cv.Pair (cv.Num 4) cv_g)
                                (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_as))) (cv.Pair (cv.Num 5) cv_g)
                                  (cv.Pair (cv.Num 4) cv_g)))
                              (cv.Pair (cv.Num 4) cv_g))
                            (cv_if (cv_ispair (cv_snd cv_as))
                              (cv_if (cv_ispair (cv_fst (cv_snd cv_as)))
                                (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_snd cv_as))))
                                  (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_snd cv_as))))
                                    (cv_if (cv_ispair (cv_snd (cv_snd cv_as))) (cv.Pair (cv.Num 4) cv_g)
                                      (cv_if
                                        (cv_if
                                          (cv_if (cv_int_lt (cv_snd (cv_fst (cv_snd cv_as))) (cv.Num 0)) (cv.Num 0)
                                            (cv.Num 1))
                                          (cv_int_lt (cv_snd (cv_fst (cv_snd cv_as)))
                                            (cv_LENGTH (cv_snd (cv_snd (cv_fst cv_as)))))
                                          (cv.Num 0))
                                        (cv.Pair
                                          (cv_EL (cv_abs (cv_snd (cv_fst (cv_snd cv_as))))
                                            (cv_snd (cv_snd (cv_fst cv_as))))
                                          cv_g)
                                        (cv.Pair (cv.Num 4) cv_g)))
                                    (cv.Pair (cv.Num 4) cv_g))
                                  (cv.Pair (cv.Num 4) cv_g))
                                (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_as))) (cv.Pair (cv.Num 5) cv_g)
                                  (cv.Pair (cv.Num 4) cv_g)))
                              (cv.Pair (cv.Num 4) cv_g)))
                          (cv_if (cv_ispair (cv_snd cv_as))
                            (cv_if (cv_ispair (cv_fst (cv_snd cv_as))) (cv.Pair (cv.Num 4) cv_g)
                              (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_as))) (cv.Pair (cv.Num 5) cv_g)
                                (cv.Pair (cv.Num 4) cv_g)))
                            (cv.Pair (cv.Num 4) cv_g)))
                        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_as)) (cv.Pair (cv.Num 5) cv_g)
                          (cv_if (cv_ispair (cv_snd cv_as))
                            (cv_if (cv_ispair (cv_fst (cv_snd cv_as))) (cv.Pair (cv.Num 4) cv_g)
                              (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_as))) (cv.Pair (cv.Num 5) cv_g)
                                (cv.Pair (cv.Num 4) cv_g)))
                            (cv.Pair (cv.Num 4) cv_g))))
                      (cv.Pair (cv.Num 4) cv_g)))
                  (cv.Pair (cv.Num 4) cv_g))))))
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_ispair cv_as)
                (let cv0 := cv_lookup (cv_snd (cv_snd cv_v)) cv_g;
                cv_if (cv_ispair cv0)
                  (cv.Pair (cv.Num 4)
                    (cv_insert (cv_snd (cv_snd cv_v)) (cv_clos_known_merge (cv_snd cv0) (cv_fst cv_as)) cv_g))
                  (cv.Pair (cv.Num 4) (cv_insert (cv_snd (cv_snd cv_v)) (cv_fst cv_as) cv_g)))
                (cv.Pair (cv.Num 4) cv_g))
              (cv_if (cv_NULL cv_as)
                (let cv0 := cv_lookup (cv_snd (cv_snd cv_v)) cv_g;
                cv_if (cv_ispair cv0) (cv.Pair (cv_snd cv0) cv_g) (cv.Pair (cv.Num 4) cv_g))
                (cv.Pair (cv.Num 4) cv_g)))
            (cv.Pair (cv.Num 4) cv_g))
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v))) (cv.Pair (cv.Num 4) cv_g)
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v))) (cv.Pair (cv.Num 4) cv_g)
                (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v))) (cv.Pair (cv.Num 4) cv_g)
                  (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv_snd (cv_snd cv_v)) cv_as)) cv_g))))
            (cv.Pair (cv.Num 4) cv_g))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Pair (cv.Num 4) cv_g)
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v))) (cv.Pair (cv.Num 4) cv_g)
              (cv.Pair (cv.Pair (cv.Num 3) (cv_snd (cv_snd cv_v))) cv_g))
            (cv.Pair (cv.Num 4) cv_g)))
        (cv.Pair (cv.Num 4) cv_g)))
    (cv.Pair (cv.Num 4) cv_g)

/- HOL4: ∀cv_t cv_tc cv_n cv_e.
    cv_clos_known_mk_Ticks cv_t cv_tc cv_n cv_e =
    cv_if (cv_lt (cv$Num 0) cv_n)
      (cv_clos_known_mk_Ticks cv_t (cv_add cv_tc (cv$Num 1)) (cv_sub cv_n (cv$Num 1))
         (cv$Pair (cv$Num 5) (cv$Pair (cv_backend_common_mk_cons cv_t cv_tc) cv_e))) cv_e -/
def cv_clos_known_mk_Ticks (cv_t : cv) (cv_tc : cv) (cv_n : cv) (cv_e : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_n)
    (cv_clos_known_mk_Ticks cv_t (cv_add cv_tc (cv.Num 1)) (cv_sub cv_n (cv.Num 1))
      (cv.Pair (cv.Num 5) (cv.Pair (cv_backend_common_mk_cons cv_t cv_tc) cv_e)))
    cv_e

/- HOL4: ∀cv_b.
    cv_clos_op_MakeBool cv_b =
    cv$Pair (cv$Num 10)
      (cv$Pair (cv$Num 3)
         (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv_if cv_b (cv$Num 1) (cv$Num 0)))) (cv$Num 0))) -/
def cv_clos_op_MakeBool (cv_b : cv) : cv :=
  cv.Pair (cv.Num 10)
    (cv.Pair (cv.Num 3)
      (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv_if cv_b (cv.Num 1) (cv.Num 0)))) (cv.Num 0)))

/- HOL4: ∀cv_v.
    cv_clos_op_dest_ElemAt cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv$Num 0)
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                     (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                        (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v))) (cv$Pair (cv$Num 1) (cv_snd (cv_snd cv_v)))
                           (cv$Num 0)))) (cv$Num 0)))) (cv$Num 0)) (cv$Num 0) -/
def cv_clos_op_dest_ElemAt (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v)) (cv.Num 0)
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv.Num 0)
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v))) (cv.Num 0)
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v))) (cv.Num 0)
                (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v))) (cv.Pair (cv.Num 1) (cv_snd (cv_snd cv_v)))
                  (cv.Num 0))))
            (cv.Num 0))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_clos_op_dest_LenEq cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv$Num 0)
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                     (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                           (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                              (cv$Pair (cv$Num 1) (cv_snd (cv_snd cv_v)))) (cv$Num 0)) (cv$Num 0))) (cv$Num 0))))
         (cv$Num 0)) (cv$Num 0) -/
def cv_clos_op_dest_LenEq (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v)) (cv.Num 0)
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv.Num 0)
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v))) (cv.Num 0)
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
                (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v))) (cv.Num 0)
                    (cv.Pair (cv.Num 1) (cv_snd (cv_snd cv_v))))
                  (cv.Num 0))
                (cv.Num 0)))
            (cv.Num 0))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_clos_op_dest_TagEq cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv$Num 0)
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                     (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                           (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v))) (cv$Pair (cv$Num 1) (cv_snd (cv_snd cv_v)))
                              (cv$Num 0)) (cv$Num 0)) (cv$Num 0))) (cv$Num 0)))) (cv$Num 0)) (cv$Num 0) -/
def cv_clos_op_dest_TagEq (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v)) (cv.Num 0)
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv.Num 0)
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v))) (cv.Num 0)
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
                (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v))) (cv.Pair (cv.Num 1) (cv_snd (cv_snd cv_v)))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0)))
            (cv.Num 0))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_clos_op_dest_TagLenEq cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv$Num 0)
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                     (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                           (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv$Num 0))) (cv$Num 0)))) (cv$Num 0)) (cv$Num 0) -/
def cv_clos_op_dest_TagLenEq (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v)) (cv.Num 0)
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv.Num 0)
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v))) (cv.Num 0)
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
                (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v))) (cv.Num 0)
                  (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                (cv.Num 0)))
            (cv.Num 0))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_op cv_t cv_xs.
    cv_clos_op_cons_op cv_op cv_t cv_xs =
    (let
       cv0 = cv_clos_op_dest_ElemAt cv_op
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_lt (cv_snd cv0) (cv_LENGTH cv_xs))
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv$Num 3)
                     (cv$Pair cv_xs
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 3) (cv_sub (cv_LENGTH cv_xs) (cv_add (cv_snd cv0) (cv$Num 1)))))))))
            (cv$Num 0))
         (let
            cv1 = cv_clos_op_dest_TagLenEq cv_op
          in
            cv_if (cv_ispair cv1)
              (cv_if (cv_ispair (cv_snd cv1))
                 (cv$Pair (cv$Num 1)
                    (cv$Pair (cv$Num 2)
                       (cv$Pair (cv$Num 3)
                          (cv$Pair cv_xs
                             (cv_clos_op_MakeBool
                                (cv_if (cv_eq (cv_fst (cv_snd cv1)) cv_t)
                                   (cv_eq (cv_LENGTH cv_xs) (cv_snd (cv_snd cv1))) (cv$Num 0))))))) (cv$Num 0))
              (let
                 cv2 = cv_clos_op_dest_TagEq cv_op
               in
                 cv_if (cv_ispair cv2)
                   (cv$Pair (cv$Num 1)
                      (cv$Pair (cv$Num 2)
                         (cv$Pair (cv$Num 3) (cv$Pair cv_xs (cv_clos_op_MakeBool (cv_eq (cv_snd cv2) cv_t))))))
                   (let
                      cv3 = cv_clos_op_dest_LenEq cv_op
                    in
                      cv_if (cv_ispair cv3)
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair cv_xs (cv_clos_op_MakeBool (cv_eq (cv_LENGTH cv_xs) (cv_snd cv3)))))))
                        (cv$Num 0))))) -/
def cv_clos_op_cons_op (cv_op : cv) (cv_t : cv) (cv_xs : cv) : cv :=
  let cv0 := cv_clos_op_dest_ElemAt cv_op;
  cv_if (cv_ispair cv0)
    (cv_if (cv_lt (cv_snd cv0) (cv_LENGTH cv_xs))
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv.Num 2)
          (cv.Pair (cv.Num 3)
            (cv.Pair cv_xs
              (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv_sub (cv_LENGTH cv_xs) (cv_add (cv_snd cv0) (cv.Num 1)))))))))
      (cv.Num 0))
    (let cv1 := cv_clos_op_dest_TagLenEq cv_op;
    cv_if (cv_ispair cv1)
      (cv_if (cv_ispair (cv_snd cv1))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv.Num 3)
              (cv.Pair cv_xs
                (cv_clos_op_MakeBool
                  (cv_if (cv_eq (cv_fst (cv_snd cv1)) cv_t) (cv_eq (cv_LENGTH cv_xs) (cv_snd (cv_snd cv1)))
                    (cv.Num 0)))))))
        (cv.Num 0))
      (let cv2 := cv_clos_op_dest_TagEq cv_op;
      cv_if (cv_ispair cv2)
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv_clos_op_MakeBool (cv_eq (cv_snd cv2) cv_t))))))
        (let cv3 := cv_clos_op_dest_LenEq cv_op;
        cv_if (cv_ispair cv3)
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv_clos_op_MakeBool (cv_eq (cv_LENGTH cv_xs) (cv_snd cv3)))))))
          (cv.Num 0))))

/- HOL4: ∀cv_x cv_y.
    cv_clos_op_dest_Op_Consts cv_x cv_y =
    (let
       cv0 = cv_dest_Op_Nil_dest_Const cv_x
     in
       cv_if (cv_ispair cv0)
         (let
            cv1 = cv_dest_Op_Nil_dest_Const cv_y
          in
            cv_if (cv_ispair cv1) (cv$Pair (cv$Num 1) (cv$Pair (cv_snd cv0) (cv_snd cv1))) (cv$Num 0)) (cv$Num 0)) -/
def cv_clos_op_dest_Op_Consts (cv_x : cv) (cv_y : cv) : cv :=
  let cv0 := cv_dest_Op_Nil_dest_Const cv_x;
  cv_if (cv_ispair cv0)
    (let cv1 := cv_dest_Op_Nil_dest_Const cv_y;
    cv_if (cv_ispair cv1) (cv.Pair (cv.Num 1) (cv.Pair (cv_snd cv0) (cv_snd cv1))) (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_clos_op_ConjList cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv$Num 3)
               (cv$Pair (cv_fst cv_v)
                  (cv$Pair (cv_clos_op_ConjList (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                     (cv_clos_op_MakeBool (cv$Num 0)))))) (cv_fst cv_v)) (cv_clos_op_MakeBool (cv$Num 1)) -/
def cv_clos_op_ConjList (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv.Num 3)
          (cv.Pair (cv_fst cv_v)
            (cv.Pair (cv_clos_op_ConjList (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
              (cv_clos_op_MakeBool (cv.Num 0))))))
      (cv_fst cv_v))
    (cv_clos_op_MakeBool (cv.Num 1))

/- HOL4: ∀cv_x cv_y.
    cv_clos_op_eq_direct_const cv_x cv_y =
    (let
       cv0 = cv_dest_Op_Nil_dest_Const cv_x
     in
       cv_if (cv_ispair cv0)
         (let
            cv1 = cv_dest_Op_Nil_dest_Const cv_y
          in
            cv_if (cv_ispair cv1) (cv$Pair (cv$Num 1) (cv_clos_op_MakeBool (cv_eq (cv_snd cv0) (cv_snd cv1))))
              (cv$Pair (cv$Num 1)
                 (cv$Pair (cv$Num 10)
                    (cv$Pair (cv$Num 3)
                       (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 16) (cv$Pair (cv$Num 1) (cv_snd cv0))))
                          (cv$Pair cv_y (cv$Num 0)))))))
         (let
            cv1 = cv_dest_Op_Nil_dest_Const cv_y
          in
            cv_if (cv_ispair cv1)
              (cv$Pair (cv$Num 1)
                 (cv$Pair (cv$Num 10)
                    (cv$Pair (cv$Num 3)
                       (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 16) (cv$Pair (cv$Num 1) (cv_snd cv1))))
                          (cv$Pair cv_x (cv$Num 0)))))) (cv$Num 0))) -/
def cv_clos_op_eq_direct_const (cv_x : cv) (cv_y : cv) : cv :=
  let cv0 := cv_dest_Op_Nil_dest_Const cv_x;
  cv_if (cv_ispair cv0)
    (let cv1 := cv_dest_Op_Nil_dest_Const cv_y;
    cv_if (cv_ispair cv1) (cv.Pair (cv.Num 1) (cv_clos_op_MakeBool (cv_eq (cv_snd cv0) (cv_snd cv1))))
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv.Num 10)
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 16) (cv.Pair (cv.Num 1) (cv_snd cv0))))
              (cv.Pair cv_y (cv.Num 0)))))))
    (let cv1 := cv_dest_Op_Nil_dest_Const cv_y;
    cv_if (cv_ispair cv1)
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv.Num 10)
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 16) (cv.Pair (cv.Num 1) (cv_snd cv1))))
              (cv.Pair cv_x (cv.Num 0))))))
      (cv.Num 0))

/- HOL4: ∀cv_x cv_y.
    cv_clos_op_eq_direct_constant cv_x cv_y =
    (let
       cv0 = cv_dest_Op_Nil_dest_Constant cv_x
     in
       cv_if (cv_ispair cv0)
         (let
            cv1 = cv_dest_Op_Nil_dest_Constant cv_y
          in
            cv_if (cv_ispair cv1) (cv$Pair (cv$Num 1) (cv_clos_op_MakeBool (cv_eq (cv_snd cv1) (cv_snd cv0))))
              (cv$Pair (cv$Num 1)
                 (cv$Pair (cv$Num 10)
                    (cv$Pair (cv$Num 3)
                       (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 16) (cv_snd cv0))) (cv$Pair cv_y (cv$Num 0)))))))
         (let
            cv1 = cv_dest_Op_Nil_dest_Constant cv_y
          in
            cv_if (cv_ispair cv1)
              (cv$Pair (cv$Num 1)
                 (cv$Pair (cv$Num 10)
                    (cv$Pair (cv$Num 3)
                       (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 16) (cv_snd cv1))) (cv$Pair cv_x (cv$Num 0))))))
              (cv$Num 0))) -/
def cv_clos_op_eq_direct_constant (cv_x : cv) (cv_y : cv) : cv :=
  let cv0 := cv_dest_Op_Nil_dest_Constant cv_x;
  cv_if (cv_ispair cv0)
    (let cv1 := cv_dest_Op_Nil_dest_Constant cv_y;
    cv_if (cv_ispair cv1) (cv.Pair (cv.Num 1) (cv_clos_op_MakeBool (cv_eq (cv_snd cv1) (cv_snd cv0))))
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv.Num 10)
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 16) (cv_snd cv0))) (cv.Pair cv_y (cv.Num 0)))))))
    (let cv1 := cv_dest_Op_Nil_dest_Constant cv_y;
    cv_if (cv_ispair cv1)
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv.Num 10)
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 16) (cv_snd cv1))) (cv.Pair cv_x (cv.Num 0))))))
      (cv.Num 0))

/- HOL4: ∀cv_x cv_y.
    cv_clos_op_eq_direct_nil cv_x cv_y =
    (let
       cv0 = cv_dest_Op_Nil_dest_Cons cv_x
     in
       cv_if (cv_ispair cv0)
         (let
            cv1 = cv_dest_Op_Nil_dest_Cons cv_y
          in
            cv_if (cv_ispair cv1) (cv$Pair (cv$Num 1) (cv_clos_op_MakeBool (cv_eq (cv_snd cv0) (cv_snd cv1))))
              (cv$Pair (cv$Num 1)
                 (cv$Pair (cv$Num 10)
                    (cv$Pair (cv$Num 3)
                       (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 2) (cv$Pair (cv_snd cv0) (cv$Num 0))))
                          (cv$Pair cv_y (cv$Num 0)))))))
         (let
            cv1 = cv_dest_Op_Nil_dest_Cons cv_y
          in
            cv_if (cv_ispair cv1)
              (cv$Pair (cv$Num 1)
                 (cv$Pair (cv$Num 10)
                    (cv$Pair (cv$Num 3)
                       (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 2) (cv$Pair (cv_snd cv1) (cv$Num 0))))
                          (cv$Pair cv_x (cv$Num 0)))))) (cv$Num 0))) -/
def cv_clos_op_eq_direct_nil (cv_x : cv) (cv_y : cv) : cv :=
  let cv0 := cv_dest_Op_Nil_dest_Cons cv_x;
  cv_if (cv_ispair cv0)
    (let cv1 := cv_dest_Op_Nil_dest_Cons cv_y;
    cv_if (cv_ispair cv1) (cv.Pair (cv.Num 1) (cv_clos_op_MakeBool (cv_eq (cv_snd cv0) (cv_snd cv1))))
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv.Num 10)
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 2) (cv.Pair (cv_snd cv0) (cv.Num 0))))
              (cv.Pair cv_y (cv.Num 0)))))))
    (let cv1 := cv_dest_Op_Nil_dest_Cons cv_y;
    cv_if (cv_ispair cv1)
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv.Num 10)
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 2) (cv.Pair (cv_snd cv1) (cv.Num 0))))
              (cv.Pair cv_x (cv.Num 0))))))
      (cv.Num 0))

/- HOL4: ∀cv_x cv_y.
    cv_clos_op_eq_direct cv_x cv_y =
    (let
       cv0 = cv_clos_op_eq_direct_const cv_x cv_y
     in
       cv_if (cv_ispair cv0) (cv$Pair (cv$Num 1) (cv_snd cv0))
         (let
            cv1 = cv_clos_op_eq_direct_constant cv_x cv_y
          in
            cv_if (cv_ispair cv1) (cv$Pair (cv$Num 1) (cv_snd cv1)) (cv_clos_op_eq_direct_nil cv_x cv_y))) -/
def cv_clos_op_eq_direct (cv_x : cv) (cv_y : cv) : cv :=
  let cv0 := cv_clos_op_eq_direct_const cv_x cv_y;
  cv_if (cv_ispair cv0) (cv.Pair (cv.Num 1) (cv_snd cv0))
    (let cv1 := cv_clos_op_eq_direct_constant cv_x cv_y;
    cv_if (cv_ispair cv1) (cv.Pair (cv.Num 1) (cv_snd cv1)) (cv_clos_op_eq_direct_nil cv_x cv_y))

/- HOL4: ∀cv_v0 cv_v.
    cv_eq_pure_list_alt cv_v0 cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv0))
            (let
               cv1 = cv_sub (cv_fst cv0) (cv$Num 1)
             in
               cv_if (cv_ispair (cv_snd cv0))
                 (cv_if (cv_ispair (cv_fst (cv_snd cv0)))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                       (cv$Pair (cv$Num 1)
                          (cv$Pair
                             (cv_eq_pure_list_alt cv1
                                (cv$Pair (cv$Pair (cv_fst (cv_fst (cv_snd cv0))) (cv_snd (cv_fst (cv_snd cv0))))
                                   (cv$Num 0)))
                             (cv_eq_pure_list_alt cv1
                                (cv$Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0)))))))
                       (let
                          cv2 = cv_clos_op_eq_direct (cv_fst (cv_fst (cv_snd cv0))) (cv_snd (cv_fst (cv_snd cv0)))
                        in
                          cv_if (cv_ispair cv2) (cv$Pair (cv$Num 0) (cv$Pair (cv_snd cv2) (cv$Num 0)))
                            (let
                               cv3 =
                                 cv$Pair (cv_dest_Op_dest_Cons (cv_fst (cv_fst (cv_snd cv0))))
                                   (cv_dest_Op_dest_Cons (cv_snd (cv_fst (cv_snd cv0))))
                             in
                               cv_if (cv_ispair cv3)
                                 (cv_if (cv_ispair (cv_fst cv3))
                                    (cv_if (cv_ispair (cv_snd (cv_fst cv3)))
                                       (cv_if (cv_ispair (cv_snd cv3))
                                          (cv_if (cv_ispair (cv_snd (cv_snd cv3)))
                                             (cv_if
                                                (cv_if
                                                   (cv_sub (cv$Num 1)
                                                      (cv_eq (cv_fst (cv_snd (cv_fst cv3)))
                                                         (cv_fst (cv_snd (cv_snd cv3))))) (cv$Num 1)
                                                   (cv_sub (cv$Num 1)
                                                      (cv_eq (cv_LENGTH (cv_snd (cv_snd (cv_fst cv3))))
                                                         (cv_LENGTH (cv_snd (cv_snd (cv_snd cv3)))))))
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv_clos_op_MakeBool (cv$Num 0)) (cv$Num 0)))
                                                (cv_eq_pure_list_alt cv1
                                                   (cv_ZIP
                                                      (cv$Pair (cv_REVERSE (cv_snd (cv_snd (cv_fst cv3))))
                                                         (cv_REVERSE (cv_snd (cv_snd (cv_snd cv3)))))))) (cv$Num 0))
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 10)
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 4)
                                                                  (cv$Pair (cv$Num 2)
                                                                     (cv$Pair (cv_fst (cv_snd (cv_fst cv3)))
                                                                        (cv_LENGTH (cv_snd (cv_snd (cv_fst cv3)))))))
                                                               (cv$Pair (cv_snd (cv_fst (cv_snd cv0))) (cv$Num 0)))))
                                                      (cv$Num 0)))
                                                (cv_eq_pure_list_alt cv1
                                                   (cv_list_mapi_0_lam_lam___Op_None_
                                                      (cv_REVERSE (cv_snd (cv_snd (cv_fst cv3))))
                                                      (cv_snd (cv_fst (cv_snd cv0))) (cv$Num 0)))))) (cv$Num 0))
                                    (cv_if (cv_ispair (cv_snd cv3))
                                       (cv_eq_pure_list_alt cv1
                                          (cv$Pair
                                             (cv$Pair (cv_snd (cv_fst (cv_snd cv0))) (cv_fst (cv_fst (cv_snd cv0))))
                                             (cv$Num 0)))
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 10)
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Pair (cv$Num 4) (cv$Num 13))
                                                      (cv$Pair (cv_fst (cv_fst (cv_snd cv0)))
                                                         (cv$Pair (cv_snd (cv_fst (cv_snd cv0))) (cv$Num 0))))))
                                             (cv$Num 0))))) (cv$Num 0)))) (cv$Num 0)) (cv$Num 2)) (cv$Num 2)) (cv$Num 0)) -/
def cv_eq_pure_list_alt : cv → cv → cv
  | cv_v0, cv_v =>
    let cv0 := cv.Pair cv_v0 cv_v;
    if h : c2b (cv_ispair cv0) then
      if h : c2b (cv_lt (cv.Num 0) (cv_fst cv0)) then
        let cv1 := cv_sub (cv_fst cv0) (cv.Num 1);
        if h : c2b (cv_ispair (cv_snd cv0)) then
          if h : c2b (cv_ispair (cv_fst (cv_snd cv0))) then
            if h : c2b (cv_ispair (cv_snd (cv_snd cv0))) then
              cv.Pair (cv.Num 1)
                (cv.Pair
                  (cv_eq_pure_list_alt cv1
                    (cv.Pair (cv.Pair (cv_fst (cv_fst (cv_snd cv0))) (cv_snd (cv_fst (cv_snd cv0)))) (cv.Num 0)))
                  (cv_eq_pure_list_alt cv1 (cv.Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0))))))
            else
              let cv2 := cv_clos_op_eq_direct (cv_fst (cv_fst (cv_snd cv0))) (cv_snd (cv_fst (cv_snd cv0)));
              if h : c2b (cv_ispair cv2) then cv.Pair (cv.Num 0) (cv.Pair (cv_snd cv2) (cv.Num 0))
              else
                let cv3 :=
                  cv.Pair (cv_dest_Op_dest_Cons (cv_fst (cv_fst (cv_snd cv0))))
                    (cv_dest_Op_dest_Cons (cv_snd (cv_fst (cv_snd cv0))));
                if h : c2b (cv_ispair cv3) then
                  if h : c2b (cv_ispair (cv_fst cv3)) then
                    if h : c2b (cv_ispair (cv_snd (cv_fst cv3))) then
                      if h : c2b (cv_ispair (cv_snd cv3)) then
                        if h : c2b (cv_ispair (cv_snd (cv_snd cv3))) then
                          if h :
                              c2b
                                (cv_if
                                  (cv_sub (cv.Num 1)
                                    (cv_eq (cv_fst (cv_snd (cv_fst cv3))) (cv_fst (cv_snd (cv_snd cv3)))))
                                  (cv.Num 1)
                                  (cv_sub (cv.Num 1)
                                    (cv_eq (cv_LENGTH (cv_snd (cv_snd (cv_fst cv3))))
                                      (cv_LENGTH (cv_snd (cv_snd (cv_snd cv3))))))) then
                            cv.Pair (cv.Num 0) (cv.Pair (cv_clos_op_MakeBool (cv.Num 0)) (cv.Num 0))
                          else
                            cv_eq_pure_list_alt cv1
                              (cv_ZIP
                                (cv.Pair (cv_REVERSE (cv_snd (cv_snd (cv_fst cv3))))
                                  (cv_REVERSE (cv_snd (cv_snd (cv_snd cv3))))))
                        else cv.Num 0
                      else
                        cv.Pair (cv.Num 1)
                          (cv.Pair
                            (cv.Pair (cv.Num 0)
                              (cv.Pair
                                (cv.Pair (cv.Num 10)
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 4)
                                        (cv.Pair (cv.Num 2)
                                          (cv.Pair (cv_fst (cv_snd (cv_fst cv3)))
                                            (cv_LENGTH (cv_snd (cv_snd (cv_fst cv3)))))))
                                      (cv.Pair (cv_snd (cv_fst (cv_snd cv0))) (cv.Num 0)))))
                                (cv.Num 0)))
                            (cv_eq_pure_list_alt cv1
                              (cv_list_mapi_0_lam_lam___Op_None_ (cv_REVERSE (cv_snd (cv_snd (cv_fst cv3))))
                                (cv_snd (cv_fst (cv_snd cv0))) (cv.Num 0))))
                    else cv.Num 0
                  else
                    if h : c2b (cv_ispair (cv_snd cv3)) then
                      cv_eq_pure_list_alt cv1
                        (cv.Pair (cv.Pair (cv_snd (cv_fst (cv_snd cv0))) (cv_fst (cv_fst (cv_snd cv0)))) (cv.Num 0))
                    else
                      cv.Pair (cv.Num 0)
                        (cv.Pair
                          (cv.Pair (cv.Num 10)
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv.Pair (cv.Num 4) (cv.Num 13))
                                (cv.Pair (cv_fst (cv_fst (cv_snd cv0)))
                                  (cv.Pair (cv_snd (cv_fst (cv_snd cv0))) (cv.Num 0))))))
                          (cv.Num 0))
                else cv.Num 0
          else cv.Num 0
        else cv.Num 2
      else cv.Num 2
    else cv.Num 0
  termination_by v0 _ => sizeOf v0
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_xs. cv_clos_op_eq_pure_list cv_xs = cv_eq_pure_list_alt (cv_SUM (cv_MAP_lam_pair_CASE_lam_lam_____ cv_xs)) cv_xs -/
def cv_clos_op_eq_pure_list (cv_xs : cv) : cv :=
  cv_eq_pure_list_alt (cv_SUM (cv_MAP_lam_pair_CASE_lam_lam_____ cv_xs)) cv_xs

/- HOL4: ∀cv_x cv_y.
    cv_clos_op_eq_pure cv_x cv_y =
    cv_clos_op_ConjList (cv_misc_append (cv_clos_op_eq_pure_list (cv$Pair (cv$Pair cv_x cv_y) (cv$Num 0)))) -/
def cv_clos_op_eq_pure (cv_x : cv) (cv_y : cv) : cv :=
  cv_clos_op_ConjList (cv_misc_append (cv_clos_op_eq_pure_list (cv.Pair (cv.Pair cv_x cv_y) (cv.Num 0))))

/- HOL4: ∀cv_x.
    cv_clos_op_dont_lift cv_x =
    (let
       cv0 = cv_dest_Op_Nil_dest_Const cv_x
     in
       cv_if (cv_ispair cv0) (cv$Num 1)
         (let
            cv1 = cv_dest_Op_Nil_dest_Cons cv_x
          in
            cv_if (cv_ispair cv1) (cv$Num 1)
              (let cv2 = cv_dest_Op_Nil_dest_Constant cv_x in cv_if (cv_ispair cv2) (cv$Num 1) (cv$Num 0)))) -/
def cv_clos_op_dont_lift (cv_x : cv) : cv :=
  let cv0 := cv_dest_Op_Nil_dest_Const cv_x;
  cv_if (cv_ispair cv0) (cv.Num 1)
    (let cv1 := cv_dest_Op_Nil_dest_Cons cv_x;
    cv_if (cv_ispair cv1) (cv.Num 1)
      (let cv2 := cv_dest_Op_Nil_dest_Constant cv_x;
      cv_if (cv_ispair cv2) (cv.Num 1) (cv.Num 0)))

/- HOL4: ∀cv_v cv_n cv_binds.
    cv_clos_op_lift_exps cv_v cv_n cv_binds =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_clos_op_dont_lift (cv_fst cv_v))
         (let
            cv0 = cv_clos_op_lift_exps (cv_snd cv_v) cv_n cv_binds
          in
            cv_if (cv_ispair cv0)
              (cv_if (cv_ispair (cv_snd cv0))
                 (cv$Pair (cv$Pair (cv_fst cv_v) (cv_fst cv0)) (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
                 (cv$Num 0)) (cv$Num 0))
         (let
            cv0 = cv_dest_Op_dest_Cons (cv_fst cv_v)
          in
            cv_if (cv_ispair cv0)
              (cv_if (cv_ispair (cv_snd cv0))
                 (let
                    cv1 = cv_clos_op_lift_exps (cv_snd (cv_snd cv0)) cv_n cv_binds
                  in
                    cv_if (cv_ispair cv1)
                      (cv_if (cv_ispair (cv_snd cv1))
                         (let
                            cv2 = cv_clos_op_lift_exps (cv_snd cv_v) (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1))
                          in
                            cv_if (cv_ispair cv2)
                              (cv_if (cv_ispair (cv_snd cv2))
                                 (cv$Pair
                                    (cv$Pair
                                       (cv$Pair (cv$Num 10)
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv_fst (cv_snd cv0))))
                                                (cv_fst cv1)))) (cv_fst cv2))
                                    (cv$Pair (cv_fst (cv_snd cv2)) (cv_snd (cv_snd cv2)))) (cv$Num 0)) (cv$Num 0))
                         (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
              (let
                 cv1 =
                   cv_clos_op_lift_exps (cv_snd cv_v) (cv_add cv_n (cv$Num 1))
                     (cv_APPEND cv_binds (cv$Pair (cv_fst cv_v) (cv$Num 0)))
               in
                 cv_if (cv_ispair cv1)
                   (cv_if (cv_ispair (cv_snd cv1))
                      (cv$Pair (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) cv_n)) (cv_fst cv1))
                         (cv$Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1)))) (cv$Num 0)) (cv$Num 0))))
      (cv$Pair (cv$Num 0) (cv$Pair cv_n cv_binds)) -/
def cv_clos_op_lift_exps (cv_v : cv) (cv_n : cv) (cv_binds : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_clos_op_dont_lift (cv_fst cv_v))
      (let cv0 := cv_clos_op_lift_exps (cv_snd cv_v) cv_n cv_binds;
      cv_if (cv_ispair cv0)
        (cv_if (cv_ispair (cv_snd cv0))
          (cv.Pair (cv.Pair (cv_fst cv_v) (cv_fst cv0)) (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
          (cv.Num 0))
        (cv.Num 0))
      (let cv0 := cv_dest_Op_dest_Cons (cv_fst cv_v);
      cv_if (cv_ispair cv0)
        (cv_if (cv_ispair (cv_snd cv0))
          (let cv1 := cv_clos_op_lift_exps (cv_snd (cv_snd cv0)) cv_n cv_binds;
          cv_if (cv_ispair cv1)
            (cv_if (cv_ispair (cv_snd cv1))
              (let cv2 := cv_clos_op_lift_exps (cv_snd cv_v) (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1));
              cv_if (cv_ispair cv2)
                (cv_if (cv_ispair (cv_snd cv2))
                  (cv.Pair
                    (cv.Pair
                      (cv.Pair (cv.Num 10)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv_fst (cv_snd cv0)))) (cv_fst cv1))))
                      (cv_fst cv2))
                    (cv.Pair (cv_fst (cv_snd cv2)) (cv_snd (cv_snd cv2))))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0))
        (let cv1 :=
          cv_clos_op_lift_exps (cv_snd cv_v) (cv_add cv_n (cv.Num 1))
            (cv_APPEND cv_binds (cv.Pair (cv_fst cv_v) (cv.Num 0)));
        cv_if (cv_ispair cv1)
          (cv_if (cv_ispair (cv_snd cv1))
            (cv.Pair (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) cv_n)) (cv_fst cv1))
              (cv.Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1))))
            (cv.Num 0))
          (cv.Num 0))))
    (cv.Pair (cv.Num 0) (cv.Pair cv_n cv_binds))

/- HOL4: ∀cv_x cv_y.
    cv_clos_op_eq_any cv_x cv_y =
    (let
       cv0 = cv_clos_op_lift_exps (cv$Pair cv_x (cv$Pair cv_y (cv$Num 0))) (cv$Num 0) (cv$Num 0)
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_ispair (cv_snd (cv_fst cv0)))
               (cv_if (cv_ispair (cv_snd cv0))
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv_snd (cv_snd cv0))
                              (cv_clos_op_eq_pure (cv_fst (cv_fst cv0)) (cv_fst (cv_snd (cv_fst cv0)))))))) (cv$Num 0))
               (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) -/
def cv_clos_op_eq_any (cv_x : cv) (cv_y : cv) : cv :=
  let cv0 := cv_clos_op_lift_exps (cv.Pair cv_x (cv.Pair cv_y (cv.Num 0))) (cv.Num 0) (cv.Num 0);
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_fst cv0))
      (cv_if (cv_ispair (cv_snd (cv_fst cv0)))
        (cv_if (cv_ispair (cv_snd cv0))
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv_snd (cv_snd cv0))
                  (cv_clos_op_eq_pure (cv_fst (cv_fst cv0)) (cv_fst (cv_snd (cv_fst cv0))))))))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_clos_op_is_Var cv_v =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv$Num 0)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Num 0) (cv_if (cv_ispair cv_v) (cv$Num 1) (cv$Num 0)))) -/
def cv_clos_op_is_Var (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv.Num 0)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Num 0) (cv_if (cv_ispair cv_v) (cv.Num 1) (cv.Num 0))))

/- HOL4: ∀cv_x cv_y.
    cv_clos_op_eq_op cv_x cv_y =
    cv_if (cv_if (cv_clos_op_is_Var cv_x) (cv_clos_op_is_Var cv_y) (cv$Num 0)) (cv$Num 0)
      (let
         cv0 = cv_clos_op_eq_direct cv_x cv_y
       in
         cv_if (cv_ispair cv0) (cv$Pair (cv$Num 1) (cv_snd cv0)) (cv_clos_op_eq_any cv_x cv_y)) -/
def cv_clos_op_eq_op (cv_x : cv) (cv_y : cv) : cv :=
  cv_if (cv_if (cv_clos_op_is_Var cv_x) (cv_clos_op_is_Var cv_y) (cv.Num 0)) (cv.Num 0)
    (let cv0 := cv_clos_op_eq_direct cv_x cv_y;
    cv_if (cv_ispair cv0) (cv.Pair (cv.Num 1) (cv_snd cv0)) (cv_clos_op_eq_any cv_x cv_y))

/- HOL4: ∀cv_i.
    cv_clos_op_MakeInt cv_i =
    cv$Pair (cv$Num 10) (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) cv_i)) (cv$Num 0))) -/
def cv_clos_op_MakeInt (cv_i : cv) : cv :=
  cv.Pair (cv.Num 10) (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) cv_i)) (cv.Num 0)))

/- HOL4: ∀cv_op cv_i cv_j.
    cv_clos_op_int_op cv_op cv_i cv_j =
    cv_if (cv_eq cv_op (cv$Pair (cv$Num 2) (cv$Num 1))) (cv$Pair (cv$Num 1) (cv_clos_op_MakeInt (cv_int_add cv_j cv_i)))
      (cv_if (cv_eq cv_op (cv$Pair (cv$Num 2) (cv$Num 2)))
         (cv$Pair (cv$Num 1) (cv_clos_op_MakeInt (cv_int_add cv_j (cv_int_neg cv_i))))
         (cv_if (cv_eq cv_op (cv$Pair (cv$Num 2) (cv$Num 3)))
            (cv$Pair (cv$Num 1) (cv_clos_op_MakeInt (cv_int_mul cv_j cv_i)))
            (cv_if (cv_eq cv_op (cv$Pair (cv$Num 2) (cv$Num 4)))
               (cv$Pair (cv$Num 1)
                  (cv_clos_op_MakeInt (cv_if (cv_eq cv_i (cv$Num 0)) (cv$Num 0) (cv_int_div cv_j cv_i))))
               (cv_if (cv_eq cv_op (cv$Pair (cv$Num 2) (cv$Num 5)))
                  (cv$Pair (cv$Num 1)
                     (cv_clos_op_MakeInt (cv_if (cv_eq cv_i (cv$Num 0)) (cv$Num 0) (cv_int_mod cv_j cv_i))))
                  (cv_if (cv_eq cv_op (cv$Pair (cv$Num 2) (cv$Num 6)))
                     (cv$Pair (cv$Num 1) (cv_clos_op_MakeBool (cv_int_lt cv_j cv_i)))
                     (cv_if (cv_eq cv_op (cv$Pair (cv$Num 2) (cv$Num 7)))
                        (cv$Pair (cv$Num 1) (cv_clos_op_MakeBool (cv_if (cv_int_lt cv_i cv_j) (cv$Num 0) (cv$Num 1))))
                        (cv_if (cv_eq cv_op (cv$Pair (cv$Num 2) (cv$Num 8)))
                           (cv$Pair (cv$Num 1) (cv_clos_op_MakeBool (cv_int_lt cv_i cv_j)))
                           (cv_if (cv_eq cv_op (cv$Pair (cv$Num 2) (cv$Num 9)))
                              (cv$Pair (cv$Num 1)
                                 (cv_clos_op_MakeBool (cv_if (cv_int_lt cv_j cv_i) (cv$Num 0) (cv$Num 1))))
                              (cv_if (cv_eq cv_op (cv$Pair (cv$Num 4) (cv$Num 13)))
                                 (cv$Pair (cv$Num 1) (cv_clos_op_MakeBool (cv_eq cv_j cv_i))) (cv$Num 0)))))))))) -/
def cv_clos_op_int_op (cv_op : cv) (cv_i : cv) (cv_j : cv) : cv :=
  cv_if (cv_eq cv_op (cv.Pair (cv.Num 2) (cv.Num 1))) (cv.Pair (cv.Num 1) (cv_clos_op_MakeInt (cv_int_add cv_j cv_i)))
    (cv_if (cv_eq cv_op (cv.Pair (cv.Num 2) (cv.Num 2)))
      (cv.Pair (cv.Num 1) (cv_clos_op_MakeInt (cv_int_add cv_j (cv_int_neg cv_i))))
      (cv_if (cv_eq cv_op (cv.Pair (cv.Num 2) (cv.Num 3)))
        (cv.Pair (cv.Num 1) (cv_clos_op_MakeInt (cv_int_mul cv_j cv_i)))
        (cv_if (cv_eq cv_op (cv.Pair (cv.Num 2) (cv.Num 4)))
          (cv.Pair (cv.Num 1) (cv_clos_op_MakeInt (cv_if (cv_eq cv_i (cv.Num 0)) (cv.Num 0) (cv_int_div cv_j cv_i))))
          (cv_if (cv_eq cv_op (cv.Pair (cv.Num 2) (cv.Num 5)))
            (cv.Pair (cv.Num 1) (cv_clos_op_MakeInt (cv_if (cv_eq cv_i (cv.Num 0)) (cv.Num 0) (cv_int_mod cv_j cv_i))))
            (cv_if (cv_eq cv_op (cv.Pair (cv.Num 2) (cv.Num 6)))
              (cv.Pair (cv.Num 1) (cv_clos_op_MakeBool (cv_int_lt cv_j cv_i)))
              (cv_if (cv_eq cv_op (cv.Pair (cv.Num 2) (cv.Num 7)))
                (cv.Pair (cv.Num 1) (cv_clos_op_MakeBool (cv_if (cv_int_lt cv_i cv_j) (cv.Num 0) (cv.Num 1))))
                (cv_if (cv_eq cv_op (cv.Pair (cv.Num 2) (cv.Num 8)))
                  (cv.Pair (cv.Num 1) (cv_clos_op_MakeBool (cv_int_lt cv_i cv_j)))
                  (cv_if (cv_eq cv_op (cv.Pair (cv.Num 2) (cv.Num 9)))
                    (cv.Pair (cv.Num 1) (cv_clos_op_MakeBool (cv_if (cv_int_lt cv_j cv_i) (cv.Num 0) (cv.Num 1))))
                    (cv_if (cv_eq cv_op (cv.Pair (cv.Num 4) (cv.Num 13)))
                      (cv.Pair (cv.Num 1) (cv_clos_op_MakeBool (cv_eq cv_j cv_i))) (cv.Num 0))))))))))

/- HOL4: ∀cv_tra cv_op cv_xs.
    cv_clos_op_SmartOp' cv_tra cv_op cv_xs =
    cv_if (cv_ispair cv_xs)
      (cv_if (cv_ispair (cv_snd cv_xs))
         (cv_if (cv_ispair (cv_snd (cv_snd cv_xs))) (cv$Num 0)
            (let
               cv0 = cv_clos_op_dest_Op_Consts (cv_fst cv_xs) (cv_fst (cv_snd cv_xs))
             in
               cv_if (cv_ispair cv0)
                 (cv_if (cv_ispair (cv_snd cv0)) (cv_clos_op_int_op cv_op (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))
                    (cv$Num 0))
                 (cv_if (cv_eq cv_op (cv$Pair (cv$Num 4) (cv$Num 13)))
                    (cv_clos_op_eq_op (cv_fst cv_xs) (cv_fst (cv_snd cv_xs))) (cv$Num 0))))
         (let
            cv0 = cv_dest_Op_dest_Cons (cv_fst cv_xs)
          in
            cv_if (cv_ispair cv0)
              (cv_if (cv_ispair (cv_snd cv0)) (cv_clos_op_cons_op cv_op (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))
                 (cv$Num 0)) (cv$Num 0))) (cv$Num 0) -/
def cv_clos_op_SmartOp' (cv_tra : cv) (cv_op : cv) (cv_xs : cv) : cv :=
  cv_if (cv_ispair cv_xs)
    (cv_if (cv_ispair (cv_snd cv_xs))
      (cv_if (cv_ispair (cv_snd (cv_snd cv_xs))) (cv.Num 0)
        (let cv0 := cv_clos_op_dest_Op_Consts (cv_fst cv_xs) (cv_fst (cv_snd cv_xs));
        cv_if (cv_ispair cv0)
          (cv_if (cv_ispair (cv_snd cv0)) (cv_clos_op_int_op cv_op (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))
            (cv.Num 0))
          (cv_if (cv_eq cv_op (cv.Pair (cv.Num 4) (cv.Num 13)))
            (cv_clos_op_eq_op (cv_fst cv_xs) (cv_fst (cv_snd cv_xs))) (cv.Num 0))))
      (let cv0 := cv_dest_Op_dest_Cons (cv_fst cv_xs);
      cv_if (cv_ispair cv0)
        (cv_if (cv_ispair (cv_snd cv0)) (cv_clos_op_cons_op cv_op (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))
          (cv.Num 0))
        (cv.Num 0)))
    (cv.Num 0)

/- HOL4: ∀cv_tra cv_op cv_xs.
    cv_clos_op_SmartOp cv_tra cv_op cv_xs =
    (let
       cv0 = cv_clos_op_SmartOp' cv_tra cv_op cv_xs
     in
       cv_if (cv_ispair cv0) (cv_snd cv0) (cv$Pair (cv$Num 10) (cv$Pair cv_tra (cv$Pair cv_op cv_xs)))) -/
def cv_clos_op_SmartOp (cv_tra : cv) (cv_op : cv) (cv_xs : cv) : cv :=
  let cv0 := cv_clos_op_SmartOp' cv_tra cv_op cv_xs;
  cv_if (cv_ispair cv0) (cv_snd cv0) (cv.Pair (cv.Num 10) (cv.Pair cv_tra (cv.Pair cv_op cv_xs)))

/- HOL4: ∀cv_x.
    cv_clos_known_closed cv_x =
    cv_eq (cv_db_vars_db_to_set (cv_snd (cv_clos_known_free (cv$Pair cv_x (cv$Num 0))))) (cv$Num 0) -/
def cv_clos_known_closed (cv_x : cv) : cv :=
  cv_eq (cv_db_vars_db_to_set (cv_snd (cv_clos_known_free (cv.Pair cv_x (cv.Num 0))))) (cv.Num 0)

/- HOL4: (∀cv_v.
     cv_contains_closures_alt cv_v =
     cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v)) (cv_contains_closures_alts (cv_snd (cv_snd (cv_snd cv_v))))
                (cv$Num 1)) (cv$Num 1))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
                (cv_if (cv_contains_closures_alt (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 1)
                   (cv_contains_closures_alts (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                (cv_contains_closures_alts (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
             (cv_contains_closures_alt (cv_snd (cv_snd cv_v)))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
                (cv_if (cv_contains_closures_alt (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 1)
                   (cv_contains_closures_alt (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv_contains_closures_alt (cv_snd (cv_snd cv_v))))
             (cv_if (cv_contains_closures_alts (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 1)
                (cv_contains_closures_alt (cv_snd (cv_snd (cv_snd cv_v))))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv_if (cv_contains_closures_alt (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 1)
                (cv_if (cv_contains_closures_alt (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 1)
                   (cv_contains_closures_alt (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) (cv$Num 0)))) ∧
  ∀cv_v.
    cv_contains_closures_alts cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_contains_closures_alt (cv_fst cv_v)) (cv$Num 1) (cv_contains_closures_alts (cv_snd cv_v))) (cv$Num 0) -/
mutual
def cv_contains_closures_alt (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 8) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 9) (cv_fst cv_v)) (cv_contains_closures_alts (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 1))
        (cv.Num 1))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
          (cv_if (cv_contains_closures_alt (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 1)
            (cv_contains_closures_alts (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
          (cv_contains_closures_alts (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
        (cv_contains_closures_alt (cv_snd (cv_snd cv_v)))))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
          (cv_if (cv_contains_closures_alt (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 1)
            (cv_contains_closures_alt (cv_snd (cv_snd (cv_snd cv_v)))))
          (cv_contains_closures_alt (cv_snd (cv_snd cv_v))))
        (cv_if (cv_contains_closures_alts (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 1)
          (cv_contains_closures_alt (cv_snd (cv_snd (cv_snd cv_v))))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv_if (cv_contains_closures_alt (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 1)
          (cv_if (cv_contains_closures_alt (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 1)
            (cv_contains_closures_alt (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
        (cv.Num 0)))
def cv_contains_closures_alts (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_contains_closures_alt (cv_fst cv_v)) (cv.Num 1) (cv_contains_closures_alts (cv_snd cv_v))) (cv.Num 0)
end

/- HOL4: ∀cv_v. cv_clos_known_contains_closures cv_v = cv_contains_closures_alts cv_v -/
def cv_clos_known_contains_closures (cv_v : cv) : cv := cv_contains_closures_alts cv_v

/- HOL4: ∀cv_c cv_fapx cv_app_lopt cv_app_arity.
    cv_decide_inline_alt cv_c cv_fapx cv_app_lopt cv_app_arity =
    cv_if (cv_ispair cv_fapx)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_fapx)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_fapx))
            (cv_if
               (cv_if (cv_eq cv_app_lopt (cv$Num 0)) (cv_eq cv_app_arity (cv_fst (cv_snd (cv_snd cv_fapx)))) (cv$Num 0))
               (cv_if
                  (cv_if
                     (cv_lt (cv_snd (cv_snd (cv_snd (cv_snd cv_fapx)))) (cv_mul cv_c (cv_add (cv$Num 1) cv_app_arity)))
                     (cv_if
                        (cv_sub (cv$Num 1)
                           (cv_clos_known_contains_closures
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_fapx)))) (cv$Num 0))))
                        (cv_clos_known_closed
                           (cv$Pair (cv$Num 8)
                              (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair cv_app_arity (cv_fst (cv_snd (cv_snd (cv_snd cv_fapx))))))))))
                        (cv$Num 0)) (cv$Num 0)) (cv$Pair (cv$Num 2) (cv_fst (cv_snd (cv_snd (cv_snd cv_fapx)))))
                  (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_fapx)))) (cv$Num 0))
            (cv_if (cv_if (cv_eq cv_app_lopt (cv$Num 0)) (cv_eq cv_app_arity (cv_snd (cv_snd cv_fapx))) (cv$Num 0))
               (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_fapx))) (cv$Num 0)))) (cv$Num 0) -/
def cv_decide_inline_alt (cv_c : cv) (cv_fapx : cv) (cv_app_lopt : cv) (cv_app_arity : cv) : cv :=
  cv_if (cv_ispair cv_fapx)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_fapx)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_fapx))
        (cv_if (cv_if (cv_eq cv_app_lopt (cv.Num 0)) (cv_eq cv_app_arity (cv_fst (cv_snd (cv_snd cv_fapx)))) (cv.Num 0))
          (cv_if
            (cv_if (cv_lt (cv_snd (cv_snd (cv_snd (cv_snd cv_fapx)))) (cv_mul cv_c (cv_add (cv.Num 1) cv_app_arity)))
              (cv_if
                (cv_sub (cv.Num 1)
                  (cv_clos_known_contains_closures (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_fapx)))) (cv.Num 0))))
                (cv_clos_known_closed
                  (cv.Pair (cv.Num 8)
                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0))
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 0) (cv.Pair cv_app_arity (cv_fst (cv_snd (cv_snd (cv_snd cv_fapx))))))))))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Pair (cv.Num 2) (cv_fst (cv_snd (cv_snd (cv_snd cv_fapx)))))
            (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_fapx))))
          (cv.Num 0))
        (cv_if (cv_if (cv_eq cv_app_lopt (cv.Num 0)) (cv_eq cv_app_arity (cv_snd (cv_snd cv_fapx))) (cv.Num 0))
          (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_fapx))) (cv.Num 0))))
    (cv.Num 0)
theorem cv_decide_inline_alt_le (c f l a : cv) : 1 < c2n (cv_fst (cv_decide_inline_alt c f l a)) → 0 < c2n c := by
  intro h
  rcases Nat.eq_zero_or_pos (c2n c) with h0 | h0
  · have hm : ∀ y, cv_mul c y = .Num 0 := by intro y; cases c <;> cases y <;> simp_all [cv_mul, c2n]
    have hz : ∀ y, c2b (cv_lt y (.Num 0)) = False := by intro y; simp [CvLess.c2b_lt, c2n]
    have hb : c2b (.Num 0) = False := by simp [c2b]
    exfalso; simp only [cv_decide_inline_alt, hm, cv_if, hz, hb, if_false] at h; clear hz hb; revert h; clear hm h0; (repeat' split) <;> intro h <;> cv_less
  · exact h0
theorem cv_decide_inline_alt_div {c f l a : cv} (h : c2b (cv_lt (.Num 1) (cv_fst (cv_decide_inline_alt c f l a)))) :
    c2n (cv_div c (.Num 2)) < c2n c := by
  have := cv_decide_inline_alt_le c f l a
  cases c <;> simp only [CvLess.c2b_lt, CvLess.n_num, CvLess.n_pair, cv_div] at * <;> omega

/- HOL4: (∀cv_vs cv_v cv_inl_max cv_inl_factor cv_g.
     cv_known_alt cv_inl_factor cv_inl_max cv_v cv_vs cv_g =
     cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
                (let
                   cv0 = cv_known_alts cv_inl_factor cv_inl_max (cv_snd (cv_snd (cv_snd cv_v))) cv_vs cv_g
                 in
                   cv_if (cv_ispair cv0)
                     (let
                        cv1 =
                          cv_clos_known_known_op (cv_fst (cv_snd (cv_snd cv_v))) (cv_REVERSE (cv_map_snd (cv_fst cv0)))
                            (cv_snd cv0)
                      in
                        cv_if (cv_ispair cv1)
                          (let
                             cv2 =
                               cv_if (cv_clos_known_isGlobal (cv_fst (cv_snd (cv_snd cv_v))))
                                 (let
                                    cv2 = cv_clos_known_gO_destApx (cv_fst cv1)
                                  in
                                    cv_if (cv_ispair cv2)
                                      (cv_if (cv_lt (cv$Num 0) (cv_fst cv2))
                                         (cv$Pair (cv$Num 10)
                                            (cv$Pair (cv_fst (cv_snd cv_v))
                                               (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv_snd cv2)))
                                                  (cv_map_fst (cv_fst cv0)))))
                                         (cv$Pair (cv$Num 10)
                                            (cv$Pair (cv_fst (cv_snd cv_v))
                                               (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv_snd cv2)))
                                                  (cv_map_fst (cv_fst cv0))))))
                                      (cv_clos_op_SmartOp (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v)))
                                         (cv_map_fst (cv_fst cv0))))
                                 (cv_clos_op_SmartOp (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v)))
                                    (cv_map_fst (cv_fst cv0)))
                           in
                             cv$Pair (cv$Pair cv2 (cv_fst cv1)) (cv_snd cv1)) (cv$Num 0)) (cv$Num 0))
                (let
                   cv0 =
                     cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                       (cv_clos_known_clos_gen_noinline (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0)
                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                       (cv_REPLICATE (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 4));
                   cv1 =
                     cv_known_let_alts cv0 cv_vs cv_inl_factor cv_inl_max cv_g
                       (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                   cv2 =
                     cv_known_alt cv_inl_factor cv_inl_max (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                       (cv_APPEND cv0 cv_vs) cv_g
                 in
                   cv_if (cv_ispair cv2)
                     (let
                        cv3 = cv_fst cv2
                      in
                        cv_if (cv_ispair cv3)
                          (cv$Pair
                             (cv$Pair
                                (cv$Pair (cv$Num 9)
                                   (cv$Pair (cv_fst (cv_snd cv_v))
                                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                         (cv$Pair (cv$Num 0) (cv$Pair cv1 (cv_fst cv3)))))) (cv_snd cv3)) (cv_snd cv2))
                          (cv$Num 0)) (cv$Num 0)))
             (let
                cv0 =
                  cv_known_alt cv_inl_factor cv_inl_max (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_APPEND (cv_REPLICATE (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 4)) cv_vs) cv_g
              in
                cv_if (cv_ispair cv0)
                  (let
                     cv1 = cv_fst cv0
                   in
                     cv_if (cv_ispair cv1)
                       (cv$Pair
                          (cv$Pair
                             (cv$Pair (cv$Num 8)
                                (cv$Pair (cv_fst (cv_snd cv_v))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                      (cv$Pair (cv$Num 0)
                                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_fst cv1))))))
                             (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                                (cv_clos_known_clos_approx cv_inl_max (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))
                                   (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                   (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 4))) (cv_snd cv0))
                       (cv$Num 0)) (cv$Num 0)))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
                (let
                   cv0 = cv_known_alts cv_inl_factor cv_inl_max (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) cv_vs cv_g
                 in
                   cv_if (cv_ispair cv0)
                     (let
                        cv1 =
                          cv_known_alt cv_inl_factor cv_inl_max (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_vs
                            (cv_snd cv0)
                      in
                        cv_if (cv_ispair cv1)
                          (let
                             cv2 = cv_fst cv1
                           in
                             cv_if (cv_ispair cv2)
                               (let
                                  cv3 =
                                    cv_decide_inline_alt cv_inl_factor (cv_snd cv2) (cv_fst (cv_snd (cv_snd cv_v)))
                                      (cv_LENGTH (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                in
                                  cv_if (cv_ispair cv3)
                                    (cv_if (cv_lt (cv$Num 1) (cv_fst cv3))
                                       (let
                                          cv4 =
                                            cv_known_alt (cv_div cv_inl_factor (cv$Num 2)) cv_inl_max (cv_snd cv3)
                                              (cv_map_snd (cv_fst cv0)) (cv_snd cv1)
                                        in
                                          cv_if (cv_ispair cv4)
                                            (let
                                               cv5 = cv_fst cv4
                                             in
                                               cv_if (cv_ispair cv5)
                                                 (cv_if (cv_closLang_pure (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                                    (cv$Pair
                                                       (cv$Pair
                                                          (cv$Pair (cv$Num 2)
                                                             (cv$Pair
                                                                (cv_backend_common_mk_cons (cv_fst (cv_snd cv_v))
                                                                   (cv$Num 0))
                                                                (cv$Pair (cv_map_fst (cv_fst cv0))
                                                                   (cv_clos_known_mk_Ticks (cv_fst (cv_snd cv_v))
                                                                      (cv$Num 1)
                                                                      (cv_LENGTH
                                                                         (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                                                      (cv_fst cv5))))) (cv_snd cv5)) (cv_snd cv1))
                                                    (cv$Pair
                                                       (cv$Pair
                                                          (cv$Pair (cv$Num 2)
                                                             (cv$Pair
                                                                (cv_backend_common_mk_cons (cv_fst (cv_snd cv_v))
                                                                   (cv$Num 0))
                                                                (cv$Pair
                                                                   (cv_SNOC (cv_fst cv2) (cv_map_fst (cv_fst cv0)))
                                                                   (cv_clos_known_mk_Ticks (cv_fst (cv_snd cv_v))
                                                                      (cv$Num 1)
                                                                      (cv_LENGTH
                                                                         (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                                                      (cv_fst cv5))))) (cv_snd cv5)) (cv_snd cv1)))
                                                 (cv$Num 0)) (cv$Num 0))
                                       (cv$Pair
                                          (cv$Pair
                                             (cv$Pair (cv$Num 7)
                                                (cv$Pair (cv_fst (cv_snd cv_v))
                                                   (cv$Pair (cv$Pair (cv$Num 1) (cv_snd cv3))
                                                      (cv$Pair (cv_fst cv2) (cv_map_fst (cv_fst cv0)))))) (cv$Num 4))
                                          (cv_snd cv1)))
                                    (cv$Pair
                                       (cv$Pair
                                          (cv$Pair (cv$Num 7)
                                             (cv$Pair (cv_fst (cv_snd cv_v))
                                                (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                                   (cv$Pair (cv_fst cv2) (cv_map_fst (cv_fst cv0)))))) (cv$Num 4))
                                       (cv_snd cv1))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                (let
                   cv0 = cv_known_alts cv_inl_factor cv_inl_max (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) cv_vs cv_g
                 in
                   cv_if (cv_ispair cv0)
                     (cv$Pair
                        (cv$Pair
                           (cv$Pair (cv$Num 6)
                              (cv$Pair (cv_fst (cv_snd cv_v))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_map_fst (cv_fst cv0))))))
                           (cv$Num 4)) (cv_snd cv0)) (cv$Num 0)))
             (let
                cv0 = cv_known_alt cv_inl_factor cv_inl_max (cv_snd (cv_snd cv_v)) cv_vs cv_g
              in
                cv_if (cv_ispair cv0)
                  (let
                     cv1 = cv_fst cv0
                   in
                     cv_if (cv_ispair cv1)
                       (cv$Pair
                          (cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_fst cv1))) (cv_snd cv1))
                          (cv_snd cv0)) (cv$Num 0)) (cv$Num 0))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
                (let
                   cv0 = cv_known_alt cv_inl_factor cv_inl_max (cv_fst (cv_snd (cv_snd cv_v))) cv_vs cv_g
                 in
                   cv_if (cv_ispair cv0)
                     (let
                        cv1 =
                          cv_known_alt cv_inl_factor cv_inl_max (cv_snd (cv_snd (cv_snd cv_v)))
                            (cv$Pair (cv$Num 4) cv_vs) (cv_snd cv0)
                      in
                        cv_if (cv_ispair cv1)
                          (let
                             cv2 = cv_fst cv0
                           in
                             cv_if (cv_ispair cv2)
                               (let
                                  cv3 = cv_fst cv1
                                in
                                  cv_if (cv_ispair cv3)
                                    (cv$Pair
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst cv2) (cv_fst cv3))))
                                          (cv_clos_known_merge (cv_snd cv2) (cv_snd cv3))) (cv_snd cv1)) (cv$Num 0))
                               (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                (let
                   cv0 = cv_known_alt cv_inl_factor cv_inl_max (cv_snd (cv_snd cv_v)) cv_vs cv_g
                 in
                   cv_if (cv_ispair cv0)
                     (let
                        cv1 = cv_fst cv0
                      in
                        cv_if (cv_ispair cv1)
                          (cv$Pair
                             (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_fst cv1))) (cv$Num 5))
                             (cv_snd cv0)) (cv$Num 0)) (cv$Num 0)))
             (let
                cv0 = cv_known_alts cv_inl_factor cv_inl_max (cv_fst (cv_snd (cv_snd cv_v))) cv_vs cv_g
              in
                cv_if (cv_ispair cv0)
                  (let
                     cv1 =
                       cv_known_alt cv_inl_factor cv_inl_max (cv_snd (cv_snd (cv_snd cv_v)))
                         (cv_APPEND (cv_map_snd (cv_fst cv0)) cv_vs) (cv_snd cv0)
                   in
                     cv_if (cv_ispair cv1)
                       (let
                          cv2 = cv_fst cv1
                        in
                          cv_if (cv_ispair cv2)
                            (cv$Pair
                               (cv$Pair
                                  (cv$Pair (cv$Num 2)
                                     (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_map_fst (cv_fst cv0)) (cv_fst cv2))))
                                  (cv_snd cv2)) (cv_snd cv1)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (let
                cv0 = cv_known_alt cv_inl_factor cv_inl_max (cv_fst (cv_snd (cv_snd cv_v))) cv_vs cv_g
              in
                cv_if (cv_ispair cv0)
                  (let
                     cv1 =
                       cv_known_alt cv_inl_factor cv_inl_max (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_vs (cv_snd cv0)
                   in
                     cv_if (cv_ispair cv1)
                       (let
                          cv2 =
                            cv_known_alt cv_inl_factor cv_inl_max (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) cv_vs
                              (cv_snd cv1)
                        in
                          cv_if (cv_ispair cv2)
                            (let
                               cv3 = cv_fst cv0
                             in
                               cv_if (cv_ispair cv3)
                                 (let
                                    cv4 = cv_fst cv1
                                  in
                                    cv_if (cv_ispair cv4)
                                      (let
                                         cv5 = cv_fst cv2
                                       in
                                         cv_if (cv_ispair cv5)
                                           (cv$Pair
                                              (cv$Pair
                                                 (cv$Pair (cv$Num 1)
                                                    (cv$Pair (cv_fst (cv_snd cv_v))
                                                       (cv$Pair (cv_fst cv3) (cv$Pair (cv_fst cv4) (cv_fst cv5)))))
                                                 (cv_clos_known_merge (cv_snd cv4) (cv_snd cv5))) (cv_snd cv2))
                                           (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
             (cv_if (cv_ispair cv_v)
                (cv$Pair
                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                      (cv_misc_any_el (cv_snd (cv_snd cv_v)) cv_vs (cv$Num 4))) cv_g) (cv$Num 0))))) ∧
  (∀cv_vs cv_v cv_inl_max cv_inl_factor cv_g.
     cv_known_alts cv_inl_factor cv_inl_max cv_v cv_vs cv_g =
     cv_if (cv_ispair cv_v)
       (let
          cv0 = cv_known_alt cv_inl_factor cv_inl_max (cv_fst cv_v) cv_vs cv_g
        in
          cv_if (cv_ispair cv0)
            (let
               cv1 = cv_known_alts cv_inl_factor cv_inl_max (cv_snd cv_v) cv_vs (cv_snd cv0)
             in
               cv_if (cv_ispair cv1) (cv$Pair (cv$Pair (cv_fst cv0) (cv_fst cv1)) (cv_snd cv1)) (cv$Num 0)) (cv$Num 0))
       (cv$Pair (cv$Num 0) cv_g)) ∧
  ∀cv_v5 cv_v4 cv_v3 cv_v2 cv_v1 cv_v.
    cv_known_let_alts cv_v1 cv_v2 cv_v3 cv_v4 cv_v5 cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (let
            cv0 = cv_APPEND (cv_APPEND (cv_REPLICATE (cv_fst (cv_fst cv_v)) (cv$Num 4)) cv_v1) cv_v2;
            cv1 = cv_known_alt cv_v3 cv_v4 (cv_snd (cv_fst cv_v)) cv0 cv_v5
          in
            cv$Pair (cv$Pair (cv_fst (cv_fst cv_v)) (cv_fst (cv_fst cv1)))
              (cv_known_let_alts cv_v1 cv_v2 cv_v3 cv_v4 cv_v5 (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0) -/
mutual
def cv_known_alt : cv → cv → cv → cv → cv → cv
  | cv_inl_factor, cv_inl_max, cv_v, cv_vs, cv_g =>
    if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
            let cv0 := cv_known_alts cv_inl_factor cv_inl_max (cv_snd (cv_snd (cv_snd cv_v))) cv_vs cv_g;
            cv_if (cv_ispair cv0)
              (let cv1 :=
                cv_clos_known_known_op (cv_fst (cv_snd (cv_snd cv_v))) (cv_REVERSE (cv_map_snd (cv_fst cv0)))
                  (cv_snd cv0);
              cv_if (cv_ispair cv1)
                (let cv2 :=
                  cv_if (cv_clos_known_isGlobal (cv_fst (cv_snd (cv_snd cv_v))))
                    (let cv2 := cv_clos_known_gO_destApx (cv_fst cv1);
                    cv_if (cv_ispair cv2)
                      (cv_if (cv_lt (cv.Num 0) (cv_fst cv2))
                        (cv.Pair (cv.Num 10)
                          (cv.Pair (cv_fst (cv_snd cv_v))
                            (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv_snd cv2))) (cv_map_fst (cv_fst cv0)))))
                        (cv.Pair (cv.Num 10)
                          (cv.Pair (cv_fst (cv_snd cv_v))
                            (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv_snd cv2))) (cv_map_fst (cv_fst cv0))))))
                      (cv_clos_op_SmartOp (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv_map_fst (cv_fst cv0))))
                    (cv_clos_op_SmartOp (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v))) (cv_map_fst (cv_fst cv0)));
                cv.Pair (cv.Pair cv2 (cv_fst cv1)) (cv_snd cv1))
                (cv.Num 0))
              (cv.Num 0)
          else
            let cv0 :=
              cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                (cv_clos_known_clos_gen_noinline (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 0)
                  (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                (cv_REPLICATE (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 4));
            let cv1 :=
              cv_known_let_alts cv0 cv_vs cv_inl_factor cv_inl_max cv_g (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
            let cv2 :=
              cv_known_alt cv_inl_factor cv_inl_max (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv_APPEND cv0 cv_vs) cv_g;
            cv_if (cv_ispair cv2)
              (let cv3 := cv_fst cv2;
              cv_if (cv_ispair cv3)
                (cv.Pair
                  (cv.Pair
                    (cv.Pair (cv.Num 9)
                      (cv.Pair (cv_fst (cv_snd cv_v))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv.Num 0) (cv.Pair cv1 (cv_fst cv3))))))
                    (cv_snd cv3))
                  (cv_snd cv2))
                (cv.Num 0))
              (cv.Num 0)
        else
          let cv0 :=
            cv_known_alt cv_inl_factor cv_inl_max (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
              (cv_APPEND (cv_REPLICATE (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 4)) cv_vs) cv_g;
          cv_if (cv_ispair cv0)
            (let cv1 := cv_fst cv0;
            cv_if (cv_ispair cv1)
              (cv.Pair
                (cv.Pair
                  (cv.Pair (cv.Num 8)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_fst cv1))))))
                  (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv_clos_known_clos_approx cv_inl_max (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                    (cv.Num 4)))
                (cv_snd cv0))
              (cv.Num 0))
            (cv.Num 0)
      else
        if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
            let cv0 := cv_known_alts cv_inl_factor cv_inl_max (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) cv_vs cv_g;
            if h : c2b (cv_ispair cv0) then
              let cv1 :=
                cv_known_alt cv_inl_factor cv_inl_max (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_vs (cv_snd cv0);
              if h : c2b (cv_ispair cv1) then
                let cv2 := cv_fst cv1;
                if h : c2b (cv_ispair cv2) then
                  let cv3 :=
                    cv_decide_inline_alt cv_inl_factor (cv_snd cv2) (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv_LENGTH (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                  if h : c2b (cv_ispair cv3) then
                    if h : c2b (cv_lt (cv.Num 1) (cv_fst cv3)) then
                      let cv4 :=
                        cv_known_alt (cv_div cv_inl_factor (cv.Num 2)) cv_inl_max (cv_snd cv3) (cv_map_snd (cv_fst cv0))
                          (cv_snd cv1);
                      cv_if (cv_ispair cv4)
                        (let cv5 := cv_fst cv4;
                        cv_if (cv_ispair cv5)
                          (cv_if (cv_closLang_pure (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv.Pair
                              (cv.Pair
                                (cv.Pair (cv.Num 2)
                                  (cv.Pair (cv_backend_common_mk_cons (cv_fst (cv_snd cv_v)) (cv.Num 0))
                                    (cv.Pair (cv_map_fst (cv_fst cv0))
                                      (cv_clos_known_mk_Ticks (cv_fst (cv_snd cv_v)) (cv.Num 1)
                                        (cv_LENGTH (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_fst cv5)))))
                                (cv_snd cv5))
                              (cv_snd cv1))
                            (cv.Pair
                              (cv.Pair
                                (cv.Pair (cv.Num 2)
                                  (cv.Pair (cv_backend_common_mk_cons (cv_fst (cv_snd cv_v)) (cv.Num 0))
                                    (cv.Pair (cv_SNOC (cv_fst cv2) (cv_map_fst (cv_fst cv0)))
                                      (cv_clos_known_mk_Ticks (cv_fst (cv_snd cv_v)) (cv.Num 1)
                                        (cv_LENGTH (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_fst cv5)))))
                                (cv_snd cv5))
                              (cv_snd cv1)))
                          (cv.Num 0))
                        (cv.Num 0)
                    else
                      cv.Pair
                        (cv.Pair
                          (cv.Pair (cv.Num 7)
                            (cv.Pair (cv_fst (cv_snd cv_v))
                              (cv.Pair (cv.Pair (cv.Num 1) (cv_snd cv3))
                                (cv.Pair (cv_fst cv2) (cv_map_fst (cv_fst cv0))))))
                          (cv.Num 4))
                        (cv_snd cv1)
                  else
                    cv.Pair
                      (cv.Pair
                        (cv.Pair (cv.Num 7)
                          (cv.Pair (cv_fst (cv_snd cv_v))
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv_fst cv2) (cv_map_fst (cv_fst cv0))))))
                        (cv.Num 4))
                      (cv_snd cv1)
                else cv.Num 0
              else cv.Num 0
            else cv.Num 0
          else
            let cv0 := cv_known_alts cv_inl_factor cv_inl_max (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) cv_vs cv_g;
            cv_if (cv_ispair cv0)
              (cv.Pair
                (cv.Pair
                  (cv.Pair (cv.Num 6)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_map_fst (cv_fst cv0))))))
                  (cv.Num 4))
                (cv_snd cv0))
              (cv.Num 0)
        else
          let cv0 := cv_known_alt cv_inl_factor cv_inl_max (cv_snd (cv_snd cv_v)) cv_vs cv_g;
          cv_if (cv_ispair cv0)
            (let cv1 := cv_fst cv0;
            cv_if (cv_ispair cv1)
              (cv.Pair (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_fst cv1))) (cv_snd cv1))
                (cv_snd cv0))
              (cv.Num 0))
            (cv.Num 0)
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
            let cv0 := cv_known_alt cv_inl_factor cv_inl_max (cv_fst (cv_snd (cv_snd cv_v))) cv_vs cv_g;
            if h : c2b (cv_ispair cv0) then
              let cv1 :=
                cv_known_alt cv_inl_factor cv_inl_max (cv_snd (cv_snd (cv_snd cv_v))) (cv.Pair (cv.Num 4) cv_vs)
                  (cv_snd cv0);
              cv_if (cv_ispair cv1)
                (let cv2 := cv_fst cv0;
                cv_if (cv_ispair cv2)
                  (let cv3 := cv_fst cv1;
                  cv_if (cv_ispair cv3)
                    (cv.Pair
                      (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst cv2) (cv_fst cv3))))
                        (cv_clos_known_merge (cv_snd cv2) (cv_snd cv3)))
                      (cv_snd cv1))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0)
            else cv.Num 0
          else
            let cv0 := cv_known_alt cv_inl_factor cv_inl_max (cv_snd (cv_snd cv_v)) cv_vs cv_g;
            cv_if (cv_ispair cv0)
              (let cv1 := cv_fst cv0;
              cv_if (cv_ispair cv1)
                (cv.Pair (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_fst cv1))) (cv.Num 5))
                  (cv_snd cv0))
                (cv.Num 0))
              (cv.Num 0)
        else
          let cv0 := cv_known_alts cv_inl_factor cv_inl_max (cv_fst (cv_snd (cv_snd cv_v))) cv_vs cv_g;
          if h : c2b (cv_ispair cv0) then
            let cv1 :=
              cv_known_alt cv_inl_factor cv_inl_max (cv_snd (cv_snd (cv_snd cv_v)))
                (cv_APPEND (cv_map_snd (cv_fst cv0)) cv_vs) (cv_snd cv0);
            cv_if (cv_ispair cv1)
              (let cv2 := cv_fst cv1;
              cv_if (cv_ispair cv2)
                (cv.Pair
                  (cv.Pair
                    (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_map_fst (cv_fst cv0)) (cv_fst cv2))))
                    (cv_snd cv2))
                  (cv_snd cv1))
                (cv.Num 0))
              (cv.Num 0)
          else cv.Num 0
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          let cv0 := cv_known_alt cv_inl_factor cv_inl_max (cv_fst (cv_snd (cv_snd cv_v))) cv_vs cv_g;
          if h : c2b (cv_ispair cv0) then
            let cv1 := cv_known_alt cv_inl_factor cv_inl_max (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_vs (cv_snd cv0);
            if h : c2b (cv_ispair cv1) then
              let cv2 :=
                cv_known_alt cv_inl_factor cv_inl_max (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) cv_vs (cv_snd cv1);
              cv_if (cv_ispair cv2)
                (let cv3 := cv_fst cv0;
                cv_if (cv_ispair cv3)
                  (let cv4 := cv_fst cv1;
                  cv_if (cv_ispair cv4)
                    (let cv5 := cv_fst cv2;
                    cv_if (cv_ispair cv5)
                      (cv.Pair
                        (cv.Pair
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst cv3) (cv.Pair (cv_fst cv4) (cv_fst cv5)))))
                          (cv_clos_known_merge (cv_snd cv4) (cv_snd cv5)))
                        (cv_snd cv2))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0)
            else cv.Num 0
          else cv.Num 0
        else
          cv_if (cv_ispair cv_v)
            (cv.Pair
              (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                (cv_misc_any_el (cv_snd (cv_snd cv_v)) cv_vs (cv.Num 4)))
              cv_g)
            (cv.Num 0)
  termination_by f _ v _ _ => (c2n f, sizeOf v)
  decreasing_by all_goals decreasing_with first | cv_less | exact cv_decide_inline_alt_div (by assumption)
def cv_known_alts : cv → cv → cv → cv → cv → cv
  | cv_inl_factor, cv_inl_max, cv_v, cv_vs, cv_g =>
    if h : c2b (cv_ispair cv_v) then
      let cv0 := cv_known_alt cv_inl_factor cv_inl_max (cv_fst cv_v) cv_vs cv_g;
      if h : c2b (cv_ispair cv0) then
        let cv1 := cv_known_alts cv_inl_factor cv_inl_max (cv_snd cv_v) cv_vs (cv_snd cv0);
        cv_if (cv_ispair cv1) (cv.Pair (cv.Pair (cv_fst cv0) (cv_fst cv1)) (cv_snd cv1)) (cv.Num 0)
      else cv.Num 0
    else cv.Pair (cv.Num 0) cv_g
  termination_by f _ v _ _ => (c2n f, sizeOf v)
  decreasing_by all_goals decreasing_with first | cv_less | exact cv_decide_inline_alt_div (by assumption)
def cv_known_let_alts : cv → cv → cv → cv → cv → cv → cv
  | cv_v1, cv_v2, cv_v3, cv_v4, cv_v5, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        let cv0 := cv_APPEND (cv_APPEND (cv_REPLICATE (cv_fst (cv_fst cv_v)) (cv.Num 4)) cv_v1) cv_v2;
        let cv1 := cv_known_alt cv_v3 cv_v4 (cv_snd (cv_fst cv_v)) cv0 cv_v5;
        cv.Pair (cv.Pair (cv_fst (cv_fst cv_v)) (cv_fst (cv_fst cv1)))
          (cv_known_let_alts cv_v1 cv_v2 cv_v3 cv_v4 cv_v5 (cv_snd cv_v))
      else cv.Num 0
    else cv.Num 0
  termination_by _ _ f _ _ v => (c2n f, sizeOf v)
  decreasing_by all_goals decreasing_with first | cv_less | exact cv_decide_inline_alt_div (by assumption)
end

/- HOL4: ∀cv_max_app cv_args cv_v.
    cv_clos_mti_collect_apps cv_max_app cv_args cv_v =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
               (cv$Pair cv_args
                  (cv$Pair (cv$Num 10)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
               (cv$Pair cv_args
                  (cv$Pair (cv$Num 9)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
            (cv$Pair cv_args
               (cv$Pair (cv$Num 8)
                  (cv$Pair (cv_fst (cv_snd cv_v))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
               (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv$Pair cv_args
                     (cv$Pair (cv$Num 7)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                  (cv_if
                     (cv_sub (cv$Num 1)
                        (cv_lt cv_max_app
                           (cv_add (cv_LENGTH cv_args) (cv_LENGTH (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                     (cv_clos_mti_collect_apps cv_max_app (cv_APPEND cv_args (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                     (cv$Pair cv_args
                        (cv$Pair (cv$Num 7)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
               (cv$Pair cv_args
                  (cv$Pair (cv$Num 6)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
            (cv$Pair cv_args (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))))
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
               (cv$Pair cv_args
                  (cv$Pair (cv$Num 4)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
               (cv$Pair cv_args (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
            (cv$Pair cv_args
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv_fst (cv_snd cv_v))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
            (cv$Pair cv_args
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv_fst (cv_snd cv_v))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
            (cv_if (cv_ispair cv_v)
               (cv$Pair cv_args (cv$Pair (cv$Num 0) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))) (cv$Num 0)))) -/
def cv_clos_mti_collect_apps : cv → cv → cv → cv
  | cv_max_app, cv_args, cv_v =>
    if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
        cv_if (cv_lt (cv.Num 8) (cv_fst cv_v))
          (cv_if (cv_lt (cv.Num 9) (cv_fst cv_v))
            (cv.Pair cv_args
              (cv.Pair (cv.Num 10)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
            (cv.Pair cv_args
              (cv.Pair (cv.Num 9)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
          (cv.Pair cv_args
            (cv.Pair (cv.Num 8)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
      else
        if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
            if h : c2b (cv_ispair (cv_fst (cv_snd (cv_snd cv_v)))) then
              cv.Pair cv_args
                (cv.Pair (cv.Num 7)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
            else
              if h :
                  c2b
                    (cv_sub (cv.Num 1)
                      (cv_lt cv_max_app
                        (cv_add (cv_LENGTH cv_args) (cv_LENGTH (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) then
                cv_clos_mti_collect_apps cv_max_app (cv_APPEND cv_args (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
              else
                cv.Pair cv_args
                  (cv.Pair (cv.Num 7)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
          else
            cv.Pair cv_args
              (cv.Pair (cv.Num 6)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
        else cv.Pair cv_args (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
    else
      cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
          (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
            (cv.Pair cv_args
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
            (cv.Pair cv_args (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
          (cv.Pair cv_args
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
        (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
          (cv.Pair cv_args
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
          (cv_if (cv_ispair cv_v)
            (cv.Pair cv_args (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))) (cv.Num 0)))
  termination_by _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_max_app cv_num_args cv_v.
    cv_clos_mti_collect_args cv_max_app cv_num_args cv_v =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
               (cv$Pair cv_num_args
                  (cv$Pair (cv$Num 10)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
               (cv$Pair cv_num_args
                  (cv$Pair (cv$Num 9)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
            (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
               (cv$Pair cv_num_args
                  (cv$Pair (cv$Num 8)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
               (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv$Pair cv_num_args
                     (cv$Pair (cv$Num 8)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                  (cv_if
                     (cv_sub (cv$Num 1)
                        (cv_lt cv_max_app (cv_add cv_num_args (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                     (cv_clos_mti_collect_args cv_max_app
                        (cv_add cv_num_args (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                     (cv$Pair cv_num_args
                        (cv$Pair (cv$Num 8)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
               (cv$Pair cv_num_args
                  (cv$Pair (cv$Num 7)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
               (cv$Pair cv_num_args
                  (cv$Pair (cv$Num 6)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
            (cv$Pair cv_num_args (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))))
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
               (cv$Pair cv_num_args
                  (cv$Pair (cv$Num 4)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
               (cv$Pair cv_num_args (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
            (cv$Pair cv_num_args
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv_fst (cv_snd cv_v))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
            (cv$Pair cv_num_args
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv_fst (cv_snd cv_v))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
            (cv_if (cv_ispair cv_v)
               (cv$Pair cv_num_args (cv$Pair (cv$Num 0) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
               (cv$Num 0)))) -/
def cv_clos_mti_collect_args : cv → cv → cv → cv
  | cv_max_app, cv_num_args, cv_v =>
    if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
          cv_if (cv_lt (cv.Num 9) (cv_fst cv_v))
            (cv.Pair cv_num_args
              (cv.Pair (cv.Num 10)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
            (cv.Pair cv_num_args
              (cv.Pair (cv.Num 9)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
        else
          if h : c2b (cv_ispair (cv_fst (cv_snd (cv_snd cv_v)))) then
            cv.Pair cv_num_args
              (cv.Pair (cv.Num 8)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
          else
            if h : c2b (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) then
              cv.Pair cv_num_args
                (cv.Pair (cv.Num 8)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
            else
              if h :
                  c2b
                    (cv_sub (cv.Num 1)
                      (cv_lt cv_max_app (cv_add cv_num_args (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) then
                cv_clos_mti_collect_args cv_max_app (cv_add cv_num_args (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                  (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
              else
                cv.Pair cv_num_args
                  (cv.Pair (cv.Num 8)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
      else
        cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
          (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
            (cv.Pair cv_num_args
              (cv.Pair (cv.Num 7)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
            (cv.Pair cv_num_args
              (cv.Pair (cv.Num 6)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
          (cv.Pair cv_num_args (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
    else
      cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
          (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
            (cv.Pair cv_num_args
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
            (cv.Pair cv_num_args (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
          (cv.Pair cv_num_args
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
        (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
          (cv.Pair cv_num_args
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
          (cv_if (cv_ispair cv_v)
            (cv.Pair cv_num_args (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
            (cv.Num 0)))
  termination_by _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: (∀cv_v0 cv_v cv_max_app.
     cv_intro_multi_alt cv_v0 cv_max_app cv_v =
     (let
        cv0 = cv$Pair cv_v0 cv_v
      in
        cv_if (cv_ispair cv0)
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv0))
             (let
                cv1 = cv_sub (cv_fst cv0) (cv$Num 1)
              in
                cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv0)))
                  (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv0)))
                     (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_snd cv0)))
                        (cv_if (cv_lt (cv$Num 9) (cv_fst (cv_snd cv0)))
                           (cv$Pair (cv$Num 10)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                    (cv_intro_multis_alt cv1 cv_max_app (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                           (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                              (cv$Pair (cv$Num 9)
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv0))))))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                             (cv_intro_multi_alt cv1 cv_max_app
                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))
                              (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                 (cv$Pair (cv$Num 9)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 1)
                                                (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                                (cv_intro_multi_alt cv1 cv_max_app
                                                   (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))
                                 (cv$Pair (cv$Num 9)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair
                                                (cv_intro_multi_collect_alt cv1 cv_max_app
                                                   (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                                (cv_intro_multi_alt cv1 cv_max_app
                                                   (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))))))))
                        (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                           (cv$Pair (cv$Num 8)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv0))))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                          (cv_intro_multi_alt cv1 cv_max_app
                                             (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))
                           (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                              (cv$Pair (cv$Num 8)
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                             (cv_intro_multi_alt cv1 cv_max_app
                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))
                              (let
                                 cv2 =
                                   cv_clos_mti_collect_args cv_max_app
                                     (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                     (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                               in
                                 cv_if (cv_ispair cv2)
                                   (cv$Pair (cv$Num 8)
                                      (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                         (cv$Pair (cv$Num 0)
                                            (cv$Pair (cv$Num 0)
                                               (cv$Pair (cv_fst cv2) (cv_intro_multi_alt cv1 cv_max_app (cv_snd cv2)))))))
                                   (cv$Num 0)))))
                     (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv0)))
                        (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv0)))
                           (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                              (cv$Pair (cv$Num 7)
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv0))))))
                                       (cv$Pair
                                          (cv_intro_multi_alt cv1 cv_max_app
                                             (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                          (cv_intro_multis_alt cv1 cv_max_app
                                             (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))
                              (let
                                 cv2 =
                                   cv_clos_mti_collect_apps cv_max_app (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                     (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                               in
                                 cv_if (cv_ispair cv2)
                                   (cv$Pair (cv$Num 7)
                                      (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                         (cv$Pair (cv$Num 0)
                                            (cv$Pair (cv_intro_multi_alt cv1 cv_max_app (cv_snd cv2))
                                               (cv_intro_multis_alt cv1 cv_max_app (cv_fst cv2)))))) (cv$Num 0)))
                           (cv$Pair (cv$Num 6)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                       (cv_intro_multis_alt cv1 cv_max_app
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))))
                        (cv$Pair (cv$Num 5)
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                              (cv_intro_multi_alt cv1 cv_max_app (cv_snd (cv_snd (cv_snd cv0))))))))
                  (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv0)))
                     (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv0)))
                        (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv0)))
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                 (cv$Pair (cv_intro_multi_alt cv1 cv_max_app (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                                    (cv_intro_multi_alt cv1 cv_max_app (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                 (cv_intro_multi_alt cv1 cv_max_app (cv_snd (cv_snd (cv_snd cv0)))))))
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                              (cv$Pair (cv_intro_multis_alt cv1 cv_max_app (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                                 (cv_intro_multi_alt cv1 cv_max_app (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
                     (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv0)))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                              (cv$Pair (cv_intro_multi_alt cv1 cv_max_app (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                                 (cv$Pair
                                    (cv_intro_multi_alt cv1 cv_max_app (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                    (cv_intro_multi_alt cv1 cv_max_app (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))
                        (cv_if (cv_ispair (cv_snd cv0))
                           (cv$Pair (cv$Num 0) (cv$Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0)))))
                           (cv$Num 0)))))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)))))
                   (cv$Num 0)))) (cv$Num 0))) ∧
  (∀cv_v0 cv_v cv_max_app.
     cv_intro_multis_alt cv_v0 cv_max_app cv_v =
     (let
        cv0 = cv$Pair cv_v0 cv_v
      in
        cv_if (cv_ispair cv0)
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv0))
             (let
                cv1 = cv_sub (cv_fst cv0) (cv$Num 1)
              in
                cv_if (cv_ispair (cv_snd cv0))
                  (cv$Pair (cv_intro_multi_alt cv1 cv_max_app (cv_fst (cv_snd cv0)))
                     (cv_intro_multis_alt cv1 cv_max_app (cv_snd (cv_snd cv0)))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))) ∧
  ∀cv_v0 cv_v cv_max_app.
    cv_intro_multi_collect_alt cv_v0 cv_max_app cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv0))
            (let
               cv1 = cv_sub (cv_fst cv0) (cv$Num 1)
             in
               cv_if (cv_ispair (cv_snd cv0))
                 (cv_if (cv_ispair (cv_fst (cv_snd cv0)))
                    (let
                       cv2 =
                         cv_clos_mti_collect_args cv_max_app (cv_fst (cv_fst (cv_snd cv0)))
                           (cv_snd (cv_fst (cv_snd cv0)))
                     in
                       cv_if (cv_ispair cv2)
                         (cv$Pair (cv$Pair (cv_fst cv2) (cv_intro_multi_alt cv1 cv_max_app (cv_snd cv2)))
                            (cv_intro_multi_collect_alt cv1 cv_max_app (cv_snd (cv_snd cv0)))) (cv$Num 0)) (cv$Num 0))
                 (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) -/
mutual
def cv_intro_multi_alt (cv_v0 : cv) (cv_max_app : cv) (cv_v : cv) : cv :=
  let cv0 := cv.Pair cv_v0 cv_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv0))
      (let cv1 := cv_sub (cv_fst cv0) (cv.Num 1);
      cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv0)))
        (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv0)))
          (cv_if (cv_lt (cv.Num 8) (cv_fst (cv_snd cv0)))
            (cv_if (cv_lt (cv.Num 9) (cv_fst (cv_snd cv0)))
              (cv.Pair (cv.Num 10)
                (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                    (cv_intro_multis_alt cv1 cv_max_app (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
              (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                (cv.Pair (cv.Num 9)
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                    (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv0))))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                          (cv_intro_multi_alt cv1 cv_max_app
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))
                (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                  (cv.Pair (cv.Num 9)
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                            (cv_intro_multi_alt cv1 cv_max_app
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))
                  (cv.Pair (cv.Num 9)
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair
                            (cv_intro_multi_collect_alt cv1 cv_max_app
                              (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                            (cv_intro_multi_alt cv1 cv_max_app
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))))))))
            (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
              (cv.Pair (cv.Num 8)
                (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                  (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv0))))))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                        (cv_intro_multi_alt cv1 cv_max_app
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))
              (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                (cv.Pair (cv.Num 8)
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                          (cv_intro_multi_alt cv1 cv_max_app
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))
                (let cv2 :=
                  cv_clos_mti_collect_args cv_max_app (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))));
                cv_if (cv_ispair cv2)
                  (cv.Pair (cv.Num 8)
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 0) (cv.Pair (cv_fst cv2) (cv_intro_multi_alt cv1 cv_max_app (cv_snd cv2)))))))
                  (cv.Num 0)))))
          (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv0)))
            (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv0)))
              (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                (cv.Pair (cv.Num 7)
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                    (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv0))))))
                      (cv.Pair (cv_intro_multi_alt cv1 cv_max_app (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                        (cv_intro_multis_alt cv1 cv_max_app (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))
                (let cv2 :=
                  cv_clos_mti_collect_apps cv_max_app (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))));
                cv_if (cv_ispair cv2)
                  (cv.Pair (cv.Num 7)
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv_intro_multi_alt cv1 cv_max_app (cv_snd cv2))
                          (cv_intro_multis_alt cv1 cv_max_app (cv_fst cv2))))))
                  (cv.Num 0)))
              (cv.Pair (cv.Num 6)
                (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                      (cv_intro_multis_alt cv1 cv_max_app (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))))
            (cv.Pair (cv.Num 5)
              (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                (cv_intro_multi_alt cv1 cv_max_app (cv_snd (cv_snd (cv_snd cv0))))))))
        (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv0)))
          (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv0)))
            (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv0)))
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                  (cv.Pair (cv_intro_multi_alt cv1 cv_max_app (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                    (cv_intro_multi_alt cv1 cv_max_app (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                  (cv_intro_multi_alt cv1 cv_max_app (cv_snd (cv_snd (cv_snd cv0)))))))
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                (cv.Pair (cv_intro_multis_alt cv1 cv_max_app (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                  (cv_intro_multi_alt cv1 cv_max_app (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
          (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv0)))
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                (cv.Pair (cv_intro_multi_alt cv1 cv_max_app (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                  (cv.Pair (cv_intro_multi_alt cv1 cv_max_app (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                    (cv_intro_multi_alt cv1 cv_max_app (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))
            (cv_if (cv_ispair (cv_snd cv0))
              (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0)))))
              (cv.Num 0)))))
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
          (cv.Num 0))))
    (cv.Num 0)
def cv_intro_multis_alt (cv_v0 : cv) (cv_max_app : cv) (cv_v : cv) : cv :=
  let cv0 := cv.Pair cv_v0 cv_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv0))
      (let cv1 := cv_sub (cv_fst cv0) (cv.Num 1);
      cv_if (cv_ispair (cv_snd cv0))
        (cv.Pair (cv_intro_multi_alt cv1 cv_max_app (cv_fst (cv_snd cv0)))
          (cv_intro_multis_alt cv1 cv_max_app (cv_snd (cv_snd cv0))))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)
def cv_intro_multi_collect_alt (cv_v0 : cv) (cv_max_app : cv) (cv_v : cv) : cv :=
  let cv0 := cv.Pair cv_v0 cv_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv0))
      (let cv1 := cv_sub (cv_fst cv0) (cv.Num 1);
      cv_if (cv_ispair (cv_snd cv0))
        (cv_if (cv_ispair (cv_fst (cv_snd cv0)))
          (let cv2 := cv_clos_mti_collect_args cv_max_app (cv_fst (cv_fst (cv_snd cv0))) (cv_snd (cv_fst (cv_snd cv0)));
          cv_if (cv_ispair cv2)
            (cv.Pair (cv.Pair (cv_fst cv2) (cv_intro_multi_alt cv1 cv_max_app (cv_snd cv2)))
              (cv_intro_multi_collect_alt cv1 cv_max_app (cv_snd (cv_snd cv0))))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)
end

/- HOL4: ∀x_v x_i. genlist_0_Var x_v x_i = genlist x_i Var x_v -/
def genlist_0_Var (x_v : Nat) (x_i : Nat) : List bvi.exp := genlist x_i bvi.Var x_v

/- HOL4: ∀x_v y_t x_i. genlist_0_Var_LENGTH x_v y_t x_i = genlist x_i (Var y_t) x_v -/
def genlist_0_Var_LENGTH (x_v : Nat) (y_t : tra) (x_i : Nat) : List closLang.exp :=
  genlist x_i (closLang.Var y_t) x_v

/- HOL4: ∀x_v x_i. genlist_0_Var_LENGTH_1 x_v x_i = genlist x_i Var x_v -/
def genlist_0_Var_LENGTH_1 (x_v : Nat) (x_i : Nat) : List bvl.exp := genlist x_i bvl.Var x_v

/- HOL4: ∀x_v x_i. genlist_0_lam_Var x_v x_i = genlist x_i (λv0. Var v0) x_v -/
def genlist_0_lam_Var (x_v : Nat) (x_i : Nat) : List bvi.exp := genlist x_i (fun v0 => bvi.Var v0) x_v

/- HOL4: ∀x_v y_x_i y_y_n x_i.
    genlist_0_lam_Var_______2___1 x_v y_x_i y_y_n x_i = genlist x_i (λv1. Var (v1 + 2 + y_y_n − y_x_i)) x_v -/
def genlist_0_lam_Var_______2___1 (x_v : Nat) (y_x_i : Nat) (y_y_n : Nat) (x_i : Nat) : List bvl.exp :=
  genlist x_i (fun v1 => bvl.Var (v1 + 2 + y_y_n - y_x_i)) x_v

/- HOL4: ∀x_v x_i. genlist_0_lam_Var___3__ x_v x_i = genlist x_i (λv1. Var (v1 + 3)) x_v -/
def genlist_0_lam_Var___3__ (x_v : Nat) (x_i : Nat) : List bvl.exp :=
  genlist x_i (fun v1 => bvl.Var (v1 + 3)) x_v

/- HOL4: ∀x_v x_i. genlist_0_lam_Var___2___1 x_v x_i = genlist x_i (λv0. Var (v0 + 2)) x_v -/
def genlist_0_lam_Var___2___1 (x_v : Nat) (x_i : Nat) : List bvl.exp :=
  genlist x_i (fun v0 => bvl.Var (v0 + 2)) x_v

/- HOL4: ∀x_v x_i. genlist_0_lam_Var___1___1 x_v x_i = genlist x_i (λv0. Var (v0 + 1)) x_v -/
def genlist_0_lam_Var___1___1 (x_v : Nat) (x_i : Nat) : List bvl.exp :=
  genlist x_i (fun v0 => bvl.Var (v0 + 1)) x_v

/- HOL4: ∀x_v y_prev_args y_total_args x_i.
    genlist_0_lam_Op_BlockOp_ElemA x_v y_prev_args y_total_args x_i =
    genlist x_i (λv0. mk_elem_at (Var (y_total_args − y_prev_args + 1)) (v0 + 3)) x_v -/
def genlist_0_lam_Op_BlockOp_ElemA (x_v : Nat) (y_prev_args : Nat) (y_total_args : Nat) (x_i : Nat) : List bvl.exp :=
  genlist x_i (fun v0 => bvl.Op (BlockOp (ElemAt (v0 + 3))) [bvl.Var (y_total_args - y_prev_args + 1)]) x_v

/- HOL4: ∀x_v x_i. genlist_0_lam_Op_BlockOp_ElemA_2 x_v x_i = genlist x_i (λv0. mk_elem_at (Var 0) v0) x_v -/
def genlist_0_lam_Op_BlockOp_ElemA_2 (x_v : Nat) (x_i : Nat) : List bvl.exp :=
  genlist x_i (fun v0 => bvl.Op (BlockOp (ElemAt v0)) [bvl.Var 0]) x_v

/- HOL4: ∀x_v y_cl x_i. genlist_0_lam_Op_BlockOp_ElemA_1 x_v y_cl x_i = genlist x_i (λv0. mk_elem_at y_cl (v0 + 2)) x_v -/
def genlist_0_lam_Op_BlockOp_ElemA_1 (x_v : Nat) (y_cl : bvl.exp) (x_i : Nat) : List bvl.exp :=
  genlist x_i (fun v0 => bvl.Op (BlockOp (ElemAt (v0 + 2))) [y_cl]) x_v

/- HOL4: ∀x_v y_max_app x_i.
    genlist_0_lam_Op_BlockOp_Cons_ x_v y_max_app x_i =
    genlist x_i
      (λv0.
         Op (BlockOp (Cons tuple_tag))
           (REVERSE (genlist 0 (λv1. mk_label (partial_app_fn_location y_max_app v0 v1)) v0))) x_v -/
def genlist_0_lam_Op_BlockOp_Cons_ (x_v : Nat) (y_max_app : Nat) (x_i : Nat) : List bvl.exp :=
  genlist x_i
    (fun v0 =>
      bvl.Op (BlockOp (closLang.Cons tuple_tag))
        (REVERSE (genlist 0 (fun v1 => mk_label (partial_app_fn_location y_max_app v0 v1)) v0)))
    x_v

/- HOL4: ∀x_v y_x_i y_y_max_app x_i.
    genlist_0_lam_mk_label_partial x_v y_x_i y_y_max_app x_i =
    genlist x_i (λv1. mk_label (partial_app_fn_location y_y_max_app y_x_i v1)) x_v -/
def genlist_0_lam_mk_label_partial (x_v : Nat) (y_x_i : Nat) (y_y_max_app : Nat) (x_i : Nat) : List bvl.exp :=
  genlist x_i (fun v1 => mk_label (partial_app_fn_location y_y_max_app y_x_i v1)) x_v

/- HOL4: ∀x_v y_v' x_i.
    genlist_0_lam_LET_lam_option_C x_v y_v' x_i =
    genlist x_i (λv3. (let v4 = ALOOKUP y_v' v3 in case v4 of NONE => Op (IntOp (Const 0)) [] | SOME v5 => Var v5)) x_v -/
def genlist_0_lam_LET_lam_option_C (x_v : Nat) (y_v' : List (Nat × Nat)) (x_i : Nat) : List bvl.exp :=
  genlist x_i
    (fun v3 =>
      let v4 := ALOOKUP y_v' v3;
      match v4 with
      | none => bvl.Op (IntOp (closLang.Const (int_of_num 0))) []
      | some v5 => bvl.Var v5)
    x_v

/- HOL4: ∀x_v y_n x_i.
    genlist_0_lam_Let_CONS_Call_NO x_v y_n x_i =
    genlist x_i
      (λv0.
         Let
           [Call v0 NONE
              (genlist 0 (λv1. Var (v1 + 2 + y_n − v0)) (v0 + 1) ++ [Var (y_n + 3)] ++ [mk_elem_at (Var (y_n + 3)) 0])]
           (mk_cl_call (Var 0) (genlist 0 (λv1. Var (v1 + 3)) (y_n − v0)))) x_v -/
def genlist_0_lam_Let_CONS_Call_NO (x_v : Nat) (y_n : Nat) (x_i : Nat) : List bvl.exp :=
  genlist x_i
    (fun v0 =>
      bvl.Let
        [bvl.Call v0 none
            (APPEND (APPEND (genlist 0 (fun v1 => bvl.Var (v1 + 2 + y_n - v0)) (v0 + 1)) [bvl.Var (y_n + 3)])
              [bvl.Op (BlockOp (ElemAt 0)) [bvl.Var (y_n + 3)]])]
        (mk_cl_call (bvl.Var 0) (genlist 0 (fun v1 => bvl.Var (v1 + 3)) (y_n - v0))))
    x_v

/- HOL4: ∀x_v x_i.
    genlist_0_lam_genlist_0_lam___ x_v x_i =
    genlist x_i (λv0. genlist 0 (λv1. (v0 − v1 + 1,generate_partial_app_closure_fn v0 v1)) v0) x_v -/
def genlist_0_lam_genlist_0_lam___ (x_v : Nat) (x_i : Nat) : List (List (Nat × bvl.exp)) :=
  genlist x_i (fun v0 => genlist 0 (fun v1 => (v0 - v1 + 1, generate_partial_app_closure_fn v0 v1)) v0) x_v

/- HOL4: ∀x_v y_h x_i. genlist_0_lam_display_num_as_v x_v y_h x_i = genlist x_i (λv5. display_num_as_varn (y_h + v5)) x_v -/
def genlist_0_lam_display_num_as_v (x_v : Nat) (y_h : Nat) (x_i : Nat) : List sExp :=
  genlist x_i (fun v5 => display_num_as_varn (y_h + v5)) x_v

/- HOL4: ∀x_v y_v1' x_i. genlist_0_lam__ x_v y_v1' x_i = genlist x_i (λv10. y_v1' + v10) x_v -/
def genlist_0_lam__ (x_v : Nat) (y_v1' : Nat) (x_i : Nat) : List Nat :=
  genlist x_i (fun v10 => y_v1' + v10) x_v

/- HOL4: ∀x_v y_x_i x_i.
    genlist_0_lam_______1_generate x_v y_x_i x_i =
    genlist x_i (λv1. (y_x_i − v1 + 1,generate_partial_app_closure_fn y_x_i v1)) x_v -/
def genlist_0_lam_______1_generate (x_v : Nat) (y_x_i : Nat) (x_i : Nat) : List (Nat × bvl.exp) :=
  genlist x_i (fun v1 => (y_x_i - v1 + 1, generate_partial_app_closure_fn y_x_i v1)) x_v

/- HOL4: ∀x_v y_max_app x_i.
    genlist_0_lam_____2_generate_g x_v y_max_app x_i = genlist x_i (λv0. (v0 + 2,generate_generic_app y_max_app v0)) x_v -/
def genlist_0_lam_____2_generate_g (x_v : Nat) (y_max_app : Nat) (x_i : Nat) : List (Nat × bvl.exp) :=
  genlist x_i (fun v0 => (v0 + 2, generate_generic_app y_max_app v0)) x_v

/- HOL4: ∀x_v x_i. genlist_0_I x_v x_i = genlist x_i I x_v -/
def genlist_0_I (x_v : Nat) (x_i : Nat) : List Nat := genlist x_i I x_v

/- HOL4: ∀x_x x_v. FUNPOW_Tick x_x x_v = FUNPOW Tick x_v x_x -/
def FUNPOW_Tick (x_x : bvl.exp) (x_v : Nat) : bvl.exp := FUNPOW bvl.Tick x_v x_x

/- HOL4: ∀x_x x_v. FUNPOW_Seq_Tick x_x x_v = FUNPOW (Seq Tick) x_v x_x -/
def FUNPOW_Seq_Tick (x_x : dataLang.prog) (x_v : Nat) : dataLang.prog :=
  FUNPOW (dataLang.Seq dataLang.Tick) x_v x_x

/- HOL4: ∀x_v x_e. FOLDR_Let_None_NONE_App_None_S x_v x_e = FOLDR (Let None NONE) x_e x_v -/
def FOLDR_Let_None_NONE_App_None_S (x_v : List flatLang.exp) (x_e : flatLang.exp) : flatLang.exp :=
  FOLDR (flatLang.Let backend_common.None none) x_e x_v

/- HOL4: ∀x_v x_e. FOLDR_lam_lam_pair_CASE_lam_la x_v x_e = FOLDR (λv0 v1. case v0 of (v2,v3) => nsBind v2 v3 v1) x_e x_v -/
def FOLDR_lam_lam_pair_CASE_lam_la {α β γ : Type} (x_v : List (β × γ)) (x_e : «namespace».namespace α β γ) : «namespace».namespace α β γ :=
  FOLDR
    (fun v0 v1 =>
      match v0 with
      | (v2, v3) => «namespace».nsBind v2 v3 v1)
    x_e x_v

/- HOL4: ∀x_v x_e y_v1'' y_v1.
    FOLDR_lam_lam_Let_SOME_SND_FST x_v x_e y_v1'' y_v1 =
    FOLDR (λv17 v22. Let y_v1 (SOME (SND (FST v17))) (App y_v1 (El (FST (FST v17))) [y_v1'']) v22) x_e x_v -/
def FOLDR_lam_lam_Let_SOME_SND_FST (x_v : List ((Nat × mlstring) × flatLang.pat × Nat × flatLang.exp)) (x_e : flatLang.exp) (y_v1'' : flatLang.exp) (y_v1 : tra) : flatLang.exp :=
  FOLDR
    (fun v17 v22 =>
      flatLang.Let y_v1 (some (Prod.snd (Prod.fst v17)))
        (flatLang.App y_v1 (flatLang.El (Prod.fst (Prod.fst v17))) [y_v1'']) v22)
    x_e x_v

/- HOL4: ∀x_v x_e. FOLDL_lam_lam_Union_Var_Empty x_v x_e = FOLDL (λv0 v1. Union (Var v1) v0) x_e x_v -/
def FOLDL_lam_lam_Union_Var_Empty (x_v : List Nat) (x_e : db_var_set) : db_var_set :=
  FOLDL (fun v0 v1 => db_vars.Union (db_vars.Var v1) v0) x_e x_v

/- HOL4: ∀x_v x_e. FOLDL_lam_lam_pair_CASE_lam_la x_v x_e = FOLDL (λv3 v4. case v4 of (v5,v6) => nsAppend v5 v3) x_e x_v -/
def FOLDL_lam_lam_pair_CASE_lam_la (x_v : List («namespace».namespace mlstring mlstring (Nat × Option (Nat × List (Nat × Nat))) × spt Nat)) (x_e : «namespace».namespace mlstring mlstring (Nat × Option (Nat × List (Nat × Nat)))) : «namespace».namespace mlstring mlstring (Nat × Option (Nat × List (Nat × Nat))) :=
  FOLDL
    (fun v3 v4 =>
      match v4 with
      | (v5, _) => «namespace».nsAppend v5 v3)
    x_e x_v

/- HOL4: ∀cv_v.
    cv_flat_to_clos_dest_Constant cv_v =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
               (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst (cv_snd (cv_snd cv_v)))))
                     (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_fst (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                        (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_fst (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                           (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))
                              (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))))
                                 (cv_if (cv_lt (cv$Num 10) (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))))
                                    (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))))
                                       (cv$Num 0)
                                       (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)
                                          (cv$Pair (cv$Num 1) (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))))))
                                    (cv$Num 0))
                                 (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))) (cv$Num 0)
                                    (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))))
                                       (cv$Num 0)
                                       (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))) (cv$Num 0))))))))
                              (cv$Num 0))))
                     (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_snd (cv_snd cv_v)))))
                        (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                           (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))
                              (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))) (cv$Num 0)
                                 (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Num 1) (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))))))
                              (cv$Num 0))) (cv$Num 0))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_flat_to_clos_dest_Constant (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 8) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 9) (cv_fst cv_v))
          (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
            (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_snd (cv_snd cv_v)))))
              (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_fst (cv_snd (cv_snd cv_v))))) (cv.Num 0)
                (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_fst (cv_snd (cv_snd cv_v))))) (cv.Num 0)
                  (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))
                    (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))))
                      (cv_if (cv_lt (cv.Num 10) (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))))
                        (cv_if (cv_lt (cv.Num 12) (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))) (cv.Num 0)
                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)
                            (cv.Pair (cv.Num 1) (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))))))
                        (cv.Num 0))
                      (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))) (cv.Num 0)
                        (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))) (cv.Num 0)
                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)
                            (cv.Pair (cv.Num 1)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))) (cv.Num 0))))))))
                    (cv.Num 0))))
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_snd (cv_snd cv_v)))))
                (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_snd (cv_snd cv_v))))) (cv.Num 0)
                  (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))
                    (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))) (cv.Num 0)
                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)
                        (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))))))
                    (cv.Num 0)))
                (cv.Num 0)))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_flat_to_clos_dest_Constants cv_v =
    cv_if (cv_ispair cv_v)
      (let
         cv0 = cv_flat_to_clos_dest_Constant (cv_fst cv_v)
       in
         cv_if (cv_ispair cv0)
           (let
              cv1 = cv_flat_to_clos_dest_Constants (cv_snd cv_v)
            in
              cv_if (cv_ispair cv1) (cv$Pair (cv$Num 1) (cv$Pair (cv_snd cv0) (cv_snd cv1))) (cv$Num 0)) (cv$Num 0))
      (cv$Pair (cv$Num 1) (cv$Num 0)) -/
def cv_flat_to_clos_dest_Constants (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (let cv0 := cv_flat_to_clos_dest_Constant (cv_fst cv_v);
    cv_if (cv_ispair cv0)
      (let cv1 := cv_flat_to_clos_dest_Constants (cv_snd cv_v);
      cv_if (cv_ispair cv1) (cv.Pair (cv.Num 1) (cv.Pair (cv_snd cv0) (cv_snd cv1))) (cv.Num 0))
      (cv.Num 0))
    (cv.Pair (cv.Num 1) (cv.Num 0))

/- HOL4: ∀cv_t cv_tag cv_xs.
    cv_flat_to_clos_SmartCons cv_t cv_tag cv_xs =
    cv_if (cv_NULL cv_xs)
      (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) cv_tag)) (cv$Num 0))))
      (let
         cv0 = cv_flat_to_clos_dest_Constants cv_xs
       in
         cv_if (cv_ispair cv0)
           (cv$Pair (cv$Num 10)
              (cv$Pair cv_t
                 (cv$Pair
                    (cv$Pair (cv$Num 4)
                       (cv$Pair (cv$Num 12) (cv$Pair (cv$Num 0) (cv$Pair cv_tag (cv_REVERSE (cv_snd cv0)))))) (cv$Num 0))))
           (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) cv_tag)) cv_xs)))) -/
def cv_flat_to_clos_SmartCons (cv_t : cv) (cv_tag : cv) (cv_xs : cv) : cv :=
  cv_if (cv_NULL cv_xs)
    (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) cv_tag)) (cv.Num 0))))
    (let cv0 := cv_flat_to_clos_dest_Constants cv_xs;
    cv_if (cv_ispair cv0)
      (cv.Pair (cv.Num 10)
        (cv.Pair cv_t
          (cv.Pair
            (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 12) (cv.Pair (cv.Num 0) (cv.Pair cv_tag (cv_REVERSE (cv_snd cv0))))))
            (cv.Num 0))))
      (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) cv_tag)) cv_xs))))

/- HOL4: ∀cv_v.
    cv_flat_to_clos_dest_pat cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_ispair (cv_fst (cv_fst cv_v)))
            (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_fst cv_v)))) (cv$Num 0)
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_fst cv_v)))) (cv$Num 0)
                  (cv_if (cv_ispair (cv_snd cv_v)) (cv$Num 0)
                     (cv$Pair (cv$Num 1) (cv$Pair (cv_snd (cv_fst (cv_fst cv_v))) (cv_snd (cv_fst cv_v))))))) (cv$Num 0))
         (cv$Num 0)) (cv$Num 0) -/
def cv_flat_to_clos_dest_pat (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv_if (cv_ispair (cv_fst (cv_fst cv_v)))
        (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_fst cv_v)))) (cv.Num 0)
          (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_fst cv_v)))) (cv.Num 0)
            (cv_if (cv_ispair (cv_snd cv_v)) (cv.Num 0)
              (cv.Pair (cv.Num 1) (cv.Pair (cv_snd (cv_fst (cv_fst cv_v))) (cv_snd (cv_fst cv_v)))))))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)
theorem cv_flat_to_clos_dest_pat_le (v : cv) : cvp (cv_flat_to_clos_dest_pat v) = 1 → sizeOf (cv_snd (cv_snd (cv_flat_to_clos_dest_pat v))) ≤ sizeOf v := by cv_le [cv_flat_to_clos_dest_pat]

/- HOL4: ∀cv_op cv_e.
    cv_flat_to_clos_dest_nop cv_op cv_e =
    cv_if (cv_eq cv_op (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 4) (cv$Num 0))))))
      (cv_if (cv_ispair cv_e)
         (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_fst cv_e)))
            (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_fst cv_e))) (cv$Num 0)
               (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_fst cv_e))) (cv$Num 0)
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst cv_e)))))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_e)))))) (cv$Num 0)
                        (cv_if (cv_ispair (cv_snd cv_e)) (cv$Num 0)
                           (cv_if
                              (cv_eq (cv_fst (cv_snd (cv_snd (cv_fst cv_e))))
                                 (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) (cv$Num 1)))))
                              (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv_e)))))) (cv$Num 0))))
                     (cv$Num 0)))) (cv$Num 0)) (cv$Num 0))
      (cv_if (cv_eq cv_op (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Num 2)))))
         (cv_if (cv_ispair cv_e)
            (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_fst cv_e)))
               (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_fst cv_e))) (cv$Num 0)
                  (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_fst cv_e))) (cv$Num 0)
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst cv_e)))))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_e)))))) (cv$Num 0)
                           (cv_if (cv_ispair (cv_snd cv_e)) (cv$Num 0)
                              (cv_if
                                 (cv_eq (cv_fst (cv_snd (cv_snd (cv_fst cv_e))))
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 4) (cv$Num 0)) (cv$Num 1)))))
                                 (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv_e)))))) (cv$Num 0))))
                        (cv$Num 0)))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) -/
def cv_flat_to_clos_dest_nop (cv_op : cv) (cv_e : cv) : cv :=
  cv_if (cv_eq cv_op (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Num 0))))))
    (cv_if (cv_ispair cv_e)
      (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_fst cv_e)))
        (cv_if (cv_lt (cv.Num 8) (cv_fst (cv_fst cv_e))) (cv.Num 0)
          (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_fst cv_e))) (cv.Num 0)
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst cv_e)))))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_e)))))) (cv.Num 0)
                (cv_if (cv_ispair (cv_snd cv_e)) (cv.Num 0)
                  (cv_if
                    (cv_eq (cv_fst (cv_snd (cv_snd (cv_fst cv_e))))
                      (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Num 1)))))
                    (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv_e)))))) (cv.Num 0))))
              (cv.Num 0))))
        (cv.Num 0))
      (cv.Num 0))
    (cv_if (cv_eq cv_op (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 2)))))
      (cv_if (cv_ispair cv_e)
        (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_fst cv_e)))
          (cv_if (cv_lt (cv.Num 8) (cv_fst (cv_fst cv_e))) (cv.Num 0)
            (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_fst cv_e))) (cv.Num 0)
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst cv_e)))))
                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_e)))))) (cv.Num 0)
                  (cv_if (cv_ispair (cv_snd cv_e)) (cv.Num 0)
                    (cv_if
                      (cv_eq (cv_fst (cv_snd (cv_snd (cv_fst cv_e))))
                        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 4) (cv.Num 0)) (cv.Num 1)))))
                      (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv_e)))))) (cv.Num 0))))
                (cv.Num 0))))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
theorem cv_flat_to_clos_dest_nop_le (op v : cv) : cvp (cv_flat_to_clos_dest_nop op v) = 1 → sizeOf (cv_snd (cv_flat_to_clos_dest_nop op v)) ≤ sizeOf v := by cv_le [cv_flat_to_clos_dest_nop]

/- HOL4: ∀cv_t cv_src_array cv_alloc_new.
    cv_flat_to_clos_CopyWord_checked cv_t cv_src_array cv_alloc_new =
    (let
       cv0 = cv_if cv_src_array (cv$Pair (cv$Num 6) (cv$Num 3)) (cv$Pair (cv$Num 4) (cv$Num 5));
       cv1 =
         cv$Pair (cv$Num 3)
           (cv$Pair cv_t
              (cv$Pair (cv$Num 10)
                 (cv$Pair cv_t
                    (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv_backend_common_runtime_exn_tag (cv$Num 3))))
                       (cv$Num 0)))));
       cv2 =
         cv_if cv_alloc_new
           (cv$Pair (cv$Num 10)
              (cv$Pair cv_t
                 (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 13) (cv$Num 1)))
                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                       (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                          (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 2))) (cv$Num 0)))))))
           (cv$Pair (cv$Num 1)
              (cv$Pair cv_t
                 (cv$Pair
                    (cv$Pair (cv$Num 10)
                       (cv$Pair cv_t
                          (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6))
                             (cv$Pair
                                (cv$Pair (cv$Num 10)
                                   (cv$Pair cv_t
                                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0))))
                                (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0))) (cv$Num 0))))))
                    (cv$Pair cv1
                       (cv$Pair (cv$Num 1)
                          (cv$Pair cv_t
                             (cv$Pair
                                (cv$Pair (cv$Num 10)
                                   (cv$Pair cv_t
                                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 7))
                                         (cv$Pair
                                            (cv$Pair (cv$Num 10)
                                               (cv$Pair cv_t
                                                  (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 3))
                                                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1))) (cv$Num 0)))))
                                            (cv$Pair
                                               (cv$Pair (cv$Num 10)
                                                  (cv$Pair cv_t
                                                     (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 1))
                                                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 2)))
                                                           (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                                              (cv$Num 0)))))) (cv$Num 0))))))
                                (cv$Pair
                                   (cv$Pair (cv$Num 10)
                                      (cv$Pair cv_t
                                         (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 13) (cv$Num 0)))
                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                                                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 2)))
                                                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 3)))
                                                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 4)))
                                                           (cv$Num 0))))))))) cv1))))))));
       cv3 = cv_if cv_alloc_new (cv$Num 2) (cv$Num 4)
     in
       cv$Pair (cv$Num 1)
         (cv$Pair cv_t
            (cv$Pair
               (cv$Pair (cv$Num 10)
                  (cv$Pair cv_t
                     (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6))
                        (cv$Pair
                           (cv$Pair (cv$Num 10)
                              (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0))))
                           (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv_sub cv3 (cv$Num 1)))) (cv$Num 0))))))
               (cv$Pair cv1
                  (cv$Pair (cv$Num 1)
                     (cv$Pair cv_t
                        (cv$Pair
                           (cv$Pair (cv$Num 10)
                              (cv$Pair cv_t
                                 (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 10)
                                          (cv$Pair cv_t
                                             (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0))))
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv_sub cv3 (cv$Num 2)))) (cv$Num 0))))))
                           (cv$Pair cv1
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair cv_t
                                    (cv$Pair
                                       (cv$Pair (cv$Num 10)
                                          (cv$Pair cv_t
                                             (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 7))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 10)
                                                      (cv$Pair cv_t
                                                         (cv$Pair cv0
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t cv3)) (cv$Num 0)))))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 10)
                                                         (cv$Pair cv_t
                                                            (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 1))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 0)
                                                                     (cv$Pair cv_t (cv_sub cv3 (cv$Num 1))))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv$Pair cv_t (cv_sub cv3 (cv$Num 2))))
                                                                     (cv$Num 0)))))) (cv$Num 0)))))) (cv$Pair cv2 cv1)))))))))))) -/
def cv_flat_to_clos_CopyWord_checked (cv_t : cv) (cv_src_array : cv) (cv_alloc_new : cv) : cv :=
  let cv0 := cv_if cv_src_array (cv.Pair (cv.Num 6) (cv.Num 3)) (cv.Pair (cv.Num 4) (cv.Num 5));
  let cv1 :=
    cv.Pair (cv.Num 3)
      (cv.Pair cv_t
        (cv.Pair (cv.Num 10)
          (cv.Pair cv_t
            (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv_backend_common_runtime_exn_tag (cv.Num 3))))
              (cv.Num 0)))));
  let cv2 :=
    cv_if cv_alloc_new
      (cv.Pair (cv.Num 10)
        (cv.Pair cv_t
          (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 13) (cv.Num 1)))
            (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
              (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1)))
                (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 2))) (cv.Num 0)))))))
      (cv.Pair (cv.Num 1)
        (cv.Pair cv_t
          (cv.Pair
            (cv.Pair (cv.Num 10)
              (cv.Pair cv_t
                (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 6))
                  (cv.Pair
                    (cv.Pair (cv.Num 10)
                      (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0))))
                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0))) (cv.Num 0))))))
            (cv.Pair cv1
              (cv.Pair (cv.Num 1)
                (cv.Pair cv_t
                  (cv.Pair
                    (cv.Pair (cv.Num 10)
                      (cv.Pair cv_t
                        (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 7))
                          (cv.Pair
                            (cv.Pair (cv.Num 10)
                              (cv.Pair cv_t
                                (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 3))
                                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1))) (cv.Num 0)))))
                            (cv.Pair
                              (cv.Pair (cv.Num 10)
                                (cv.Pair cv_t
                                  (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 1))
                                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 2)))
                                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0))) (cv.Num 0))))))
                              (cv.Num 0))))))
                    (cv.Pair
                      (cv.Pair (cv.Num 10)
                        (cv.Pair cv_t
                          (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 13) (cv.Num 0)))
                            (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                              (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1)))
                                (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 2)))
                                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 3)))
                                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 4))) (cv.Num 0)))))))))
                      cv1))))))));
  let cv3 := cv_if cv_alloc_new (cv.Num 2) (cv.Num 4);
  cv.Pair (cv.Num 1)
    (cv.Pair cv_t
      (cv.Pair
        (cv.Pair (cv.Num 10)
          (cv.Pair cv_t
            (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 6))
              (cv.Pair
                (cv.Pair (cv.Num 10)
                  (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0))))
                (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv_sub cv3 (cv.Num 1)))) (cv.Num 0))))))
        (cv.Pair cv1
          (cv.Pair (cv.Num 1)
            (cv.Pair cv_t
              (cv.Pair
                (cv.Pair (cv.Num 10)
                  (cv.Pair cv_t
                    (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 6))
                      (cv.Pair
                        (cv.Pair (cv.Num 10)
                          (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0))))
                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv_sub cv3 (cv.Num 2)))) (cv.Num 0))))))
                (cv.Pair cv1
                  (cv.Pair (cv.Num 1)
                    (cv.Pair cv_t
                      (cv.Pair
                        (cv.Pair (cv.Num 10)
                          (cv.Pair cv_t
                            (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 7))
                              (cv.Pair
                                (cv.Pair (cv.Num 10)
                                  (cv.Pair cv_t
                                    (cv.Pair cv0 (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t cv3)) (cv.Num 0)))))
                                (cv.Pair
                                  (cv.Pair (cv.Num 10)
                                    (cv.Pair cv_t
                                      (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 1))
                                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv_sub cv3 (cv.Num 1))))
                                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv_sub cv3 (cv.Num 2))))
                                            (cv.Num 0))))))
                                  (cv.Num 0))))))
                        (cv.Pair cv2 cv1)))))))))))

/- HOL4: ∀cv_t.
    cv_flat_to_clos_CopyByteStr cv_t =
    cv$Pair (cv$Num 1)
      (cv$Pair cv_t
         (cv$Pair
            (cv$Pair (cv$Num 10)
               (cv$Pair cv_t
                  (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 23) (cv$Num 1)))
                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 2))) (cv$Num 0))))))
            (cv$Pair
               (cv$Pair (cv$Num 1)
                  (cv$Pair cv_t
                     (cv$Pair
                        (cv$Pair (cv$Num 10)
                           (cv$Pair cv_t
                              (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 23) (cv$Num 1)))
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 2))) (cv$Num 0))))))
                        (cv$Pair
                           (cv$Pair (cv$Num 1)
                              (cv$Pair cv_t
                                 (cv$Pair
                                    (cv$Pair (cv$Num 10)
                                       (cv$Pair cv_t
                                          (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 23) (cv$Num 1)))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 10)
                                                   (cv$Pair cv_t
                                                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 11) (cv$Num 0)))
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 2)))
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                                                                  (cv$Num 0)))))))
                                                (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 2))) (cv$Num 0))))))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 10)
                                          (cv$Pair cv_t
                                             (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 14) (cv$Num 1)))
                                                (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 2))) (cv$Num 0)))))))
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair cv_t
                                             (cv$Pair (cv$Num 10)
                                                (cv$Pair cv_t
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 4)
                                                         (cv$Pair (cv$Num 0)
                                                            (cv_backend_common_runtime_exn_tag (cv$Num 3)))) (cv$Num 0))))))))))
                           (cv$Pair (cv$Num 3)
                              (cv$Pair cv_t
                                 (cv$Pair (cv$Num 10)
                                    (cv$Pair cv_t
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair (cv$Num 0) (cv_backend_common_runtime_exn_tag (cv$Num 3))))
                                          (cv$Num 0))))))))))
               (cv$Pair (cv$Num 3)
                  (cv$Pair cv_t
                     (cv$Pair (cv$Num 10)
                        (cv$Pair cv_t
                           (cv$Pair
                              (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv_backend_common_runtime_exn_tag (cv$Num 3))))
                              (cv$Num 0))))))))) -/
def cv_flat_to_clos_CopyByteStr (cv_t : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair cv_t
      (cv.Pair
        (cv.Pair (cv.Num 10)
          (cv.Pair cv_t
            (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 23) (cv.Num 1)))
              (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 2))) (cv.Num 0))))))
        (cv.Pair
          (cv.Pair (cv.Num 1)
            (cv.Pair cv_t
              (cv.Pair
                (cv.Pair (cv.Num 10)
                  (cv.Pair cv_t
                    (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 23) (cv.Num 1)))
                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1)))
                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 2))) (cv.Num 0))))))
                (cv.Pair
                  (cv.Pair (cv.Num 1)
                    (cv.Pair cv_t
                      (cv.Pair
                        (cv.Pair (cv.Num 10)
                          (cv.Pair cv_t
                            (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 23) (cv.Num 1)))
                              (cv.Pair
                                (cv.Pair (cv.Num 10)
                                  (cv.Pair cv_t
                                    (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 11) (cv.Num 0)))
                                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 2)))
                                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1))) (cv.Num 0)))))))
                                (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 2))) (cv.Num 0))))))
                        (cv.Pair
                          (cv.Pair (cv.Num 10)
                            (cv.Pair cv_t
                              (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 14) (cv.Num 1)))
                                (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1)))
                                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 2))) (cv.Num 0)))))))
                          (cv.Pair (cv.Num 3)
                            (cv.Pair cv_t
                              (cv.Pair (cv.Num 10)
                                (cv.Pair cv_t
                                  (cv.Pair
                                    (cv.Pair (cv.Num 4)
                                      (cv.Pair (cv.Num 0) (cv_backend_common_runtime_exn_tag (cv.Num 3))))
                                    (cv.Num 0))))))))))
                  (cv.Pair (cv.Num 3)
                    (cv.Pair cv_t
                      (cv.Pair (cv.Num 10)
                        (cv.Pair cv_t
                          (cv.Pair
                            (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv_backend_common_runtime_exn_tag (cv.Num 3))))
                            (cv.Num 0))))))))))
          (cv.Pair (cv.Num 3)
            (cv.Pair cv_t
              (cv.Pair (cv.Num 10)
                (cv.Pair cv_t
                  (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv_backend_common_runtime_exn_tag (cv.Num 3))))
                    (cv.Num 0)))))))))

/- HOL4: ∀cv_t.
    cv_flat_to_clos_CopyByteAw8 cv_t =
    cv$Pair (cv$Num 1)
      (cv$Pair cv_t
         (cv$Pair
            (cv$Pair (cv$Num 10)
               (cv$Pair cv_t
                  (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 23) (cv$Num 1)))
                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 2)))
                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 4))) (cv$Num 0))))))
            (cv$Pair
               (cv$Pair (cv$Num 1)
                  (cv$Pair cv_t
                     (cv$Pair
                        (cv$Pair (cv$Num 10)
                           (cv$Pair cv_t
                              (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 23) (cv$Num 1)))
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 3)))
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 4))) (cv$Num 0))))))
                        (cv$Pair
                           (cv$Pair (cv$Num 1)
                              (cv$Pair cv_t
                                 (cv$Pair
                                    (cv$Pair (cv$Num 10)
                                       (cv$Pair cv_t
                                          (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 23) (cv$Num 1)))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 10)
                                                   (cv$Pair cv_t
                                                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 11) (cv$Num 0)))
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 4)))
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 2)))
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 3)))
                                                                  (cv$Num 0)))))))
                                                (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 4))) (cv$Num 0))))))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair cv_t
                                             (cv$Pair
                                                (cv$Pair (cv$Num 10)
                                                   (cv$Pair cv_t
                                                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6))
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 10)
                                                               (cv$Pair cv_t
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                     (cv$Num 0))))
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                                               (cv$Num 0))))))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair cv_t
                                                         (cv$Pair (cv$Num 10)
                                                            (cv$Pair cv_t
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 4)
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv_backend_common_runtime_exn_tag (cv$Num 3))))
                                                                  (cv$Num 0))))))
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair cv_t
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 10)
                                                               (cv$Pair cv_t
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 6)
                                                                        (cv$Pair (cv$Num 23) (cv$Num 1)))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 10)
                                                                           (cv$Pair cv_t
                                                                              (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 1))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 0)
                                                                                       (cv$Pair cv_t (cv$Num 2)))
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 0)
                                                                                          (cv$Pair cv_t (cv$Num 0)))
                                                                                       (cv$Num 0))))))
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                                                                           (cv$Num 0))))))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 10)
                                                                  (cv$Pair cv_t
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 6)
                                                                           (cv$Pair (cv$Num 14) (cv$Num 0)))
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 0)
                                                                                 (cv$Pair cv_t (cv$Num 1)))
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 0)
                                                                                    (cv$Pair cv_t (cv$Num 2)))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 0)
                                                                                       (cv$Pair cv_t (cv$Num 3)))
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 0)
                                                                                          (cv$Pair cv_t (cv$Num 4)))
                                                                                       (cv$Num 0)))))))))
                                                               (cv$Pair (cv$Num 3)
                                                                  (cv$Pair cv_t
                                                                     (cv$Pair (cv$Num 10)
                                                                        (cv$Pair cv_t
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 4)
                                                                                 (cv$Pair (cv$Num 0)
                                                                                    (cv_backend_common_runtime_exn_tag
                                                                                       (cv$Num 3)))) (cv$Num 0))))))))))))))
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair cv_t
                                             (cv$Pair (cv$Num 10)
                                                (cv$Pair cv_t
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 4)
                                                         (cv$Pair (cv$Num 0)
                                                            (cv_backend_common_runtime_exn_tag (cv$Num 3)))) (cv$Num 0))))))))))
                           (cv$Pair (cv$Num 3)
                              (cv$Pair cv_t
                                 (cv$Pair (cv$Num 10)
                                    (cv$Pair cv_t
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair (cv$Num 0) (cv_backend_common_runtime_exn_tag (cv$Num 3))))
                                          (cv$Num 0))))))))))
               (cv$Pair (cv$Num 3)
                  (cv$Pair cv_t
                     (cv$Pair (cv$Num 10)
                        (cv$Pair cv_t
                           (cv$Pair
                              (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv_backend_common_runtime_exn_tag (cv$Num 3))))
                              (cv$Num 0))))))))) -/
def cv_flat_to_clos_CopyByteAw8 (cv_t : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair cv_t
      (cv.Pair
        (cv.Pair (cv.Num 10)
          (cv.Pair cv_t
            (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 23) (cv.Num 1)))
              (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 2)))
                (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 4))) (cv.Num 0))))))
        (cv.Pair
          (cv.Pair (cv.Num 1)
            (cv.Pair cv_t
              (cv.Pair
                (cv.Pair (cv.Num 10)
                  (cv.Pair cv_t
                    (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 23) (cv.Num 1)))
                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 3)))
                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 4))) (cv.Num 0))))))
                (cv.Pair
                  (cv.Pair (cv.Num 1)
                    (cv.Pair cv_t
                      (cv.Pair
                        (cv.Pair (cv.Num 10)
                          (cv.Pair cv_t
                            (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 23) (cv.Num 1)))
                              (cv.Pair
                                (cv.Pair (cv.Num 10)
                                  (cv.Pair cv_t
                                    (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 11) (cv.Num 0)))
                                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 4)))
                                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 2)))
                                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 3))) (cv.Num 0)))))))
                                (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 4))) (cv.Num 0))))))
                        (cv.Pair
                          (cv.Pair (cv.Num 1)
                            (cv.Pair cv_t
                              (cv.Pair
                                (cv.Pair (cv.Num 10)
                                  (cv.Pair cv_t
                                    (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 6))
                                      (cv.Pair
                                        (cv.Pair (cv.Num 10)
                                          (cv.Pair cv_t
                                            (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0))))
                                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0))) (cv.Num 0))))))
                                (cv.Pair
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair cv_t
                                      (cv.Pair (cv.Num 10)
                                        (cv.Pair cv_t
                                          (cv.Pair
                                            (cv.Pair (cv.Num 4)
                                              (cv.Pair (cv.Num 0) (cv_backend_common_runtime_exn_tag (cv.Num 3))))
                                            (cv.Num 0))))))
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair cv_t
                                      (cv.Pair
                                        (cv.Pair (cv.Num 10)
                                          (cv.Pair cv_t
                                            (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 23) (cv.Num 1)))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 10)
                                                  (cv.Pair cv_t
                                                    (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 1))
                                                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 2)))
                                                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                                                          (cv.Num 0))))))
                                                (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1))) (cv.Num 0))))))
                                        (cv.Pair
                                          (cv.Pair (cv.Num 10)
                                            (cv.Pair cv_t
                                              (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 14) (cv.Num 0)))
                                                (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                                                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1)))
                                                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 2)))
                                                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 3)))
                                                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 4)))
                                                          (cv.Num 0)))))))))
                                          (cv.Pair (cv.Num 3)
                                            (cv.Pair cv_t
                                              (cv.Pair (cv.Num 10)
                                                (cv.Pair cv_t
                                                  (cv.Pair
                                                    (cv.Pair (cv.Num 4)
                                                      (cv.Pair (cv.Num 0)
                                                        (cv_backend_common_runtime_exn_tag (cv.Num 3))))
                                                    (cv.Num 0))))))))))))))
                          (cv.Pair (cv.Num 3)
                            (cv.Pair cv_t
                              (cv.Pair (cv.Num 10)
                                (cv.Pair cv_t
                                  (cv.Pair
                                    (cv.Pair (cv.Num 4)
                                      (cv.Pair (cv.Num 0) (cv_backend_common_runtime_exn_tag (cv.Num 3))))
                                    (cv.Num 0))))))))))
                  (cv.Pair (cv.Num 3)
                    (cv.Pair cv_t
                      (cv.Pair (cv.Num 10)
                        (cv.Pair cv_t
                          (cv.Pair
                            (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv_backend_common_runtime_exn_tag (cv.Num 3))))
                            (cv.Num 0))))))))))
          (cv.Pair (cv.Num 3)
            (cv.Pair cv_t
              (cv.Pair (cv.Num 10)
                (cv.Pair cv_t
                  (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv_backend_common_runtime_exn_tag (cv.Num 3))))
                    (cv.Num 0)))))))))

/- HOL4: ∀cv_t cv_k.
    cv_flat_to_clos_compile_sign_differs cv_t cv_k =
    cv$Pair (cv$Num 1)
      (cv$Pair cv_t
         (cv$Pair
            (cv$Pair (cv$Num 10)
               (cv$Pair cv_t
                  (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6))
                     (cv$Pair
                        (cv$Pair (cv$Num 10)
                           (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0))))
                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv_add cv_k (cv$Num 1)))) (cv$Num 0))))))
            (cv$Pair
               (cv$Pair (cv$Num 10)
                  (cv$Pair cv_t
                     (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 9))
                        (cv$Pair
                           (cv$Pair (cv$Num 10)
                              (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0))))
                           (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t cv_k)) (cv$Num 0))))))
               (cv$Pair (cv$Num 10)
                  (cv$Pair cv_t
                     (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6))
                        (cv$Pair
                           (cv$Pair (cv$Num 10)
                              (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0))))
                           (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t cv_k)) (cv$Num 0))))))))) -/
def cv_flat_to_clos_compile_sign_differs (cv_t : cv) (cv_k : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair cv_t
      (cv.Pair
        (cv.Pair (cv.Num 10)
          (cv.Pair cv_t
            (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 6))
              (cv.Pair
                (cv.Pair (cv.Num 10)
                  (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0))))
                (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv_add cv_k (cv.Num 1)))) (cv.Num 0))))))
        (cv.Pair
          (cv.Pair (cv.Num 10)
            (cv.Pair cv_t
              (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 9))
                (cv.Pair
                  (cv.Pair (cv.Num 10)
                    (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0))))
                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t cv_k)) (cv.Num 0))))))
          (cv.Pair (cv.Num 10)
            (cv.Pair cv_t
              (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 6))
                (cv.Pair
                  (cv.Pair (cv.Num 10)
                    (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0))))
                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t cv_k)) (cv.Num 0)))))))))

/- HOL4: ∀cv_t cv_k.
    cv_flat_to_clos_compile_quot cv_t cv_k =
    cv$Pair (cv$Num 2)
      (cv$Pair cv_t
         (cv$Pair
            (cv$Pair
               (cv$Pair (cv$Num 10)
                  (cv$Pair cv_t
                     (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 5))
                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t cv_k))
                           (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv_add cv_k (cv$Num 1)))) (cv$Num 0))))))
               (cv$Pair
                  (cv$Pair (cv$Num 10)
                     (cv$Pair cv_t
                        (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 4))
                           (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t cv_k))
                              (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv_add cv_k (cv$Num 1)))) (cv$Num 0))))))
                  (cv$Num 0)))
            (cv$Pair (cv$Num 1)
               (cv$Pair cv_t
                  (cv$Pair
                     (cv$Pair (cv$Num 10)
                        (cv$Pair cv_t
                           (cv$Pair (cv$Pair (cv$Num 4) (cv$Num 13))
                              (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 10)
                                       (cv$Pair cv_t
                                          (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0))))
                                    (cv$Num 0))))))
                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair cv_t
                              (cv$Pair (cv_flat_to_clos_compile_sign_differs cv_t (cv_add cv_k (cv$Num 2)))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 10)
                                       (cv$Pair cv_t
                                          (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 1))
                                             (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 10)
                                                      (cv$Pair cv_t
                                                         (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 1)))
                                                            (cv$Num 0)))) (cv$Num 0))))))
                                    (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1))))))))))))) -/
def cv_flat_to_clos_compile_quot (cv_t : cv) (cv_k : cv) : cv :=
  cv.Pair (cv.Num 2)
    (cv.Pair cv_t
      (cv.Pair
        (cv.Pair
          (cv.Pair (cv.Num 10)
            (cv.Pair cv_t
              (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 5))
                (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t cv_k))
                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv_add cv_k (cv.Num 1)))) (cv.Num 0))))))
          (cv.Pair
            (cv.Pair (cv.Num 10)
              (cv.Pair cv_t
                (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 4))
                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t cv_k))
                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv_add cv_k (cv.Num 1)))) (cv.Num 0))))))
            (cv.Num 0)))
        (cv.Pair (cv.Num 1)
          (cv.Pair cv_t
            (cv.Pair
              (cv.Pair (cv.Num 10)
                (cv.Pair cv_t
                  (cv.Pair (cv.Pair (cv.Num 4) (cv.Num 13))
                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                      (cv.Pair
                        (cv.Pair (cv.Num 10)
                          (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0))))
                        (cv.Num 0))))))
              (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1)))
                (cv.Pair (cv.Num 1)
                  (cv.Pair cv_t
                    (cv.Pair (cv_flat_to_clos_compile_sign_differs cv_t (cv_add cv_k (cv.Num 2)))
                      (cv.Pair
                        (cv.Pair (cv.Num 10)
                          (cv.Pair cv_t
                            (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 1))
                              (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1)))
                                (cv.Pair
                                  (cv.Pair (cv.Num 10)
                                    (cv.Pair cv_t
                                      (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 1))) (cv.Num 0))))
                                  (cv.Num 0))))))
                        (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1)))))))))))))

/- HOL4: ∀cv_t cv_k.
    cv_flat_to_clos_compile_rem cv_t cv_k =
    cv$Pair (cv$Num 2)
      (cv$Pair cv_t
         (cv$Pair
            (cv$Pair
               (cv$Pair (cv$Num 10)
                  (cv$Pair cv_t
                     (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 5))
                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t cv_k))
                           (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv_add cv_k (cv$Num 1)))) (cv$Num 0))))))
               (cv$Num 0))
            (cv$Pair (cv$Num 1)
               (cv$Pair cv_t
                  (cv$Pair
                     (cv$Pair (cv$Num 10)
                        (cv$Pair cv_t
                           (cv$Pair (cv$Pair (cv$Num 4) (cv$Num 13))
                              (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 10)
                                       (cv$Pair cv_t
                                          (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0))))
                                    (cv$Num 0))))))
                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair cv_t
                              (cv$Pair (cv_flat_to_clos_compile_sign_differs cv_t (cv_add cv_k (cv$Num 1)))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 10)
                                       (cv$Pair cv_t
                                          (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 2))
                                             (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv_add cv_k (cv$Num 1))))
                                                (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0))) (cv$Num 0))))))
                                    (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0))))))))))))) -/
def cv_flat_to_clos_compile_rem (cv_t : cv) (cv_k : cv) : cv :=
  cv.Pair (cv.Num 2)
    (cv.Pair cv_t
      (cv.Pair
        (cv.Pair
          (cv.Pair (cv.Num 10)
            (cv.Pair cv_t
              (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 5))
                (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t cv_k))
                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv_add cv_k (cv.Num 1)))) (cv.Num 0))))))
          (cv.Num 0))
        (cv.Pair (cv.Num 1)
          (cv.Pair cv_t
            (cv.Pair
              (cv.Pair (cv.Num 10)
                (cv.Pair cv_t
                  (cv.Pair (cv.Pair (cv.Num 4) (cv.Num 13))
                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                      (cv.Pair
                        (cv.Pair (cv.Num 10)
                          (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0))))
                        (cv.Num 0))))))
              (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                (cv.Pair (cv.Num 1)
                  (cv.Pair cv_t
                    (cv.Pair (cv_flat_to_clos_compile_sign_differs cv_t (cv_add cv_k (cv.Num 1)))
                      (cv.Pair
                        (cv.Pair (cv.Num 10)
                          (cv.Pair cv_t
                            (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 2))
                              (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv_add cv_k (cv.Num 1))))
                                (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0))) (cv.Num 0))))))
                        (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))))))))))))

/- HOL4: ∀cv_t cv_is_div cv_k cv_xs.
    cv_flat_to_clos_compile_trunc_div cv_t cv_is_div cv_k cv_xs =
    cv$Pair (cv$Num 2)
      (cv$Pair cv_t
         (cv$Pair cv_xs
            (cv$Pair (cv$Num 1)
               (cv$Pair cv_t
                  (cv$Pair
                     (cv$Pair (cv$Num 10)
                        (cv$Pair cv_t
                           (cv$Pair (cv$Pair (cv$Num 4) (cv$Num 13))
                              (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t cv_k))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 10)
                                       (cv$Pair cv_t
                                          (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0))))
                                    (cv$Num 0))))))
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair cv_t
                              (cv$Pair (cv$Num 10)
                                 (cv$Pair cv_t
                                    (cv$Pair
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair (cv$Num 0) (cv_backend_common_runtime_exn_tag (cv$Num 2))))
                                       (cv$Num 0))))))
                        (cv_if cv_is_div (cv_flat_to_clos_compile_quot cv_t cv_k)
                           (cv_flat_to_clos_compile_rem cv_t cv_k)))))))) -/
def cv_flat_to_clos_compile_trunc_div (cv_t : cv) (cv_is_div : cv) (cv_k : cv) (cv_xs : cv) : cv :=
  cv.Pair (cv.Num 2)
    (cv.Pair cv_t
      (cv.Pair cv_xs
        (cv.Pair (cv.Num 1)
          (cv.Pair cv_t
            (cv.Pair
              (cv.Pair (cv.Num 10)
                (cv.Pair cv_t
                  (cv.Pair (cv.Pair (cv.Num 4) (cv.Num 13))
                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t cv_k))
                      (cv.Pair
                        (cv.Pair (cv.Num 10)
                          (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0))))
                        (cv.Num 0))))))
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair cv_t
                    (cv.Pair (cv.Num 10)
                      (cv.Pair cv_t
                        (cv.Pair
                          (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv_backend_common_runtime_exn_tag (cv.Num 2))))
                          (cv.Num 0))))))
                (cv_if cv_is_div (cv_flat_to_clos_compile_quot cv_t cv_k) (cv_flat_to_clos_compile_rem cv_t cv_k))))))))

/- HOL4: ∀cv_t cv_l.
    cv_flat_to_clos_compile_lit cv_t cv_l =
    cv$Pair (cv$Num 10)
      (cv$Pair cv_t
         (cv$Pair
            (cv_if (cv_lt (cv$Num 2) (cv_fst cv_l))
               (cv_if (cv_lt (cv$Num 3) (cv_fst cv_l))
                  (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 12) (cv$Pair (cv$Num 3) (cv_snd cv_l))))
                  (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv_snd cv_l))))
               (cv_if (cv_lt (cv$Num 0) (cv_fst cv_l))
                  (cv_if (cv_lt (cv$Num 1) (cv_fst cv_l))
                     (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 12) (cv$Pair (cv$Num 2) (cv_snd cv_l))))
                     (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv_snd cv_l))))
                  (cv_if (cv_ispair cv_l) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv_snd cv_l))) (cv$Num 0))))
            (cv$Num 0))) -/
def cv_flat_to_clos_compile_lit (cv_t : cv) (cv_l : cv) : cv :=
  cv.Pair (cv.Num 10)
    (cv.Pair cv_t
      (cv.Pair
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_l))
          (cv_if (cv_lt (cv.Num 3) (cv_fst cv_l))
            (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 12) (cv.Pair (cv.Num 3) (cv_snd cv_l))))
            (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv_snd cv_l))))
          (cv_if (cv_lt (cv.Num 0) (cv_fst cv_l))
            (cv_if (cv_lt (cv.Num 1) (cv_fst cv_l))
              (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 12) (cv.Pair (cv.Num 2) (cv_snd cv_l))))
              (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv_snd cv_l))))
            (cv_if (cv_ispair cv_l) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv_snd cv_l))) (cv.Num 0))))
        (cv.Num 0)))

/- HOL4: ∀cv_x_xs.
    cv_arg1_lam cv_x_xs =
    cv_if (cv_ispair cv_x_xs)
      (cv_if (cv_ispair (cv_snd cv_x_xs))
         (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Pair cv_x_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))))))
         (cv_fst cv_x_xs))
      (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Pair cv_x_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))))) -/
def cv_arg1_lam (cv_x_xs : cv) : cv :=
  cv_if (cv_ispair cv_x_xs)
    (cv_if (cv_ispair (cv_snd cv_x_xs))
      (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair cv_x_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))
      (cv_fst cv_x_xs))
    (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair cv_x_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))

/- HOL4: ∀cv_y_v0 cv_y_t cv_x_xs.
    cv_arg1_lam_Op_MemOp_El_CONS_Op_N cv_y_v0 cv_y_t cv_x_xs =
    cv_if (cv_ispair cv_x_xs)
      (cv_if (cv_ispair (cv_snd cv_x_xs))
         (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Pair cv_x_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))))))
         (cv$Pair (cv$Num 10)
            (cv$Pair cv_y_t
               (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 2))
                  (cv$Pair
                     (cv$Pair (cv$Num 10)
                        (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) cv_y_v0)) (cv$Num 0))))
                     (cv$Pair (cv_fst cv_x_xs) (cv$Num 0)))))))
      (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Pair cv_x_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))))) -/
def cv_arg1_lam_Op_MemOp_El_CONS_Op_N (cv_y_v0 : cv) (cv_y_t : cv) (cv_x_xs : cv) : cv :=
  cv_if (cv_ispair cv_x_xs)
    (cv_if (cv_ispair (cv_snd cv_x_xs))
      (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair cv_x_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))
      (cv.Pair (cv.Num 10)
        (cv.Pair cv_y_t
          (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 2))
            (cv.Pair
              (cv.Pair (cv.Num 10)
                (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) cv_y_v0)) (cv.Num 0))))
              (cv.Pair (cv_fst cv_x_xs) (cv.Num 0)))))))
    (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair cv_x_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))

/- HOL4: ∀cv_y_t cv_x_xs.
    cv_arg2_lam_lam_App_NONE_CONS_NIL cv_y_t cv_x_xs =
    cv_if (cv_ispair cv_x_xs)
      (cv_if (cv_ispair (cv_snd cv_x_xs))
         (cv_if (cv_ispair (cv_snd (cv_snd cv_x_xs)))
            (cv$Pair (cv$Num 2)
               (cv$Pair (cv$Num 3) (cv$Pair cv_x_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))))))
            (cv$Pair (cv$Num 7)
               (cv$Pair cv_y_t
                  (cv$Pair (cv$Num 0) (cv$Pair (cv_fst (cv_snd cv_x_xs)) (cv$Pair (cv_fst cv_x_xs) (cv$Num 0)))))))
         (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Pair cv_x_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))))))
      (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Pair cv_x_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))))) -/
def cv_arg2_lam_lam_App_NONE_CONS_NIL (cv_y_t : cv) (cv_x_xs : cv) : cv :=
  cv_if (cv_ispair cv_x_xs)
    (cv_if (cv_ispair (cv_snd cv_x_xs))
      (cv_if (cv_ispair (cv_snd (cv_snd cv_x_xs)))
        (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair cv_x_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))
        (cv.Pair (cv.Num 7)
          (cv.Pair cv_y_t
            (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd cv_x_xs)) (cv.Pair (cv_fst cv_x_xs) (cv.Num 0)))))))
      (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair cv_x_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0)))))))
    (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair cv_x_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))

/- HOL4: ∀cv_y_t cv_x_xs.
    cv_arg2_lam_lam_Op_MemOp_Update_C cv_y_t cv_x_xs =
    cv_if (cv_ispair cv_x_xs)
      (cv_if (cv_ispair (cv_snd cv_x_xs))
         (cv_if (cv_ispair (cv_snd (cv_snd cv_x_xs)))
            (cv$Pair (cv$Num 2)
               (cv$Pair (cv$Num 3) (cv$Pair cv_x_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))))))
            (cv$Pair (cv$Num 10)
               (cv$Pair cv_y_t
                  (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 1))
                     (cv$Pair (cv_fst cv_x_xs)
                        (cv$Pair
                           (cv$Pair (cv$Num 10)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0))))
                           (cv$Pair (cv_fst (cv_snd cv_x_xs)) (cv$Num 0))))))))
         (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Pair cv_x_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))))))
      (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Pair cv_x_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))))) -/
def cv_arg2_lam_lam_Op_MemOp_Update_C (cv_y_t : cv) (cv_x_xs : cv) : cv :=
  cv_if (cv_ispair cv_x_xs)
    (cv_if (cv_ispair (cv_snd cv_x_xs))
      (cv_if (cv_ispair (cv_snd (cv_snd cv_x_xs)))
        (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair cv_x_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))
        (cv.Pair (cv.Num 10)
          (cv.Pair cv_y_t
            (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 1))
              (cv.Pair (cv_fst cv_x_xs)
                (cv.Pair
                  (cv.Pair (cv.Num 10)
                    (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0))))
                  (cv.Pair (cv_fst (cv_snd cv_x_xs)) (cv.Num 0))))))))
      (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair cv_x_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0)))))))
    (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair cv_x_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))

/- HOL4: ∀cv_t cv_smallop cv_xs.
    cv_flat_to_clos_compile_smallnum_div cv_t cv_smallop cv_xs =
    cv$Pair (cv$Num 2)
      (cv$Pair cv_t
         (cv$Pair cv_xs
            (cv$Pair (cv$Num 1)
               (cv$Pair cv_t
                  (cv$Pair
                     (cv$Pair (cv$Num 10)
                        (cv$Pair cv_t
                           (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 11) (cv$Num 9)))
                              (cv_if (cv_eq (cv_LENGTH cv_xs) (cv$Num 3))
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 10)
                                          (cv$Pair cv_t
                                             (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0))))
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1))) (cv$Num 0))))
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 10)
                                          (cv$Pair cv_t
                                             (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0))))
                                       (cv$Num 0)))))))
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair cv_t
                              (cv$Pair (cv$Num 10)
                                 (cv$Pair cv_t
                                    (cv$Pair
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair (cv$Num 0) (cv_backend_common_runtime_exn_tag (cv$Num 2))))
                                       (cv$Num 0))))))
                        (cv$Pair (cv$Num 10)
                           (cv$Pair cv_t
                              (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 11) cv_smallop))
                                 (cv_genlist_0_Var_LENGTH (cv_LENGTH cv_xs) cv_t (cv$Num 0))))))))))) -/
def cv_flat_to_clos_compile_smallnum_div (cv_t : cv) (cv_smallop : cv) (cv_xs : cv) : cv :=
  cv.Pair (cv.Num 2)
    (cv.Pair cv_t
      (cv.Pair cv_xs
        (cv.Pair (cv.Num 1)
          (cv.Pair cv_t
            (cv.Pair
              (cv.Pair (cv.Num 10)
                (cv.Pair cv_t
                  (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 11) (cv.Num 9)))
                    (cv_if (cv_eq (cv_LENGTH cv_xs) (cv.Num 3))
                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                        (cv.Pair
                          (cv.Pair (cv.Num 10)
                            (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0))))
                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1))) (cv.Num 0))))
                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                        (cv.Pair
                          (cv.Pair (cv.Num 10)
                            (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0))))
                          (cv.Num 0)))))))
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair cv_t
                    (cv.Pair (cv.Num 10)
                      (cv.Pair cv_t
                        (cv.Pair
                          (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv_backend_common_runtime_exn_tag (cv.Num 2))))
                          (cv.Num 0))))))
                (cv.Pair (cv.Num 10)
                  (cv.Pair cv_t
                    (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 11) cv_smallop))
                      (cv_genlist_0_Var_LENGTH (cv_LENGTH cv_xs) cv_t (cv.Num 0)))))))))))

/- HOL4: ∀cv_t cv_a cv_xs.
    cv_flat_to_clos_compile_smallnum_arith cv_t cv_a cv_xs =
    cv_if (cv_ispair cv_a)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_a))
         (cv_if (cv_lt (cv$Num 4) (cv_fst cv_a))
            (cv$Pair (cv$Num 2)
               (cv$Pair (cv$Num 3) (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))))))
            (cv_if (cv_lt (cv$Num 0) (cv_snd cv_a)) (cv_flat_to_clos_compile_smallnum_div cv_t (cv$Num 4) cv_xs)
               (cv_flat_to_clos_compile_trunc_div cv_t (cv$Num 0)
                  (cv_if (cv_eq (cv_LENGTH cv_xs) (cv$Num 3)) (cv$Num 1) (cv$Num 0)) cv_xs)))
         (cv_if (cv_lt (cv$Num 0) (cv_snd cv_a)) (cv_flat_to_clos_compile_smallnum_div cv_t (cv$Num 3) cv_xs)
            (cv_flat_to_clos_compile_trunc_div cv_t (cv$Num 1)
               (cv_if (cv_eq (cv_LENGTH cv_xs) (cv$Num 3)) (cv$Num 1) (cv$Num 0)) cv_xs)))
      (cv_if (cv_lt (cv$Num 6) cv_a)
         (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))))))
         (cv_if (cv_lt (cv$Num 1) cv_a)
            (cv_if (cv_lt (cv$Num 2) cv_a)
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv$Num 3) (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))))))
               (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 11) (cv$Num 2))) cv_xs))))
            (cv_if (cv_lt (cv$Num 0) cv_a)
               (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 11) (cv$Num 1))) cv_xs)))
               (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 11) (cv$Num 0))) cv_xs)))))) -/
def cv_flat_to_clos_compile_smallnum_arith (cv_t : cv) (cv_a : cv) (cv_xs : cv) : cv :=
  cv_if (cv_ispair cv_a)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_a))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_a))
        (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))
        (cv_if (cv_lt (cv.Num 0) (cv_snd cv_a)) (cv_flat_to_clos_compile_smallnum_div cv_t (cv.Num 4) cv_xs)
          (cv_flat_to_clos_compile_trunc_div cv_t (cv.Num 0)
            (cv_if (cv_eq (cv_LENGTH cv_xs) (cv.Num 3)) (cv.Num 1) (cv.Num 0)) cv_xs)))
      (cv_if (cv_lt (cv.Num 0) (cv_snd cv_a)) (cv_flat_to_clos_compile_smallnum_div cv_t (cv.Num 3) cv_xs)
        (cv_flat_to_clos_compile_trunc_div cv_t (cv.Num 1)
          (cv_if (cv_eq (cv_LENGTH cv_xs) (cv.Num 3)) (cv.Num 1) (cv.Num 0)) cv_xs)))
    (cv_if (cv_lt (cv.Num 6) cv_a)
      (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))
      (cv_if (cv_lt (cv.Num 1) cv_a)
        (cv_if (cv_lt (cv.Num 2) cv_a)
          (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))
          (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 11) (cv.Num 2))) cv_xs))))
        (cv_if (cv_lt (cv.Num 0) cv_a)
          (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 11) (cv.Num 1))) cv_xs)))
          (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 11) (cv.Num 0))) cv_xs))))))

/- HOL4: ∀cv_x_xs cv_y_v0 cv_y_t cv_x_t.
    cv_compile_unsafe_index_lam_compi cv_x_xs cv_y_v0 cv_y_t cv_x_t =
    cv_if (cv_if (cv_eq (cv_LENGTH cv_x_xs) (cv$Num 2)) (cv$Num 1) (cv_eq (cv_LENGTH cv_x_xs) (cv$Num 3)))
      (cv_flat_to_clos_compile_smallnum_arith cv_y_t cv_y_v0 cv_x_xs)
      (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Pair cv_x_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))))) -/
def cv_compile_unsafe_index_lam_compi (cv_x_xs : cv) (cv_y_v0 : cv) (cv_y_t : cv) (cv_x_t : cv) : cv :=
  cv_if (cv_if (cv_eq (cv_LENGTH cv_x_xs) (cv.Num 2)) (cv.Num 1) (cv_eq (cv_LENGTH cv_x_xs) (cv.Num 3)))
    (cv_flat_to_clos_compile_smallnum_arith cv_y_t cv_y_v0 cv_x_xs)
    (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair cv_x_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))

/- HOL4: ∀cv_t cv_test cv_xs.
    cv_flat_to_clos_compile_smallnum_test cv_t cv_test cv_xs =
    cv_if (cv_ispair cv_test)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_test))
         (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 11) (cv$Num 9))) cv_xs)))
         (cv_if (cv_lt (cv$Num 1) (cv_snd cv_test))
            (cv_if (cv_lt (cv$Num 2) (cv_snd cv_test))
               (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 11) (cv$Num 8))) cv_xs)))
               (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 11) (cv$Num 6))) cv_xs))))
            (cv_if (cv_lt (cv$Num 0) (cv_snd cv_test))
               (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 11) (cv$Num 7))) cv_xs)))
               (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 11) (cv$Num 5))) cv_xs))))))
      (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 11) (cv$Num 9))) cv_xs))) -/
def cv_flat_to_clos_compile_smallnum_test (cv_t : cv) (cv_test : cv) (cv_xs : cv) : cv :=
  cv_if (cv_ispair cv_test)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_test))
      (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 11) (cv.Num 9))) cv_xs)))
      (cv_if (cv_lt (cv.Num 1) (cv_snd cv_test))
        (cv_if (cv_lt (cv.Num 2) (cv_snd cv_test))
          (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 11) (cv.Num 8))) cv_xs)))
          (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 11) (cv.Num 6))) cv_xs))))
        (cv_if (cv_lt (cv.Num 0) (cv_snd cv_test))
          (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 11) (cv.Num 7))) cv_xs)))
          (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 11) (cv.Num 5))) cv_xs))))))
    (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 11) (cv.Num 9))) cv_xs)))

/- HOL4: ∀cv_x_xs cv_y_v0 cv_y_t cv_x_t.
    cv_compile_unsafe_index_lam_compi_2 cv_x_xs cv_y_v0 cv_y_t cv_x_t =
    cv_if (cv_if (cv_eq (cv_LENGTH cv_x_xs) (cv$Num 2)) (cv$Num 1) (cv_eq (cv_LENGTH cv_x_xs) (cv$Num 3)))
      (cv_flat_to_clos_compile_smallnum_test cv_y_t cv_y_v0 cv_x_xs)
      (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Pair cv_x_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))))) -/
def cv_compile_unsafe_index_lam_compi_2 (cv_x_xs : cv) (cv_y_v0 : cv) (cv_y_t : cv) (cv_x_t : cv) : cv :=
  cv_if (cv_if (cv_eq (cv_LENGTH cv_x_xs) (cv.Num 2)) (cv.Num 1) (cv_eq (cv_LENGTH cv_x_xs) (cv.Num 3)))
    (cv_flat_to_clos_compile_smallnum_test cv_y_t cv_y_v0 cv_x_xs)
    (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair cv_x_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))

/- HOL4: ∀cv_t cv_ws cv_sh cv_xs.
    cv_flat_to_clos_compile_shift cv_t cv_ws cv_sh cv_xs =
    (let
       cv0 = cv$Pair cv_ws cv_xs
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_snd cv0))
            (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_fst (cv_snd cv0))))
               (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_fst (cv_snd cv0))))
                  (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_fst (cv_snd cv0))))
                     (cv_if (cv_lt (cv$Num 9) (cv_fst (cv_fst (cv_snd cv0))))
                        (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                           (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0))))
                              (cv$Pair (cv$Num 10)
                                 (cv$Pair cv_t
                                    (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) (cv$Pair cv_ws cv_sh))) cv_xs)))
                              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))
                                 (cv$Pair (cv$Num 10)
                                    (cv$Pair cv_t
                                       (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) (cv$Pair cv_ws cv_sh))) cv_xs)))
                                 (cv_if (cv_lt (cv$Num 0) (cv_fst cv0))
                                    (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))
                                       (cv_if
                                          (cv_lt (cv$Num 3) (cv_fst (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))
                                          (cv_if
                                             (cv_lt (cv$Num 5) (cv_fst (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))
                                             (cv$Pair (cv$Num 10)
                                                (cv$Pair cv_t
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) (cv$Pair cv_ws cv_sh)))
                                                      cv_xs)))
                                             (cv_if
                                                (cv_lt (cv$Num 4)
                                                   (cv_fst (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))
                                                (cv$Pair (cv$Num 10)
                                                   (cv$Pair cv_t
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) (cv$Pair cv_ws cv_sh)))
                                                         cv_xs)))
                                                (cv_if
                                                   (cv_ispair (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))
                                                   (cv_if
                                                      (cv_lt (cv$Num 4)
                                                         (cv_fst
                                                            (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))))
                                                      (cv_if
                                                         (cv_lt (cv$Num 10)
                                                            (cv_fst
                                                               (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))))
                                                         (cv_if
                                                            (cv_lt (cv$Num 12)
                                                               (cv_fst
                                                                  (cv_snd
                                                                     (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))))
                                                            (cv$Pair (cv$Num 10)
                                                               (cv$Pair cv_t
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 3)
                                                                        (cv$Pair (cv$Num 2) (cv$Pair cv_ws cv_sh)))
                                                                     cv_xs)))
                                                            (cv_if
                                                               (cv_lt (cv$Num 1)
                                                                  (cv_fst
                                                                     (cv_snd
                                                                        (cv_snd
                                                                           (cv_fst
                                                                              (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))))
                                                               (cv_if
                                                                  (cv_lt (cv$Num 2)
                                                                     (cv_fst
                                                                        (cv_snd
                                                                           (cv_snd
                                                                              (cv_fst
                                                                                 (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))))
                                                                  (cv$Pair (cv$Num 10)
                                                                     (cv$Pair cv_t
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 3)
                                                                              (cv$Pair (cv$Num 1)
                                                                                 (cv$Pair (cv$Num 1)
                                                                                    (cv$Pair cv_sh
                                                                                       (cv_snd
                                                                                          (cv_snd
                                                                                             (cv_snd
                                                                                                (cv_fst
                                                                                                   (cv_snd
                                                                                                      (cv_snd
                                                                                                         (cv_fst
                                                                                                            (cv_snd cv0))))))))))))
                                                                           (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                                                              (cv$Num 0)))))
                                                                  (cv$Pair (cv$Num 10)
                                                                     (cv$Pair cv_t
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 3)
                                                                              (cv$Pair (cv$Num 2) (cv$Pair cv_ws cv_sh)))
                                                                           cv_xs))))
                                                               (cv_if
                                                                  (cv_lt (cv$Num 0)
                                                                     (cv_fst
                                                                        (cv_snd
                                                                           (cv_snd
                                                                              (cv_fst
                                                                                 (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))))
                                                                  (cv$Pair (cv$Num 10)
                                                                     (cv$Pair cv_t
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 3)
                                                                              (cv$Pair (cv$Num 2) (cv$Pair cv_ws cv_sh)))
                                                                           cv_xs)))
                                                                  (cv_if
                                                                     (cv_ispair
                                                                        (cv_snd
                                                                           (cv_snd
                                                                              (cv_fst
                                                                                 (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))))
                                                                     (cv$Pair (cv$Num 10)
                                                                        (cv$Pair cv_t
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 3)
                                                                                 (cv$Pair (cv$Num 2)
                                                                                    (cv$Pair cv_ws cv_sh))) cv_xs)))
                                                                     (cv$Num 0)))))
                                                         (cv$Pair (cv$Num 10)
                                                            (cv$Pair cv_t
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 3)
                                                                     (cv$Pair (cv$Num 2) (cv$Pair cv_ws cv_sh))) cv_xs))))
                                                      (cv$Pair (cv$Num 10)
                                                         (cv$Pair cv_t
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 3)
                                                                  (cv$Pair (cv$Num 2) (cv$Pair cv_ws cv_sh))) cv_xs))))
                                                   (cv$Pair (cv$Num 10)
                                                      (cv$Pair cv_t
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair (cv$Num 2) (cv$Pair cv_ws cv_sh))) cv_xs))))))
                                          (cv$Pair (cv$Num 10)
                                             (cv$Pair cv_t
                                                (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) (cv$Pair cv_ws cv_sh)))
                                                   cv_xs))))
                                       (cv$Pair (cv$Num 10)
                                          (cv$Pair cv_t
                                             (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) (cv$Pair cv_ws cv_sh)))
                                                cv_xs))))
                                    (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))
                                       (cv_if
                                          (cv_lt (cv$Num 3) (cv_fst (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))
                                          (cv$Pair (cv$Num 10)
                                             (cv$Pair cv_t
                                                (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) (cv$Pair cv_ws cv_sh)))
                                                   cv_xs)))
                                          (cv_if
                                             (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))
                                             (cv_if
                                                (cv_lt (cv$Num 2)
                                                   (cv_fst (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))
                                                (cv$Pair (cv$Num 10)
                                                   (cv$Pair cv_t
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) (cv$Pair cv_ws cv_sh)))
                                                         cv_xs)))
                                                (cv_if
                                                   (cv_ispair (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))
                                                   (cv_if
                                                      (cv_lt (cv$Num 0)
                                                         (cv_fst
                                                            (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))))
                                                      (cv$Pair (cv$Num 10)
                                                         (cv$Pair cv_t
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 3)
                                                                  (cv$Pair (cv$Num 2) (cv$Pair cv_ws cv_sh))) cv_xs)))
                                                      (cv_if
                                                         (cv_if
                                                            (cv_if
                                                               (cv_int_lt
                                                                  (cv_snd
                                                                     (cv_snd
                                                                        (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))
                                                                  (cv$Num 0)) (cv$Num 0) (cv$Num 1))
                                                            (cv_int_lt
                                                               (cv_snd
                                                                  (cv_snd
                                                                     (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))
                                                               (cv$Num 256)) (cv$Num 0))
                                                         (cv$Pair (cv$Num 10)
                                                            (cv$Pair cv_t
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 3)
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv$Pair cv_sh
                                                                              (cv_abs
                                                                                 (cv_snd
                                                                                    (cv_snd
                                                                                       (cv_fst
                                                                                          (cv_snd
                                                                                             (cv_snd
                                                                                                (cv_fst (cv_snd cv0))))))))))))
                                                                  (cv$Pair (cv_fst (cv_snd (cv_snd cv0))) (cv$Num 0)))))
                                                         (cv$Pair (cv$Num 10)
                                                            (cv$Pair cv_t
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 3)
                                                                     (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) cv_sh)))
                                                                  cv_xs)))))
                                                   (cv$Pair (cv$Num 10)
                                                      (cv$Pair cv_t
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair (cv$Num 2) (cv$Pair cv_ws cv_sh))) cv_xs)))))
                                             (cv$Pair (cv$Num 10)
                                                (cv$Pair cv_t
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) (cv$Pair cv_ws cv_sh)))
                                                      cv_xs)))))
                                       (cv$Pair (cv$Num 10)
                                          (cv$Pair cv_t
                                             (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) (cv$Pair cv_ws cv_sh)))
                                                cv_xs)))))))
                           (cv$Pair (cv$Num 10)
                              (cv$Pair cv_t
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) (cv$Pair cv_ws cv_sh))) cv_xs))))
                        (cv$Pair (cv$Num 10)
                           (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) (cv$Pair cv_ws cv_sh))) cv_xs))))
                     (cv$Pair (cv$Num 10)
                        (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) (cv$Pair cv_ws cv_sh))) cv_xs))))
                  (cv$Pair (cv$Num 10)
                     (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) (cv$Pair cv_ws cv_sh))) cv_xs))))
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_snd cv0))))
                  (cv$Pair (cv$Num 10)
                     (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) (cv$Pair cv_ws cv_sh))) cv_xs)))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd cv0))))
                     (cv$Pair (cv$Num 10)
                        (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) (cv$Pair cv_ws cv_sh))) cv_xs)))
                     (cv_if (cv_ispair (cv_fst (cv_snd cv0)))
                        (cv$Pair (cv$Num 10)
                           (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) (cv$Pair cv_ws cv_sh))) cv_xs)))
                        (cv$Num 0)))))
            (cv$Pair (cv$Num 10)
               (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) (cv$Pair cv_ws cv_sh))) cv_xs))))
         (cv$Num 0)) -/
def cv_flat_to_clos_compile_shift (cv_t : cv) (cv_ws : cv) (cv_sh : cv) (cv_xs : cv) : cv :=
  let cv0 := cv.Pair cv_ws cv_xs;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_snd cv0))
      (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_fst (cv_snd cv0))))
        (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_fst (cv_snd cv0))))
          (cv_if (cv_lt (cv.Num 8) (cv_fst (cv_fst (cv_snd cv0))))
            (cv_if (cv_lt (cv.Num 9) (cv_fst (cv_fst (cv_snd cv0))))
              (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0))))
                  (cv.Pair (cv.Num 10)
                    (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair cv_ws cv_sh))) cv_xs)))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))
                    (cv.Pair (cv.Num 10)
                      (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair cv_ws cv_sh))) cv_xs)))
                    (cv_if (cv_lt (cv.Num 0) (cv_fst cv0))
                      (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))
                        (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))
                          (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))
                            (cv.Pair (cv.Num 10)
                              (cv.Pair cv_t
                                (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair cv_ws cv_sh))) cv_xs)))
                            (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))
                              (cv.Pair (cv.Num 10)
                                (cv.Pair cv_t
                                  (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair cv_ws cv_sh))) cv_xs)))
                              (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))
                                (cv_if
                                  (cv_lt (cv.Num 4) (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))))
                                  (cv_if
                                    (cv_lt (cv.Num 10)
                                      (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))))
                                    (cv_if
                                      (cv_lt (cv.Num 12)
                                        (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))))
                                      (cv.Pair (cv.Num 10)
                                        (cv.Pair cv_t
                                          (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair cv_ws cv_sh)))
                                            cv_xs)))
                                      (cv_if
                                        (cv_lt (cv.Num 1)
                                          (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))))
                                        (cv_if
                                          (cv_lt (cv.Num 2)
                                            (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))))
                                          (cv.Pair (cv.Num 10)
                                            (cv.Pair cv_t
                                              (cv.Pair
                                                (cv.Pair (cv.Num 3)
                                                  (cv.Pair (cv.Num 1)
                                                    (cv.Pair (cv.Num 1)
                                                      (cv.Pair cv_sh
                                                        (cv_snd
                                                          (cv_snd
                                                            (cv_snd
                                                              (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))))))))
                                                (cv.Pair (cv_fst (cv_snd (cv_snd cv0))) (cv.Num 0)))))
                                          (cv.Pair (cv.Num 10)
                                            (cv.Pair cv_t
                                              (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair cv_ws cv_sh)))
                                                cv_xs))))
                                        (cv_if
                                          (cv_lt (cv.Num 0)
                                            (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))))
                                          (cv.Pair (cv.Num 10)
                                            (cv.Pair cv_t
                                              (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair cv_ws cv_sh)))
                                                cv_xs)))
                                          (cv_if
                                            (cv_ispair
                                              (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))))
                                            (cv.Pair (cv.Num 10)
                                              (cv.Pair cv_t
                                                (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair cv_ws cv_sh)))
                                                  cv_xs)))
                                            (cv.Num 0)))))
                                    (cv.Pair (cv.Num 10)
                                      (cv.Pair cv_t
                                        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair cv_ws cv_sh)))
                                          cv_xs))))
                                  (cv.Pair (cv.Num 10)
                                    (cv.Pair cv_t
                                      (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair cv_ws cv_sh))) cv_xs))))
                                (cv.Pair (cv.Num 10)
                                  (cv.Pair cv_t
                                    (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair cv_ws cv_sh))) cv_xs))))))
                          (cv.Pair (cv.Num 10)
                            (cv.Pair cv_t
                              (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair cv_ws cv_sh))) cv_xs))))
                        (cv.Pair (cv.Num 10)
                          (cv.Pair cv_t
                            (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair cv_ws cv_sh))) cv_xs))))
                      (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))
                        (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))
                          (cv.Pair (cv.Num 10)
                            (cv.Pair cv_t
                              (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair cv_ws cv_sh))) cv_xs)))
                          (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))
                            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))
                              (cv.Pair (cv.Num 10)
                                (cv.Pair cv_t
                                  (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair cv_ws cv_sh))) cv_xs)))
                              (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))))
                                  (cv.Pair (cv.Num 10)
                                    (cv.Pair cv_t
                                      (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair cv_ws cv_sh))) cv_xs)))
                                  (cv_if
                                    (cv_if
                                      (cv_if
                                        (cv_int_lt (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))
                                          (cv.Num 0))
                                        (cv.Num 0) (cv.Num 1))
                                      (cv_int_lt (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))
                                        (cv.Num 256))
                                      (cv.Num 0))
                                    (cv.Pair (cv.Num 10)
                                      (cv.Pair cv_t
                                        (cv.Pair
                                          (cv.Pair (cv.Num 3)
                                            (cv.Pair (cv.Num 1)
                                              (cv.Pair (cv.Num 0)
                                                (cv.Pair cv_sh
                                                  (cv_abs
                                                    (cv_snd
                                                      (cv_snd (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))))))))
                                          (cv.Pair (cv_fst (cv_snd (cv_snd cv0))) (cv.Num 0)))))
                                    (cv.Pair (cv.Num 10)
                                      (cv.Pair cv_t
                                        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) cv_sh)))
                                          cv_xs)))))
                                (cv.Pair (cv.Num 10)
                                  (cv.Pair cv_t
                                    (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair cv_ws cv_sh))) cv_xs)))))
                            (cv.Pair (cv.Num 10)
                              (cv.Pair cv_t
                                (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair cv_ws cv_sh))) cv_xs)))))
                        (cv.Pair (cv.Num 10)
                          (cv.Pair cv_t
                            (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair cv_ws cv_sh))) cv_xs)))))))
                (cv.Pair (cv.Num 10)
                  (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair cv_ws cv_sh))) cv_xs))))
              (cv.Pair (cv.Num 10)
                (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair cv_ws cv_sh))) cv_xs))))
            (cv.Pair (cv.Num 10)
              (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair cv_ws cv_sh))) cv_xs))))
          (cv.Pair (cv.Num 10)
            (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair cv_ws cv_sh))) cv_xs))))
        (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_snd cv0))))
          (cv.Pair (cv.Num 10)
            (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair cv_ws cv_sh))) cv_xs)))
          (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd cv0))))
            (cv.Pair (cv.Num 10)
              (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair cv_ws cv_sh))) cv_xs)))
            (cv_if (cv_ispair (cv_fst (cv_snd cv0)))
              (cv.Pair (cv.Num 10)
                (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair cv_ws cv_sh))) cv_xs)))
              (cv.Num 0)))))
      (cv.Pair (cv.Num 10)
        (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair cv_ws cv_sh))) cv_xs))))
    (cv.Num 0)

/- HOL4: ∀cv_t cv_a cv_ty cv_xs.
    cv_flat_to_clos_compile_arith cv_t cv_a cv_ty cv_xs =
    cv_if (cv_ispair cv_ty)
      (cv_if (cv_ispair cv_a)
         (cv_if (cv_lt (cv$Num 3) (cv_fst cv_a))
            (cv_if (cv_lt (cv$Num 4) (cv_fst cv_a))
               (cv_flat_to_clos_compile_shift cv_t (cv_snd cv_ty) (cv_snd cv_a) cv_xs)
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv$Num 3) (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))))))
            (cv$Pair (cv$Num 2)
               (cv$Pair (cv$Num 3) (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))))))
         (cv_if (cv_lt (cv$Num 6) cv_a)
            (cv_if (cv_lt (cv$Num 9) cv_a)
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv$Num 3) (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))))))
               (cv_if (cv_lt (cv$Num 7) cv_a)
                  (cv_if (cv_lt (cv$Num 8) cv_a)
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 3) (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))))))
                     (cv$Pair (cv$Num 10)
                        (cv$Pair cv_t
                           (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair (cv_snd cv_ty) (cv$Num 1)))) cv_xs))))
                  (cv$Pair (cv$Num 10)
                     (cv$Pair cv_t
                        (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair (cv_snd cv_ty) (cv$Num 2)))) cv_xs)))))
            (cv_if (cv_lt (cv$Num 1) cv_a)
               (cv_if (cv_lt (cv$Num 2) cv_a)
                  (cv_if (cv_lt (cv$Num 5) cv_a)
                     (cv$Pair (cv$Num 10)
                        (cv$Pair cv_t
                           (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair (cv_snd cv_ty) (cv$Num 0)))) cv_xs)))
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 3) (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))))))
                  (cv$Pair (cv$Num 2)
                     (cv$Pair (cv$Num 3) (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))))))
               (cv_if (cv_lt (cv$Num 0) cv_a)
                  (cv$Pair (cv$Num 10)
                     (cv$Pair cv_t
                        (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair (cv_snd cv_ty) (cv$Num 4)))) cv_xs)))
                  (cv$Pair (cv$Num 10)
                     (cv$Pair cv_t
                        (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair (cv_snd cv_ty) (cv$Num 3)))) cv_xs)))))))
      (cv_if (cv_lt (cv$Num 1) cv_ty)
         (cv_if (cv_lt (cv$Num 2) cv_ty)
            (cv_if (cv_lt (cv$Num 3) cv_ty)
               (cv_if (cv_ispair cv_a)
                  (cv_if (cv_lt (cv$Num 3) (cv_fst cv_a))
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 3) (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))))))
                     (cv$Pair (cv$Num 10)
                        (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 9) (cv$Num 3))) cv_xs))))
                  (cv_if (cv_lt (cv$Num 6) cv_a)
                     (cv_if (cv_lt (cv$Num 9) cv_a)
                        (cv_if (cv_lt (cv$Num 10) cv_a)
                           (cv_if (cv_lt (cv$Num 11) cv_a)
                              (cv$Pair (cv$Num 10)
                                 (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 10) (cv$Num 0))) cv_xs)))
                              (cv$Pair (cv$Num 10)
                                 (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 8) (cv$Num 2))) cv_xs))))
                           (cv$Pair (cv$Num 10)
                              (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 8) (cv$Num 0))) cv_xs))))
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv$Num 3) (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))))))
                     (cv_if (cv_lt (cv$Num 1) cv_a)
                        (cv_if (cv_lt (cv$Num 2) cv_a)
                           (cv_if (cv_lt (cv$Num 5) cv_a)
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))))))
                              (cv$Pair (cv$Num 10)
                                 (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 8) (cv$Num 1))) cv_xs))))
                           (cv$Pair (cv$Num 10)
                              (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 9) (cv$Num 2))) cv_xs))))
                        (cv_if (cv_lt (cv$Num 0) cv_a)
                           (cv$Pair (cv$Num 10)
                              (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 9) (cv$Num 1))) cv_xs)))
                           (cv$Pair (cv$Num 10)
                              (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 9) (cv$Num 0))) cv_xs)))))))
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv$Num 3) (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))))))
            (cv$Pair (cv$Num 2)
               (cv$Pair (cv$Num 3) (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))))))
         (cv_if (cv_lt (cv$Num 0) cv_ty)
            (cv_if (cv_ispair cv_a)
               (cv_if (cv_lt (cv$Num 3) (cv_fst cv_a))
                  (cv_if (cv_lt (cv$Num 4) (cv_fst cv_a))
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 3) (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))))))
                     (cv_if (cv_lt (cv$Num 0) (cv_snd cv_a))
                        (cv$Pair (cv$Num 2)
                           (cv$Pair cv_t
                              (cv$Pair cv_xs
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair cv_t
                                       (cv$Pair
                                          (cv$Pair (cv$Num 10)
                                             (cv$Pair cv_t
                                                (cv$Pair (cv$Pair (cv$Num 4) (cv$Num 13))
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 10)
                                                            (cv$Pair cv_t
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                  (cv$Num 0)))) (cv$Num 0))))))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair cv_t
                                                   (cv$Pair (cv$Num 10)
                                                      (cv$Pair cv_t
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 4)
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv_backend_common_runtime_exn_tag (cv$Num 2))))
                                                            (cv$Num 0))))))
                                             (cv$Pair (cv$Num 10)
                                                (cv$Pair cv_t
                                                   (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 5))
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                                                            (cv$Num 0)))))))))))))
                        (cv_flat_to_clos_compile_trunc_div cv_t (cv$Num 0) (cv$Num 0) cv_xs)))
                  (cv_if (cv_lt (cv$Num 0) (cv_snd cv_a))
                     (cv$Pair (cv$Num 2)
                        (cv$Pair cv_t
                           (cv$Pair cv_xs
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair cv_t
                                    (cv$Pair
                                       (cv$Pair (cv$Num 10)
                                          (cv$Pair cv_t
                                             (cv$Pair (cv$Pair (cv$Num 4) (cv$Num 13))
                                                (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 10)
                                                         (cv$Pair cv_t
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                               (cv$Num 0)))) (cv$Num 0))))))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair cv_t
                                                (cv$Pair (cv$Num 10)
                                                   (cv$Pair cv_t
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 4)
                                                            (cv$Pair (cv$Num 0)
                                                               (cv_backend_common_runtime_exn_tag (cv$Num 2))))
                                                         (cv$Num 0))))))
                                          (cv$Pair (cv$Num 10)
                                             (cv$Pair cv_t
                                                (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 4))
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1))) (cv$Num 0)))))))))))))
                     (cv_flat_to_clos_compile_trunc_div cv_t (cv$Num 1) (cv$Num 0) cv_xs)))
               (cv_if (cv_lt (cv$Num 6) cv_a)
                  (cv$Pair (cv$Num 2)
                     (cv$Pair (cv$Num 3) (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))))))
                  (cv_if (cv_lt (cv$Num 1) cv_a)
                     (cv_if (cv_lt (cv$Num 2) cv_a)
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv$Num 3) (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))))))
                        (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 3)) cv_xs))))
                     (cv_if (cv_lt (cv$Num 0) cv_a)
                        (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 2)) cv_xs)))
                        (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 1)) cv_xs)))))))
            (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 4) (cv$Num 7)) cv_xs))))) -/
def cv_flat_to_clos_compile_arith (cv_t : cv) (cv_a : cv) (cv_ty : cv) (cv_xs : cv) : cv :=
  cv_if (cv_ispair cv_ty)
    (cv_if (cv_ispair cv_a)
      (cv_if (cv_lt (cv.Num 3) (cv_fst cv_a))
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_a)) (cv_flat_to_clos_compile_shift cv_t (cv_snd cv_ty) (cv_snd cv_a) cv_xs)
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0)))))))
        (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0)))))))
      (cv_if (cv_lt (cv.Num 6) cv_a)
        (cv_if (cv_lt (cv.Num 9) cv_a)
          (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))
          (cv_if (cv_lt (cv.Num 7) cv_a)
            (cv_if (cv_lt (cv.Num 8) cv_a)
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))
              (cv.Pair (cv.Num 10)
                (cv.Pair cv_t
                  (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair (cv_snd cv_ty) (cv.Num 1)))) cv_xs))))
            (cv.Pair (cv.Num 10)
              (cv.Pair cv_t
                (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair (cv_snd cv_ty) (cv.Num 2)))) cv_xs)))))
        (cv_if (cv_lt (cv.Num 1) cv_a)
          (cv_if (cv_lt (cv.Num 2) cv_a)
            (cv_if (cv_lt (cv.Num 5) cv_a)
              (cv.Pair (cv.Num 10)
                (cv.Pair cv_t
                  (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair (cv_snd cv_ty) (cv.Num 0)))) cv_xs)))
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0)))))))
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0)))))))
          (cv_if (cv_lt (cv.Num 0) cv_a)
            (cv.Pair (cv.Num 10)
              (cv.Pair cv_t
                (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair (cv_snd cv_ty) (cv.Num 4)))) cv_xs)))
            (cv.Pair (cv.Num 10)
              (cv.Pair cv_t
                (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair (cv_snd cv_ty) (cv.Num 3)))) cv_xs)))))))
    (cv_if (cv_lt (cv.Num 1) cv_ty)
      (cv_if (cv_lt (cv.Num 2) cv_ty)
        (cv_if (cv_lt (cv.Num 3) cv_ty)
          (cv_if (cv_ispair cv_a)
            (cv_if (cv_lt (cv.Num 3) (cv_fst cv_a))
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))
              (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 9) (cv.Num 3))) cv_xs))))
            (cv_if (cv_lt (cv.Num 6) cv_a)
              (cv_if (cv_lt (cv.Num 9) cv_a)
                (cv_if (cv_lt (cv.Num 10) cv_a)
                  (cv_if (cv_lt (cv.Num 11) cv_a)
                    (cv.Pair (cv.Num 10)
                      (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 10) (cv.Num 0))) cv_xs)))
                    (cv.Pair (cv.Num 10)
                      (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 8) (cv.Num 2))) cv_xs))))
                  (cv.Pair (cv.Num 10)
                    (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 8) (cv.Num 0))) cv_xs))))
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0)))))))
              (cv_if (cv_lt (cv.Num 1) cv_a)
                (cv_if (cv_lt (cv.Num 2) cv_a)
                  (cv_if (cv_lt (cv.Num 5) cv_a)
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))
                    (cv.Pair (cv.Num 10)
                      (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 8) (cv.Num 1))) cv_xs))))
                  (cv.Pair (cv.Num 10)
                    (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 9) (cv.Num 2))) cv_xs))))
                (cv_if (cv_lt (cv.Num 0) cv_a)
                  (cv.Pair (cv.Num 10)
                    (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 9) (cv.Num 1))) cv_xs)))
                  (cv.Pair (cv.Num 10)
                    (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 9) (cv.Num 0))) cv_xs)))))))
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0)))))))
        (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0)))))))
      (cv_if (cv_lt (cv.Num 0) cv_ty)
        (cv_if (cv_ispair cv_a)
          (cv_if (cv_lt (cv.Num 3) (cv_fst cv_a))
            (cv_if (cv_lt (cv.Num 4) (cv_fst cv_a))
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))
              (cv_if (cv_lt (cv.Num 0) (cv_snd cv_a))
                (cv.Pair (cv.Num 2)
                  (cv.Pair cv_t
                    (cv.Pair cv_xs
                      (cv.Pair (cv.Num 1)
                        (cv.Pair cv_t
                          (cv.Pair
                            (cv.Pair (cv.Num 10)
                              (cv.Pair cv_t
                                (cv.Pair (cv.Pair (cv.Num 4) (cv.Num 13))
                                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                                    (cv.Pair
                                      (cv.Pair (cv.Num 10)
                                        (cv.Pair cv_t
                                          (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0))))
                                      (cv.Num 0))))))
                            (cv.Pair
                              (cv.Pair (cv.Num 3)
                                (cv.Pair cv_t
                                  (cv.Pair (cv.Num 10)
                                    (cv.Pair cv_t
                                      (cv.Pair
                                        (cv.Pair (cv.Num 4)
                                          (cv.Pair (cv.Num 0) (cv_backend_common_runtime_exn_tag (cv.Num 2))))
                                        (cv.Num 0))))))
                              (cv.Pair (cv.Num 10)
                                (cv.Pair cv_t
                                  (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 5))
                                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1))) (cv.Num 0)))))))))))))
                (cv_flat_to_clos_compile_trunc_div cv_t (cv.Num 0) (cv.Num 0) cv_xs)))
            (cv_if (cv_lt (cv.Num 0) (cv_snd cv_a))
              (cv.Pair (cv.Num 2)
                (cv.Pair cv_t
                  (cv.Pair cv_xs
                    (cv.Pair (cv.Num 1)
                      (cv.Pair cv_t
                        (cv.Pair
                          (cv.Pair (cv.Num 10)
                            (cv.Pair cv_t
                              (cv.Pair (cv.Pair (cv.Num 4) (cv.Num 13))
                                (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 10)
                                      (cv.Pair cv_t
                                        (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0))))
                                    (cv.Num 0))))))
                          (cv.Pair
                            (cv.Pair (cv.Num 3)
                              (cv.Pair cv_t
                                (cv.Pair (cv.Num 10)
                                  (cv.Pair cv_t
                                    (cv.Pair
                                      (cv.Pair (cv.Num 4)
                                        (cv.Pair (cv.Num 0) (cv_backend_common_runtime_exn_tag (cv.Num 2))))
                                      (cv.Num 0))))))
                            (cv.Pair (cv.Num 10)
                              (cv.Pair cv_t
                                (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 4))
                                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1))) (cv.Num 0)))))))))))))
              (cv_flat_to_clos_compile_trunc_div cv_t (cv.Num 1) (cv.Num 0) cv_xs)))
          (cv_if (cv_lt (cv.Num 6) cv_a)
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))
            (cv_if (cv_lt (cv.Num 1) cv_a)
              (cv_if (cv_lt (cv.Num 2) cv_a)
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))
                (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 3)) cv_xs))))
              (cv_if (cv_lt (cv.Num 0) cv_a)
                (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 2)) cv_xs)))
                (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 1)) cv_xs)))))))
        (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 4) (cv.Num 7)) cv_xs)))))

/- HOL4: ∀cv_t cv_neq cv_xs.
    cv_flat_to_clos_compile_scan cv_t cv_neq cv_xs =
    cv$Pair (cv$Num 2)
      (cv$Pair cv_t
         (cv$Pair cv_xs
            (cv$Pair (cv$Num 1)
               (cv$Pair cv_t
                  (cv$Pair
                     (cv$Pair (cv$Num 10)
                        (cv$Pair cv_t
                           (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 23) (cv$Num 1)))
                              (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 3)))
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0))) (cv$Num 0))))))
                     (cv$Pair
                        (cv$Pair (cv$Num 1)
                           (cv$Pair cv_t
                              (cv$Pair
                                 (cv$Pair (cv$Num 10)
                                    (cv$Pair cv_t
                                       (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 23) (cv$Num 1)))
                                          (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 2)))
                                             (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0))) (cv$Num 0))))))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 10)
                                       (cv$Pair cv_t
                                          (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 7) cv_neq))
                                             (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                                (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 2)))
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 3))) (cv$Num 0))))))))
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair cv_t
                                          (cv$Pair (cv$Num 10)
                                             (cv$Pair cv_t
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair (cv$Num 0) (cv_backend_common_runtime_exn_tag (cv$Num 3))))
                                                   (cv$Num 0))))))))))
                        (cv$Pair (cv$Num 3)
                           (cv$Pair cv_t
                              (cv$Pair (cv$Num 10)
                                 (cv$Pair cv_t
                                    (cv$Pair
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair (cv$Num 0) (cv_backend_common_runtime_exn_tag (cv$Num 3))))
                                       (cv$Num 0)))))))))))) -/
def cv_flat_to_clos_compile_scan (cv_t : cv) (cv_neq : cv) (cv_xs : cv) : cv :=
  cv.Pair (cv.Num 2)
    (cv.Pair cv_t
      (cv.Pair cv_xs
        (cv.Pair (cv.Num 1)
          (cv.Pair cv_t
            (cv.Pair
              (cv.Pair (cv.Num 10)
                (cv.Pair cv_t
                  (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 23) (cv.Num 1)))
                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 3)))
                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0))) (cv.Num 0))))))
              (cv.Pair
                (cv.Pair (cv.Num 1)
                  (cv.Pair cv_t
                    (cv.Pair
                      (cv.Pair (cv.Num 10)
                        (cv.Pair cv_t
                          (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 23) (cv.Num 1)))
                            (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 2)))
                              (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0))) (cv.Num 0))))))
                      (cv.Pair
                        (cv.Pair (cv.Num 10)
                          (cv.Pair cv_t
                            (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 7) cv_neq))
                              (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                                (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1)))
                                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 2)))
                                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 3))) (cv.Num 0))))))))
                        (cv.Pair (cv.Num 3)
                          (cv.Pair cv_t
                            (cv.Pair (cv.Num 10)
                              (cv.Pair cv_t
                                (cv.Pair
                                  (cv.Pair (cv.Num 4)
                                    (cv.Pair (cv.Num 0) (cv_backend_common_runtime_exn_tag (cv.Num 3))))
                                  (cv.Num 0))))))))))
                (cv.Pair (cv.Num 3)
                  (cv.Pair cv_t
                    (cv.Pair (cv.Num 10)
                      (cv.Pair cv_t
                        (cv.Pair
                          (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv_backend_common_runtime_exn_tag (cv.Num 3))))
                          (cv.Num 0))))))))))))

/- HOL4: ∀cv_t cv_op cv_xs.
    cv_flat_to_clos_compile_op cv_t cv_op cv_xs =
    cv_if (cv_ispair cv_op)
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_op))
         (cv_if (cv_lt (cv$Num 4) (cv_fst cv_op))
            (cv_if (cv_lt (cv$Num 5) (cv_fst cv_op)) (cv_arg1_lam_Op_MemOp_El_CONS_Op_N (cv_snd cv_op) cv_t cv_xs)
               (cv$Pair (cv$Num 10)
                  (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 3) (cv_snd cv_op))) cv_xs))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_op))
               (cv$Pair (cv$Num 10)
                  (cv$Pair cv_t
                     (cv$Pair
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_op)) (cv_snd (cv_snd cv_op))))) cv_xs)))
               (cv$Pair (cv$Num 10)
                  (cv$Pair cv_t
                     (cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 0) (cv_add (cv_snd cv_op) (cv$Num 1)))) cv_xs)))))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_op))
            (cv_if (cv_lt (cv$Num 1) (cv_fst cv_op))
               (cv$Pair (cv$Num 10)
                  (cv$Pair cv_t
                     (cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 1) (cv_add (cv_snd cv_op) (cv$Num 1)))) cv_xs)))
               (cv$Pair (cv$Num 2)
                  (cv$Pair cv_t
                     (cv$Pair cv_xs
                        (cv$Pair (cv$Num 10)
                           (cv$Pair cv_t
                              (cv$Pair (cv$Pair (cv$Num 5) (cv$Num 2))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 10)
                                       (cv$Pair cv_t
                                          (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv_snd cv_op))) (cv$Num 0))))
                                    (cv$Num 0)))))))))
            (cv_if (cv_ispair (cv_snd cv_op))
               (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_op)))
                  (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_op)))
                     (cv_if (cv_lt (cv$Num 53) (cv_fst (cv_snd cv_op)))
                        (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_snd cv_op))) cv_xs)))
                        (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 8) (cv_snd (cv_snd cv_op))) cv_xs))))
                     (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_op)))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_op))))
                           (cv_if (cv_lt (cv$Num 0) (cv_snd (cv_snd (cv_snd (cv_snd cv_op)))))
                              (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 4) (cv$Num 13)) cv_xs)))
                              (cv$Pair (cv$Num 10)
                                 (cv$Pair cv_t
                                    (cv$Pair
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_op))))))
                                       cv_xs))))
                           (cv_if (cv_lt (cv$Num 1) (cv_snd (cv_snd (cv_snd cv_op))))
                              (cv_if (cv_lt (cv$Num 2) (cv_snd (cv_snd (cv_snd cv_op))))
                                 (cv_if (cv_lt (cv$Num 3) (cv_snd (cv_snd (cv_snd cv_op))))
                                    (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_op))))
                                       (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_snd (cv_snd cv_op)))))
                                          (cv$Pair (cv$Num 10)
                                             (cv$Pair cv_t
                                                (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 7) (cv$Num 4))) cv_xs)))
                                          (cv_if (cv_lt (cv$Num 1) (cv_snd (cv_fst (cv_snd (cv_snd cv_op)))))
                                             (cv_if (cv_lt (cv$Num 2) (cv_snd (cv_fst (cv_snd (cv_snd cv_op)))))
                                                (cv$Pair (cv$Num 10)
                                                   (cv$Pair cv_t
                                                      (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 7) (cv$Num 3)))
                                                         cv_xs)))
                                                (cv$Pair (cv$Num 10)
                                                   (cv$Pair cv_t
                                                      (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 7) (cv$Num 1)))
                                                         cv_xs))))
                                             (cv_if (cv_lt (cv$Num 0) (cv_snd (cv_fst (cv_snd (cv_snd cv_op)))))
                                                (cv$Pair (cv$Num 10)
                                                   (cv$Pair cv_t
                                                      (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 7) (cv$Num 2)))
                                                         cv_xs)))
                                                (cv$Pair (cv$Num 10)
                                                   (cv$Pair cv_t
                                                      (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 7) (cv$Num 0)))
                                                         cv_xs))))))
                                       (cv$Pair (cv$Num 10)
                                          (cv$Pair cv_t
                                             (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 7) (cv$Num 4))) cv_xs))))
                                    (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_op))))
                                       (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_snd (cv_snd cv_op)))))
                                          (cv$Pair (cv$Num 10)
                                             (cv$Pair cv_t
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 6)
                                                      (cv$Pair (cv$Num 19)
                                                         (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_snd (cv_snd cv_op)))))))
                                                   cv_xs)))
                                          (cv$Pair (cv$Num 10)
                                             (cv$Pair cv_t
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 6)
                                                      (cv$Pair (cv$Num 19)
                                                         (cv$Pair (cv$Num 0) (cv_snd (cv_fst (cv_snd (cv_snd cv_op)))))))
                                                   cv_xs))))
                                       (cv$Pair (cv$Num 10)
                                          (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 4) (cv$Num 13)) cv_xs)))))
                                 (cv$Pair (cv$Num 10)
                                    (cv$Pair cv_t
                                       (cv$Pair
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_op))))))
                                          cv_xs))))
                              (cv_if (cv_lt (cv$Num 0) (cv_snd (cv_snd (cv_snd cv_op))))
                                 (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_op))))
                                    (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_snd (cv_snd cv_op)))))
                                       (cv$Pair (cv$Num 10)
                                          (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 4) (cv$Num 13)) cv_xs)))
                                       (cv_if (cv_lt (cv$Num 1) (cv_snd (cv_fst (cv_snd (cv_snd cv_op)))))
                                          (cv_if (cv_lt (cv$Num 2) (cv_snd (cv_fst (cv_snd (cv_snd cv_op)))))
                                             (cv$Pair (cv$Num 10)
                                                (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 9)) cv_xs)))
                                             (cv$Pair (cv$Num 10)
                                                (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 7)) cv_xs))))
                                          (cv_if (cv_lt (cv$Num 0) (cv_snd (cv_fst (cv_snd (cv_snd cv_op)))))
                                             (cv$Pair (cv$Num 10)
                                                (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 8)) cv_xs)))
                                             (cv$Pair (cv$Num 10)
                                                (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6)) cv_xs))))))
                                    (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 4) (cv$Num 13)) cv_xs))))
                                 (cv$Pair (cv$Num 10)
                                    (cv$Pair cv_t
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 6) (cv_fst (cv_snd (cv_snd cv_op)))))
                                          cv_xs))))))
                        (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_op))))
                           (cv_if (cv_lt (cv$Num 0) (cv_snd (cv_fst (cv_snd (cv_snd cv_op)))))
                              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_op))))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))))))
                                 (cv_if (cv_lt (cv$Num 1) (cv_snd (cv_snd (cv_snd cv_op))))
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))))))
                                    (cv_if (cv_lt (cv$Num 0) (cv_snd (cv_snd (cv_snd cv_op))))
                                       (cv$Pair (cv$Num 10)
                                          (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 3) (cv$Num 5)) cv_xs)))
                                       (cv$Pair (cv$Num 2)
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))))))))
                              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_op))))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))))))
                                 (cv_if (cv_lt (cv$Num 1) (cv_snd (cv_snd (cv_snd cv_op))))
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))))))
                                    (cv_if (cv_lt (cv$Num 0) (cv_snd (cv_snd (cv_snd cv_op)))) (cv_arg1_lam cv_xs)
                                       (cv$Pair (cv$Num 2)
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))))))))))
                           (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_op))))
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))))))
                              (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_op))))
                                 (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_op))))
                                    (cv_if (cv_lt (cv$Num 0) (cv_snd (cv_snd (cv_snd (cv_snd cv_op)))))
                                       (cv$Pair (cv$Num 10)
                                          (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 3) (cv$Num 4)) cv_xs)))
                                       (cv$Pair (cv$Num 2)
                                          (cv$Pair cv_t
                                             (cv$Pair cv_xs
                                                (cv$Pair (cv$Num 1)
                                                   (cv$Pair cv_t
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 10)
                                                            (cv$Pair cv_t
                                                               (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 10)
                                                                        (cv$Pair (cv$Num 3)
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 2)
                                                                                 (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                              (cv$Num 0))))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                                                        (cv$Num 0))))))
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 10)
                                                               (cv$Pair cv_t
                                                                  (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 5))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 10)
                                                                           (cv$Pair (cv$Num 3)
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 2)
                                                                                    (cv$Pair (cv$Num 0) (cv$Num 256)))
                                                                                 (cv$Num 0))))
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                                                           (cv$Num 0))))))
                                                            (cv$Pair (cv$Num 1)
                                                               (cv$Pair cv_t
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 10)
                                                                        (cv$Pair cv_t
                                                                           (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6))
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 10)
                                                                                    (cv$Pair (cv$Num 3)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 2)
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Num 256)))
                                                                                          (cv$Num 0))))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 0)
                                                                                       (cv$Pair cv_t (cv$Num 0)))
                                                                                    (cv$Num 0))))))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                                                        (cv$Pair (cv$Num 10)
                                                                           (cv$Pair cv_t
                                                                              (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 5))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 10)
                                                                                       (cv$Pair (cv$Num 3)
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 2)
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv$Num 256)))
                                                                                             (cv$Num 0))))
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 0)
                                                                                          (cv$Pair cv_t (cv$Num 0)))
                                                                                       (cv$Num 0))))))))))))))))))
                                    (cv_if (cv_lt (cv$Num 1) (cv_snd (cv_snd (cv_snd cv_op))))
                                       (cv_if (cv_lt (cv$Num 2) (cv_snd (cv_snd (cv_snd cv_op))))
                                          (cv$Pair (cv$Num 2)
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))))))
                                          (cv$Pair (cv$Num 2)
                                             (cv$Pair cv_t
                                                (cv$Pair cv_xs
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair cv_t
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 10)
                                                               (cv$Pair cv_t
                                                                  (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 10)
                                                                           (cv$Pair (cv$Num 3)
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 2)
                                                                                    (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                                 (cv$Num 0))))
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                                                           (cv$Num 0))))))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 3)
                                                                  (cv$Pair cv_t
                                                                     (cv$Pair (cv$Num 10)
                                                                        (cv$Pair cv_t
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 4)
                                                                                 (cv$Pair (cv$Num 0)
                                                                                    (cv_backend_common_runtime_exn_tag
                                                                                       (cv$Num 1)))) (cv$Num 0))))))
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv$Pair cv_t
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 10)
                                                                           (cv$Pair cv_t
                                                                              (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 0)
                                                                                       (cv$Pair cv_t (cv$Num 0)))
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 10)
                                                                                          (cv$Pair (cv$Num 3)
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 2)
                                                                                                   (cv$Pair (cv$Num 0)
                                                                                                      (cv$Num 255)))
                                                                                                (cv$Num 0)))) (cv$Num 0))))))
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 3)
                                                                              (cv$Pair cv_t
                                                                                 (cv$Pair (cv$Num 10)
                                                                                    (cv$Pair cv_t
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 4)
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv_backend_common_runtime_exn_tag
                                                                                                   (cv$Num 1))))
                                                                                          (cv$Num 0))))))
                                                                           (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))))))))))))))
                                       (cv$Pair (cv$Num 2)
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))))))))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))))))))))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_op)))
                     (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_op)))
                        (cv_compile_unsafe_index_lam_compi_2 cv_xs (cv_snd (cv_snd cv_op)) cv_t cv_t)
                        (cv_compile_unsafe_index_lam_compi cv_xs (cv_snd (cv_snd cv_op)) cv_t cv_t))
                     (cv_flat_to_clos_compile_arith cv_t (cv_fst (cv_snd (cv_snd cv_op)))
                        (cv_snd (cv_snd (cv_snd cv_op))) cv_xs)))
               (cv_if (cv_lt (cv$Num 30) (cv_snd cv_op))
                  (cv_if (cv_lt (cv$Num 43) (cv_snd cv_op))
                     (cv_if (cv_lt (cv$Num 49) (cv_snd cv_op))
                        (cv_if (cv_lt (cv$Num 52) (cv_snd cv_op))
                           (cv_if (cv_lt (cv$Num 55) (cv_snd cv_op))
                              (cv_if (cv_lt (cv$Num 57) (cv_snd cv_op))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))))))
                                 (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Num 7) cv_xs))))
                              (cv_if (cv_lt (cv$Num 54) (cv_snd cv_op))
                                 (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 27)) cv_xs)))
                                 (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 4) (cv$Num 11)) cv_xs)))))
                           (cv_if (cv_lt (cv$Num 50) (cv_snd cv_op))
                              (cv_if (cv_lt (cv$Num 51) (cv_snd cv_op))
                                 (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 11)) cv_xs)))
                                 (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 10)) cv_xs))))
                              (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 9)) cv_xs)))))
                        (cv_if (cv_lt (cv$Num 46) (cv_snd cv_op))
                           (cv_if (cv_lt (cv$Num 47) (cv_snd cv_op))
                              (cv_if (cv_lt (cv$Num 48) (cv_snd cv_op))
                                 (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 8)) cv_xs)))
                                 (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 1)) cv_xs))))
                              (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 2)) cv_xs))))
                           (cv_if (cv_lt (cv$Num 44) (cv_snd cv_op))
                              (cv_if (cv_lt (cv$Num 45) (cv_snd cv_op))
                                 (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 2)) cv_xs)))
                                 (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 18)) cv_xs))))
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair cv_t
                                    (cv$Pair cv_xs
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair cv_t
                                             (cv$Pair
                                                (cv$Pair (cv$Num 10)
                                                   (cv$Pair cv_t
                                                      (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 21))
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 2)))
                                                               (cv$Num 0))))))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 10)
                                                      (cv$Pair cv_t
                                                         (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 1))
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 2)))
                                                                     (cv$Num 0)))))))
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair cv_t
                                                         (cv$Pair (cv$Num 10)
                                                            (cv$Pair cv_t
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 4)
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv_backend_common_runtime_exn_tag (cv$Num 3))))
                                                                  (cv$Num 0))))))))))))))))
                     (cv_if (cv_lt (cv$Num 36) (cv_snd cv_op))
                        (cv_if (cv_lt (cv$Num 39) (cv_snd cv_op))
                           (cv_if (cv_lt (cv$Num 41) (cv_snd cv_op))
                              (cv_if (cv_lt (cv$Num 42) (cv_snd cv_op))
                                 (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 3)) cv_xs)))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair cv_t
                                       (cv$Pair cv_xs
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair cv_t
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 10)
                                                      (cv$Pair cv_t
                                                         (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 21))
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                                                                  (cv$Num 0))))))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 10)
                                                         (cv$Pair cv_t
                                                            (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 2))
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                                                                     (cv$Num 0))))))
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair cv_t
                                                            (cv$Pair (cv$Num 10)
                                                               (cv$Pair cv_t
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 4)
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv_backend_common_runtime_exn_tag (cv$Num 3))))
                                                                     (cv$Num 0))))))))))))))
                              (cv_if (cv_lt (cv$Num 40) (cv_snd cv_op))
                                 (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 0)) cv_xs)))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))))))))
                           (cv_if (cv_lt (cv$Num 37) (cv_snd cv_op))
                              (cv_if (cv_lt (cv$Num 38) (cv_snd cv_op))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair cv_t
                                       (cv$Pair cv_xs
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair cv_t
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 10)
                                                      (cv$Pair cv_t
                                                         (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 10)
                                                                  (cv$Pair cv_t
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 2)
                                                                           (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0))))
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                                                                  (cv$Num 0))))))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair cv_t
                                                            (cv$Pair (cv$Num 10)
                                                               (cv$Pair cv_t
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 4)
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv_backend_common_runtime_exn_tag (cv$Num 3))))
                                                                     (cv$Num 0))))))
                                                      (cv$Pair (cv$Num 10)
                                                         (cv$Pair cv_t
                                                            (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 6))
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                                                                     (cv$Num 0)))))))))))))
                                 (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 4) (cv$Num 5)) cv_xs))))
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair cv_t
                                    (cv$Pair cv_xs
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair cv_t
                                             (cv$Pair
                                                (cv$Pair (cv$Num 10)
                                                   (cv$Pair cv_t
                                                      (cv$Pair (cv$Pair (cv$Num 4) (cv$Num 8))
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                                                               (cv$Num 0))))))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 10)
                                                      (cv$Pair cv_t
                                                         (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 2))
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                                                                  (cv$Num 0))))))
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair cv_t
                                                         (cv$Pair (cv$Num 10)
                                                            (cv$Pair cv_t
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 4)
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv_backend_common_runtime_exn_tag (cv$Num 3))))
                                                                  (cv$Num 0)))))))))))))))
                        (cv_if (cv_lt (cv$Num 33) (cv_snd cv_op))
                           (cv_if (cv_lt (cv$Num 34) (cv_snd cv_op))
                              (cv_if (cv_lt (cv$Num 35) (cv_snd cv_op))
                                 (cv$Pair (cv$Num 10)
                                    (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 10) (cv$Num 0))) cv_xs)))
                                 (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 12)) cv_xs))))
                              (cv_flat_to_clos_compile_scan cv_t (cv$Num 1) cv_xs))
                           (cv_if (cv_lt (cv$Num 31) (cv_snd cv_op))
                              (cv_if (cv_lt (cv$Num 32) (cv_snd cv_op))
                                 (cv_flat_to_clos_compile_scan cv_t (cv$Num 0) cv_xs)
                                 (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 17)) cv_xs))))
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair cv_t
                                    (cv$Pair cv_xs
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair cv_t
                                             (cv$Pair
                                                (cv$Pair (cv$Num 10)
                                                   (cv$Pair cv_t
                                                      (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 23) (cv$Num 0)))
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                                                               (cv$Num 0))))))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 10)
                                                      (cv$Pair cv_t
                                                         (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 18))
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                                                                  (cv$Num 0))))))
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair cv_t
                                                         (cv$Pair (cv$Num 10)
                                                            (cv$Pair cv_t
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 4)
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv_backend_common_runtime_exn_tag (cv$Num 3))))
                                                                  (cv$Num 0)))))))))))))))))
                  (cv_if (cv_lt (cv$Num 17) (cv_snd cv_op))
                     (cv_if (cv_lt (cv$Num 23) (cv_snd cv_op))
                        (cv_if (cv_lt (cv$Num 26) (cv_snd cv_op))
                           (cv_if (cv_lt (cv$Num 28) (cv_snd cv_op))
                              (cv_if (cv_lt (cv$Num 29) (cv_snd cv_op))
                                 (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 16)) cv_xs)))
                                 (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 15)) cv_xs))))
                              (cv_if (cv_lt (cv$Num 27) (cv_snd cv_op))
                                 (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 20)) cv_xs)))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair cv_t
                                       (cv$Pair cv_xs (cv_flat_to_clos_CopyWord_checked cv_t (cv$Num 1) (cv$Num 0)))))))
                           (cv_if (cv_lt (cv$Num 24) (cv_snd cv_op))
                              (cv_if (cv_lt (cv$Num 25) (cv_snd cv_op))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair cv_t
                                       (cv$Pair cv_xs (cv_flat_to_clos_CopyWord_checked cv_t (cv$Num 1) (cv$Num 1)))))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair cv_t
                                       (cv$Pair cv_xs (cv_flat_to_clos_CopyWord_checked cv_t (cv$Num 0) (cv$Num 0))))))
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair cv_t
                                    (cv$Pair cv_xs (cv_flat_to_clos_CopyWord_checked cv_t (cv$Num 0) (cv$Num 1)))))))
                        (cv_if (cv_lt (cv$Num 20) (cv_snd cv_op))
                           (cv_if (cv_lt (cv$Num 21) (cv_snd cv_op))
                              (cv_if (cv_lt (cv$Num 22) (cv_snd cv_op))
                                 (cv$Pair (cv$Num 2) (cv$Pair cv_t (cv$Pair cv_xs (cv_flat_to_clos_CopyByteAw8 cv_t))))
                                 (cv$Pair (cv$Num 2) (cv$Pair cv_t (cv$Pair cv_xs (cv_flat_to_clos_CopyByteStr cv_t)))))
                              (cv$Pair (cv$Num 2) (cv$Pair cv_t (cv$Pair cv_xs (cv_flat_to_clos_CopyByteAw8 cv_t)))))
                           (cv_if (cv_lt (cv$Num 18) (cv_snd cv_op))
                              (cv_if (cv_lt (cv$Num 19) (cv_snd cv_op))
                                 (cv$Pair (cv$Num 2) (cv$Pair cv_t (cv$Pair cv_xs (cv_flat_to_clos_CopyByteStr cv_t))))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair cv_t
                                       (cv$Pair cv_xs
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair cv_t
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 10)
                                                      (cv$Pair cv_t
                                                         (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 22))
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 2)))
                                                                  (cv$Num 0))))))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 10)
                                                         (cv$Pair cv_t
                                                            (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 11))
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 2)))
                                                                        (cv$Num 0)))))))
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair cv_t
                                                            (cv$Pair (cv$Num 10)
                                                               (cv$Pair cv_t
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 4)
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv_backend_common_runtime_exn_tag (cv$Num 3))))
                                                                     (cv$Num 0))))))))))))))
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair cv_t
                                    (cv$Pair cv_xs
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair cv_t
                                             (cv$Pair
                                                (cv$Pair (cv$Num 10)
                                                   (cv$Pair cv_t
                                                      (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 22))
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                                                               (cv$Num 0))))))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 10)
                                                      (cv$Pair cv_t
                                                         (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 10))
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                                                                  (cv$Num 0))))))
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair cv_t
                                                         (cv$Pair (cv$Num 10)
                                                            (cv$Pair cv_t
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 4)
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv_backend_common_runtime_exn_tag (cv$Num 3))))
                                                                  (cv$Num 0))))))))))))))))
                     (cv_if (cv_lt (cv$Num 10) (cv_snd cv_op))
                        (cv_if (cv_lt (cv$Num 13) (cv_snd cv_op))
                           (cv_if (cv_lt (cv$Num 15) (cv_snd cv_op))
                              (cv_if (cv_lt (cv$Num 16) (cv_snd cv_op))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair cv_t
                                       (cv$Pair cv_xs
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair cv_t
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 10)
                                                      (cv$Pair cv_t
                                                         (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 23) (cv$Num 0)))
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 2)))
                                                                  (cv$Num 0))))))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 10)
                                                         (cv$Pair cv_t
                                                            (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 9))
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 2)))
                                                                        (cv$Num 0)))))))
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair cv_t
                                                            (cv$Pair (cv$Num 10)
                                                               (cv$Pair cv_t
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 4)
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv_backend_common_runtime_exn_tag (cv$Num 3))))
                                                                     (cv$Num 0)))))))))))))
                                 (cv_flat_to_clos_compile_scan cv_t (cv$Num 1) cv_xs))
                              (cv_if (cv_lt (cv$Num 14) (cv_snd cv_op))
                                 (cv_flat_to_clos_compile_scan cv_t (cv$Num 0) cv_xs)
                                 (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 4)) cv_xs)))))
                           (cv_if (cv_lt (cv$Num 11) (cv_snd cv_op))
                              (cv_if (cv_lt (cv$Num 12) (cv_snd cv_op))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair cv_t
                                       (cv$Pair cv_xs
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair cv_t
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 10)
                                                      (cv$Pair cv_t
                                                         (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 23) (cv$Num 0)))
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                                                                  (cv$Num 0))))))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 10)
                                                         (cv$Pair cv_t
                                                            (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 8))
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                                                                     (cv$Num 0))))))
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair cv_t
                                                            (cv$Pair (cv$Num 10)
                                                               (cv$Pair cv_t
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 4)
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv_backend_common_runtime_exn_tag (cv$Num 3))))
                                                                     (cv$Num 0)))))))))))))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair cv_t
                                       (cv$Pair cv_xs
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair cv_t
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 10)
                                                      (cv$Pair cv_t
                                                         (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 10)
                                                                  (cv$Pair cv_t
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 2)
                                                                           (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0))))
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                                                                  (cv$Num 0))))))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair cv_t
                                                            (cv$Pair (cv$Num 10)
                                                               (cv$Pair cv_t
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 4)
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv_backend_common_runtime_exn_tag (cv$Num 3))))
                                                                     (cv$Num 0))))))
                                                      (cv$Pair (cv$Num 10)
                                                         (cv$Pair cv_t
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 5) (cv$Num 0)))
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 0)))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 0) (cv$Pair cv_t (cv$Num 1)))
                                                                     (cv$Num 0))))))))))))))
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair cv_xs (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))))))))
                        (cv_if (cv_lt (cv$Num 6) (cv_snd cv_op))
                           (cv_if (cv_lt (cv$Num 8) (cv_snd cv_op))
                              (cv_if (cv_lt (cv$Num 9) (cv_snd cv_op))
                                 (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 0)) cv_xs)))
                                 (cv_arg2_lam_lam_Op_MemOp_Update_C cv_t cv_xs))
                              (cv_arg2_lam_lam_App_NONE_CONS_NIL cv_t cv_xs))
                           (cv_if (cv_lt (cv$Num 4) (cv_snd cv_op))
                              (cv_if (cv_lt (cv$Num 5) (cv_snd cv_op))
                                 (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 4) (cv$Num 15)) cv_xs)))
                                 (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 4) (cv$Num 14)) cv_xs))))
                              (cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 4) (cv$Num 13)) cv_xs)))))))))))
      (cv_arg1_lam cv_xs) -/
def cv_flat_to_clos_compile_op (cv_t : cv) (cv_op : cv) (cv_xs : cv) : cv :=
  cv_if (cv_ispair cv_op)
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_op))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_op))
        (cv_if (cv_lt (cv.Num 5) (cv_fst cv_op)) (cv_arg1_lam_Op_MemOp_El_CONS_Op_N (cv_snd cv_op) cv_t cv_xs)
          (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 3) (cv_snd cv_op))) cv_xs))))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_op))
          (cv.Pair (cv.Num 10)
            (cv.Pair cv_t
              (cv.Pair
                (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_op)) (cv_snd (cv_snd cv_op)))))
                cv_xs)))
          (cv.Pair (cv.Num 10)
            (cv.Pair cv_t
              (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 0) (cv_add (cv_snd cv_op) (cv.Num 1)))) cv_xs)))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_op))
        (cv_if (cv_lt (cv.Num 1) (cv_fst cv_op))
          (cv.Pair (cv.Num 10)
            (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 1) (cv_add (cv_snd cv_op) (cv.Num 1)))) cv_xs)))
          (cv.Pair (cv.Num 2)
            (cv.Pair cv_t
              (cv.Pair cv_xs
                (cv.Pair (cv.Num 10)
                  (cv.Pair cv_t
                    (cv.Pair (cv.Pair (cv.Num 5) (cv.Num 2))
                      (cv.Pair
                        (cv.Pair (cv.Num 10)
                          (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv_snd cv_op))) (cv.Num 0))))
                        (cv.Num 0)))))))))
        (cv_if (cv_ispair (cv_snd cv_op))
          (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_op)))
            (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_op)))
              (cv_if (cv_lt (cv.Num 53) (cv_fst (cv_snd cv_op)))
                (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_snd cv_op))) cv_xs)))
                (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 8) (cv_snd (cv_snd cv_op))) cv_xs))))
              (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_op)))
                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_op))))
                  (cv_if (cv_lt (cv.Num 0) (cv_snd (cv_snd (cv_snd (cv_snd cv_op)))))
                    (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 4) (cv.Num 13)) cv_xs)))
                    (cv.Pair (cv.Num 10)
                      (cv.Pair cv_t
                        (cv.Pair
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_op))))))
                          cv_xs))))
                  (cv_if (cv_lt (cv.Num 1) (cv_snd (cv_snd (cv_snd cv_op))))
                    (cv_if (cv_lt (cv.Num 2) (cv_snd (cv_snd (cv_snd cv_op))))
                      (cv_if (cv_lt (cv.Num 3) (cv_snd (cv_snd (cv_snd cv_op))))
                        (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_op))))
                          (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_snd (cv_snd cv_op)))))
                            (cv.Pair (cv.Num 10)
                              (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 7) (cv.Num 4))) cv_xs)))
                            (cv_if (cv_lt (cv.Num 1) (cv_snd (cv_fst (cv_snd (cv_snd cv_op)))))
                              (cv_if (cv_lt (cv.Num 2) (cv_snd (cv_fst (cv_snd (cv_snd cv_op)))))
                                (cv.Pair (cv.Num 10)
                                  (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 7) (cv.Num 3))) cv_xs)))
                                (cv.Pair (cv.Num 10)
                                  (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 7) (cv.Num 1))) cv_xs))))
                              (cv_if (cv_lt (cv.Num 0) (cv_snd (cv_fst (cv_snd (cv_snd cv_op)))))
                                (cv.Pair (cv.Num 10)
                                  (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 7) (cv.Num 2))) cv_xs)))
                                (cv.Pair (cv.Num 10)
                                  (cv.Pair cv_t
                                    (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 7) (cv.Num 0))) cv_xs))))))
                          (cv.Pair (cv.Num 10)
                            (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 7) (cv.Num 4))) cv_xs))))
                        (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_op))))
                          (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_snd (cv_snd cv_op)))))
                            (cv.Pair (cv.Num 10)
                              (cv.Pair cv_t
                                (cv.Pair
                                  (cv.Pair (cv.Num 6)
                                    (cv.Pair (cv.Num 19)
                                      (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd (cv_snd cv_op)))))))
                                  cv_xs)))
                            (cv.Pair (cv.Num 10)
                              (cv.Pair cv_t
                                (cv.Pair
                                  (cv.Pair (cv.Num 6)
                                    (cv.Pair (cv.Num 19)
                                      (cv.Pair (cv.Num 0) (cv_snd (cv_fst (cv_snd (cv_snd cv_op)))))))
                                  cv_xs))))
                          (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 4) (cv.Num 13)) cv_xs)))))
                      (cv.Pair (cv.Num 10)
                        (cv.Pair cv_t
                          (cv.Pair
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_op))))))
                            cv_xs))))
                    (cv_if (cv_lt (cv.Num 0) (cv_snd (cv_snd (cv_snd cv_op))))
                      (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_op))))
                        (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_snd (cv_snd cv_op)))))
                          (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 4) (cv.Num 13)) cv_xs)))
                          (cv_if (cv_lt (cv.Num 1) (cv_snd (cv_fst (cv_snd (cv_snd cv_op)))))
                            (cv_if (cv_lt (cv.Num 2) (cv_snd (cv_fst (cv_snd (cv_snd cv_op)))))
                              (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 9)) cv_xs)))
                              (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 7)) cv_xs))))
                            (cv_if (cv_lt (cv.Num 0) (cv_snd (cv_fst (cv_snd (cv_snd cv_op)))))
                              (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 8)) cv_xs)))
                              (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 6)) cv_xs))))))
                        (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 4) (cv.Num 13)) cv_xs))))
                      (cv.Pair (cv.Num 10)
                        (cv.Pair cv_t
                          (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 6) (cv_fst (cv_snd (cv_snd cv_op)))))
                            cv_xs))))))
                (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_op))))
                  (cv_if (cv_lt (cv.Num 0) (cv_snd (cv_fst (cv_snd (cv_snd cv_op)))))
                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_op))))
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))
                      (cv_if (cv_lt (cv.Num 1) (cv_snd (cv_snd (cv_snd cv_op))))
                        (cv.Pair (cv.Num 2)
                          (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))
                        (cv_if (cv_lt (cv.Num 0) (cv_snd (cv_snd (cv_snd cv_op))))
                          (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 3) (cv.Num 5)) cv_xs)))
                          (cv.Pair (cv.Num 2)
                            (cv.Pair (cv.Num 3)
                              (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0)))))))))
                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_op))))
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))
                      (cv_if (cv_lt (cv.Num 1) (cv_snd (cv_snd (cv_snd cv_op))))
                        (cv.Pair (cv.Num 2)
                          (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))
                        (cv_if (cv_lt (cv.Num 0) (cv_snd (cv_snd (cv_snd cv_op)))) (cv_arg1_lam cv_xs)
                          (cv.Pair (cv.Num 2)
                            (cv.Pair (cv.Num 3)
                              (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))))))
                  (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_op))))
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))
                    (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_op))))
                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_op))))
                        (cv_if (cv_lt (cv.Num 0) (cv_snd (cv_snd (cv_snd (cv_snd cv_op)))))
                          (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 3) (cv.Num 4)) cv_xs)))
                          (cv.Pair (cv.Num 2)
                            (cv.Pair cv_t
                              (cv.Pair cv_xs
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair cv_t
                                    (cv.Pair
                                      (cv.Pair (cv.Num 10)
                                        (cv.Pair cv_t
                                          (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 6))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 10)
                                                (cv.Pair (cv.Num 3)
                                                  (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0)))
                                                    (cv.Num 0))))
                                              (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0))) (cv.Num 0))))))
                                      (cv.Pair
                                        (cv.Pair (cv.Num 10)
                                          (cv.Pair cv_t
                                            (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 5))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 10)
                                                  (cv.Pair (cv.Num 3)
                                                    (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 256)))
                                                      (cv.Num 0))))
                                                (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0))) (cv.Num 0))))))
                                        (cv.Pair (cv.Num 1)
                                          (cv.Pair cv_t
                                            (cv.Pair
                                              (cv.Pair (cv.Num 10)
                                                (cv.Pair cv_t
                                                  (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 6))
                                                    (cv.Pair
                                                      (cv.Pair (cv.Num 10)
                                                        (cv.Pair (cv.Num 3)
                                                          (cv.Pair
                                                            (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 256)))
                                                            (cv.Num 0))))
                                                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                                                        (cv.Num 0))))))
                                              (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                                                (cv.Pair (cv.Num 10)
                                                  (cv.Pair cv_t
                                                    (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 5))
                                                      (cv.Pair
                                                        (cv.Pair (cv.Num 10)
                                                          (cv.Pair (cv.Num 3)
                                                            (cv.Pair
                                                              (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 256)))
                                                              (cv.Num 0))))
                                                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                                                          (cv.Num 0))))))))))))))))))
                        (cv_if (cv_lt (cv.Num 1) (cv_snd (cv_snd (cv_snd cv_op))))
                          (cv_if (cv_lt (cv.Num 2) (cv_snd (cv_snd (cv_snd cv_op))))
                            (cv.Pair (cv.Num 2)
                              (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))
                            (cv.Pair (cv.Num 2)
                              (cv.Pair cv_t
                                (cv.Pair cv_xs
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair cv_t
                                      (cv.Pair
                                        (cv.Pair (cv.Num 10)
                                          (cv.Pair cv_t
                                            (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 6))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 10)
                                                  (cv.Pair (cv.Num 3)
                                                    (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0)))
                                                      (cv.Num 0))))
                                                (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0))) (cv.Num 0))))))
                                        (cv.Pair
                                          (cv.Pair (cv.Num 3)
                                            (cv.Pair cv_t
                                              (cv.Pair (cv.Num 10)
                                                (cv.Pair cv_t
                                                  (cv.Pair
                                                    (cv.Pair (cv.Num 4)
                                                      (cv.Pair (cv.Num 0)
                                                        (cv_backend_common_runtime_exn_tag (cv.Num 1))))
                                                    (cv.Num 0))))))
                                          (cv.Pair (cv.Num 1)
                                            (cv.Pair cv_t
                                              (cv.Pair
                                                (cv.Pair (cv.Num 10)
                                                  (cv.Pair cv_t
                                                    (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 6))
                                                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                                                        (cv.Pair
                                                          (cv.Pair (cv.Num 10)
                                                            (cv.Pair (cv.Num 3)
                                                              (cv.Pair
                                                                (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 255)))
                                                                (cv.Num 0))))
                                                          (cv.Num 0))))))
                                                (cv.Pair
                                                  (cv.Pair (cv.Num 3)
                                                    (cv.Pair cv_t
                                                      (cv.Pair (cv.Num 10)
                                                        (cv.Pair cv_t
                                                          (cv.Pair
                                                            (cv.Pair (cv.Num 4)
                                                              (cv.Pair (cv.Num 0)
                                                                (cv_backend_common_runtime_exn_tag (cv.Num 1))))
                                                            (cv.Num 0))))))
                                                  (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))))))))))))))
                          (cv.Pair (cv.Num 2)
                            (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))))
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0)))))))))))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_op)))
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_op)))
                (cv_compile_unsafe_index_lam_compi_2 cv_xs (cv_snd (cv_snd cv_op)) cv_t cv_t)
                (cv_compile_unsafe_index_lam_compi cv_xs (cv_snd (cv_snd cv_op)) cv_t cv_t))
              (cv_flat_to_clos_compile_arith cv_t (cv_fst (cv_snd (cv_snd cv_op))) (cv_snd (cv_snd (cv_snd cv_op)))
                cv_xs)))
          (cv_if (cv_lt (cv.Num 30) (cv_snd cv_op))
            (cv_if (cv_lt (cv.Num 43) (cv_snd cv_op))
              (cv_if (cv_lt (cv.Num 49) (cv_snd cv_op))
                (cv_if (cv_lt (cv.Num 52) (cv_snd cv_op))
                  (cv_if (cv_lt (cv.Num 55) (cv_snd cv_op))
                    (cv_if (cv_lt (cv.Num 57) (cv_snd cv_op))
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))
                      (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Num 7) cv_xs))))
                    (cv_if (cv_lt (cv.Num 54) (cv_snd cv_op))
                      (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 27)) cv_xs)))
                      (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 4) (cv.Num 11)) cv_xs)))))
                  (cv_if (cv_lt (cv.Num 50) (cv_snd cv_op))
                    (cv_if (cv_lt (cv.Num 51) (cv_snd cv_op))
                      (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 11)) cv_xs)))
                      (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 10)) cv_xs))))
                    (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 9)) cv_xs)))))
                (cv_if (cv_lt (cv.Num 46) (cv_snd cv_op))
                  (cv_if (cv_lt (cv.Num 47) (cv_snd cv_op))
                    (cv_if (cv_lt (cv.Num 48) (cv_snd cv_op))
                      (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 8)) cv_xs)))
                      (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 1)) cv_xs))))
                    (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 2)) cv_xs))))
                  (cv_if (cv_lt (cv.Num 44) (cv_snd cv_op))
                    (cv_if (cv_lt (cv.Num 45) (cv_snd cv_op))
                      (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 2)) cv_xs)))
                      (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 18)) cv_xs))))
                    (cv.Pair (cv.Num 2)
                      (cv.Pair cv_t
                        (cv.Pair cv_xs
                          (cv.Pair (cv.Num 1)
                            (cv.Pair cv_t
                              (cv.Pair
                                (cv.Pair (cv.Num 10)
                                  (cv.Pair cv_t
                                    (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 21))
                                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1)))
                                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 2))) (cv.Num 0))))))
                                (cv.Pair
                                  (cv.Pair (cv.Num 10)
                                    (cv.Pair cv_t
                                      (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 1))
                                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1)))
                                            (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 2))) (cv.Num 0)))))))
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair cv_t
                                      (cv.Pair (cv.Num 10)
                                        (cv.Pair cv_t
                                          (cv.Pair
                                            (cv.Pair (cv.Num 4)
                                              (cv.Pair (cv.Num 0) (cv_backend_common_runtime_exn_tag (cv.Num 3))))
                                            (cv.Num 0))))))))))))))))
              (cv_if (cv_lt (cv.Num 36) (cv_snd cv_op))
                (cv_if (cv_lt (cv.Num 39) (cv_snd cv_op))
                  (cv_if (cv_lt (cv.Num 41) (cv_snd cv_op))
                    (cv_if (cv_lt (cv.Num 42) (cv_snd cv_op))
                      (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 3)) cv_xs)))
                      (cv.Pair (cv.Num 2)
                        (cv.Pair cv_t
                          (cv.Pair cv_xs
                            (cv.Pair (cv.Num 1)
                              (cv.Pair cv_t
                                (cv.Pair
                                  (cv.Pair (cv.Num 10)
                                    (cv.Pair cv_t
                                      (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 21))
                                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1))) (cv.Num 0))))))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 10)
                                      (cv.Pair cv_t
                                        (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 2))
                                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                                            (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1))) (cv.Num 0))))))
                                    (cv.Pair (cv.Num 3)
                                      (cv.Pair cv_t
                                        (cv.Pair (cv.Num 10)
                                          (cv.Pair cv_t
                                            (cv.Pair
                                              (cv.Pair (cv.Num 4)
                                                (cv.Pair (cv.Num 0) (cv_backend_common_runtime_exn_tag (cv.Num 3))))
                                              (cv.Num 0))))))))))))))
                    (cv_if (cv_lt (cv.Num 40) (cv_snd cv_op))
                      (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 0)) cv_xs)))
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))))
                  (cv_if (cv_lt (cv.Num 37) (cv_snd cv_op))
                    (cv_if (cv_lt (cv.Num 38) (cv_snd cv_op))
                      (cv.Pair (cv.Num 2)
                        (cv.Pair cv_t
                          (cv.Pair cv_xs
                            (cv.Pair (cv.Num 1)
                              (cv.Pair cv_t
                                (cv.Pair
                                  (cv.Pair (cv.Num 10)
                                    (cv.Pair cv_t
                                      (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 6))
                                        (cv.Pair
                                          (cv.Pair (cv.Num 10)
                                            (cv.Pair cv_t
                                              (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0)))
                                                (cv.Num 0))))
                                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1))) (cv.Num 0))))))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 3)
                                      (cv.Pair cv_t
                                        (cv.Pair (cv.Num 10)
                                          (cv.Pair cv_t
                                            (cv.Pair
                                              (cv.Pair (cv.Num 4)
                                                (cv.Pair (cv.Num 0) (cv_backend_common_runtime_exn_tag (cv.Num 3))))
                                              (cv.Num 0))))))
                                    (cv.Pair (cv.Num 10)
                                      (cv.Pair cv_t
                                        (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 6))
                                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                                            (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1)))
                                              (cv.Num 0)))))))))))))
                      (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 4) (cv.Num 5)) cv_xs))))
                    (cv.Pair (cv.Num 2)
                      (cv.Pair cv_t
                        (cv.Pair cv_xs
                          (cv.Pair (cv.Num 1)
                            (cv.Pair cv_t
                              (cv.Pair
                                (cv.Pair (cv.Num 10)
                                  (cv.Pair cv_t
                                    (cv.Pair (cv.Pair (cv.Num 4) (cv.Num 8))
                                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1))) (cv.Num 0))))))
                                (cv.Pair
                                  (cv.Pair (cv.Num 10)
                                    (cv.Pair cv_t
                                      (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 2))
                                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1))) (cv.Num 0))))))
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair cv_t
                                      (cv.Pair (cv.Num 10)
                                        (cv.Pair cv_t
                                          (cv.Pair
                                            (cv.Pair (cv.Num 4)
                                              (cv.Pair (cv.Num 0) (cv_backend_common_runtime_exn_tag (cv.Num 3))))
                                            (cv.Num 0)))))))))))))))
                (cv_if (cv_lt (cv.Num 33) (cv_snd cv_op))
                  (cv_if (cv_lt (cv.Num 34) (cv_snd cv_op))
                    (cv_if (cv_lt (cv.Num 35) (cv_snd cv_op))
                      (cv.Pair (cv.Num 10)
                        (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 10) (cv.Num 0))) cv_xs)))
                      (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 12)) cv_xs))))
                    (cv_flat_to_clos_compile_scan cv_t (cv.Num 1) cv_xs))
                  (cv_if (cv_lt (cv.Num 31) (cv_snd cv_op))
                    (cv_if (cv_lt (cv.Num 32) (cv_snd cv_op)) (cv_flat_to_clos_compile_scan cv_t (cv.Num 0) cv_xs)
                      (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 17)) cv_xs))))
                    (cv.Pair (cv.Num 2)
                      (cv.Pair cv_t
                        (cv.Pair cv_xs
                          (cv.Pair (cv.Num 1)
                            (cv.Pair cv_t
                              (cv.Pair
                                (cv.Pair (cv.Num 10)
                                  (cv.Pair cv_t
                                    (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 23) (cv.Num 0)))
                                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1))) (cv.Num 0))))))
                                (cv.Pair
                                  (cv.Pair (cv.Num 10)
                                    (cv.Pair cv_t
                                      (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 18))
                                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1))) (cv.Num 0))))))
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair cv_t
                                      (cv.Pair (cv.Num 10)
                                        (cv.Pair cv_t
                                          (cv.Pair
                                            (cv.Pair (cv.Num 4)
                                              (cv.Pair (cv.Num 0) (cv_backend_common_runtime_exn_tag (cv.Num 3))))
                                            (cv.Num 0)))))))))))))))))
            (cv_if (cv_lt (cv.Num 17) (cv_snd cv_op))
              (cv_if (cv_lt (cv.Num 23) (cv_snd cv_op))
                (cv_if (cv_lt (cv.Num 26) (cv_snd cv_op))
                  (cv_if (cv_lt (cv.Num 28) (cv_snd cv_op))
                    (cv_if (cv_lt (cv.Num 29) (cv_snd cv_op))
                      (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 16)) cv_xs)))
                      (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 15)) cv_xs))))
                    (cv_if (cv_lt (cv.Num 27) (cv_snd cv_op))
                      (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 20)) cv_xs)))
                      (cv.Pair (cv.Num 2)
                        (cv.Pair cv_t (cv.Pair cv_xs (cv_flat_to_clos_CopyWord_checked cv_t (cv.Num 1) (cv.Num 0)))))))
                  (cv_if (cv_lt (cv.Num 24) (cv_snd cv_op))
                    (cv_if (cv_lt (cv.Num 25) (cv_snd cv_op))
                      (cv.Pair (cv.Num 2)
                        (cv.Pair cv_t (cv.Pair cv_xs (cv_flat_to_clos_CopyWord_checked cv_t (cv.Num 1) (cv.Num 1)))))
                      (cv.Pair (cv.Num 2)
                        (cv.Pair cv_t (cv.Pair cv_xs (cv_flat_to_clos_CopyWord_checked cv_t (cv.Num 0) (cv.Num 0))))))
                    (cv.Pair (cv.Num 2)
                      (cv.Pair cv_t (cv.Pair cv_xs (cv_flat_to_clos_CopyWord_checked cv_t (cv.Num 0) (cv.Num 1)))))))
                (cv_if (cv_lt (cv.Num 20) (cv_snd cv_op))
                  (cv_if (cv_lt (cv.Num 21) (cv_snd cv_op))
                    (cv_if (cv_lt (cv.Num 22) (cv_snd cv_op))
                      (cv.Pair (cv.Num 2) (cv.Pair cv_t (cv.Pair cv_xs (cv_flat_to_clos_CopyByteAw8 cv_t))))
                      (cv.Pair (cv.Num 2) (cv.Pair cv_t (cv.Pair cv_xs (cv_flat_to_clos_CopyByteStr cv_t)))))
                    (cv.Pair (cv.Num 2) (cv.Pair cv_t (cv.Pair cv_xs (cv_flat_to_clos_CopyByteAw8 cv_t)))))
                  (cv_if (cv_lt (cv.Num 18) (cv_snd cv_op))
                    (cv_if (cv_lt (cv.Num 19) (cv_snd cv_op))
                      (cv.Pair (cv.Num 2) (cv.Pair cv_t (cv.Pair cv_xs (cv_flat_to_clos_CopyByteStr cv_t))))
                      (cv.Pair (cv.Num 2)
                        (cv.Pair cv_t
                          (cv.Pair cv_xs
                            (cv.Pair (cv.Num 1)
                              (cv.Pair cv_t
                                (cv.Pair
                                  (cv.Pair (cv.Num 10)
                                    (cv.Pair cv_t
                                      (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 22))
                                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1)))
                                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 2))) (cv.Num 0))))))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 10)
                                      (cv.Pair cv_t
                                        (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 11))
                                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                                            (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1)))
                                              (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 2))) (cv.Num 0)))))))
                                    (cv.Pair (cv.Num 3)
                                      (cv.Pair cv_t
                                        (cv.Pair (cv.Num 10)
                                          (cv.Pair cv_t
                                            (cv.Pair
                                              (cv.Pair (cv.Num 4)
                                                (cv.Pair (cv.Num 0) (cv_backend_common_runtime_exn_tag (cv.Num 3))))
                                              (cv.Num 0))))))))))))))
                    (cv.Pair (cv.Num 2)
                      (cv.Pair cv_t
                        (cv.Pair cv_xs
                          (cv.Pair (cv.Num 1)
                            (cv.Pair cv_t
                              (cv.Pair
                                (cv.Pair (cv.Num 10)
                                  (cv.Pair cv_t
                                    (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 22))
                                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1))) (cv.Num 0))))))
                                (cv.Pair
                                  (cv.Pair (cv.Num 10)
                                    (cv.Pair cv_t
                                      (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 10))
                                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1))) (cv.Num 0))))))
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair cv_t
                                      (cv.Pair (cv.Num 10)
                                        (cv.Pair cv_t
                                          (cv.Pair
                                            (cv.Pair (cv.Num 4)
                                              (cv.Pair (cv.Num 0) (cv_backend_common_runtime_exn_tag (cv.Num 3))))
                                            (cv.Num 0))))))))))))))))
              (cv_if (cv_lt (cv.Num 10) (cv_snd cv_op))
                (cv_if (cv_lt (cv.Num 13) (cv_snd cv_op))
                  (cv_if (cv_lt (cv.Num 15) (cv_snd cv_op))
                    (cv_if (cv_lt (cv.Num 16) (cv_snd cv_op))
                      (cv.Pair (cv.Num 2)
                        (cv.Pair cv_t
                          (cv.Pair cv_xs
                            (cv.Pair (cv.Num 1)
                              (cv.Pair cv_t
                                (cv.Pair
                                  (cv.Pair (cv.Num 10)
                                    (cv.Pair cv_t
                                      (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 23) (cv.Num 0)))
                                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1)))
                                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 2))) (cv.Num 0))))))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 10)
                                      (cv.Pair cv_t
                                        (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 9))
                                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                                            (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1)))
                                              (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 2))) (cv.Num 0)))))))
                                    (cv.Pair (cv.Num 3)
                                      (cv.Pair cv_t
                                        (cv.Pair (cv.Num 10)
                                          (cv.Pair cv_t
                                            (cv.Pair
                                              (cv.Pair (cv.Num 4)
                                                (cv.Pair (cv.Num 0) (cv_backend_common_runtime_exn_tag (cv.Num 3))))
                                              (cv.Num 0)))))))))))))
                      (cv_flat_to_clos_compile_scan cv_t (cv.Num 1) cv_xs))
                    (cv_if (cv_lt (cv.Num 14) (cv_snd cv_op)) (cv_flat_to_clos_compile_scan cv_t (cv.Num 0) cv_xs)
                      (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 4)) cv_xs)))))
                  (cv_if (cv_lt (cv.Num 11) (cv_snd cv_op))
                    (cv_if (cv_lt (cv.Num 12) (cv_snd cv_op))
                      (cv.Pair (cv.Num 2)
                        (cv.Pair cv_t
                          (cv.Pair cv_xs
                            (cv.Pair (cv.Num 1)
                              (cv.Pair cv_t
                                (cv.Pair
                                  (cv.Pair (cv.Num 10)
                                    (cv.Pair cv_t
                                      (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 23) (cv.Num 0)))
                                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1))) (cv.Num 0))))))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 10)
                                      (cv.Pair cv_t
                                        (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 8))
                                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                                            (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1))) (cv.Num 0))))))
                                    (cv.Pair (cv.Num 3)
                                      (cv.Pair cv_t
                                        (cv.Pair (cv.Num 10)
                                          (cv.Pair cv_t
                                            (cv.Pair
                                              (cv.Pair (cv.Num 4)
                                                (cv.Pair (cv.Num 0) (cv_backend_common_runtime_exn_tag (cv.Num 3))))
                                              (cv.Num 0)))))))))))))
                      (cv.Pair (cv.Num 2)
                        (cv.Pair cv_t
                          (cv.Pair cv_xs
                            (cv.Pair (cv.Num 1)
                              (cv.Pair cv_t
                                (cv.Pair
                                  (cv.Pair (cv.Num 10)
                                    (cv.Pair cv_t
                                      (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 6))
                                        (cv.Pair
                                          (cv.Pair (cv.Num 10)
                                            (cv.Pair cv_t
                                              (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0)))
                                                (cv.Num 0))))
                                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1))) (cv.Num 0))))))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 3)
                                      (cv.Pair cv_t
                                        (cv.Pair (cv.Num 10)
                                          (cv.Pair cv_t
                                            (cv.Pair
                                              (cv.Pair (cv.Num 4)
                                                (cv.Pair (cv.Num 0) (cv_backend_common_runtime_exn_tag (cv.Num 3))))
                                              (cv.Num 0))))))
                                    (cv.Pair (cv.Num 10)
                                      (cv.Pair cv_t
                                        (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 5) (cv.Num 0)))
                                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 0)))
                                            (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_t (cv.Num 1)))
                                              (cv.Num 0))))))))))))))
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv.Num 3) (cv.Pair cv_xs (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0))))))))
                (cv_if (cv_lt (cv.Num 6) (cv_snd cv_op))
                  (cv_if (cv_lt (cv.Num 8) (cv_snd cv_op))
                    (cv_if (cv_lt (cv.Num 9) (cv_snd cv_op))
                      (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 0)) cv_xs)))
                      (cv_arg2_lam_lam_Op_MemOp_Update_C cv_t cv_xs))
                    (cv_arg2_lam_lam_App_NONE_CONS_NIL cv_t cv_xs))
                  (cv_if (cv_lt (cv.Num 4) (cv_snd cv_op))
                    (cv_if (cv_lt (cv.Num 5) (cv_snd cv_op))
                      (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 4) (cv.Num 15)) cv_xs)))
                      (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 4) (cv.Num 14)) cv_xs))))
                    (cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 4) (cv.Num 13)) cv_xs)))))))))))
    (cv_arg1_lam cv_xs)

/- HOL4: (∀cv_v cv_m.
     cv_flat_to_clos_compile_alts cv_m cv_v =
     cv_if (cv_ispair cv_v)
       (cv$Pair (cv_flat_to_clos_compile_alt cv_m (cv_fst cv_v)) (cv_flat_to_clos_compile_alts cv_m (cv_snd cv_v)))
       (cv$Num 0)) ∧
  (∀cv_v cv_m.
     cv_flat_to_clos_compile_alt cv_m cv_v =
     cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
                (cv$Pair (cv$Num 2)
                   (cv$Pair (cv_fst (cv_snd cv_v))
                      (cv$Pair (cv$Pair (cv_flat_to_clos_compile_alt cv_m (cv_snd (cv_snd cv_v))) (cv$Num 0))
                         (cv$Pair (cv$Num 5)
                            (cv$Pair (cv_fst (cv_snd cv_v))
                               (cv$Pair (cv$Num 0) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Num 0))))))))
                (let
                   cv0 = cv_APPEND (cv_MAP_lam_SOME_FST (cv_fst (cv_snd (cv_snd cv_v)))) cv_m
                 in
                   cv$Pair (cv$Num 9)
                     (cv$Pair (cv_MAP_lam_join_strings_FST (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd cv_v)))
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv_flat_to_clos_compile_lets_alt cv0 (cv_fst (cv_snd (cv_snd cv_v))))
                                 (cv_flat_to_clos_compile_alt cv0 (cv_snd (cv_snd (cv_snd cv_v))))))))))
             (cv$Pair (cv$Num 2)
                (cv$Pair (cv_fst (cv_snd cv_v))
                   (cv$Pair
                      (cv$Pair (cv_flat_to_clos_compile_alt cv_m (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0))
                      (cv_flat_to_clos_compile_alt (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) cv_m)
                         (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
          (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                (cv$Pair (cv$Num 10)
                   (cv$Pair (cv_fst (cv_snd cv_v))
                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0))))
                (cv$Pair (cv$Num 1)
                   (cv$Pair (cv_fst (cv_snd cv_v))
                      (cv$Pair (cv_flat_to_clos_compile_alt cv_m (cv_fst (cv_snd (cv_snd cv_v))))
                         (cv$Pair (cv_flat_to_clos_compile_alt cv_m (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv_flat_to_clos_compile_alt cv_m (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
             (let
                cv0 = cv_flat_to_clos_dest_nop (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))
              in
                cv_if (cv_ispair cv0) (cv_flat_to_clos_compile_alt cv_m (cv_snd cv0))
                  (cv_flat_to_clos_compile_op (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v)))
                     (cv_flat_to_clos_compile_alts cv_m (cv_REVERSE (cv_snd (cv_snd (cv_snd cv_v)))))))))
       (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
                (cv$Pair (cv$Num 8)
                   (cv$Pair (cv_fst (cv_snd cv_v))
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 1)
                               (cv_flat_to_clos_compile_alt
                                  (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_v)))) cv_m)
                                  (cv_snd (cv_snd (cv_snd cv_v)))))))))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv_fst (cv_snd cv_v)) (cv_findi (cv$Pair (cv$Num 1) (cv_snd (cv_snd cv_v))) cv_m))))
             (let
                cv0 =
                  cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))
                       (cv_flatLang_encode_ctor_tag (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))
                          (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))) (cv$Num 0)) (cv$Num 0)
              in
                cv_flat_to_clos_SmartCons (cv_fst (cv_snd cv_v)) cv0
                  (cv_flat_to_clos_compile_alts cv_m (cv_REVERSE (cv_snd (cv_snd (cv_snd cv_v)))))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
                (cv_flat_to_clos_compile_lit (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))
                (let
                   cv0 = cv_flat_to_clos_dest_pat (cv_snd (cv_snd (cv_snd cv_v)))
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_flat_to_clos_compile_alt cv_m (cv_fst (cv_snd (cv_snd cv_v))))
                                 (cv_flat_to_clos_compile_alt (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv0))) cv_m)
                                    (cv_snd (cv_snd cv0)))))) (cv$Num 0))
                     (cv_flat_to_clos_compile_alt cv_m (cv_fst (cv_snd (cv_snd cv_v))))))
             (cv_if (cv_ispair cv_v)
                (cv$Pair (cv$Num 3)
                   (cv$Pair (cv_fst (cv_snd cv_v)) (cv_flat_to_clos_compile_alt cv_m (cv_snd (cv_snd cv_v)))))
                (cv$Num 0))))) ∧
  ∀cv_v cv_m.
    cv_flat_to_clos_compile_lets_alt cv_m cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_ispair (cv_snd (cv_fst cv_v)))
            (cv$Pair
               (cv$Pair (cv$Num 1)
                  (cv_flat_to_clos_compile_alt (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_fst cv_v)))) cv_m)
                     (cv_snd (cv_snd (cv_fst cv_v))))) (cv_flat_to_clos_compile_lets_alt cv_m (cv_snd cv_v))) (cv$Num 0))
         (cv$Num 0)) (cv$Num 0) -/
mutual
def cv_flat_to_clos_compile_alts : cv → cv → cv
  | cv_m, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      cv.Pair (cv_flat_to_clos_compile_alt cv_m (cv_fst cv_v)) (cv_flat_to_clos_compile_alts cv_m (cv_snd cv_v))
    else cv.Num 0
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_flat_to_clos_compile_alt : cv → cv → cv
  | cv_m, cv_v =>
    if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 10) (cv_fst cv_v)) then
            cv.Pair (cv.Num 2)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv.Pair (cv_flat_to_clos_compile_alt cv_m (cv_snd (cv_snd cv_v))) (cv.Num 0))
                  (cv.Pair (cv.Num 5)
                    (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Num 0)))))))
          else
            let cv0 := cv_APPEND (cv_MAP_lam_SOME_FST (cv_fst (cv_snd (cv_snd cv_v)))) cv_m;
            cv.Pair (cv.Num 9)
              (cv.Pair (cv_MAP_lam_join_strings_FST (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv_flat_to_clos_compile_lets_alt cv0 (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv_flat_to_clos_compile_alt cv0 (cv_snd (cv_snd (cv_snd cv_v))))))))
        else
          cv.Pair (cv.Num 2)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv.Pair (cv_flat_to_clos_compile_alt cv_m (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0))
                (cv_flat_to_clos_compile_alt (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) cv_m)
                  (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
      else
        if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
            cv.Pair (cv.Num 10)
              (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0)))
          else
            cv.Pair (cv.Num 1)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_flat_to_clos_compile_alt cv_m (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv.Pair (cv_flat_to_clos_compile_alt cv_m (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_flat_to_clos_compile_alt cv_m (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
        else
          let cv0 := cv_flat_to_clos_dest_nop (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)));
          if h : c2b (cv_ispair cv0) then cv_flat_to_clos_compile_alt cv_m (cv_snd cv0)
          else
            cv_flat_to_clos_compile_op (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v)))
              (cv_flat_to_clos_compile_alts cv_m (cv_REVERSE (cv_snd (cv_snd (cv_snd cv_v)))))
    else
      if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
            cv.Pair (cv.Num 8)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 1)
                      (cv_flat_to_clos_compile_alt (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_v)))) cv_m)
                        (cv_snd (cv_snd (cv_snd cv_v))))))))
          else
            cv.Pair (cv.Num 0)
              (cv.Pair (cv_fst (cv_snd cv_v)) (cv_findi (cv.Pair (cv.Num 1) (cv_snd (cv_snd cv_v))) cv_m))
        else
          let cv0 :=
            cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
              (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))
                (cv_flatLang_encode_ctor_tag (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))
                  (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))))
                (cv.Num 0))
              (cv.Num 0);
          cv_flat_to_clos_SmartCons (cv_fst (cv_snd cv_v)) cv0
            (cv_flat_to_clos_compile_alts cv_m (cv_REVERSE (cv_snd (cv_snd (cv_snd cv_v)))))
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
            cv_flat_to_clos_compile_lit (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))
          else
            let cv0 := cv_flat_to_clos_dest_pat (cv_snd (cv_snd (cv_snd cv_v)));
            if h : c2b (cv_ispair cv0) then
              if h : c2b (cv_ispair (cv_snd cv0)) then
                cv.Pair (cv.Num 4)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_flat_to_clos_compile_alt cv_m (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv_flat_to_clos_compile_alt (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv0))) cv_m)
                        (cv_snd (cv_snd cv0)))))
              else cv.Num 0
            else cv_flat_to_clos_compile_alt cv_m (cv_fst (cv_snd (cv_snd cv_v)))
        else
          if h : c2b (cv_ispair cv_v) then
            cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_flat_to_clos_compile_alt cv_m (cv_snd (cv_snd cv_v))))
          else cv.Num 0
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_flat_to_clos_compile_lets_alt : cv → cv → cv
  | cv_m, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        if h : c2b (cv_ispair (cv_snd (cv_fst cv_v))) then
          cv.Pair
            (cv.Pair (cv.Num 1)
              (cv_flat_to_clos_compile_alt (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_fst cv_v)))) cv_m)
                (cv_snd (cv_snd (cv_fst cv_v)))))
            (cv_flat_to_clos_compile_lets_alt cv_m (cv_snd cv_v))
        else cv.Num 0
      else cv.Num 0
    else cv.Num 0
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_m cv_xs. cv_flat_to_clos_compile cv_m cv_xs = cv_flat_to_clos_compile_alts cv_m cv_xs -/
def cv_flat_to_clos_compile (cv_m : cv) (cv_xs : cv) : cv := cv_flat_to_clos_compile_alts cv_m cv_xs

/- HOL4: (∀cv_v.
     cv_closLang_has_install cv_v =
     cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
                (cv_if (cv_eq (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 7)) (cv$Num 1)
                   (cv_closLang_has_install_list (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv_if (cv_closLang_has_install_list (cv_map_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                   (cv$Num 1) (cv_closLang_has_install (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
             (cv_closLang_has_install (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
                (cv_if (cv_closLang_has_install (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 1)
                   (cv_closLang_has_install_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                (cv_closLang_has_install_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
             (cv_closLang_has_install (cv_snd (cv_snd cv_v)))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
                (cv_if (cv_closLang_has_install (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 1)
                   (cv_closLang_has_install (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv_closLang_has_install (cv_snd (cv_snd cv_v))))
             (cv_if (cv_closLang_has_install (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 1)
                (cv_closLang_has_install_list (cv_fst (cv_snd (cv_snd cv_v))))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv_if (cv_closLang_has_install (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 1)
                (cv_if (cv_closLang_has_install (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 1)
                   (cv_closLang_has_install (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) (cv$Num 0)))) ∧
  ∀cv_v.
    cv_closLang_has_install_list cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_closLang_has_install (cv_fst cv_v)) (cv$Num 1) (cv_closLang_has_install_list (cv_snd cv_v))) (cv$Num 0) -/
mutual
def cv_closLang_has_install (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 8) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 9) (cv_fst cv_v))
          (cv_if (cv_eq (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 7)) (cv.Num 1)
            (cv_closLang_has_install_list (cv_snd (cv_snd (cv_snd cv_v)))))
          (cv_if (cv_closLang_has_install_list (cv_map_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
            (cv.Num 1) (cv_closLang_has_install (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
        (cv_closLang_has_install (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
          (cv_if (cv_closLang_has_install (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 1)
            (cv_closLang_has_install_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
          (cv_closLang_has_install_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
        (cv_closLang_has_install (cv_snd (cv_snd cv_v)))))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
          (cv_if (cv_closLang_has_install (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 1)
            (cv_closLang_has_install (cv_snd (cv_snd (cv_snd cv_v)))))
          (cv_closLang_has_install (cv_snd (cv_snd cv_v))))
        (cv_if (cv_closLang_has_install (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 1)
          (cv_closLang_has_install_list (cv_fst (cv_snd (cv_snd cv_v))))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv_if (cv_closLang_has_install (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 1)
          (cv_if (cv_closLang_has_install (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 1)
            (cv_closLang_has_install (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
        (cv.Num 0)))
def cv_closLang_has_install_list (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_closLang_has_install (cv_fst cv_v)) (cv.Num 1) (cv_closLang_has_install_list (cv_snd cv_v))) (cv.Num 0)
end

/- HOL4: ∀cv.
    cv_clos_interp_clos_interp_el cv =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv$Num 3)
         (cv$Pair
            (cv$Pair (cv$Num 10)
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 16) (cv$Pair (cv$Num 1) (cv$Num 0))))
                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 1))) (cv$Num 0)))))
            (cv$Pair
               (cv$Pair (cv$Num 10)
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv$Num 0)))
                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))) (cv$Num 0)))))
               (cv$Pair (cv$Num 7)
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair
                           (cv$Pair (cv$Num 7)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 2)))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 10)
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 2))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 10)
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 1)))
                                                               (cv$Num 0))))
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 1)))
                                                         (cv$Num 0)))))) (cv$Num 0))))))
                           (cv$Pair
                              (cv$Pair (cv$Num 10)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv$Num 1)))
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))) (cv$Num 0)))))
                              (cv$Num 0))))))))) -/
def cv_clos_interp_clos_interp_el (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 1)
    (HOL.cv.Pair (HOL.cv.Num 3)
      (HOL.cv.Pair
        (HOL.cv.Pair (HOL.cv.Num 10)
          (HOL.cv.Pair (HOL.cv.Num 3)
            (HOL.cv.Pair
              (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 16) (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 0))))
              (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 1))) (HOL.cv.Num 0)))))
        (HOL.cv.Pair
          (HOL.cv.Pair (HOL.cv.Num 10)
            (HOL.cv.Pair (HOL.cv.Num 3)
              (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 0)))
                (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 0))) (HOL.cv.Num 0)))))
          (HOL.cv.Pair (HOL.cv.Num 7)
            (HOL.cv.Pair (HOL.cv.Num 3)
              (HOL.cv.Pair (HOL.cv.Num 0)
                (HOL.cv.Pair
                  (HOL.cv.Pair (HOL.cv.Num 7)
                    (HOL.cv.Pair (HOL.cv.Num 3)
                      (HOL.cv.Pair (HOL.cv.Num 0)
                        (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 2)))
                          (HOL.cv.Pair
                            (HOL.cv.Pair (HOL.cv.Num 10)
                              (HOL.cv.Pair (HOL.cv.Num 3)
                                (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Num 2))
                                  (HOL.cv.Pair
                                    (HOL.cv.Pair (HOL.cv.Num 10)
                                      (HOL.cv.Pair (HOL.cv.Num 3)
                                        (HOL.cv.Pair
                                          (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1)))
                                          (HOL.cv.Num 0))))
                                    (HOL.cv.Pair
                                      (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 1)))
                                      (HOL.cv.Num 0))))))
                            (HOL.cv.Num 0))))))
                  (HOL.cv.Pair
                    (HOL.cv.Pair (HOL.cv.Num 10)
                      (HOL.cv.Pair (HOL.cv.Num 3)
                        (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 1)))
                          (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 0)))
                            (HOL.cv.Num 0)))))
                    (HOL.cv.Num 0)))))))))

/- HOL4: ∀cv.
    cv_clos_interp_clos_interp_rev cv =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv$Num 3)
         (cv$Pair
            (cv$Pair (cv$Num 10)
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 3) (cv$Num 0)))
                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 1))) (cv$Num 0)))))
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))
               (cv$Pair (cv$Num 7)
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair
                           (cv$Pair (cv$Num 7)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 2)))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 10)
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv$Num 1)))
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 1)))
                                                      (cv$Num 0))))) (cv$Num 0))))))
                           (cv$Pair
                              (cv$Pair (cv$Num 10)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv$Num 0)))
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 10)
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv$Num 0)))
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 1)))
                                                         (cv$Num 0))))) (cv$Num 0)))))) (cv$Num 0))))))))) -/
def cv_clos_interp_clos_interp_rev (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 1)
    (HOL.cv.Pair (HOL.cv.Num 3)
      (HOL.cv.Pair
        (HOL.cv.Pair (HOL.cv.Num 10)
          (HOL.cv.Pair (HOL.cv.Num 3)
            (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 0)))
              (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 1))) (HOL.cv.Num 0)))))
        (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 0)))
          (HOL.cv.Pair (HOL.cv.Num 7)
            (HOL.cv.Pair (HOL.cv.Num 3)
              (HOL.cv.Pair (HOL.cv.Num 0)
                (HOL.cv.Pair
                  (HOL.cv.Pair (HOL.cv.Num 7)
                    (HOL.cv.Pair (HOL.cv.Num 3)
                      (HOL.cv.Pair (HOL.cv.Num 0)
                        (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 2)))
                          (HOL.cv.Pair
                            (HOL.cv.Pair (HOL.cv.Num 10)
                              (HOL.cv.Pair (HOL.cv.Num 3)
                                (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 1)))
                                  (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 1)))
                                    (HOL.cv.Num 0)))))
                            (HOL.cv.Num 0))))))
                  (HOL.cv.Pair
                    (HOL.cv.Pair (HOL.cv.Num 10)
                      (HOL.cv.Pair (HOL.cv.Num 3)
                        (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                          (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 0)))
                            (HOL.cv.Pair
                              (HOL.cv.Pair (HOL.cv.Num 10)
                                (HOL.cv.Pair (HOL.cv.Num 3)
                                  (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 0)))
                                    (HOL.cv.Pair
                                      (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Num 1)))
                                      (HOL.cv.Num 0)))))
                              (HOL.cv.Num 0))))))
                    (HOL.cv.Num 0)))))))))

end to_data_cv
