import CakeML.CvTranslator.Generated.ToDataCv1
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


/- HOL4: ∀cv_acc cv_v.
    cv_source_dce_free_vars_dec cv_acc cv_v =
    cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) cv_acc
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) cv_acc
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
            (cv_free_vars_alt_funs (cv_map_fst (cv_snd (cv_snd cv_v))) cv_acc (cv_snd (cv_snd cv_v)))
            (cv_if (cv_ispair cv_v) (cv_free_vars_alt (cv$Num 0) cv_acc (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)))) -/
def cv_source_dce_free_vars_dec (cv_acc : cv) (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) (cv_fst cv_v)) cv_acc
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) cv_acc
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv_free_vars_alt_funs (cv_map_fst (cv_snd (cv_snd cv_v))) cv_acc (cv_snd (cv_snd cv_v)))
        (cv_if (cv_ispair cv_v) (cv_free_vars_alt (cv.Num 0) cv_acc (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))))

/- HOL4: ∀cv_used cv_d.
    cv_source_dce_update_names cv_used cv_d =
    cv_source_dce_free_vars_dec (cv_source_dce_delete_names cv_used (cv_source_dce_dec_binds cv_d)) cv_d -/
def cv_source_dce_update_names (cv_used : cv) (cv_d : cv) : cv :=
  cv_source_dce_free_vars_dec (cv_source_dce_delete_names cv_used (cv_source_dce_dec_binds cv_d)) cv_d

/- HOL4: (∀cv_v cv_used.
     cv_source_dce_dce_decs cv_used cv_v =
     cv_if (cv_ispair cv_v)
       (let
          cv0 = cv_source_dce_dce_decs cv_used (cv_snd cv_v)
        in
          cv_if (cv_ispair cv0)
            (let
               cv1 = cv_source_dce_dce_dec (cv_snd cv0) (cv_fst cv_v)
             in
               cv_if (cv_ispair cv1) (cv$Pair (cv_misc_SmartAppend (cv_fst cv1) (cv_fst cv0)) (cv_snd cv1)) (cv$Num 0))
            (cv$Num 0)) (cv$Pair (cv$Num 2) cv_used)) ∧
  ∀cv_v cv_used.
    cv_source_dce_dce_dec cv_used cv_v =
    cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
               (cv_if
                  (cv_source_dce_can_remove cv_used
                     (cv$Pair (cv$Num 8) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                  (cv$Pair (cv$Num 2) cv_used)
                  (cv$Pair
                     (cv$Pair (cv$Num 0)
                        (cv$Pair
                           (cv_source_dce_prune_dec cv_used
                              (cv$Pair (cv$Num 8) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))) (cv$Num 0)))
                     (cv_source_dce_update_names cv_used
                        (cv$Pair (cv$Num 8) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))))
               (cv_if (cv_source_dce_can_remove cv_used (cv$Pair (cv$Num 7) (cv_snd cv_v))) (cv$Pair (cv$Num 2) cv_used)
                  (cv$Pair
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv_source_dce_prune_dec cv_used (cv$Pair (cv$Num 7) (cv_snd cv_v))) (cv$Num 0)))
                     (cv_source_dce_update_names cv_used (cv$Pair (cv$Num 7) (cv_snd cv_v))))))
            (let
               cv0 = cv_source_dce_dce_decs cv_used (cv_snd (cv_snd cv_v))
             in
               cv_if (cv_ispair cv0)
                 (let
                    cv1 = cv_source_dce_dce_decs (cv_snd cv0) (cv_fst (cv_snd cv_v))
                  in
                    cv_if (cv_ispair cv1)
                      (let
                         cv2 = cv_misc_append (cv_fst cv1)
                       in
                         cv_if (cv_NULL cv2) (cv$Pair (cv_fst cv0) (cv_snd cv0))
                           (cv$Pair
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair cv2 (cv_misc_append (cv_fst cv0)))) (cv$Num 0)))
                              (cv_source_dce_union_names cv_used (cv_snd cv1)))) (cv$Num 0)) (cv$Num 0)))
         (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
            (let
               cv0 =
                 cv_source_dce_dce_decs (cv_source_dce_strip_mod (cv_fst (cv_snd cv_v)) cv_used) (cv_snd (cv_snd cv_v))
             in
               cv_if (cv_ispair cv0)
                 (let
                    cv1 = cv_misc_append (cv_fst cv0)
                  in
                    cv_if (cv_NULL cv1)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Num 0))) (cv$Num 0)))
                         cv_used)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) cv1)) (cv$Num 0)))
                         (cv_source_dce_union_names cv_used (cv_snd cv0)))) (cv$Num 0))
            (cv_if
               (cv_source_dce_can_remove cv_used
                  (cv$Pair (cv$Num 4)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
               (cv$Pair (cv$Num 2) cv_used)
               (cv$Pair
                  (cv$Pair (cv$Num 0)
                     (cv$Pair
                        (cv_source_dce_prune_dec cv_used
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv_fst (cv_snd cv_v))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))) (cv$Num 0)))
                  (cv_source_dce_update_names cv_used
                     (cv$Pair (cv$Num 4)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))))))
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_if
               (cv_source_dce_can_remove cv_used
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
               (cv$Pair (cv$Num 2) cv_used)
               (cv$Pair
                  (cv$Pair (cv$Num 0)
                     (cv$Pair
                        (cv_source_dce_prune_dec cv_used
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv_fst (cv_snd cv_v))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))) (cv$Num 0)))
                  (cv_source_dce_update_names cv_used
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
            (cv_if
               (cv_source_dce_can_remove cv_used
                  (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
               (cv$Pair (cv$Num 2) cv_used)
               (cv$Pair
                  (cv$Pair (cv$Num 0)
                     (cv$Pair
                        (cv_source_dce_prune_dec cv_used
                           (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))) (cv$Num 0)))
                  (cv_source_dce_update_names cv_used
                     (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
            (cv_if
               (cv_source_dce_can_remove cv_used
                  (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
               (cv$Pair (cv$Num 2) cv_used)
               (cv$Pair
                  (cv$Pair (cv$Num 0)
                     (cv$Pair
                        (cv_source_dce_prune_dec cv_used
                           (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))) (cv$Num 0)))
                  (cv_source_dce_update_names cv_used
                     (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))))
            (cv_if (cv_ispair cv_v)
               (cv_if
                  (cv_source_dce_can_remove cv_used
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                  (cv$Pair (cv$Num 2) cv_used)
                  (cv$Pair
                     (cv$Pair (cv$Num 0)
                        (cv$Pair
                           (cv_source_dce_prune_dec cv_used
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv_fst (cv_snd cv_v))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                           (cv$Num 0)))
                     (cv_source_dce_update_names cv_used
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))) (cv$Num 0)))) -/
mutual
def cv_source_dce_dce_decs : cv → cv → cv
  | cv_used, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      let cv0 := cv_source_dce_dce_decs cv_used (cv_snd cv_v);
      if h : c2b (cv_ispair cv0) then
        let cv1 := cv_source_dce_dce_dec (cv_snd cv0) (cv_fst cv_v);
        cv_if (cv_ispair cv1) (cv.Pair (cv_misc_SmartAppend (cv_fst cv1) (cv_fst cv0)) (cv_snd cv1)) (cv.Num 0)
      else cv.Num 0
    else cv.Pair (cv.Num 2) cv_used
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_source_dce_dce_dec : cv → cv → cv
  | cv_used, cv_v =>
    if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
          cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
            (cv_if
              (cv_source_dce_can_remove cv_used
                (cv.Pair (cv.Num 8) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
              (cv.Pair (cv.Num 2) cv_used)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair
                    (cv_source_dce_prune_dec cv_used
                      (cv.Pair (cv.Num 8) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                    (cv.Num 0)))
                (cv_source_dce_update_names cv_used
                  (cv.Pair (cv.Num 8) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))))
            (cv_if (cv_source_dce_can_remove cv_used (cv.Pair (cv.Num 7) (cv_snd cv_v))) (cv.Pair (cv.Num 2) cv_used)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv_source_dce_prune_dec cv_used (cv.Pair (cv.Num 7) (cv_snd cv_v))) (cv.Num 0)))
                (cv_source_dce_update_names cv_used (cv.Pair (cv.Num 7) (cv_snd cv_v)))))
        else
          let cv0 := cv_source_dce_dce_decs cv_used (cv_snd (cv_snd cv_v));
          if h : c2b (cv_ispair cv0) then
            let cv1 := cv_source_dce_dce_decs (cv_snd cv0) (cv_fst (cv_snd cv_v));
            cv_if (cv_ispair cv1)
              (let cv2 := cv_misc_append (cv_fst cv1);
              cv_if (cv_NULL cv2) (cv.Pair (cv_fst cv0) (cv_snd cv0))
                (cv.Pair
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair cv2 (cv_misc_append (cv_fst cv0)))) (cv.Num 0)))
                  (cv_source_dce_union_names cv_used (cv_snd cv1))))
              (cv.Num 0)
          else cv.Num 0
      else
        if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
          let cv0 :=
            cv_source_dce_dce_decs (cv_source_dce_strip_mod (cv_fst (cv_snd cv_v)) cv_used) (cv_snd (cv_snd cv_v));
          cv_if (cv_ispair cv0)
            (let cv1 := cv_misc_append (cv_fst cv0);
            cv_if (cv_NULL cv1)
              (cv.Pair
                (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Num 0))) (cv.Num 0)))
                cv_used)
              (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) cv1)) (cv.Num 0)))
                (cv_source_dce_union_names cv_used (cv_snd cv0))))
            (cv.Num 0)
        else
          cv_if
            (cv_source_dce_can_remove cv_used
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
            (cv.Pair (cv.Num 2) cv_used)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair
                  (cv_source_dce_prune_dec cv_used
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv_fst (cv_snd cv_v))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                  (cv.Num 0)))
              (cv_source_dce_update_names cv_used
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
    else
      cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
          (cv_if
            (cv_source_dce_can_remove cv_used
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
            (cv.Pair (cv.Num 2) cv_used)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair
                  (cv_source_dce_prune_dec cv_used
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv_fst (cv_snd cv_v))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                  (cv.Num 0)))
              (cv_source_dce_update_names cv_used
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
          (cv_if
            (cv_source_dce_can_remove cv_used
              (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
            (cv.Pair (cv.Num 2) cv_used)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair
                  (cv_source_dce_prune_dec cv_used
                    (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                  (cv.Num 0)))
              (cv_source_dce_update_names cv_used
                (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))))
        (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
          (cv_if
            (cv_source_dce_can_remove cv_used
              (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
            (cv.Pair (cv.Num 2) cv_used)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair
                  (cv_source_dce_prune_dec cv_used
                    (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                  (cv.Num 0)))
              (cv_source_dce_update_names cv_used
                (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))))
          (cv_if (cv_ispair cv_v)
            (cv_if
              (cv_source_dce_can_remove cv_used
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
              (cv.Pair (cv.Num 2) cv_used)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair
                    (cv_source_dce_prune_dec cv_used
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv_fst (cv_snd cv_v))
                          (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                    (cv.Num 0)))
                (cv_source_dce_update_names cv_used
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))))
            (cv.Num 0)))
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: (∀cv_v.
     cv_source_dce_has_Denv_dec cv_v =
     cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v)) (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v)) (cv$Num 0) (cv$Num 1))
             (cv_if (cv_source_dce_has_Denv_decs (cv_fst (cv_snd cv_v))) (cv$Num 1)
                (cv_source_dce_has_Denv_decs (cv_snd (cv_snd cv_v)))))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv_source_dce_has_Denv_decs (cv_snd (cv_snd cv_v))) (cv$Num 0)))
       (cv$Num 0)) ∧
  ∀cv_v.
    cv_source_dce_has_Denv_decs cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_source_dce_has_Denv_dec (cv_fst cv_v)) (cv$Num 1) (cv_source_dce_has_Denv_decs (cv_snd cv_v)))
      (cv$Num 0) -/
mutual
def cv_source_dce_has_Denv_dec (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v)) (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v)) (cv.Num 0) (cv.Num 1))
        (cv_if (cv_source_dce_has_Denv_decs (cv_fst (cv_snd cv_v))) (cv.Num 1)
          (cv_source_dce_has_Denv_decs (cv_snd (cv_snd cv_v)))))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv_source_dce_has_Denv_decs (cv_snd (cv_snd cv_v))) (cv.Num 0)))
    (cv.Num 0)
def cv_source_dce_has_Denv_decs (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_source_dce_has_Denv_dec (cv_fst cv_v)) (cv.Num 1) (cv_source_dce_has_Denv_decs (cv_snd cv_v))) (cv.Num 0)
end

/- HOL4: (∀cv_v.
     cv_no_Open_alt cv_v =
     cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 13) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 14) (cv_fst cv_v)) (cv_no_Open_alt (cv_fst (cv_snd cv_v))) (cv$Num 0))
             (cv_no_Open_alt (cv_fst (cv_snd cv_v))))
          (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
                (cv_if (cv_no_Open_alt (cv_snd (cv_snd cv_v))) (cv_no_Open_funs (cv_fst (cv_snd cv_v))) (cv$Num 0))
                (cv_if (cv_no_Open_alt (cv_fst (cv_snd (cv_snd cv_v)))) (cv_no_Open_alt (cv_snd (cv_snd (cv_snd cv_v))))
                   (cv$Num 0)))
             (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                (cv_if (cv_no_Open_alt (cv_fst (cv_snd cv_v))) (cv_no_Open_pes (cv_snd (cv_snd cv_v))) (cv$Num 0))
                (cv_if (cv_no_Open_alt (cv_fst (cv_snd cv_v)))
                   (cv_if (cv_no_Open_alt (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv_no_Open_alt (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)) (cv$Num 0)))))
       (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
                (cv_if (cv_no_Open_alt (cv_fst (cv_snd (cv_snd cv_v)))) (cv_no_Open_alt (cv_snd (cv_snd (cv_snd cv_v))))
                   (cv$Num 0)) (cv_no_Open_list (cv_snd (cv_snd cv_v))))
             (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv_no_Open_alt (cv_snd (cv_snd cv_v))) (cv$Num 1)))
          (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv_no_Open_list (cv_snd (cv_snd cv_v))) (cv$Num 1))
             (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
                (cv_if (cv_no_Open_alt (cv_fst (cv_snd cv_v))) (cv_no_Open_pes (cv_snd (cv_snd cv_v))) (cv$Num 0))
                (cv_if (cv_ispair cv_v) (cv_no_Open_alt (cv_snd cv_v)) (cv$Num 0)))))) ∧
  (∀cv_v.
     cv_no_Open_list cv_v =
     cv_if (cv_ispair cv_v) (cv_if (cv_no_Open_alt (cv_fst cv_v)) (cv_no_Open_list (cv_snd cv_v)) (cv$Num 0)) (cv$Num 1)) ∧
  (∀cv_v.
     cv_no_Open_pes cv_v =
     cv_if (cv_ispair cv_v)
       (cv_if (cv_ispair (cv_fst cv_v))
          (cv_if (cv_no_Open_alt (cv_snd (cv_fst cv_v))) (cv_no_Open_pes (cv_snd cv_v)) (cv$Num 0)) (cv$Num 0))
       (cv$Num 1)) ∧
  ∀cv_v.
    cv_no_Open_funs cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_ispair (cv_snd (cv_fst cv_v)))
            (cv_if (cv_no_Open_alt (cv_snd (cv_snd (cv_fst cv_v)))) (cv_no_Open_funs (cv_snd cv_v)) (cv$Num 0))
            (cv$Num 0)) (cv$Num 0)) (cv$Num 1) -/
mutual
def cv_no_Open_alt : cv → cv
  | cv_v =>
    if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 11) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 13) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 14) (cv_fst cv_v)) then cv_no_Open_alt (cv_fst (cv_snd cv_v)) else cv.Num 0
        else cv_no_Open_alt (cv_fst (cv_snd cv_v))
      else
        if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 10) (cv_fst cv_v)) then
            if h : c2b (cv_no_Open_alt (cv_snd (cv_snd cv_v))) then cv_no_Open_funs (cv_fst (cv_snd cv_v)) else cv.Num 0
          else
            if h : c2b (cv_no_Open_alt (cv_fst (cv_snd (cv_snd cv_v)))) then
              cv_no_Open_alt (cv_snd (cv_snd (cv_snd cv_v)))
            else cv.Num 0
        else
          if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
            if h : c2b (cv_no_Open_alt (cv_fst (cv_snd cv_v))) then cv_no_Open_pes (cv_snd (cv_snd cv_v)) else cv.Num 0
          else
            if h : c2b (cv_no_Open_alt (cv_fst (cv_snd cv_v))) then
              if h : c2b (cv_no_Open_alt (cv_fst (cv_snd (cv_snd cv_v)))) then
                cv_no_Open_alt (cv_snd (cv_snd (cv_snd cv_v)))
              else cv.Num 0
            else cv.Num 0
    else
      if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
            if h : c2b (cv_no_Open_alt (cv_fst (cv_snd (cv_snd cv_v)))) then
              cv_no_Open_alt (cv_snd (cv_snd (cv_snd cv_v)))
            else cv.Num 0
          else cv_no_Open_list (cv_snd (cv_snd cv_v))
        else if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then cv_no_Open_alt (cv_snd (cv_snd cv_v)) else cv.Num 1
      else
        if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then cv_no_Open_list (cv_snd (cv_snd cv_v)) else cv.Num 1
        else
          if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
            if h : c2b (cv_no_Open_alt (cv_fst (cv_snd cv_v))) then cv_no_Open_pes (cv_snd (cv_snd cv_v)) else cv.Num 0
          else if h : c2b (cv_ispair cv_v) then cv_no_Open_alt (cv_snd cv_v) else cv.Num 0
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_no_Open_list : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_no_Open_alt (cv_fst cv_v)) then cv_no_Open_list (cv_snd cv_v) else cv.Num 0
    else cv.Num 1
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_no_Open_pes : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        if h : c2b (cv_no_Open_alt (cv_snd (cv_fst cv_v))) then cv_no_Open_pes (cv_snd cv_v) else cv.Num 0
      else cv.Num 0
    else cv.Num 1
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_no_Open_funs : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        if h : c2b (cv_ispair (cv_snd (cv_fst cv_v))) then
          if h : c2b (cv_no_Open_alt (cv_snd (cv_snd (cv_fst cv_v)))) then cv_no_Open_funs (cv_snd cv_v) else cv.Num 0
        else cv.Num 0
      else cv.Num 0
    else cv.Num 1
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: (∀cv_v.
     cv_source_dce_open_free_dec cv_v =
     cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v)) (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v)) (cv$Num 0) (cv$Num 1))
             (cv_if (cv_source_dce_open_free_decs (cv_fst (cv_snd cv_v)))
                (cv_source_dce_open_free_decs (cv_snd (cv_snd cv_v))) (cv$Num 0)))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv_source_dce_open_free_decs (cv_snd (cv_snd cv_v))) (cv$Num 1)))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv$Num 1)
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv_no_Open_funs (cv_snd (cv_snd cv_v)))
             (cv_if (cv_ispair cv_v) (cv_no_Open_alt (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))))) ∧
  ∀cv_v.
    cv_source_dce_open_free_decs cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_source_dce_open_free_dec (cv_fst cv_v)) (cv_source_dce_open_free_decs (cv_snd cv_v)) (cv$Num 0))
      (cv$Num 1) -/
mutual
def cv_source_dce_open_free_dec (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v)) (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v)) (cv.Num 0) (cv.Num 1))
        (cv_if (cv_source_dce_open_free_decs (cv_fst (cv_snd cv_v)))
          (cv_source_dce_open_free_decs (cv_snd (cv_snd cv_v))) (cv.Num 0)))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv_source_dce_open_free_decs (cv_snd (cv_snd cv_v))) (cv.Num 1)))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv.Num 1)
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv_no_Open_funs (cv_snd (cv_snd cv_v)))
        (cv_if (cv_ispair cv_v) (cv_no_Open_alt (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))))
def cv_source_dce_open_free_decs (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_source_dce_open_free_dec (cv_fst cv_v)) (cv_source_dce_open_free_decs (cv_snd cv_v)) (cv.Num 0))
    (cv.Num 1)
end

/- HOL4: ∀cv_ds.
    cv_source_dce_compile_decs cv_ds =
    cv_if (cv_sub (cv$Num 1) (cv_source_dce_open_free_decs cv_ds)) cv_ds
      (let
         cv0 = cv_misc_append (cv_fst (cv_source_dce_dce_decs (cv_source_dce_empty_names (cv$Num 0)) cv_ds))
       in
         cv_if (cv_source_dce_has_Denv_decs cv0) cv_ds cv0) -/
def cv_source_dce_compile_decs (cv_ds : cv) : cv :=
  cv_if (cv_sub (cv.Num 1) (cv_source_dce_open_free_decs cv_ds)) cv_ds
    (let cv0 := cv_misc_append (cv_fst (cv_source_dce_dce_decs (cv_source_dce_empty_names (cv.Num 0)) cv_ds));
    cv_if (cv_source_dce_has_Denv_decs cv0) cv_ds cv0)

/- HOL4: ∀cv_v.
    cv_source_let_dest_Let cv_v =
    cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v)) (cv$Num 0)
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv_fst (cv_snd cv_v))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))) (cv$Num 0)))
      (cv$Num 0) -/
def cv_source_let_dest_Let (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 11) (cv_fst cv_v)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 9) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 10) (cv_fst cv_v)) (cv.Num 0)
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
        (cv.Num 0)))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_source_let_dest_Letrec cv_v =
    cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
               (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) (cv$Num 0)) (cv$Num 0)))
      (cv$Num 0) -/
def cv_source_let_dest_Letrec (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 11) (cv_fst cv_v)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 9) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 10) (cv_fst cv_v))
          (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) (cv.Num 0))
        (cv.Num 0)))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_source_let_lift_let cv_v =
    cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) (cv$Num 0)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_ispair cv_v)
               (let
                  cv0 = cv_source_let_dest_Let (cv_snd (cv_snd (cv_snd cv_v)))
                in
                  cv_if (cv_ispair cv0)
                    (cv_if (cv_ispair (cv_snd cv0))
                       (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                          (cv_if (cv_ispair (cv_fst (cv_snd cv0)))
                             (cv$Pair (cv$Num 1)
                                (cv$Pair
                                   (cv$Pair (cv$Num 0)
                                      (cv$Pair (cv_fst (cv_snd cv_v))
                                         (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_snd cv0))))
                                            (cv_fst (cv_snd (cv_snd cv0))))))
                                   (cv$Pair (cv$Num 0)
                                      (cv$Pair (cv_fst (cv_snd cv_v))
                                         (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv0))))))))
                             (cv$Pair (cv$Num 1)
                                (cv$Pair
                                   (cv$Pair (cv$Num 0)
                                      (cv$Pair (cv_fst (cv_snd cv_v))
                                         (cv$Pair (cv$Num 0) (cv_fst (cv_snd (cv_snd cv0))))))
                                   (cv$Pair (cv$Num 0)
                                      (cv$Pair (cv_fst (cv_snd cv_v))
                                         (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv0)))))))))
                          (cv$Num 0)) (cv$Num 0))
                    (let
                       cv1 = cv_source_let_dest_Letrec (cv_snd (cv_snd (cv_snd cv_v)))
                     in
                       cv_if (cv_ispair cv1)
                         (cv_if (cv_ispair (cv_snd cv1))
                            (cv$Pair (cv$Num 1)
                               (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv1))))
                                  (cv$Pair (cv$Num 0)
                                     (cv$Pair (cv_fst (cv_snd cv_v))
                                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd cv1))))))) (cv$Num 0))
                         (cv$Num 0))) (cv$Num 0)))) -/
def cv_source_let_lift_let (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) (cv_fst cv_v)) (cv.Num 0)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Num 0)
        (cv_if (cv_ispair cv_v)
          (let cv0 := cv_source_let_dest_Let (cv_snd (cv_snd (cv_snd cv_v)));
          cv_if (cv_ispair cv0)
            (cv_if (cv_ispair (cv_snd cv0))
              (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                (cv_if (cv_ispair (cv_fst (cv_snd cv0)))
                  (cv.Pair (cv.Num 1)
                    (cv.Pair
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv_fst (cv_snd cv_v))
                          (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd cv0)))) (cv_fst (cv_snd (cv_snd cv0))))))
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv_fst (cv_snd cv_v))
                          (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv0))))))))
                  (cv.Pair (cv.Num 1)
                    (cv.Pair
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv.Num 0) (cv_fst (cv_snd (cv_snd cv0))))))
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv_fst (cv_snd cv_v))
                          (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv0)))))))))
                (cv.Num 0))
              (cv.Num 0))
            (let cv1 := cv_source_let_dest_Letrec (cv_snd (cv_snd (cv_snd cv_v)));
            cv_if (cv_ispair cv1)
              (cv_if (cv_ispair (cv_snd cv1))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv1))))
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv_fst (cv_snd cv_v))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd cv1)))))))
                (cv.Num 0))
              (cv.Num 0)))
          (cv.Num 0))))

/- HOL4: ∀cv_sofar cv_d.
    cv_source_let_lift_lets cv_sofar cv_d =
    (let
       cv0 = cv_source_let_lift_let cv_d
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_snd cv0))
            (cv_source_let_lift_lets (cv$Pair (cv_fst (cv_snd cv0)) cv_sofar) (cv_snd (cv_snd cv0))) (cv$Num 0))
         (cv_if (cv_ispair cv_sofar) (cv$Pair (cv$Num 1) (cv$Pair (cv_REVERSE cv_sofar) cv_d)) (cv$Num 0))) -/
/-- the loop of `cv_source_let_lift_lets`: the next arguments, or the result -/
def run_cv_source_let_lift_lets : (cv × cv) → (cv × cv) ⊕ cv
  | (cv_sofar, cv_d) =>
    let cv0 := cv_source_let_lift_let cv_d
    if c2b (cv_ispair cv0) then
      if c2b (cv_ispair (cv_snd cv0)) then
        .inl (cv.Pair (cv_fst (cv_snd cv0)) cv_sofar, cv_snd (cv_snd cv0))
      else
        .inr (cv.Num 0)
    else
      .inr (cv_if (cv_ispair cv_sofar) (cv.Pair (cv.Num 1) (cv.Pair (cv_REVERSE cv_sofar) cv_d)) (cv.Num 0))
def cv_source_let_lift_lets (cv_sofar cv_d : cv) : cv := TAILREC run_cv_source_let_lift_lets (cv_sofar, cv_d)

/- HOL4: ∀cv_v.
    cv_source_let_compile_decs cv_v =
    cv_if (cv_ispair cv_v)
      (let
         cv0 = cv_source_let_lift_lets (cv$Num 0) (cv_fst cv_v)
       in
         cv_if (cv_ispair cv0)
           (cv_if (cv_ispair (cv_snd cv0))
              (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv_fst (cv_snd cv0)) (cv$Pair (cv_snd (cv_snd cv0)) (cv$Num 0))))
                 (cv_source_let_compile_decs (cv_snd cv_v))) (cv$Num 0))
           (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst cv_v)))
              (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_fst cv_v)))
                 (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_fst cv_v)))
                    (cv$Pair (cv_fst cv_v) (cv_source_let_compile_decs (cv_snd cv_v)))
                    (cv$Pair
                       (cv$Pair (cv$Num 6)
                          (cv$Pair (cv_source_let_compile_decs (cv_fst (cv_snd (cv_fst cv_v))))
                             (cv_source_let_compile_decs (cv_snd (cv_snd (cv_fst cv_v))))))
                       (cv_source_let_compile_decs (cv_snd cv_v))))
                 (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_fst cv_v)))
                    (cv$Pair
                       (cv$Pair (cv$Num 5)
                          (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                             (cv_source_let_compile_decs (cv_snd (cv_snd (cv_fst cv_v))))))
                       (cv_source_let_compile_decs (cv_snd cv_v)))
                    (cv$Pair (cv_fst cv_v) (cv_source_let_compile_decs (cv_snd cv_v)))))
              (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst cv_v)))
                 (cv$Pair (cv_fst cv_v) (cv_source_let_compile_decs (cv_snd cv_v)))
                 (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst cv_v)))
                    (cv$Pair (cv_fst cv_v) (cv_source_let_compile_decs (cv_snd cv_v)))
                    (cv_if (cv_ispair (cv_fst cv_v)) (cv$Pair (cv_fst cv_v) (cv_source_let_compile_decs (cv_snd cv_v)))
                       (cv$Num 0)))))) (cv$Num 0) -/
def cv_source_let_compile_decs (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (let cv0 := cv_source_let_lift_lets (cv.Num 0) (cv_fst cv_v);
    cv_if (cv_ispair cv0)
      (cv_if (cv_ispair (cv_snd cv0))
        (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv_fst (cv_snd cv0)) (cv.Pair (cv_snd (cv_snd cv0)) (cv.Num 0))))
          (cv_source_let_compile_decs (cv_snd cv_v)))
        (cv.Num 0))
      (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst cv_v)))
        (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_fst cv_v)))
          (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_fst cv_v)))
            (cv.Pair (cv_fst cv_v) (cv_source_let_compile_decs (cv_snd cv_v)))
            (cv.Pair
              (cv.Pair (cv.Num 6)
                (cv.Pair (cv_source_let_compile_decs (cv_fst (cv_snd (cv_fst cv_v))))
                  (cv_source_let_compile_decs (cv_snd (cv_snd (cv_fst cv_v))))))
              (cv_source_let_compile_decs (cv_snd cv_v))))
          (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_fst cv_v)))
            (cv.Pair
              (cv.Pair (cv.Num 5)
                (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_source_let_compile_decs (cv_snd (cv_snd (cv_fst cv_v))))))
              (cv_source_let_compile_decs (cv_snd cv_v)))
            (cv.Pair (cv_fst cv_v) (cv_source_let_compile_decs (cv_snd cv_v)))))
        (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst cv_v)))
          (cv.Pair (cv_fst cv_v) (cv_source_let_compile_decs (cv_snd cv_v)))
          (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst cv_v)))
            (cv.Pair (cv_fst cv_v) (cv_source_let_compile_decs (cv_snd cv_v)))
            (cv_if (cv_ispair (cv_fst cv_v)) (cv.Pair (cv_fst cv_v) (cv_source_let_compile_decs (cv_snd cv_v)))
              (cv.Num 0))))))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_fun_heads cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_ispair (cv_snd (cv_fst cv_v)))
            (cv$Pair (cv$Pair (cv_fst (cv_fst cv_v)) (cv_fst (cv_snd (cv_fst cv_v)))) (cv_fun_heads (cv_snd cv_v)))
            (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_fun_heads (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv_if (cv_ispair (cv_snd (cv_fst cv_v)))
        (cv.Pair (cv.Pair (cv_fst (cv_fst cv_v)) (cv_fst (cv_snd (cv_fst cv_v)))) (cv_fun_heads (cv_snd cv_v)))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_fun_params cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_ispair (cv_snd (cv_fst cv_v)))
            (cv$Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_fun_params (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_fun_params (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv_if (cv_ispair (cv_snd (cv_fst cv_v))) (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_fun_params (cv_snd cv_v)))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_m cv_v.
    cv_fupdate_pairs cv_m cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_fupdate_pairs (cv_st_set cv_m (cv_mlstring_explode (cv_fst (cv_fst cv_v))) (cv_snd (cv_fst cv_v)))
            (cv_snd cv_v)) (cv$Num 0)) cv_m -/
def cv_fupdate_pairs (cv_m : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv_fupdate_pairs (cv_st_set cv_m (cv_mlstring_explode (cv_fst (cv_fst cv_v))) (cv_snd (cv_fst cv_v)))
        (cv_snd cv_v))
      (cv.Num 0))
    cv_m

/- HOL4: ∀cv_n.
    cv_source_lift_consts_make_name cv_n =
    cv_mlstring_strcat
      (cv$Pair (cv$Num 0)
         (cv$Pair (cv$Num 99)
            (cv$Pair (cv$Num 111)
               (cv$Pair (cv$Num 110)
                  (cv$Pair (cv$Num 115)
                     (cv$Pair (cv$Num 116)
                        (cv$Pair (cv$Num 97)
                           (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 95) (cv$Num 0)))))))))))
      (cv$Pair (cv$Num 0) (cv_REPLICATE cv_n (cv$Num 95))) -/
def cv_source_lift_consts_make_name (cv_n : cv) : cv :=
  cv_mlstring_strcat
    (cv.Pair (cv.Num 0)
      (cv.Pair (cv.Num 99)
        (cv.Pair (cv.Num 111)
          (cv.Pair (cv.Num 110)
            (cv.Pair (cv.Num 115)
              (cv.Pair (cv.Num 116)
                (cv.Pair (cv.Num 97)
                  (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 95) (cv.Num 0)))))))))))
    (cv.Pair (cv.Num 0) (cv_REPLICATE cv_n (cv.Num 95)))

/- HOL4: ∀cv_e cv_v.
    cv_source_lift_consts_emit_value cv_e cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (let
            cv0 = cv_source_lift_consts_make_name (cv_fst cv_v)
          in
            cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) cv0))
              (cv$Pair (cv_add (cv_fst cv_v) (cv$Num 1))
                 (cv$Pair
                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv$Num 1) cv0) cv_e)))
                       (cv_fst (cv_snd cv_v))) (cv_st_set (cv_snd (cv_snd cv_v)) (cv_mlstring_explode cv0) (cv$Num 0)))))
         (cv$Num 0)) (cv$Num 0) -/
def cv_source_lift_consts_emit_value (cv_e : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (let cv0 := cv_source_lift_consts_make_name (cv_fst cv_v);
      cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) cv0))
        (cv.Pair (cv_add (cv_fst cv_v) (cv.Num 1))
          (cv.Pair
            (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 1) cv0) cv_e)))
              (cv_fst (cv_snd cv_v)))
            (cv_st_set (cv_snd (cv_snd cv_v)) (cv_mlstring_explode cv0) (cv.Num 0)))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_b cv_r.
    cv_lift_finish cv_b cv_r =
    cv_if cv_b (cv_if (cv_ispair cv_r) (cv_source_lift_consts_emit_value (cv_fst cv_r) (cv_snd cv_r)) (cv$Num 0)) cv_r -/
def cv_lift_finish (cv_b : cv) (cv_r : cv) : cv :=
  cv_if cv_b (cv_if (cv_ispair cv_r) (cv_source_lift_consts_emit_value (cv_fst cv_r) (cv_snd cv_r)) (cv.Num 0)) cv_r

/- HOL4: ∀cv_v.
    cv_source_lift_consts_is_Fun cv_v =
    cv_if (cv_lt (cv$Num 7) (cv_fst cv_v)) (cv$Num 0)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv$Num 1) (cv$Num 0))) (cv$Num 0)) -/
def cv_source_lift_consts_is_Fun (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 7) (cv_fst cv_v)) (cv.Num 0)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v)) (cv.Num 0) (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv.Num 1) (cv.Num 0)))
      (cv.Num 0))

/- HOL4: ∀cv_e.
    cv_source_lift_consts_is_trivial cv_e =
    cv_if (cv_lt (cv$Num 7) (cv_fst cv_e)) (cv$Num 0)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_e)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_e))
            (cv_if (cv_lt (cv$Num 2) (cv_fst cv_e)) (cv_NULL (cv_snd (cv_snd cv_e)))
               (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_e)))
                  (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_e))) (cv$Num 0) (cv$Num 1))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_e)))
                     (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_e))) (cv$Num 0) (cv$Num 1))
                     (cv_if (cv_ispair (cv_snd cv_e))
                        (cv_if (cv_int_lt (cv_int_neg (cv$Num 2147483648)) (cv_snd (cv_snd cv_e)))
                           (cv_int_lt (cv_snd (cv_snd cv_e)) (cv$Num 2147483648)) (cv$Num 0)) (cv$Num 0))))) (cv$Num 0))) -/
def cv_source_lift_consts_is_trivial (cv_e : cv) : cv :=
  cv_if (cv_lt (cv.Num 7) (cv_fst cv_e)) (cv.Num 0)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_e)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_e))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_e)) (cv_NULL (cv_snd (cv_snd cv_e)))
          (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_e)))
            (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_e))) (cv.Num 0) (cv.Num 1))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_e)))
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_e))) (cv.Num 0) (cv.Num 1))
              (cv_if (cv_ispair (cv_snd cv_e))
                (cv_if (cv_int_lt (cv_int_neg (cv.Num 2147483648)) (cv_snd (cv_snd cv_e)))
                  (cv_int_lt (cv_snd (cv_snd cv_e)) (cv.Num 2147483648)) (cv.Num 0))
                (cv.Num 0)))))
        (cv.Num 0)))

/- HOL4: ∀cv_fvs cv_bound.
    cv_source_lift_consts_maps_disjoint cv_fvs cv_bound = cv_eq (cv_st_card (cv_st_inter cv_fvs cv_bound)) (cv$Num 0) -/
def cv_source_lift_consts_maps_disjoint (cv_fvs : cv) (cv_bound : cv) : cv :=
  cv_eq (cv_st_card (cv_st_inter cv_fvs cv_bound)) (cv.Num 0)

/- HOL4: ∀cv_v. cv_source_lift_consts_tree_exp cv_v = cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv$Num 0) -/
def cv_source_lift_consts_tree_exp (cv_v : cv) : cv := cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv.Num 0)

/- HOL4: ∀cv_v. cv_source_lift_consts_tree_fvs cv_v = cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (cv$Num 0) -/
def cv_source_lift_consts_tree_fvs (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (cv.Num 0)

/- HOL4: ∀cv_v. cv_source_lift_consts_tree_value cv_v = cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0) -/
def cv_source_lift_consts_tree_value (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0)

/- HOL4: ∀cv_mode cv_bound cv_t.
    cv_lift_now cv_mode cv_bound cv_t =
    cv_if (cv_source_lift_consts_tree_value cv_t)
      (cv_if
         (cv_if (cv_eq cv_mode (cv$Num 1)) (cv$Num 1)
            (cv_if (cv_eq cv_mode (cv$Num 2)) (cv_source_lift_consts_is_Fun (cv_source_lift_consts_tree_exp cv_t))
               (cv$Num 0)))
         (cv_if (cv_source_lift_consts_maps_disjoint (cv_source_lift_consts_tree_fvs cv_t) cv_bound)
            (cv_sub (cv$Num 1) (cv_source_lift_consts_is_trivial (cv_source_lift_consts_tree_exp cv_t))) (cv$Num 0))
         (cv$Num 0)) (cv$Num 0) -/
def cv_lift_now (cv_mode : cv) (cv_bound : cv) (cv_t : cv) : cv :=
  cv_if (cv_source_lift_consts_tree_value cv_t)
    (cv_if
      (cv_if (cv_eq cv_mode (cv.Num 1)) (cv.Num 1)
        (cv_if (cv_eq cv_mode (cv.Num 2)) (cv_source_lift_consts_is_Fun (cv_source_lift_consts_tree_exp cv_t))
          (cv.Num 0)))
      (cv_if (cv_source_lift_consts_maps_disjoint (cv_source_lift_consts_tree_fvs cv_t) cv_bound)
        (cv_sub (cv.Num 1) (cv_source_lift_consts_is_trivial (cv_source_lift_consts_tree_exp cv_t))) (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_pes_pats cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v)) (cv$Pair (cv_fst (cv_fst cv_v)) (cv_pes_pats (cv_snd cv_v))) (cv$Num 0))
      (cv$Num 0) -/
def cv_pes_pats (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v)) (cv.Pair (cv_fst (cv_fst cv_v)) (cv_pes_pats (cv_snd cv_v))) (cv.Num 0)) (cv.Num 0)

/- HOL4: ∀cv_mode cv_bound cv_t.
    cv_pick_mode cv_mode cv_bound cv_t = cv_if (cv_lift_now cv_mode cv_bound cv_t) (cv$Num 2) cv_mode -/
def cv_pick_mode (cv_mode : cv) (cv_bound : cv) (cv_t : cv) : cv :=
  cv_if (cv_lift_now cv_mode cv_bound cv_t) (cv.Num 2) cv_mode

/- HOL4: ∀cv_v.
    cv_source_lift_consts_is_shift_name cv_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv_source_lift_consts_is_shift_name (cv_snd (cv_snd cv_v)))
      (cv_if (cv_ispair cv_v)
         (cv_if (cv_eq (cv_snd cv_v) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 60) (cv$Pair (cv$Num 60) (cv$Num 0)))))
            (cv$Num 1)
            (cv_if (cv_eq (cv_snd cv_v) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 62) (cv$Pair (cv$Num 62) (cv$Num 0)))))
               (cv$Num 1)
               (cv_eq (cv_snd cv_v)
                  (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 126) (cv$Pair (cv$Num 62) (cv$Pair (cv$Num 62) (cv$Num 0))))))))
         (cv$Num 0)) -/
def cv_source_lift_consts_is_shift_name (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv_source_lift_consts_is_shift_name (cv_snd (cv_snd cv_v)))
    (cv_if (cv_ispair cv_v)
      (cv_if (cv_eq (cv_snd cv_v) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 60) (cv.Pair (cv.Num 60) (cv.Num 0)))))
        (cv.Num 1)
        (cv_if (cv_eq (cv_snd cv_v) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 62) (cv.Pair (cv.Num 62) (cv.Num 0)))))
          (cv.Num 1)
          (cv_eq (cv_snd cv_v)
            (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 126) (cv.Pair (cv.Num 62) (cv.Pair (cv.Num 62) (cv.Num 0))))))))
      (cv.Num 0))

/- HOL4: ∀cv_v.
    cv_source_lift_consts_is_shift_call cv_v =
    cv_if (cv_lt (cv$Num 7) (cv_fst cv_v)) (cv$Num 0)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v)) (cv$Num 0)
               (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 8))
                  (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_fst (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                        (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst (cv_snd (cv_snd cv_v)))))
                           (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_fst (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                              (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_fst (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                                 (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                                       (cv_source_lift_consts_is_shift_name (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))))
                                    (cv$Num 0)))) (cv$Num 0))) (cv$Num 0)) (cv$Num 0))) (cv$Num 0)) (cv$Num 0)) -/
def cv_source_lift_consts_is_shift_call (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 7) (cv_fst cv_v)) (cv.Num 0)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v)) (cv.Num 0)
          (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 8))
            (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_fst (cv_snd (cv_snd cv_v))))) (cv.Num 0)
                (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_snd (cv_snd cv_v)))))
                  (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_fst (cv_snd (cv_snd cv_v))))) (cv.Num 0)
                    (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_fst (cv_snd (cv_snd cv_v))))) (cv.Num 0)
                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)
                          (cv_source_lift_consts_is_shift_name (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))))
                        (cv.Num 0))))
                  (cv.Num 0)))
              (cv.Num 0))
            (cv.Num 0)))
        (cv.Num 0))
      (cv.Num 0))

/- HOL4: ∀cv_v.
    cv_source_lift_consts_is_word64_lit cv_v =
    cv_if (cv_lt (cv$Num 7) (cv_fst cv_v)) (cv$Num 0)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Num 0)
               (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v))) (cv$Num 0) (cv$Num 1)) (cv$Num 0)) (cv$Num 0)))
            (cv$Num 0))) -/
def cv_source_lift_consts_is_word64_lit (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 7) (cv_fst cv_v)) (cv.Num 0)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Num 0)
          (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v))) (cv.Num 0) (cv.Num 1)) (cv.Num 0))
            (cv.Num 0)))
        (cv.Num 0)))

/- HOL4: ∀cv_op cv_es.
    cv_source_lift_consts_is_lit_shift cv_op cv_es =
    cv_if (cv_ispair cv_es)
      (cv_if (cv_ispair (cv_snd cv_es))
         (cv_if (cv_ispair (cv_snd (cv_snd cv_es))) (cv$Num 0)
            (cv_if (cv_source_lift_consts_is_word64_lit (cv_fst (cv_snd cv_es)))
               (cv_if
                  (cv_if
                     (cv_eq cv_op
                        (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv$Num 13) (cv$Num 0)) (cv$Pair (cv$Num 4) (cv$Num 1)))))
                     (cv$Num 1)
                     (cv_if
                        (cv_eq cv_op
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Pair (cv$Num 13) (cv$Num 1)) (cv$Pair (cv$Num 4) (cv$Num 1))))) (cv$Num 1)
                        (cv_if
                           (cv_eq cv_op
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Pair (cv$Num 13) (cv$Num 2)) (cv$Pair (cv$Num 4) (cv$Num 1))))) (cv$Num 1)
                           (cv_eq cv_op
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Pair (cv$Num 13) (cv$Num 3)) (cv$Pair (cv$Num 4) (cv$Num 1))))))))
                  (cv$Num 1)
                  (cv_if (cv_eq cv_op (cv$Num 8)) (cv_source_lift_consts_is_shift_call (cv_fst cv_es)) (cv$Num 0)))
               (cv$Num 0))) (cv$Num 0)) (cv$Num 0) -/
def cv_source_lift_consts_is_lit_shift (cv_op : cv) (cv_es : cv) : cv :=
  cv_if (cv_ispair cv_es)
    (cv_if (cv_ispair (cv_snd cv_es))
      (cv_if (cv_ispair (cv_snd (cv_snd cv_es))) (cv.Num 0)
        (cv_if (cv_source_lift_consts_is_word64_lit (cv_fst (cv_snd cv_es)))
          (cv_if
            (cv_if
              (cv_eq cv_op
                (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 13) (cv.Num 0)) (cv.Pair (cv.Num 4) (cv.Num 1)))))
              (cv.Num 1)
              (cv_if
                (cv_eq cv_op
                  (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 13) (cv.Num 1)) (cv.Pair (cv.Num 4) (cv.Num 1)))))
                (cv.Num 1)
                (cv_if
                  (cv_eq cv_op
                    (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 13) (cv.Num 2)) (cv.Pair (cv.Num 4) (cv.Num 1)))))
                  (cv.Num 1)
                  (cv_eq cv_op
                    (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 13) (cv.Num 3)) (cv.Pair (cv.Num 4) (cv.Num 1))))))))
            (cv.Num 1) (cv_if (cv_eq cv_op (cv.Num 8)) (cv_source_lift_consts_is_shift_call (cv_fst cv_es)) (cv.Num 0)))
          (cv.Num 0)))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_op cv_es.
    cv_source_lift_consts_allow_lift cv_op cv_es =
    cv_if (cv_sub (cv$Num 1) (cv_eq cv_op (cv$Num 4)))
      (cv_sub (cv$Num 1) (cv_source_lift_consts_is_lit_shift cv_op cv_es)) (cv$Num 0) -/
def cv_source_lift_consts_allow_lift (cv_op : cv) (cv_es : cv) : cv :=
  cv_if (cv_sub (cv.Num 1) (cv_eq cv_op (cv.Num 4)))
    (cv_sub (cv.Num 1) (cv_source_lift_consts_is_lit_shift cv_op cv_es)) (cv.Num 0)

/- HOL4: ∀cv_v cv_bound.
    cv_source_lift_consts_bind_all cv_v cv_bound =
    cv_if (cv_ispair cv_v)
      (cv_source_lift_consts_bind_all (cv_snd cv_v) (cv_st_set cv_bound (cv_mlstring_explode (cv_fst cv_v)) (cv$Num 0)))
      cv_bound -/
def cv_source_lift_consts_bind_all (cv_v : cv) (cv_bound : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_source_lift_consts_bind_all (cv_snd cv_v) (cv_st_set cv_bound (cv_mlstring_explode (cv_fst cv_v)) (cv.Num 0)))
    cv_bound

/- HOL4: ∀cv_bound cv_x cv_v.
    cv_source_lift_consts_choose_name cv_bound cv_x cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv_if
            (cv_if (cv_eq (cv_st_get (cv_snd (cv_snd cv_v)) (cv_mlstring_explode cv_x)) (cv$Num 0))
               (cv_eq (cv_st_get cv_bound (cv_mlstring_explode cv_x)) (cv$Num 0)) (cv$Num 0))
            (cv$Pair cv_x
               (cv$Pair (cv_fst cv_v)
                  (cv$Pair (cv_fst (cv_snd cv_v))
                     (cv_st_set (cv_snd (cv_snd cv_v)) (cv_mlstring_explode cv_x) (cv$Num 0)))))
            (let
               cv0 = cv_source_lift_consts_make_name (cv_fst cv_v)
             in
               cv$Pair cv0
                 (cv$Pair (cv_add (cv_fst cv_v) (cv$Num 1))
                    (cv$Pair (cv_fst (cv_snd cv_v))
                       (cv_st_set (cv_st_set (cv_snd (cv_snd cv_v)) (cv_mlstring_explode cv_x) (cv$Num 0))
                          (cv_mlstring_explode cv0) (cv$Num 0)))))) (cv$Num 0)) (cv$Num 0) -/
def cv_source_lift_consts_choose_name (cv_bound : cv) (cv_x : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv_if
        (cv_if (cv_eq (cv_st_get (cv_snd (cv_snd cv_v)) (cv_mlstring_explode cv_x)) (cv.Num 0))
          (cv_eq (cv_st_get cv_bound (cv_mlstring_explode cv_x)) (cv.Num 0)) (cv.Num 0))
        (cv.Pair cv_x
          (cv.Pair (cv_fst cv_v)
            (cv.Pair (cv_fst (cv_snd cv_v)) (cv_st_set (cv_snd (cv_snd cv_v)) (cv_mlstring_explode cv_x) (cv.Num 0)))))
        (let cv0 := cv_source_lift_consts_make_name (cv_fst cv_v);
        cv.Pair cv0
          (cv.Pair (cv_add (cv_fst cv_v) (cv.Num 1))
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv_st_set (cv_st_set (cv_snd (cv_snd cv_v)) (cv_mlstring_explode cv_x) (cv.Num 0))
                (cv_mlstring_explode cv0) (cv.Num 0))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_st cv_bound.
    cv_source_lift_consts_choose_names cv_bound cv_v cv_st =
    cv_if (cv_ispair cv_v)
      (let
         cv0 = cv_source_lift_consts_choose_name cv_bound (cv_fst cv_v) cv_st
       in
         cv_if (cv_ispair cv0)
           (let
              cv1 = cv_source_lift_consts_choose_names cv_bound (cv_snd cv_v) (cv_snd cv0)
            in
              cv_if (cv_ispair cv1) (cv$Pair (cv$Pair (cv_fst cv0) (cv_fst cv1)) (cv_snd cv1)) (cv$Num 0)) (cv$Num 0))
      (cv$Pair (cv$Num 0) cv_st) -/
def cv_source_lift_consts_choose_names (cv_bound : cv) (cv_v : cv) (cv_st : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (let cv0 := cv_source_lift_consts_choose_name cv_bound (cv_fst cv_v) cv_st;
    cv_if (cv_ispair cv0)
      (let cv1 := cv_source_lift_consts_choose_names cv_bound (cv_snd cv_v) (cv_snd cv0);
      cv_if (cv_ispair cv1) (cv.Pair (cv.Pair (cv_fst cv0) (cv_fst cv1)) (cv_snd cv1)) (cv.Num 0))
      (cv.Num 0))
    (cv.Pair (cv.Num 0) cv_st)

/- HOL4: ∀cv_v cv_s.
    cv_source_lift_consts_delete_all cv_v cv_s =
    cv_if (cv_ispair cv_v)
      (cv_st_del (cv_source_lift_consts_delete_all (cv_snd cv_v) cv_s) (cv_mlstring_explode (cv_fst cv_v))) cv_s -/
def cv_source_lift_consts_delete_all (cv_v : cv) (cv_s : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_st_del (cv_source_lift_consts_delete_all (cv_snd cv_v) cv_s) (cv_mlstring_explode (cv_fst cv_v))) cv_s

/- HOL4: ∀cv_d cv_v.
    cv_source_lift_consts_emit_dec cv_d cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv$Pair (cv_fst cv_v) (cv$Pair (cv$Pair cv_d (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v)))) (cv$Num 0))
      (cv$Num 0) -/
def cv_source_lift_consts_emit_dec (cv_d : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv.Pair (cv_fst cv_v) (cv.Pair (cv.Pair cv_d (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v)))) (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_ren cv_v.
    cv_source_lift_consts_rename_var cv_ren cv_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
      (cv_if (cv_ispair cv_v)
         (let
            cv0 = cv_st_get cv_ren (cv_mlstring_explode (cv_snd cv_v))
          in
            cv_if (cv_ispair cv0) (cv$Pair (cv$Num 0) (cv_snd cv0)) (cv$Pair (cv$Num 0) (cv_snd cv_v))) (cv$Num 0)) -/
def cv_source_lift_consts_rename_var (cv_ren : cv) (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
    (cv_if (cv_ispair cv_v)
      (let cv0 := cv_st_get cv_ren (cv_mlstring_explode (cv_snd cv_v));
      cv_if (cv_ispair cv0) (cv.Pair (cv.Num 0) (cv_snd cv0)) (cv.Pair (cv.Num 0) (cv_snd cv_v)))
      (cv.Num 0))

/- HOL4: (∀cv_v cv_st cv_ren cv_mode cv_bound.
     cv_lower_alt cv_mode cv_bound cv_ren cv_st cv_v =
     cv_if (cv_ispair cv_v)
       (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_fst cv_v)))
          (cv_if (cv_lt (cv$Num 11) (cv_fst (cv_fst cv_v)))
             (cv_if (cv_lt (cv$Num 13) (cv_fst (cv_fst cv_v)))
                (cv_if (cv_lt (cv$Num 14) (cv_fst (cv_fst cv_v)))
                   (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                         (cv$Pair
                            (cv$Pair (cv$Num 15)
                               (cv$Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v))))) cv_st)
                         (cv_lift_finish (cv_lift_now cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv_lower_alt (cv_pick_mode cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                               cv_bound cv_ren cv_st (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))
                      (cv$Pair
                         (cv$Pair (cv$Num 15) (cv$Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                         cv_st))
                   (cv$Pair
                      (cv$Pair (cv$Num 14) (cv$Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                      cv_st))
                (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_fst cv_v)))
                   (cv$Pair
                      (cv$Pair (cv$Num 13) (cv$Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                      cv_st)
                   (cv$Pair
                      (cv$Pair (cv$Num 12) (cv$Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                      cv_st)))
             (cv_if (cv_lt (cv$Num 9) (cv_fst (cv_fst cv_v)))
                (cv_if (cv_lt (cv$Num 10) (cv_fst (cv_fst cv_v)))
                   (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                      (let
                         cv0 = cv_fun_names (cv_fst (cv_snd (cv_fst cv_v)))
                       in
                         cv_if
                           (cv_if (cv_sub (cv$Num 1) (cv_eq cv_mode (cv$Num 0)))
                              (cv_source_lift_consts_maps_disjoint (cv_fst (cv_snd cv_v)) cv_bound) (cv$Num 0))
                           (let
                              cv1 = cv_source_lift_consts_choose_names cv_bound cv0 cv_st
                            in
                              cv_if (cv_ispair cv1)
                                (let
                                   cv2 = cv_fupdate_pairs cv_ren (cv_ZIP (cv$Pair cv0 (cv_fst cv1)));
                                   cv3 = cv_source_lift_consts_delete_all cv0 cv_bound;
                                   cv4 =
                                     cv_funs_alt (cv_source_lift_consts_bind_all cv0 cv3) cv2 (cv_snd cv1)
                                       (cv_ZIP (cv$Pair (cv_fst cv1) (cv_fun_params (cv_fst (cv_snd (cv_fst cv_v))))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                                 in
                                   cv_if (cv_ispair cv4)
                                     (let
                                        cv5 =
                                          cv_source_lift_consts_emit_dec
                                            (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv_fst cv4))) (cv_snd cv4)
                                      in
                                        cv_lift_finish
                                          (cv_lift_now cv_mode cv3 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                          (cv_lower_alt
                                             (cv_pick_mode cv_mode cv3 (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) cv3 cv2
                                             cv5 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)) (cv$Num 0))
                           (let
                              cv1 = cv_source_lift_consts_bind_all cv0 cv_bound;
                              cv2 = cv_source_lift_consts_delete_all cv0 cv_ren;
                              cv3 =
                                cv_funs_alt cv1 cv2 cv_st (cv_fun_heads (cv_fst (cv_snd (cv_fst cv_v))))
                                  (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                            in
                              cv_if (cv_ispair cv3)
                                (let
                                   cv4 =
                                     cv_lift_finish (cv_lift_now cv_mode cv1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                       (cv_lower_alt (cv_pick_mode cv_mode cv1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                          cv1 cv2 (cv_snd cv3) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                 in
                                   cv_if (cv_ispair cv4)
                                     (cv$Pair (cv$Pair (cv$Num 11) (cv$Pair (cv_fst cv3) (cv_fst cv4))) (cv_snd cv4))
                                     (cv$Num 0)) (cv$Num 0)))
                      (cv$Pair
                         (cv$Pair (cv$Num 11) (cv$Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                         cv_st))
                   (cv_if (cv_ispair (cv_fst (cv_snd (cv_fst cv_v))))
                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                         (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                               (cv$Pair
                                  (cv$Pair (cv$Num 10)
                                     (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))))
                                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                                           (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))) cv_st)
                               (let
                                  cv0 = cv_source_lift_consts_tree_exp (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                                  cv1 = cv_source_lift_consts_tree_fvs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                in
                                  cv_if
                                    (cv_if (cv_sub (cv$Num 1) (cv_eq cv_mode (cv$Num 0)))
                                       (cv_if (cv_source_lift_consts_is_Fun cv0)
                                          (cv_source_lift_consts_maps_disjoint cv1 cv_bound) (cv$Num 0)) (cv$Num 0))
                                    (let
                                       cv2 =
                                         cv_lower_alt cv_mode cv_bound cv_ren cv_st
                                           (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                     in
                                       cv_if (cv_ispair cv2)
                                         (let
                                            cv3 =
                                              cv_source_lift_consts_choose_name cv_bound
                                                (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))) (cv_snd cv2)
                                          in
                                            cv_if (cv_ispair cv3)
                                              (let
                                                 cv4 =
                                                   cv_source_lift_consts_emit_dec
                                                     (cv$Pair (cv$Num 0)
                                                        (cv$Pair (cv$Num 0)
                                                           (cv$Pair (cv$Pair (cv$Num 1) (cv_fst cv3)) (cv_fst cv2))))
                                                     (cv_snd cv3)
                                               in
                                                 cv_lift_finish
                                                   (cv_lift_now cv_mode
                                                      (cv_st_del cv_bound
                                                         (cv_mlstring_explode (cv_snd (cv_fst (cv_snd (cv_fst cv_v))))))
                                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                   (cv_lower_alt
                                                      (cv_pick_mode cv_mode
                                                         (cv_st_del cv_bound
                                                            (cv_mlstring_explode
                                                               (cv_snd (cv_fst (cv_snd (cv_fst cv_v))))))
                                                         (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                      (cv_st_del cv_bound
                                                         (cv_mlstring_explode (cv_snd (cv_fst (cv_snd (cv_fst cv_v))))))
                                                      (cv_st_set cv_ren
                                                         (cv_mlstring_explode (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))))
                                                         (cv_fst cv3)) cv4
                                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) (cv$Num 0))
                                         (cv$Num 0))
                                    (let
                                       cv2 =
                                         cv_lift_finish
                                           (cv_lift_now cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                           (cv_lower_alt
                                              (cv_pick_mode cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                              cv_bound cv_ren cv_st (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                     in
                                       cv_if (cv_ispair cv2)
                                         (let
                                            cv3 =
                                              cv_lift_finish
                                                (cv_lift_now cv_mode
                                                   (cv_st_set cv_bound
                                                      (cv_mlstring_explode (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))))
                                                      (cv$Num 0)) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                (cv_lower_alt
                                                   (cv_pick_mode cv_mode
                                                      (cv_st_set cv_bound
                                                         (cv_mlstring_explode (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))))
                                                         (cv$Num 0)) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                   (cv_st_set cv_bound
                                                      (cv_mlstring_explode (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))))
                                                      (cv$Num 0))
                                                   (cv_st_del cv_ren
                                                      (cv_mlstring_explode (cv_snd (cv_fst (cv_snd (cv_fst cv_v))))))
                                                   (cv_snd cv2) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                          in
                                            cv_if (cv_ispair cv3)
                                              (cv$Pair
                                                 (cv$Pair (cv$Num 10)
                                                    (cv$Pair
                                                       (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))))
                                                       (cv$Pair (cv_fst cv2) (cv_fst cv3)))) (cv_snd cv3)) (cv$Num 0))
                                         (cv$Num 0))))
                            (cv$Pair
                               (cv$Pair (cv$Num 10)
                                  (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))))
                                     (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                                        (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))) cv_st))
                         (cv$Pair
                            (cv$Pair (cv$Num 10)
                               (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))))
                                  (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                                     (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))) cv_st))
                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                         (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                               (cv$Pair
                                  (cv$Pair (cv$Num 10)
                                     (cv$Pair (cv$Num 0)
                                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                                           (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))) cv_st)
                               (let
                                  cv0 =
                                    cv_lift_finish
                                      (cv_lift_now cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                      (cv_lower_alt
                                         (cv_pick_mode cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                         cv_bound cv_ren cv_st (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                in
                                  cv_if (cv_ispair cv0)
                                    (let
                                       cv1 =
                                         cv_lift_finish
                                           (cv_lift_now cv_mode cv_bound
                                              (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                           (cv_lower_alt
                                              (cv_pick_mode cv_mode cv_bound
                                                 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) cv_bound cv_ren
                                              (cv_snd cv0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                     in
                                       cv_if (cv_ispair cv1)
                                         (cv$Pair
                                            (cv$Pair (cv$Num 10)
                                               (cv$Pair (cv$Num 0) (cv$Pair (cv_fst cv0) (cv_fst cv1)))) (cv_snd cv1))
                                         (cv$Num 0)) (cv$Num 0)))
                            (cv$Pair
                               (cv$Pair (cv$Num 10)
                                  (cv$Pair (cv$Num 0)
                                     (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                                        (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))) cv_st))
                         (cv$Pair
                            (cv$Pair (cv$Num 10)
                               (cv$Pair (cv$Num 0)
                                  (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                                     (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))) cv_st))))
                (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_fst cv_v)))
                   (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                      (let
                         cv0 =
                           cv_lift_finish (cv_lift_now cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                             (cv_lower_alt (cv_pick_mode cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                cv_bound cv_ren cv_st (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                       in
                         cv_if (cv_ispair cv0)
                           (let
                              cv1 =
                                cv_pes_alt cv_mode cv_bound cv_ren (cv_snd cv0)
                                  (cv_pes_pats (cv_snd (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                            in
                              cv_if (cv_ispair cv1)
                                (cv$Pair (cv$Pair (cv$Num 9) (cv$Pair (cv_fst cv0) (cv_fst cv1))) (cv_snd cv1))
                                (cv$Num 0)) (cv$Num 0))
                      (cv$Pair
                         (cv$Pair (cv$Num 9) (cv$Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                         cv_st))
                   (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                         (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                               (cv$Pair
                                  (cv$Pair (cv$Num 8)
                                     (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                                           (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))) cv_st)
                               (let
                                  cv0 =
                                    cv_lift_finish
                                      (cv_lift_now cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                      (cv_lower_alt
                                         (cv_pick_mode cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                         cv_bound cv_ren cv_st (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                in
                                  cv_if (cv_ispair cv0)
                                    (let
                                       cv1 =
                                         cv_lift_finish
                                           (cv_lift_now cv_mode cv_bound
                                              (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                           (cv_lower_alt
                                              (cv_pick_mode cv_mode cv_bound
                                                 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) cv_bound cv_ren
                                              (cv_snd cv0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                     in
                                       cv_if (cv_ispair cv1)
                                         (let
                                            cv2 =
                                              cv_lift_finish
                                                (cv_lift_now cv_mode cv_bound
                                                   (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                (cv_lower_alt
                                                   (cv_pick_mode cv_mode cv_bound
                                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                   cv_bound cv_ren (cv_snd cv1)
                                                   (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                          in
                                            cv_if (cv_ispair cv2)
                                              (cv$Pair
                                                 (cv$Pair (cv$Num 8)
                                                    (cv$Pair (cv_fst cv0) (cv$Pair (cv_fst cv1) (cv_fst cv2))))
                                                 (cv_snd cv2)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
                            (cv$Pair
                               (cv$Pair (cv$Num 8)
                                  (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                                     (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                                        (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))) cv_st))
                         (cv$Pair
                            (cv$Pair (cv$Num 8)
                               (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                                  (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                                     (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))) cv_st))
                      (cv$Pair
                         (cv$Pair (cv$Num 8)
                            (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                                  (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))) cv_st)))))
          (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst cv_v)))
             (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_fst cv_v)))
                (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_fst cv_v)))
                   (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                         (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                            (cv$Pair
                               (cv$Pair (cv$Num 7)
                                  (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                                     (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                                        (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))) cv_st)
                            (let
                               cv0 =
                                 cv_lift_finish (cv_lift_now cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                   (cv_lower_alt
                                      (cv_pick_mode cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) cv_bound
                                      cv_ren cv_st (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                             in
                               cv_if (cv_ispair cv0)
                                 (let
                                    cv1 =
                                      cv_lift_finish
                                        (cv_lift_now cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                        (cv_lower_alt
                                           (cv_pick_mode cv_mode cv_bound
                                              (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) cv_bound cv_ren
                                           (cv_snd cv0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                  in
                                    cv_if (cv_ispair cv1)
                                      (cv$Pair
                                         (cv$Pair (cv$Num 7)
                                            (cv$Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv$Pair (cv_fst cv0) (cv_fst cv1))))
                                         (cv_snd cv1)) (cv$Num 0)) (cv$Num 0)))
                         (cv$Pair
                            (cv$Pair (cv$Num 7)
                               (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                                  (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                                     (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))) cv_st))
                      (cv$Pair
                         (cv$Pair (cv$Num 7)
                            (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                                  (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))) cv_st))
                   (let
                      cv0 =
                        cv_if
                          (cv_source_lift_consts_allow_lift (cv_fst (cv_snd (cv_fst cv_v)))
                             (cv_snd (cv_snd (cv_fst cv_v)))) cv_mode (cv$Num 0);
                      cv1 = cv_lifts_alt cv0 cv_bound cv_ren cv_st (cv_snd (cv_snd (cv_snd cv_v)))
                    in
                      cv_if (cv_ispair cv1)
                        (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_fst cv1)))
                           (cv_snd cv1)) (cv$Num 0)))
                (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_fst cv_v)))
                   (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                         (cv$Pair
                            (cv$Pair (cv$Num 5)
                               (cv$Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v))))) cv_st)
                         (let
                            cv0 = cv_st_set cv_bound (cv_mlstring_explode (cv_fst (cv_snd (cv_fst cv_v)))) (cv$Num 0);
                            cv1 = cv_st_del cv_ren (cv_mlstring_explode (cv_fst (cv_snd (cv_fst cv_v))));
                            cv2 =
                              cv_if
                                (cv_source_lift_consts_is_Fun
                                   (cv_source_lift_consts_tree_exp (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                                (cv_lower_alt (cv$Num 1) cv0 cv1 cv_st (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                (cv_lift_finish (cv_lift_now (cv$Num 1) cv0 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                   (cv_lower_alt (cv_pick_mode (cv$Num 1) cv0 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                      cv0 cv1 cv_st (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                          in
                            cv_if (cv_ispair cv2)
                              (cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_fst cv2)))
                                 (cv_snd cv2)) (cv$Num 0)))
                      (cv$Pair
                         (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                         cv_st))
                   (cv$Pair (cv$Pair (cv$Num 4) (cv_source_lift_consts_rename_var cv_ren (cv_snd (cv_fst cv_v)))) cv_st)))
             (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst cv_v)))
                (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst cv_v)))
                   (let
                      cv0 = cv_lifts_alt cv_mode cv_bound cv_ren cv_st (cv_snd (cv_snd (cv_snd cv_v)))
                    in
                      cv_if (cv_ispair cv0)
                        (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_fst cv0)))
                           (cv_snd cv0)) (cv$Num 0)) (cv$Pair (cv$Pair (cv$Num 2) (cv_snd (cv_fst cv_v))) cv_st))
                (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst cv_v)))
                   (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                      (let
                         cv0 =
                           cv_lift_finish (cv_lift_now cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                             (cv_lower_alt (cv_pick_mode cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                cv_bound cv_ren cv_st (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                       in
                         cv_if (cv_ispair cv0)
                           (let
                              cv1 =
                                cv_pes_alt cv_mode cv_bound cv_ren (cv_snd cv0)
                                  (cv_pes_pats (cv_snd (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                            in
                              cv_if (cv_ispair cv1)
                                (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv_fst cv0) (cv_fst cv1))) (cv_snd cv1))
                                (cv$Num 0)) (cv$Num 0))
                      (cv$Pair
                         (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                         cv_st))
                   (cv_if (cv_ispair (cv_fst cv_v))
                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                         (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv$Pair (cv$Pair (cv$Num 0) (cv_snd (cv_fst cv_v))) cv_st)
                            (let
                               cv0 =
                                 cv_lift_finish (cv_lift_now cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                   (cv_lower_alt
                                      (cv_pick_mode cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) cv_bound
                                      cv_ren cv_st (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                             in
                               cv_if (cv_ispair cv0) (cv$Pair (cv$Pair (cv$Num 0) (cv_fst cv0)) (cv_snd cv0)) (cv$Num 0)))
                         (cv$Pair (cv$Pair (cv$Num 0) (cv_snd (cv_fst cv_v))) cv_st)) (cv$Num 0)))))) (cv$Num 0)) ∧
  (∀cv_v cv_st cv_ren cv_mode cv_bound.
     cv_lifts_alt cv_mode cv_bound cv_ren cv_st cv_v =
     cv_if (cv_ispair cv_v)
       (let
          cv0 =
            cv_lift_finish (cv_lift_now cv_mode cv_bound (cv_fst cv_v))
              (cv_lower_alt (cv_pick_mode cv_mode cv_bound (cv_fst cv_v)) cv_bound cv_ren cv_st (cv_fst cv_v))
        in
          cv_if (cv_ispair cv0)
            (let
               cv1 = cv_lifts_alt cv_mode cv_bound cv_ren (cv_snd cv0) (cv_snd cv_v)
             in
               cv_if (cv_ispair cv1) (cv$Pair (cv$Pair (cv_fst cv0) (cv_fst cv1)) (cv_snd cv1)) (cv$Num 0)) (cv$Num 0))
       (cv$Pair (cv$Num 0) cv_st)) ∧
  (∀cv_v0 cv_v cv_st cv_ren cv_mode cv_bound.
     cv_pes_alt cv_mode cv_bound cv_ren cv_st cv_v0 cv_v =
     (let
        cv0 = cv$Pair cv_v0 cv_v
      in
        cv_if (cv_ispair cv0)
          (cv_if (cv_ispair (cv_fst cv0))
             (cv_if (cv_ispair (cv_snd cv0))
                (let
                   cv1 = cv_ast_pat_bindings (cv_fst (cv_fst cv0));
                   cv2 = cv_source_lift_consts_bind_all cv1 cv_bound;
                   cv3 =
                     cv_lift_finish (cv_lift_now cv_mode cv2 (cv_fst (cv_snd cv0)))
                       (cv_lower_alt (cv_pick_mode cv_mode cv2 (cv_fst (cv_snd cv0))) cv2
                          (cv_source_lift_consts_delete_all cv1 cv_ren) cv_st (cv_fst (cv_snd cv0)))
                 in
                   cv_if (cv_ispair cv3)
                     (let
                        cv4 =
                          cv_pes_alt cv_mode cv_bound cv_ren (cv_snd cv3) (cv_snd (cv_fst cv0)) (cv_snd (cv_snd cv0))
                      in
                        cv_if (cv_ispair cv4)
                          (cv$Pair (cv$Pair (cv$Pair (cv_fst (cv_fst cv0)) (cv_fst cv3)) (cv_fst cv4)) (cv_snd cv4))
                          (cv$Num 0)) (cv$Num 0)) (cv$Pair (cv$Num 0) cv_st)) (cv$Pair (cv$Num 0) cv_st)) (cv$Num 0))) ∧
  ∀cv_v0 cv_v cv_st cv_ren cv_bound.
    cv_funs_alt cv_bound cv_ren cv_st cv_v0 cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_ispair (cv_fst (cv_fst cv0)))
               (cv_if (cv_ispair (cv_snd cv0))
                  (let
                     cv1 = cv_st_set cv_bound (cv_mlstring_explode (cv_snd (cv_fst (cv_fst cv0)))) (cv$Num 0);
                     cv2 = cv_st_del cv_ren (cv_mlstring_explode (cv_snd (cv_fst (cv_fst cv0))));
                     cv3 =
                       cv_if (cv_source_lift_consts_is_Fun (cv_source_lift_consts_tree_exp (cv_fst (cv_snd cv0))))
                         (cv_lower_alt (cv$Num 1) cv1 cv2 cv_st (cv_fst (cv_snd cv0)))
                         (cv_lift_finish (cv_lift_now (cv$Num 1) cv1 (cv_fst (cv_snd cv0)))
                            (cv_lower_alt (cv_pick_mode (cv$Num 1) cv1 (cv_fst (cv_snd cv0))) cv1 cv2 cv_st
                               (cv_fst (cv_snd cv0))))
                   in
                     cv_if (cv_ispair cv3)
                       (let
                          cv4 = cv_funs_alt cv_bound cv_ren (cv_snd cv3) (cv_snd (cv_fst cv0)) (cv_snd (cv_snd cv0))
                        in
                          cv_if (cv_ispair cv4)
                            (cv$Pair
                               (cv$Pair
                                  (cv$Pair (cv_fst (cv_fst (cv_fst cv0)))
                                     (cv$Pair (cv_snd (cv_fst (cv_fst cv0))) (cv_fst cv3))) (cv_fst cv4)) (cv_snd cv4))
                            (cv$Num 0)) (cv$Num 0)) (cv$Pair (cv$Num 0) cv_st)) (cv$Num 0)) (cv$Pair (cv$Num 0) cv_st))
         (cv$Num 0)) -/
mutual
def cv_lower_alt : cv → cv → cv → cv → cv → cv
  | cv_mode, cv_bound, cv_ren, cv_st, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_lt (cv.Num 7) (cv_fst (cv_fst cv_v))) then
        if h : c2b (cv_lt (cv.Num 11) (cv_fst (cv_fst cv_v))) then
          if h : c2b (cv_lt (cv.Num 13) (cv_fst (cv_fst cv_v))) then
            if h : c2b (cv_lt (cv.Num 14) (cv_fst (cv_fst cv_v))) then
              if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) then
                if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
                  cv.Pair (cv.Pair (cv.Num 15) (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                    cv_st
                else
                  cv_lift_finish (cv_lift_now cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_lower_alt (cv_pick_mode cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) cv_bound cv_ren
                      cv_st (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
              else
                cv.Pair (cv.Pair (cv.Num 15) (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                  cv_st
            else
              cv.Pair (cv.Pair (cv.Num 14) (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                cv_st
          else
            cv_if (cv_lt (cv.Num 12) (cv_fst (cv_fst cv_v)))
              (cv.Pair (cv.Pair (cv.Num 13) (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                cv_st)
              (cv.Pair (cv.Pair (cv.Num 12) (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                cv_st)
        else
          if h : c2b (cv_lt (cv.Num 9) (cv_fst (cv_fst cv_v))) then
            if h : c2b (cv_lt (cv.Num 10) (cv_fst (cv_fst cv_v))) then
              if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) then
                let cv0 := cv_fun_names (cv_fst (cv_snd (cv_fst cv_v)));
                if h :
                    c2b
                      (cv_if (cv_sub (cv.Num 1) (cv_eq cv_mode (cv.Num 0)))
                        (cv_source_lift_consts_maps_disjoint (cv_fst (cv_snd cv_v)) cv_bound) (cv.Num 0)) then
                  let cv1 := cv_source_lift_consts_choose_names cv_bound cv0 cv_st;
                  if h : c2b (cv_ispair cv1) then
                    let cv2 := cv_fupdate_pairs cv_ren (cv_ZIP (cv.Pair cv0 (cv_fst cv1)));
                    let cv3 := cv_source_lift_consts_delete_all cv0 cv_bound;
                    let cv4 :=
                      cv_funs_alt (cv_source_lift_consts_bind_all cv0 cv3) cv2 (cv_snd cv1)
                        (cv_ZIP (cv.Pair (cv_fst cv1) (cv_fun_params (cv_fst (cv_snd (cv_fst cv_v))))))
                        (cv_snd (cv_snd (cv_snd (cv_snd cv_v))));
                    if h : c2b (cv_ispair cv4) then
                      let cv5 :=
                        cv_source_lift_consts_emit_dec (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv_fst cv4)))
                          (cv_snd cv4);
                      cv_lift_finish (cv_lift_now cv_mode cv3 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_lower_alt (cv_pick_mode cv_mode cv3 (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) cv3 cv2 cv5
                          (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    else cv.Num 0
                  else cv.Num 0
                else
                  let cv1 := cv_source_lift_consts_bind_all cv0 cv_bound;
                  let cv2 := cv_source_lift_consts_delete_all cv0 cv_ren;
                  let cv3 :=
                    cv_funs_alt cv1 cv2 cv_st (cv_fun_heads (cv_fst (cv_snd (cv_fst cv_v))))
                      (cv_snd (cv_snd (cv_snd (cv_snd cv_v))));
                  if h : c2b (cv_ispair cv3) then
                    let cv4 :=
                      cv_lift_finish (cv_lift_now cv_mode cv1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_lower_alt (cv_pick_mode cv_mode cv1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) cv1 cv2
                          (cv_snd cv3) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))));
                    cv_if (cv_ispair cv4) (cv.Pair (cv.Pair (cv.Num 11) (cv.Pair (cv_fst cv3) (cv_fst cv4))) (cv_snd cv4))
                      (cv.Num 0)
                  else cv.Num 0
              else
                cv.Pair (cv.Pair (cv.Num 11) (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                  cv_st
            else
              if h : c2b (cv_ispair (cv_fst (cv_snd (cv_fst cv_v)))) then
                if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) then
                  if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
                    if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) then
                      cv.Pair
                        (cv.Pair (cv.Num 10)
                          (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                        cv_st
                    else
                      let cv0 := cv_source_lift_consts_tree_exp (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                      let cv1 := cv_source_lift_consts_tree_fvs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                      if h :
                          c2b
                            (cv_if (cv_sub (cv.Num 1) (cv_eq cv_mode (cv.Num 0)))
                              (cv_if (cv_source_lift_consts_is_Fun cv0) (cv_source_lift_consts_maps_disjoint cv1 cv_bound)
                                (cv.Num 0))
                              (cv.Num 0)) then
                        let cv2 := cv_lower_alt cv_mode cv_bound cv_ren cv_st (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                        if h : c2b (cv_ispair cv2) then
                          let cv3 :=
                            cv_source_lift_consts_choose_name cv_bound (cv_snd (cv_fst (cv_snd (cv_fst cv_v))))
                              (cv_snd cv2);
                          if h : c2b (cv_ispair cv3) then
                            let cv4 :=
                              cv_source_lift_consts_emit_dec
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 1) (cv_fst cv3)) (cv_fst cv2))))
                                (cv_snd cv3);
                            cv_lift_finish
                              (cv_lift_now cv_mode
                                (cv_st_del cv_bound (cv_mlstring_explode (cv_snd (cv_fst (cv_snd (cv_fst cv_v))))))
                                (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                              (cv_lower_alt
                                (cv_pick_mode cv_mode
                                  (cv_st_del cv_bound (cv_mlstring_explode (cv_snd (cv_fst (cv_snd (cv_fst cv_v))))))
                                  (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                (cv_st_del cv_bound (cv_mlstring_explode (cv_snd (cv_fst (cv_snd (cv_fst cv_v))))))
                                (cv_st_set cv_ren (cv_mlstring_explode (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))))
                                  (cv_fst cv3))
                                cv4 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                          else cv.Num 0
                        else cv.Num 0
                      else
                        let cv2 :=
                          cv_lift_finish (cv_lift_now cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv_lower_alt (cv_pick_mode cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                              cv_bound cv_ren cv_st (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))));
                        if h : c2b (cv_ispair cv2) then
                          let cv3 :=
                            cv_lift_finish
                              (cv_lift_now cv_mode
                                (cv_st_set cv_bound (cv_mlstring_explode (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))))
                                  (cv.Num 0))
                                (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                              (cv_lower_alt
                                (cv_pick_mode cv_mode
                                  (cv_st_set cv_bound (cv_mlstring_explode (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))))
                                    (cv.Num 0))
                                  (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                (cv_st_set cv_bound (cv_mlstring_explode (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))))
                                  (cv.Num 0))
                                (cv_st_del cv_ren (cv_mlstring_explode (cv_snd (cv_fst (cv_snd (cv_fst cv_v))))))
                                (cv_snd cv2) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))));
                          cv_if (cv_ispair cv3)
                            (cv.Pair
                              (cv.Pair (cv.Num 10)
                                (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))))
                                  (cv.Pair (cv_fst cv2) (cv_fst cv3))))
                              (cv_snd cv3))
                            (cv.Num 0)
                        else cv.Num 0
                  else
                    cv.Pair
                      (cv.Pair (cv.Num 10)
                        (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                      cv_st
                else
                  cv.Pair
                    (cv.Pair (cv.Num 10)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                    cv_st
              else
                if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) then
                  if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
                    if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) then
                      cv.Pair
                        (cv.Pair (cv.Num 10)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                        cv_st
                    else
                      let cv0 :=
                        cv_lift_finish (cv_lift_now cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv_lower_alt (cv_pick_mode cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) cv_bound
                            cv_ren cv_st (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))));
                      if h : c2b (cv_ispair cv0) then
                        let cv1 :=
                          cv_lift_finish (cv_lift_now cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                            (cv_lower_alt
                              (cv_pick_mode cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) cv_bound
                              cv_ren (cv_snd cv0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))));
                        cv_if (cv_ispair cv1)
                          (cv.Pair (cv.Pair (cv.Num 10) (cv.Pair (cv.Num 0) (cv.Pair (cv_fst cv0) (cv_fst cv1))))
                            (cv_snd cv1))
                          (cv.Num 0)
                      else cv.Num 0
                  else
                    cv.Pair
                      (cv.Pair (cv.Num 10)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                      cv_st
                else
                  cv.Pair
                    (cv.Pair (cv.Num 10)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                    cv_st
          else
            if h : c2b (cv_lt (cv.Num 8) (cv_fst (cv_fst cv_v))) then
              if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) then
                let cv0 :=
                  cv_lift_finish (cv_lift_now cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_lower_alt (cv_pick_mode cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) cv_bound cv_ren
                      cv_st (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))));
                if h : c2b (cv_ispair cv0) then
                  let cv1 :=
                    cv_pes_alt cv_mode cv_bound cv_ren (cv_snd cv0) (cv_pes_pats (cv_snd (cv_snd (cv_fst cv_v))))
                      (cv_snd (cv_snd (cv_snd (cv_snd cv_v))));
                  cv_if (cv_ispair cv1) (cv.Pair (cv.Pair (cv.Num 9) (cv.Pair (cv_fst cv0) (cv_fst cv1))) (cv_snd cv1))
                    (cv.Num 0)
                else cv.Num 0
              else
                cv.Pair (cv.Pair (cv.Num 9) (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                  cv_st
            else
              if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) then
                if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
                  if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) then
                    if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) then
                      cv.Pair
                        (cv.Pair (cv.Num 8)
                          (cv.Pair (cv_fst (cv_snd (cv_fst cv_v)))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                        cv_st
                    else
                      let cv0 :=
                        cv_lift_finish (cv_lift_now cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv_lower_alt (cv_pick_mode cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) cv_bound
                            cv_ren cv_st (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))));
                      if h : c2b (cv_ispair cv0) then
                        let cv1 :=
                          cv_lift_finish (cv_lift_now cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                            (cv_lower_alt
                              (cv_pick_mode cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) cv_bound
                              cv_ren (cv_snd cv0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))));
                        if h : c2b (cv_ispair cv1) then
                          let cv2 :=
                            cv_lift_finish
                              (cv_lift_now cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                              (cv_lower_alt
                                (cv_pick_mode cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                cv_bound cv_ren (cv_snd cv1) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))));
                          cv_if (cv_ispair cv2)
                            (cv.Pair (cv.Pair (cv.Num 8) (cv.Pair (cv_fst cv0) (cv.Pair (cv_fst cv1) (cv_fst cv2))))
                              (cv_snd cv2))
                            (cv.Num 0)
                        else cv.Num 0
                      else cv.Num 0
                  else
                    cv.Pair
                      (cv.Pair (cv.Num 8)
                        (cv.Pair (cv_fst (cv_snd (cv_fst cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                      cv_st
                else
                  cv.Pair
                    (cv.Pair (cv.Num 8)
                      (cv.Pair (cv_fst (cv_snd (cv_fst cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                    cv_st
              else
                cv.Pair
                  (cv.Pair (cv.Num 8)
                    (cv.Pair (cv_fst (cv_snd (cv_fst cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                  cv_st
      else
        if h : c2b (cv_lt (cv.Num 3) (cv_fst (cv_fst cv_v))) then
          if h : c2b (cv_lt (cv.Num 5) (cv_fst (cv_fst cv_v))) then
            if h : c2b (cv_lt (cv.Num 6) (cv_fst (cv_fst cv_v))) then
              if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) then
                if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
                  if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) then
                    cv.Pair
                      (cv.Pair (cv.Num 7)
                        (cv.Pair (cv_fst (cv_snd (cv_fst cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                      cv_st
                  else
                    let cv0 :=
                      cv_lift_finish (cv_lift_now cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_lower_alt (cv_pick_mode cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) cv_bound
                          cv_ren cv_st (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))));
                    if h : c2b (cv_ispair cv0) then
                      let cv1 :=
                        cv_lift_finish (cv_lift_now cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                          (cv_lower_alt (cv_pick_mode cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                            cv_bound cv_ren (cv_snd cv0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))));
                      cv_if (cv_ispair cv1)
                        (cv.Pair
                          (cv.Pair (cv.Num 7)
                            (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv.Pair (cv_fst cv0) (cv_fst cv1))))
                          (cv_snd cv1))
                        (cv.Num 0)
                    else cv.Num 0
                else
                  cv.Pair
                    (cv.Pair (cv.Num 7)
                      (cv.Pair (cv_fst (cv_snd (cv_fst cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                    cv_st
              else
                cv.Pair
                  (cv.Pair (cv.Num 7)
                    (cv.Pair (cv_fst (cv_snd (cv_fst cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                  cv_st
            else
              let cv0 :=
                cv_if (cv_source_lift_consts_allow_lift (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v))))
                  cv_mode (cv.Num 0);
              let cv1 := cv_lifts_alt cv0 cv_bound cv_ren cv_st (cv_snd (cv_snd (cv_snd cv_v)));
              cv_if (cv_ispair cv1)
                (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_fst cv1))) (cv_snd cv1))
                (cv.Num 0)
          else
            if h : c2b (cv_lt (cv.Num 4) (cv_fst (cv_fst cv_v))) then
              if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) then
                if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
                  cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                    cv_st
                else
                  let cv0 := cv_st_set cv_bound (cv_mlstring_explode (cv_fst (cv_snd (cv_fst cv_v)))) (cv.Num 0);
                  let cv1 := cv_st_del cv_ren (cv_mlstring_explode (cv_fst (cv_snd (cv_fst cv_v))));
                  let cv2 :=
                    if h :
                        c2b
                          (cv_source_lift_consts_is_Fun
                            (cv_source_lift_consts_tree_exp (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))) then
                      cv_lower_alt (cv.Num 1) cv0 cv1 cv_st (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                    else
                      cv_lift_finish (cv_lift_now (cv.Num 1) cv0 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_lower_alt (cv_pick_mode (cv.Num 1) cv0 (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) cv0 cv1 cv_st
                          (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))));
                  cv_if (cv_ispair cv2)
                    (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_fst cv2))) (cv_snd cv2))
                    (cv.Num 0)
              else
                cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                  cv_st
            else cv.Pair (cv.Pair (cv.Num 4) (cv_source_lift_consts_rename_var cv_ren (cv_snd (cv_fst cv_v)))) cv_st
        else
          if h : c2b (cv_lt (cv.Num 1) (cv_fst (cv_fst cv_v))) then
            if h : c2b (cv_lt (cv.Num 2) (cv_fst (cv_fst cv_v))) then
              let cv0 := cv_lifts_alt cv_mode cv_bound cv_ren cv_st (cv_snd (cv_snd (cv_snd cv_v)));
              cv_if (cv_ispair cv0)
                (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_fst cv0))) (cv_snd cv0))
                (cv.Num 0)
            else cv.Pair (cv.Pair (cv.Num 2) (cv_snd (cv_fst cv_v))) cv_st
          else
            if h : c2b (cv_lt (cv.Num 0) (cv_fst (cv_fst cv_v))) then
              if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) then
                let cv0 :=
                  cv_lift_finish (cv_lift_now cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_lower_alt (cv_pick_mode cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) cv_bound cv_ren
                      cv_st (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))));
                if h : c2b (cv_ispair cv0) then
                  let cv1 :=
                    cv_pes_alt cv_mode cv_bound cv_ren (cv_snd cv0) (cv_pes_pats (cv_snd (cv_snd (cv_fst cv_v))))
                      (cv_snd (cv_snd (cv_snd (cv_snd cv_v))));
                  cv_if (cv_ispair cv1) (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv_fst cv0) (cv_fst cv1))) (cv_snd cv1))
                    (cv.Num 0)
                else cv.Num 0
              else
                cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                  cv_st
            else
              if h : c2b (cv_ispair (cv_fst cv_v)) then
                if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) then
                  if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
                    cv.Pair (cv.Pair (cv.Num 0) (cv_snd (cv_fst cv_v))) cv_st
                  else
                    let cv0 :=
                      cv_lift_finish (cv_lift_now cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_lower_alt (cv_pick_mode cv_mode cv_bound (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) cv_bound
                          cv_ren cv_st (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))));
                    cv_if (cv_ispair cv0) (cv.Pair (cv.Pair (cv.Num 0) (cv_fst cv0)) (cv_snd cv0)) (cv.Num 0)
                else cv.Pair (cv.Pair (cv.Num 0) (cv_snd (cv_fst cv_v))) cv_st
              else cv.Num 0
    else cv.Num 0
  termination_by _ _ _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_lifts_alt : cv → cv → cv → cv → cv → cv
  | cv_mode, cv_bound, cv_ren, cv_st, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      let cv0 :=
        cv_lift_finish (cv_lift_now cv_mode cv_bound (cv_fst cv_v))
          (cv_lower_alt (cv_pick_mode cv_mode cv_bound (cv_fst cv_v)) cv_bound cv_ren cv_st (cv_fst cv_v));
      if h : c2b (cv_ispair cv0) then
        let cv1 := cv_lifts_alt cv_mode cv_bound cv_ren (cv_snd cv0) (cv_snd cv_v);
        cv_if (cv_ispair cv1) (cv.Pair (cv.Pair (cv_fst cv0) (cv_fst cv1)) (cv_snd cv1)) (cv.Num 0)
      else cv.Num 0
    else cv.Pair (cv.Num 0) cv_st
  termination_by _ _ _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_pes_alt : cv → cv → cv → cv → cv → cv → cv
  | cv_mode, cv_bound, cv_ren, cv_st, cv_v0, cv_v =>
    let cv0 := cv.Pair cv_v0 cv_v;
    if h : c2b (cv_ispair cv0) then
      if h : c2b (cv_ispair (cv_fst cv0)) then
        if h : c2b (cv_ispair (cv_snd cv0)) then
          let cv1 := cv_ast_pat_bindings (cv_fst (cv_fst cv0));
          let cv2 := cv_source_lift_consts_bind_all cv1 cv_bound;
          let cv3 :=
            cv_lift_finish (cv_lift_now cv_mode cv2 (cv_fst (cv_snd cv0)))
              (cv_lower_alt (cv_pick_mode cv_mode cv2 (cv_fst (cv_snd cv0))) cv2
                (cv_source_lift_consts_delete_all cv1 cv_ren) cv_st (cv_fst (cv_snd cv0)));
          if h : c2b (cv_ispair cv3) then
            let cv4 := cv_pes_alt cv_mode cv_bound cv_ren (cv_snd cv3) (cv_snd (cv_fst cv0)) (cv_snd (cv_snd cv0));
            cv_if (cv_ispair cv4)
              (cv.Pair (cv.Pair (cv.Pair (cv_fst (cv_fst cv0)) (cv_fst cv3)) (cv_fst cv4)) (cv_snd cv4)) (cv.Num 0)
          else cv.Num 0
        else cv.Pair (cv.Num 0) cv_st
      else cv.Pair (cv.Num 0) cv_st
    else cv.Num 0
  termination_by _ _ _ _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_funs_alt : cv → cv → cv → cv → cv → cv
  | cv_bound, cv_ren, cv_st, cv_v0, cv_v =>
    let cv0 := cv.Pair cv_v0 cv_v;
    if h : c2b (cv_ispair cv0) then
      if h : c2b (cv_ispair (cv_fst cv0)) then
        if h : c2b (cv_ispair (cv_fst (cv_fst cv0))) then
          if h : c2b (cv_ispair (cv_snd cv0)) then
            let cv1 := cv_st_set cv_bound (cv_mlstring_explode (cv_snd (cv_fst (cv_fst cv0)))) (cv.Num 0);
            let cv2 := cv_st_del cv_ren (cv_mlstring_explode (cv_snd (cv_fst (cv_fst cv0))));
            let cv3 :=
              if h : c2b (cv_source_lift_consts_is_Fun (cv_source_lift_consts_tree_exp (cv_fst (cv_snd cv0)))) then
                cv_lower_alt (cv.Num 1) cv1 cv2 cv_st (cv_fst (cv_snd cv0))
              else
                cv_lift_finish (cv_lift_now (cv.Num 1) cv1 (cv_fst (cv_snd cv0)))
                  (cv_lower_alt (cv_pick_mode (cv.Num 1) cv1 (cv_fst (cv_snd cv0))) cv1 cv2 cv_st (cv_fst (cv_snd cv0)));
            if h : c2b (cv_ispair cv3) then
              let cv4 := cv_funs_alt cv_bound cv_ren (cv_snd cv3) (cv_snd (cv_fst cv0)) (cv_snd (cv_snd cv0));
              cv_if (cv_ispair cv4)
                (cv.Pair
                  (cv.Pair (cv.Pair (cv_fst (cv_fst (cv_fst cv0))) (cv.Pair (cv_snd (cv_fst (cv_fst cv0))) (cv_fst cv3)))
                    (cv_fst cv4))
                  (cv_snd cv4))
                (cv.Num 0)
            else cv.Num 0
          else cv.Pair (cv.Num 0) cv_st
        else cv.Num 0
      else cv.Pair (cv.Num 0) cv_st
    else cv.Num 0
  termination_by _ _ _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_v.
    cv_every_tree_value cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_source_lift_consts_tree_value (cv_fst cv_v)) (cv_every_tree_value (cv_snd cv_v)) (cv$Num 0)) (cv$Num 1) -/
def cv_every_tree_value (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_source_lift_consts_tree_value (cv_fst cv_v)) (cv_every_tree_value (cv_snd cv_v)) (cv.Num 0)) (cv.Num 1)

/- HOL4: ∀cv_x cv_n.
    cv_source_lift_consts_bump cv_x cv_n =
    cv_if
      (cv_isPREFIX
         (cv$Pair (cv$Num 99)
            (cv$Pair (cv$Num 111)
               (cv$Pair (cv$Num 110)
                  (cv$Pair (cv$Num 115)
                     (cv$Pair (cv$Num 116)
                        (cv$Pair (cv$Num 97)
                           (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 95) (cv$Num 0))))))))))
         (cv_mlstring_explode cv_x)) (cv_max cv_n (cv_add (cv_LENGTH (cv_mlstring_explode cv_x)) (cv$Num 1))) cv_n -/
def cv_source_lift_consts_bump (cv_x : cv) (cv_n : cv) : cv :=
  cv_if
    (cv_isPREFIX
      (cv.Pair (cv.Num 99)
        (cv.Pair (cv.Num 111)
          (cv.Pair (cv.Num 110)
            (cv.Pair (cv.Num 115)
              (cv.Pair (cv.Num 116)
                (cv.Pair (cv.Num 97)
                  (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 95) (cv.Num 0))))))))))
      (cv_mlstring_explode cv_x))
    (cv_max cv_n (cv_add (cv_LENGTH (cv_mlstring_explode cv_x)) (cv.Num 1))) cv_n

/- HOL4: ∀cv_v cv_n.
    cv_source_lift_consts_bump_all cv_v cv_n =
    cv_if (cv_ispair cv_v)
      (cv_source_lift_consts_bump_all (cv_snd cv_v) (cv_source_lift_consts_bump (cv_fst cv_v) cv_n)) cv_n -/
def cv_source_lift_consts_bump_all (cv_v : cv) (cv_n : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_source_lift_consts_bump_all (cv_snd cv_v) (cv_source_lift_consts_bump (cv_fst cv_v) cv_n))
    cv_n

/- HOL4: (∀cv_v cv_n.
     cv_source_lift_consts_bump_pat cv_n cv_v =
     cv_if (cv_ispair cv_v)
       (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v)) (cv_source_lift_consts_bump_pat cv_n (cv_fst (cv_snd cv_v)))
                (cv_source_lift_consts_bump_pat (cv_source_lift_consts_bump (cv_snd (cv_snd cv_v)) cv_n)
                   (cv_fst (cv_snd cv_v)))) (cv_source_lift_consts_bump_pat cv_n (cv_snd cv_v)))
          (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv_source_lift_consts_bump_pats cv_n (cv_snd (cv_snd cv_v))) cv_n)
             (cv_source_lift_consts_bump (cv_snd cv_v) cv_n))) cv_n) ∧
  ∀cv_v cv_n.
    cv_source_lift_consts_bump_pats cv_n cv_v =
    cv_if (cv_ispair cv_v)
      (cv_source_lift_consts_bump_pats (cv_source_lift_consts_bump_pat cv_n (cv_fst cv_v)) (cv_snd cv_v)) cv_n -/
mutual
def cv_source_lift_consts_bump_pat (cv_n : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v)) (cv_source_lift_consts_bump_pat cv_n (cv_fst (cv_snd cv_v)))
          (cv_source_lift_consts_bump_pat (cv_source_lift_consts_bump (cv_snd (cv_snd cv_v)) cv_n)
            (cv_fst (cv_snd cv_v))))
        (cv_source_lift_consts_bump_pat cv_n (cv_snd cv_v)))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv_source_lift_consts_bump_pats cv_n (cv_snd (cv_snd cv_v))) cv_n)
        (cv_source_lift_consts_bump (cv_snd cv_v) cv_n)))
    cv_n
def cv_source_lift_consts_bump_pats (cv_n : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_source_lift_consts_bump_pats (cv_source_lift_consts_bump_pat cv_n (cv_fst cv_v)) (cv_snd cv_v)) cv_n
end

/- HOL4: ∀cv. cv_source_lift_consts_str_empty cv = cv$Num 0 -/
def cv_source_lift_consts_str_empty (cv : HOL.cv) : HOL.cv := HOL.cv.Num 0

/- HOL4: (∀cv_v cv_t.
     cv_source_lift_consts_annotate_exp cv_t cv_v =
     cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 13) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 14) (cv_fst cv_v))
                (let
                   cv0 = cv_source_lift_consts_annotate_exp cv_t (cv_fst (cv_snd cv_v))
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (cv$Pair
                           (cv$Pair (cv$Pair (cv$Num 15) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                              (cv$Pair (cv_snd (cv_snd cv0)) (cv$Pair (cv$Num 0) (cv$Pair (cv_fst cv0) (cv$Num 0)))))
                           (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))) (cv$Num 0)) (cv$Num 0))
                (cv$Pair
                   (cv$Pair (cv$Pair (cv$Num 14) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                      (cv$Pair (cv_source_lift_consts_str_empty (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Num 0))))
                   (cv$Pair (cv$Num 0) (cv_source_lift_consts_str_empty (cv$Num 0)))))
             (cv_source_lift_consts_annotate_exp cv_t (cv_fst (cv_snd cv_v))))
          (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
                (let
                   cv0 = cv_fun_names (cv_fst (cv_snd cv_v));
                   cv1 = cv_source_lift_consts_annotate_funs cv_t (cv_fst (cv_snd cv_v))
                 in
                   cv_if (cv_ispair cv1)
                     (cv_if (cv_ispair (cv_snd cv1))
                        (let
                           cv2 = cv_source_lift_consts_delete_all cv0 (cv_snd (cv_snd cv1));
                           cv3 = cv_source_lift_consts_annotate_exp cv_t (cv_snd (cv_snd cv_v))
                         in
                           cv_if (cv_ispair cv3)
                             (cv_if (cv_ispair (cv_snd cv3))
                                (cv$Pair
                                   (cv$Pair
                                      (cv$Pair (cv$Num 11) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                                      (cv$Pair cv2 (cv$Pair (cv$Num 0) (cv$Pair (cv_fst cv3) (cv_fst cv1)))))
                                   (cv$Pair
                                      (cv_source_lift_consts_bump_all cv0
                                         (cv_max (cv_fst (cv_snd cv1)) (cv_fst (cv_snd cv3))))
                                      (cv_source_lift_consts_delete_all cv0
                                         (cv_st_union (cv_snd (cv_snd cv3)) (cv_snd (cv_snd cv1)))))) (cv$Num 0))
                             (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                (let
                   cv0 = cv_source_lift_consts_annotate_exp cv_t (cv_fst (cv_snd (cv_snd cv_v)))
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (let
                           cv1 = cv_source_lift_consts_annotate_exp cv_t (cv_snd (cv_snd (cv_snd cv_v)))
                         in
                           cv_if (cv_ispair cv1)
                             (cv_if (cv_ispair (cv_snd cv1))
                                (let
                                   cv2 =
                                     cv_st_union (cv_snd (cv_snd cv0))
                                       (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                                          (cv_st_del (cv_snd (cv_snd cv1))
                                             (cv_mlstring_explode (cv_snd (cv_fst (cv_snd cv_v)))))
                                          (cv_snd (cv_snd cv1)));
                                   cv3 =
                                     cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                                       (cv_source_lift_consts_bump (cv_snd (cv_fst (cv_snd cv_v)))
                                          (cv_max (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1))))
                                       (cv_max (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1)))
                                 in
                                   cv$Pair
                                     (cv$Pair
                                        (cv$Pair (cv$Num 10)
                                           (cv$Pair (cv_fst (cv_snd cv_v))
                                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                                        (cv$Pair cv2
                                           (cv$Pair (cv$Num 0) (cv$Pair (cv_fst cv0) (cv$Pair (cv_fst cv1) (cv$Num 0))))))
                                     (cv$Pair cv3 cv2)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
             (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                (let
                   cv0 = cv_source_lift_consts_annotate_exp cv_t (cv_fst (cv_snd cv_v))
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (let
                           cv1 = cv_source_lift_consts_annotate_pes cv_t (cv_snd (cv_snd cv_v))
                         in
                           cv_if (cv_ispair cv1)
                             (cv_if (cv_ispair (cv_snd cv1))
                                (let
                                   cv2 = cv_st_union (cv_snd (cv_snd cv0)) (cv_snd (cv_snd cv1))
                                 in
                                   cv$Pair
                                     (cv$Pair
                                        (cv$Pair (cv$Num 9) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                                        (cv$Pair cv2 (cv$Pair (cv$Num 0) (cv$Pair (cv_fst cv0) (cv_fst cv1)))))
                                     (cv$Pair (cv_max (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1))) cv2)) (cv$Num 0))
                             (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                (let
                   cv0 = cv_source_lift_consts_annotate_exp cv_t (cv_fst (cv_snd cv_v))
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (let
                           cv1 = cv_source_lift_consts_annotate_exp cv_t (cv_fst (cv_snd (cv_snd cv_v)))
                         in
                           cv_if (cv_ispair cv1)
                             (cv_if (cv_ispair (cv_snd cv1))
                                (let
                                   cv2 = cv_source_lift_consts_annotate_exp cv_t (cv_snd (cv_snd (cv_snd cv_v)))
                                 in
                                   cv_if (cv_ispair cv2)
                                     (cv_if (cv_ispair (cv_snd cv2))
                                        (let
                                           cv3 =
                                             cv_st_union (cv_snd (cv_snd cv0))
                                               (cv_st_union (cv_snd (cv_snd cv1)) (cv_snd (cv_snd cv2)))
                                         in
                                           cv$Pair
                                             (cv$Pair
                                                (cv$Pair (cv$Num 8)
                                                   (cv$Pair (cv_fst (cv_snd cv_v))
                                                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                                         (cv_snd (cv_snd (cv_snd cv_v))))))
                                                (cv$Pair cv3
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv_fst cv0)
                                                         (cv$Pair (cv_fst cv1) (cv$Pair (cv_fst cv2) (cv$Num 0)))))))
                                             (cv$Pair
                                                (cv_max (cv_fst (cv_snd cv0))
                                                   (cv_max (cv_fst (cv_snd cv1)) (cv_fst (cv_snd cv2)))) cv3))
                                        (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))))
       (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
                (let
                   cv0 = cv_source_lift_consts_annotate_exp cv_t (cv_fst (cv_snd (cv_snd cv_v)))
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (let
                           cv1 = cv_source_lift_consts_annotate_exp cv_t (cv_snd (cv_snd (cv_snd cv_v)))
                         in
                           cv_if (cv_ispair cv1)
                             (cv_if (cv_ispair (cv_snd cv1))
                                (let
                                   cv2 = cv_st_union (cv_snd (cv_snd cv0)) (cv_snd (cv_snd cv1))
                                 in
                                   cv$Pair
                                     (cv$Pair
                                        (cv$Pair (cv$Num 7)
                                           (cv$Pair (cv_fst (cv_snd cv_v))
                                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                                        (cv$Pair cv2
                                           (cv$Pair (cv$Num 0) (cv$Pair (cv_fst cv0) (cv$Pair (cv_fst cv1) (cv$Num 0))))))
                                     (cv$Pair (cv_max (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1))) cv2)) (cv$Num 0))
                             (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                (let
                   cv0 = cv_source_lift_consts_annotate_exps cv_t (cv_snd (cv_snd cv_v))
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (cv$Pair
                           (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                              (cv$Pair (cv_snd (cv_snd cv0)) (cv$Pair (cv$Num 0) (cv_fst cv0))))
                           (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))) (cv$Num 0)) (cv$Num 0)))
             (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
                (let
                   cv0 = cv_source_lift_consts_annotate_exp cv_t (cv_snd (cv_snd cv_v))
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (let
                           cv1 = cv_st_del (cv_snd (cv_snd cv0)) (cv_mlstring_explode (cv_fst (cv_snd cv_v)))
                         in
                           cv$Pair
                             (cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                                (cv$Pair cv1 (cv$Pair (cv$Num 1) (cv$Pair (cv_fst cv0) (cv$Num 0)))))
                             (cv$Pair (cv_source_lift_consts_bump (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv0))) cv1))
                        (cv$Num 0)) (cv$Num 0))
                (let
                   cv0 =
                     cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v))) (cv_source_lift_consts_str_empty (cv$Num 0))
                       (cv_if (cv_ispair (cv_snd cv_v))
                          (cv_st_set (cv_source_lift_consts_str_empty (cv$Num 0))
                             (cv_mlstring_explode (cv_snd (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0));
                   cv1 =
                     cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                       (cv_if (cv_ispair (cv_snd cv_v)) (cv_source_lift_consts_bump (cv_snd (cv_snd cv_v)) (cv$Num 0))
                          (cv$Num 0))
                 in
                   cv$Pair (cv$Pair (cv$Pair (cv$Num 4) (cv_snd cv_v)) (cv$Pair cv0 (cv$Pair (cv$Num 0) (cv$Num 0))))
                     (cv$Pair cv1 cv0))))
          (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
                (let
                   cv0 = cv_source_lift_consts_annotate_exps cv_t (cv_snd (cv_snd cv_v))
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (cv$Pair
                           (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                              (cv$Pair (cv_snd (cv_snd cv0)) (cv$Pair (cv_every_tree_value (cv_fst cv0)) (cv_fst cv0))))
                           (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))) (cv$Num 0)) (cv$Num 0))
                (cv$Pair
                   (cv$Pair (cv$Pair (cv$Num 2) (cv_snd cv_v))
                      (cv$Pair (cv_source_lift_consts_str_empty (cv$Num 0)) (cv$Pair (cv$Num 1) (cv$Num 0))))
                   (cv$Pair (cv$Num 0) (cv_source_lift_consts_str_empty (cv$Num 0)))))
             (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
                (let
                   cv0 = cv_source_lift_consts_annotate_exp cv_t (cv_fst (cv_snd cv_v))
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (let
                           cv1 = cv_source_lift_consts_annotate_pes cv_t (cv_snd (cv_snd cv_v))
                         in
                           cv_if (cv_ispair cv1)
                             (cv_if (cv_ispair (cv_snd cv1))
                                (let
                                   cv2 = cv_st_union (cv_snd (cv_snd cv0)) (cv_snd (cv_snd cv1))
                                 in
                                   cv$Pair
                                     (cv$Pair
                                        (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                                        (cv$Pair cv2 (cv$Pair (cv$Num 0) (cv$Pair (cv_fst cv0) (cv_fst cv1)))))
                                     (cv$Pair (cv_max (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1))) cv2)) (cv$Num 0))
                             (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                (cv_if (cv_ispair cv_v)
                   (let
                      cv0 = cv_source_lift_consts_annotate_exp cv_t (cv_snd cv_v)
                    in
                      cv_if (cv_ispair cv0)
                        (cv_if (cv_ispair (cv_snd cv0))
                           (cv$Pair
                              (cv$Pair (cv$Pair (cv$Num 0) (cv_snd cv_v))
                                 (cv$Pair (cv_snd (cv_snd cv0)) (cv$Pair (cv$Num 0) (cv$Pair (cv_fst cv0) (cv$Num 0)))))
                              (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))))) ∧
  (∀cv_v cv_t.
     cv_source_lift_consts_annotate_exps cv_t cv_v =
     cv_if (cv_ispair cv_v)
       (let
          cv0 = cv_source_lift_consts_annotate_exp cv_t (cv_fst cv_v)
        in
          cv_if (cv_ispair cv0)
            (cv_if (cv_ispair (cv_snd cv0))
               (cv_if (cv_NULL (cv_snd cv_v))
                  (cv$Pair (cv$Pair (cv_fst cv0) (cv$Num 0)) (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
                  (let
                     cv1 = cv_source_lift_consts_annotate_exps cv_t (cv_snd cv_v)
                   in
                     cv_if (cv_ispair cv1)
                       (cv_if (cv_ispair (cv_snd cv1))
                          (cv$Pair (cv$Pair (cv_fst cv0) (cv_fst cv1))
                             (cv$Pair (cv_max (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1)))
                                (cv_st_union (cv_snd (cv_snd cv0)) (cv_snd (cv_snd cv1))))) (cv$Num 0)) (cv$Num 0)))
               (cv$Num 0)) (cv$Num 0))
       (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv_source_lift_consts_str_empty (cv$Num 0))))) ∧
  (∀cv_v cv_t.
     cv_source_lift_consts_annotate_pes cv_t cv_v =
     cv_if (cv_ispair cv_v)
       (cv_if (cv_ispair (cv_fst cv_v))
          (let
             cv0 = cv_source_lift_consts_annotate_exp cv_t (cv_snd (cv_fst cv_v))
           in
             cv_if (cv_ispair cv0)
               (cv_if (cv_ispair (cv_snd cv0))
                  (let
                     cv1 =
                       cv_source_lift_consts_delete_all (cv_ast_pat_bindings (cv_fst (cv_fst cv_v)))
                         (cv_snd (cv_snd cv0));
                     cv2 = cv_source_lift_consts_annotate_pes cv_t (cv_snd cv_v)
                   in
                     cv_if (cv_ispair cv2)
                       (cv_if (cv_ispair (cv_snd cv2))
                          (cv$Pair (cv$Pair (cv_fst cv0) (cv_fst cv2))
                             (cv$Pair
                                (cv_max (cv_source_lift_consts_bump_pat (cv_fst (cv_snd cv0)) (cv_fst (cv_fst cv_v)))
                                   (cv_fst (cv_snd cv2))) (cv_st_union cv1 (cv_snd (cv_snd cv2))))) (cv$Num 0))
                       (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
       (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv_source_lift_consts_str_empty (cv$Num 0))))) ∧
  ∀cv_v cv_t.
    cv_source_lift_consts_annotate_funs cv_t cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_ispair (cv_snd (cv_fst cv_v)))
            (let
               cv0 = cv_source_lift_consts_annotate_exp cv_t (cv_snd (cv_snd (cv_fst cv_v)))
             in
               cv_if (cv_ispair cv0)
                 (cv_if (cv_ispair (cv_snd cv0))
                    (let
                       cv1 = cv_st_del (cv_snd (cv_snd cv0)) (cv_mlstring_explode (cv_fst (cv_snd (cv_fst cv_v))));
                       cv2 = cv_source_lift_consts_annotate_funs cv_t (cv_snd cv_v)
                     in
                       cv_if (cv_ispair cv2)
                         (cv_if (cv_ispair (cv_snd cv2))
                            (cv$Pair (cv$Pair (cv_fst cv0) (cv_fst cv2))
                               (cv$Pair
                                  (cv_max
                                     (cv_source_lift_consts_bump (cv_fst (cv_fst cv_v))
                                        (cv_source_lift_consts_bump (cv_fst (cv_snd (cv_fst cv_v)))
                                           (cv_fst (cv_snd cv0)))) (cv_fst (cv_snd cv2)))
                                  (cv_st_union cv1 (cv_snd (cv_snd cv2))))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                 (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
      (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv_source_lift_consts_str_empty (cv$Num 0)))) -/
mutual
def cv_source_lift_consts_annotate_exp : cv → cv → cv
  | cv_t, cv_v =>
    if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 11) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 13) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 14) (cv_fst cv_v)) then
            let cv0 := cv_source_lift_consts_annotate_exp cv_t (cv_fst (cv_snd cv_v));
            cv_if (cv_ispair cv0)
              (cv_if (cv_ispair (cv_snd cv0))
                (cv.Pair
                  (cv.Pair (cv.Pair (cv.Num 15) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_snd (cv_snd cv0)) (cv.Pair (cv.Num 0) (cv.Pair (cv_fst cv0) (cv.Num 0)))))
                  (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
                (cv.Num 0))
              (cv.Num 0)
          else
            cv.Pair
              (cv.Pair (cv.Pair (cv.Num 14) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                (cv.Pair (cv_source_lift_consts_str_empty (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0))))
              (cv.Pair (cv.Num 0) (cv_source_lift_consts_str_empty (cv.Num 0)))
        else cv_source_lift_consts_annotate_exp cv_t (cv_fst (cv_snd cv_v))
      else
        if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 10) (cv_fst cv_v)) then
            let cv0 := cv_fun_names (cv_fst (cv_snd cv_v));
            let cv1 := cv_source_lift_consts_annotate_funs cv_t (cv_fst (cv_snd cv_v));
            if h : c2b (cv_ispair cv1) then
              if h : c2b (cv_ispair (cv_snd cv1)) then
                let cv2 := cv_source_lift_consts_delete_all cv0 (cv_snd (cv_snd cv1));
                let cv3 := cv_source_lift_consts_annotate_exp cv_t (cv_snd (cv_snd cv_v));
                cv_if (cv_ispair cv3)
                  (cv_if (cv_ispair (cv_snd cv3))
                    (cv.Pair
                      (cv.Pair (cv.Pair (cv.Num 11) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                        (cv.Pair cv2 (cv.Pair (cv.Num 0) (cv.Pair (cv_fst cv3) (cv_fst cv1)))))
                      (cv.Pair (cv_source_lift_consts_bump_all cv0 (cv_max (cv_fst (cv_snd cv1)) (cv_fst (cv_snd cv3))))
                        (cv_source_lift_consts_delete_all cv0 (cv_st_union (cv_snd (cv_snd cv3)) (cv_snd (cv_snd cv1))))))
                    (cv.Num 0))
                  (cv.Num 0)
              else cv.Num 0
            else cv.Num 0
          else
            let cv0 := cv_source_lift_consts_annotate_exp cv_t (cv_fst (cv_snd (cv_snd cv_v)));
            if h : c2b (cv_ispair cv0) then
              if h : c2b (cv_ispair (cv_snd cv0)) then
                let cv1 := cv_source_lift_consts_annotate_exp cv_t (cv_snd (cv_snd (cv_snd cv_v)));
                cv_if (cv_ispair cv1)
                  (cv_if (cv_ispair (cv_snd cv1))
                    (let cv2 :=
                      cv_st_union (cv_snd (cv_snd cv0))
                        (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                          (cv_st_del (cv_snd (cv_snd cv1)) (cv_mlstring_explode (cv_snd (cv_fst (cv_snd cv_v)))))
                          (cv_snd (cv_snd cv1)));
                    let cv3 :=
                      cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                        (cv_source_lift_consts_bump (cv_snd (cv_fst (cv_snd cv_v)))
                          (cv_max (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1))))
                        (cv_max (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1)));
                    cv.Pair
                      (cv.Pair
                        (cv.Pair (cv.Num 10)
                          (cv.Pair (cv_fst (cv_snd cv_v))
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv.Pair cv2 (cv.Pair (cv.Num 0) (cv.Pair (cv_fst cv0) (cv.Pair (cv_fst cv1) (cv.Num 0))))))
                      (cv.Pair cv3 cv2))
                    (cv.Num 0))
                  (cv.Num 0)
              else cv.Num 0
            else cv.Num 0
        else
          if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
            let cv0 := cv_source_lift_consts_annotate_exp cv_t (cv_fst (cv_snd cv_v));
            if h : c2b (cv_ispair cv0) then
              if h : c2b (cv_ispair (cv_snd cv0)) then
                let cv1 := cv_source_lift_consts_annotate_pes cv_t (cv_snd (cv_snd cv_v));
                cv_if (cv_ispair cv1)
                  (cv_if (cv_ispair (cv_snd cv1))
                    (let cv2 := cv_st_union (cv_snd (cv_snd cv0)) (cv_snd (cv_snd cv1));
                    cv.Pair
                      (cv.Pair (cv.Pair (cv.Num 9) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                        (cv.Pair cv2 (cv.Pair (cv.Num 0) (cv.Pair (cv_fst cv0) (cv_fst cv1)))))
                      (cv.Pair (cv_max (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1))) cv2))
                    (cv.Num 0))
                  (cv.Num 0)
              else cv.Num 0
            else cv.Num 0
          else
            let cv0 := cv_source_lift_consts_annotate_exp cv_t (cv_fst (cv_snd cv_v));
            if h : c2b (cv_ispair cv0) then
              if h : c2b (cv_ispair (cv_snd cv0)) then
                let cv1 := cv_source_lift_consts_annotate_exp cv_t (cv_fst (cv_snd (cv_snd cv_v)));
                if h : c2b (cv_ispair cv1) then
                  if h : c2b (cv_ispair (cv_snd cv1)) then
                    let cv2 := cv_source_lift_consts_annotate_exp cv_t (cv_snd (cv_snd (cv_snd cv_v)));
                    cv_if (cv_ispair cv2)
                      (cv_if (cv_ispair (cv_snd cv2))
                        (let cv3 :=
                          cv_st_union (cv_snd (cv_snd cv0)) (cv_st_union (cv_snd (cv_snd cv1)) (cv_snd (cv_snd cv2)));
                        cv.Pair
                          (cv.Pair
                            (cv.Pair (cv.Num 8)
                              (cv.Pair (cv_fst (cv_snd cv_v))
                                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                            (cv.Pair cv3
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv_fst cv0) (cv.Pair (cv_fst cv1) (cv.Pair (cv_fst cv2) (cv.Num 0)))))))
                          (cv.Pair (cv_max (cv_fst (cv_snd cv0)) (cv_max (cv_fst (cv_snd cv1)) (cv_fst (cv_snd cv2))))
                            cv3))
                        (cv.Num 0))
                      (cv.Num 0)
                  else cv.Num 0
                else cv.Num 0
              else cv.Num 0
            else cv.Num 0
    else
      if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
            let cv0 := cv_source_lift_consts_annotate_exp cv_t (cv_fst (cv_snd (cv_snd cv_v)));
            if h : c2b (cv_ispair cv0) then
              if h : c2b (cv_ispair (cv_snd cv0)) then
                let cv1 := cv_source_lift_consts_annotate_exp cv_t (cv_snd (cv_snd (cv_snd cv_v)));
                cv_if (cv_ispair cv1)
                  (cv_if (cv_ispair (cv_snd cv1))
                    (let cv2 := cv_st_union (cv_snd (cv_snd cv0)) (cv_snd (cv_snd cv1));
                    cv.Pair
                      (cv.Pair
                        (cv.Pair (cv.Num 7)
                          (cv.Pair (cv_fst (cv_snd cv_v))
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv.Pair cv2 (cv.Pair (cv.Num 0) (cv.Pair (cv_fst cv0) (cv.Pair (cv_fst cv1) (cv.Num 0))))))
                      (cv.Pair (cv_max (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1))) cv2))
                    (cv.Num 0))
                  (cv.Num 0)
              else cv.Num 0
            else cv.Num 0
          else
            let cv0 := cv_source_lift_consts_annotate_exps cv_t (cv_snd (cv_snd cv_v));
            cv_if (cv_ispair cv0)
              (cv_if (cv_ispair (cv_snd cv0))
                (cv.Pair
                  (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_snd (cv_snd cv0)) (cv.Pair (cv.Num 0) (cv_fst cv0))))
                  (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
                (cv.Num 0))
              (cv.Num 0)
        else
          if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
            let cv0 := cv_source_lift_consts_annotate_exp cv_t (cv_snd (cv_snd cv_v));
            cv_if (cv_ispair cv0)
              (cv_if (cv_ispair (cv_snd cv0))
                (let cv1 := cv_st_del (cv_snd (cv_snd cv0)) (cv_mlstring_explode (cv_fst (cv_snd cv_v)));
                cv.Pair
                  (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                    (cv.Pair cv1 (cv.Pair (cv.Num 1) (cv.Pair (cv_fst cv0) (cv.Num 0)))))
                  (cv.Pair (cv_source_lift_consts_bump (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv0))) cv1))
                (cv.Num 0))
              (cv.Num 0)
          else
            let cv0 :=
              cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v))) (cv_source_lift_consts_str_empty (cv.Num 0))
                (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_st_set (cv_source_lift_consts_str_empty (cv.Num 0)) (cv_mlstring_explode (cv_snd (cv_snd cv_v)))
                    (cv.Num 0))
                  (cv.Num 0));
            let cv1 :=
              cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v))) (cv.Num 0)
                (cv_if (cv_ispair (cv_snd cv_v)) (cv_source_lift_consts_bump (cv_snd (cv_snd cv_v)) (cv.Num 0))
                  (cv.Num 0));
            cv.Pair (cv.Pair (cv.Pair (cv.Num 4) (cv_snd cv_v)) (cv.Pair cv0 (cv.Pair (cv.Num 0) (cv.Num 0))))
              (cv.Pair cv1 cv0)
      else
        if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
            let cv0 := cv_source_lift_consts_annotate_exps cv_t (cv_snd (cv_snd cv_v));
            cv_if (cv_ispair cv0)
              (cv_if (cv_ispair (cv_snd cv0))
                (cv.Pair
                  (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_snd (cv_snd cv0)) (cv.Pair (cv_every_tree_value (cv_fst cv0)) (cv_fst cv0))))
                  (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
                (cv.Num 0))
              (cv.Num 0)
          else
            cv.Pair
              (cv.Pair (cv.Pair (cv.Num 2) (cv_snd cv_v))
                (cv.Pair (cv_source_lift_consts_str_empty (cv.Num 0)) (cv.Pair (cv.Num 1) (cv.Num 0))))
              (cv.Pair (cv.Num 0) (cv_source_lift_consts_str_empty (cv.Num 0)))
        else
          if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
            let cv0 := cv_source_lift_consts_annotate_exp cv_t (cv_fst (cv_snd cv_v));
            if h : c2b (cv_ispair cv0) then
              if h : c2b (cv_ispair (cv_snd cv0)) then
                let cv1 := cv_source_lift_consts_annotate_pes cv_t (cv_snd (cv_snd cv_v));
                cv_if (cv_ispair cv1)
                  (cv_if (cv_ispair (cv_snd cv1))
                    (let cv2 := cv_st_union (cv_snd (cv_snd cv0)) (cv_snd (cv_snd cv1));
                    cv.Pair
                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                        (cv.Pair cv2 (cv.Pair (cv.Num 0) (cv.Pair (cv_fst cv0) (cv_fst cv1)))))
                      (cv.Pair (cv_max (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1))) cv2))
                    (cv.Num 0))
                  (cv.Num 0)
              else cv.Num 0
            else cv.Num 0
          else
            if h : c2b (cv_ispair cv_v) then
              let cv0 := cv_source_lift_consts_annotate_exp cv_t (cv_snd cv_v);
              cv_if (cv_ispair cv0)
                (cv_if (cv_ispair (cv_snd cv0))
                  (cv.Pair
                    (cv.Pair (cv.Pair (cv.Num 0) (cv_snd cv_v))
                      (cv.Pair (cv_snd (cv_snd cv0)) (cv.Pair (cv.Num 0) (cv.Pair (cv_fst cv0) (cv.Num 0)))))
                    (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
                  (cv.Num 0))
                (cv.Num 0)
            else cv.Num 0
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_source_lift_consts_annotate_exps : cv → cv → cv
  | cv_t, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      let cv0 := cv_source_lift_consts_annotate_exp cv_t (cv_fst cv_v);
      if h : c2b (cv_ispair cv0) then
        if h : c2b (cv_ispair (cv_snd cv0)) then
          if h : c2b (cv_NULL (cv_snd cv_v)) then
            cv.Pair (cv.Pair (cv_fst cv0) (cv.Num 0)) (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))
          else
            let cv1 := cv_source_lift_consts_annotate_exps cv_t (cv_snd cv_v);
            cv_if (cv_ispair cv1)
              (cv_if (cv_ispair (cv_snd cv1))
                (cv.Pair (cv.Pair (cv_fst cv0) (cv_fst cv1))
                  (cv.Pair (cv_max (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1)))
                    (cv_st_union (cv_snd (cv_snd cv0)) (cv_snd (cv_snd cv1)))))
                (cv.Num 0))
              (cv.Num 0)
        else cv.Num 0
      else cv.Num 0
    else cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv_source_lift_consts_str_empty (cv.Num 0)))
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_source_lift_consts_annotate_pes : cv → cv → cv
  | cv_t, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        let cv0 := cv_source_lift_consts_annotate_exp cv_t (cv_snd (cv_fst cv_v));
        if h : c2b (cv_ispair cv0) then
          if h : c2b (cv_ispair (cv_snd cv0)) then
            let cv1 :=
              cv_source_lift_consts_delete_all (cv_ast_pat_bindings (cv_fst (cv_fst cv_v))) (cv_snd (cv_snd cv0));
            let cv2 := cv_source_lift_consts_annotate_pes cv_t (cv_snd cv_v);
            cv_if (cv_ispair cv2)
              (cv_if (cv_ispair (cv_snd cv2))
                (cv.Pair (cv.Pair (cv_fst cv0) (cv_fst cv2))
                  (cv.Pair
                    (cv_max (cv_source_lift_consts_bump_pat (cv_fst (cv_snd cv0)) (cv_fst (cv_fst cv_v)))
                      (cv_fst (cv_snd cv2)))
                    (cv_st_union cv1 (cv_snd (cv_snd cv2)))))
                (cv.Num 0))
              (cv.Num 0)
          else cv.Num 0
        else cv.Num 0
      else cv.Num 0
    else cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv_source_lift_consts_str_empty (cv.Num 0)))
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_source_lift_consts_annotate_funs : cv → cv → cv
  | cv_t, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        if h : c2b (cv_ispair (cv_snd (cv_fst cv_v))) then
          let cv0 := cv_source_lift_consts_annotate_exp cv_t (cv_snd (cv_snd (cv_fst cv_v)));
          if h : c2b (cv_ispair cv0) then
            if h : c2b (cv_ispair (cv_snd cv0)) then
              let cv1 := cv_st_del (cv_snd (cv_snd cv0)) (cv_mlstring_explode (cv_fst (cv_snd (cv_fst cv_v))));
              let cv2 := cv_source_lift_consts_annotate_funs cv_t (cv_snd cv_v);
              cv_if (cv_ispair cv2)
                (cv_if (cv_ispair (cv_snd cv2))
                  (cv.Pair (cv.Pair (cv_fst cv0) (cv_fst cv2))
                    (cv.Pair
                      (cv_max
                        (cv_source_lift_consts_bump (cv_fst (cv_fst cv_v))
                          (cv_source_lift_consts_bump (cv_fst (cv_snd (cv_fst cv_v))) (cv_fst (cv_snd cv0))))
                        (cv_fst (cv_snd cv2)))
                      (cv_st_union cv1 (cv_snd (cv_snd cv2)))))
                  (cv.Num 0))
                (cv.Num 0)
            else cv.Num 0
          else cv.Num 0
        else cv.Num 0
      else cv.Num 0
    else cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv_source_lift_consts_str_empty (cv.Num 0)))
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_ds cv_d.
    cv_source_lift_consts_make_local cv_ds cv_d =
    cv_if (cv_NULL cv_ds) cv_d (cv$Pair (cv$Num 6) (cv$Pair (cv_REVERSE cv_ds) (cv$Pair cv_d (cv$Num 0)))) -/
def cv_source_lift_consts_make_local (cv_ds : cv) (cv_d : cv) : cv :=
  cv_if (cv_NULL cv_ds) cv_d (cv.Pair (cv.Num 6) (cv.Pair (cv_REVERSE cv_ds) (cv.Pair cv_d (cv.Num 0))))

/- HOL4: (∀cv_v.
     cv_source_lift_consts_compile_dec cv_v =
     cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                (cv$Pair (cv$Num 8) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                (cv$Pair (cv$Num 7) (cv_snd cv_v)))
             (cv$Pair (cv$Num 6)
                (cv$Pair (cv_source_lift_consts_compile_decs (cv_fst (cv_snd cv_v)))
                   (cv_source_lift_consts_compile_decs (cv_snd (cv_snd cv_v))))))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
             (cv$Pair (cv$Num 5)
                (cv$Pair (cv_fst (cv_snd cv_v)) (cv_source_lift_consts_compile_decs (cv_snd (cv_snd cv_v)))))
             (cv$Pair (cv$Num 4)
                (cv$Pair (cv_fst (cv_snd cv_v))
                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv$Pair (cv$Num 3)
                (cv$Pair (cv_fst (cv_snd cv_v))
                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
             (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv_if (cv_sub (cv$Num 1) (cv_no_Open_funs (cv_snd (cv_snd cv_v))))
                (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                (let
                   cv0 = cv_fun_names (cv_snd (cv_snd cv_v));
                   cv1 = cv_source_lift_consts_annotate_funs (cv$Num 0) (cv_snd (cv_snd cv_v))
                 in
                   cv_if (cv_ispair cv1)
                     (cv_if (cv_ispair (cv_snd cv1))
                        (let
                           cv2 =
                             cv$Pair (cv_fst (cv_snd cv1))
                               (cv$Pair (cv$Num 0) (cv_source_lift_consts_bind_all cv0 (cv_snd (cv_snd cv1))));
                           cv3 =
                             cv_funs_alt
                               (cv_source_lift_consts_bind_all cv0 (cv_source_lift_consts_str_empty (cv$Num 0)))
                               (cv$Num 0) cv2 (cv_fun_heads (cv_snd (cv_snd cv_v))) (cv_fst cv1)
                         in
                           cv_if (cv_ispair cv3)
                             (cv_if (cv_ispair (cv_snd cv3))
                                (cv_if (cv_ispair (cv_snd (cv_snd cv3)))
                                   (cv_source_lift_consts_make_local (cv_fst (cv_snd (cv_snd cv3)))
                                      (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_fst cv3)))) (cv$Num 0))
                                (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
             (cv_if (cv_ispair cv_v)
                (cv_if (cv_sub (cv$Num 1) (cv_no_Open_alt (cv_snd (cv_snd (cv_snd cv_v)))))
                   (cv$Pair (cv$Num 0)
                      (cv$Pair (cv_fst (cv_snd cv_v))
                         (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                   (let
                      cv0 = cv_source_lift_consts_annotate_exp (cv$Num 0) (cv_snd (cv_snd (cv_snd cv_v)))
                    in
                      cv_if (cv_ispair cv0)
                        (cv_if (cv_ispair (cv_snd cv0))
                           (let
                              cv1 =
                                cv$Pair
                                  (cv_source_lift_consts_bump_pat (cv_fst (cv_snd cv0)) (cv_fst (cv_snd (cv_snd cv_v))))
                                  (cv$Pair (cv$Num 0)
                                     (cv_source_lift_consts_bind_all
                                        (cv_ast_pat_bindings (cv_fst (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd cv0))));
                              cv2 =
                                cv_lower_alt (cv$Num 0) (cv_source_lift_consts_str_empty (cv$Num 0)) (cv$Num 0) cv1
                                  (cv_fst cv0)
                            in
                              cv_if (cv_ispair cv2)
                                (cv_if (cv_ispair (cv_snd cv2))
                                   (cv_if (cv_ispair (cv_snd (cv_snd cv2)))
                                      (cv_source_lift_consts_make_local (cv_fst (cv_snd (cv_snd cv2)))
                                         (cv$Pair (cv$Num 0)
                                            (cv$Pair (cv_fst (cv_snd cv_v))
                                               (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst cv2))))) (cv$Num 0))
                                   (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))) (cv$Num 0))))) ∧
  ∀cv_v.
    cv_source_lift_consts_compile_decs cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair (cv_source_lift_consts_compile_dec (cv_fst cv_v)) (cv_source_lift_consts_compile_decs (cv_snd cv_v)))
      (cv$Num 0) -/
mutual
def cv_source_lift_consts_compile_dec : cv → cv
  | cv_v =>
    if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
          cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
            (cv.Pair (cv.Num 8) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
            (cv.Pair (cv.Num 7) (cv_snd cv_v))
        else
          cv.Pair (cv.Num 6)
            (cv.Pair (cv_source_lift_consts_compile_decs (cv_fst (cv_snd cv_v)))
              (cv_source_lift_consts_compile_decs (cv_snd (cv_snd cv_v))))
      else
        if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
          cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_source_lift_consts_compile_decs (cv_snd (cv_snd cv_v))))
        else
          cv.Pair (cv.Num 4)
            (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))
    else
      cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
          (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
        (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
          (cv_if (cv_sub (cv.Num 1) (cv_no_Open_funs (cv_snd (cv_snd cv_v))))
            (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
            (let cv0 := cv_fun_names (cv_snd (cv_snd cv_v));
            let cv1 := cv_source_lift_consts_annotate_funs (cv.Num 0) (cv_snd (cv_snd cv_v));
            cv_if (cv_ispair cv1)
              (cv_if (cv_ispair (cv_snd cv1))
                (let cv2 :=
                  cv.Pair (cv_fst (cv_snd cv1))
                    (cv.Pair (cv.Num 0) (cv_source_lift_consts_bind_all cv0 (cv_snd (cv_snd cv1))));
                let cv3 :=
                  cv_funs_alt (cv_source_lift_consts_bind_all cv0 (cv_source_lift_consts_str_empty (cv.Num 0))) (cv.Num 0)
                    cv2 (cv_fun_heads (cv_snd (cv_snd cv_v))) (cv_fst cv1);
                cv_if (cv_ispair cv3)
                  (cv_if (cv_ispair (cv_snd cv3))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv3)))
                      (cv_source_lift_consts_make_local (cv_fst (cv_snd (cv_snd cv3)))
                        (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_fst cv3))))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Num 0)))
          (cv_if (cv_ispair cv_v)
            (cv_if (cv_sub (cv.Num 1) (cv_no_Open_alt (cv_snd (cv_snd (cv_snd cv_v)))))
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
              (let cv0 := cv_source_lift_consts_annotate_exp (cv.Num 0) (cv_snd (cv_snd (cv_snd cv_v)));
              cv_if (cv_ispair cv0)
                (cv_if (cv_ispair (cv_snd cv0))
                  (let cv1 :=
                    cv.Pair (cv_source_lift_consts_bump_pat (cv_fst (cv_snd cv0)) (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv.Num 0)
                        (cv_source_lift_consts_bind_all (cv_ast_pat_bindings (cv_fst (cv_snd (cv_snd cv_v))))
                          (cv_snd (cv_snd cv0))));
                  let cv2 :=
                    cv_lower_alt (cv.Num 0) (cv_source_lift_consts_str_empty (cv.Num 0)) (cv.Num 0) cv1 (cv_fst cv0);
                  cv_if (cv_ispair cv2)
                    (cv_if (cv_ispair (cv_snd cv2))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv2)))
                        (cv_source_lift_consts_make_local (cv_fst (cv_snd (cv_snd cv2)))
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst cv2)))))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0)))
            (cv.Num 0)))
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_source_lift_consts_compile_decs : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      cv.Pair (cv_source_lift_consts_compile_dec (cv_fst cv_v)) (cv_source_lift_consts_compile_decs (cv_snd cv_v))
    else cv.Num 0
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_p.
    cv_source_to_source_compile cv_p =
    (let
       cv0 = cv_source_dce_compile_decs cv_p;
       cv1 = cv_source_let_compile_decs cv0;
       cv2 = cv_source_lift_consts_compile_decs cv1
     in
       cv2) -/
def cv_source_to_source_compile (cv_p : cv) : cv :=
  let cv0 := cv_source_dce_compile_decs cv_p;
  let cv1 := cv_source_let_compile_decs cv0;
  let cv2 := cv_source_lift_consts_compile_decs cv1;
  cv2

/- HOL4: ∀cv_v.
    cv_source_to_flat_type_group_id_type cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))
               (cv$Num 0)) (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Num 0)))) (cv$Num 0)) (cv$Num 0) -/
def cv_source_to_flat_type_group_id_type (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))
          (cv.Num 0))
        (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Num 0))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_n cv_e.
    cv_source_to_flat_tick_n cv_n cv_e =
    cv_if (cv_lt (cv$Num 0) cv_n)
      (cv$Pair (cv$Num 11) (cv$Pair (cv$Num 3) (cv_source_to_flat_tick_n (cv_sub cv_n (cv$Num 1)) cv_e))) cv_e -/
def cv_source_to_flat_tick_n (cv_n : cv) (cv_e : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_n)
    (cv.Pair (cv.Num 11) (cv.Pair (cv.Num 3) (cv_source_to_flat_tick_n (cv_sub cv_n (cv.Num 1)) cv_e))) cv_e

/- HOL4: ∀cv. cv_source_to_flat_str_sep cv = cv$Pair (cv$Num 0) (cv$Pair (cv$Num 95) (cv$Num 0)) -/
def cv_source_to_flat_str_sep (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 95) (HOL.cv.Num 0))

/- HOL4: ∀cv_p cv_e.
    cv_source_to_flat_simple_dlet cv_p cv_e =
    cv_if (cv_ispair cv_p)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_p)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_p)) (cv$Num 0)
            (cv_if (cv_lt (cv$Num 7) (cv_fst cv_e)) (cv$Num 0)
               (cv_if (cv_lt (cv$Num 3) (cv_fst cv_e))
                  (cv_if (cv_lt (cv$Num 5) (cv_fst cv_e)) (cv$Num 0)
                     (cv_if (cv_lt (cv$Num 4) (cv_fst cv_e)) (cv$Num 0)
                        (cv$Pair (cv$Num 1) (cv$Pair (cv_snd cv_p) (cv_snd cv_e))))) (cv$Num 0))))) (cv$Num 0) -/
def cv_source_to_flat_simple_dlet (cv_p : cv) (cv_e : cv) : cv :=
  cv_if (cv_ispair cv_p)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_p)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_p)) (cv.Num 0)
        (cv_if (cv_lt (cv.Num 7) (cv_fst cv_e)) (cv.Num 0)
          (cv_if (cv_lt (cv.Num 3) (cv_fst cv_e))
            (cv_if (cv_lt (cv.Num 5) (cv_fst cv_e)) (cv.Num 0)
              (cv_if (cv_lt (cv.Num 4) (cv_fst cv_e)) (cv.Num 0)
                (cv.Pair (cv.Num 1) (cv.Pair (cv_snd cv_p) (cv_snd cv_e)))))
            (cv.Num 0)))))
    (cv.Num 0)

/- HOL4: ∀cv_v. cv_source_to_flat_recordtype.next_indices.seldef.vidx cv_v = cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv$Num 0) -/
def cv_source_to_flat_recordtype.next_indices.seldef.vidx (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_source_to_flat_recordtype.next_indices.seldef.eidx cv_v =
    cv_if (cv_ispair cv_v) (cv_snd (cv_snd cv_v)) (cv$Num 0) -/
def cv_source_to_flat_recordtype.next_indices.seldef.eidx (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_snd (cv_snd cv_v)) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_source_to_flat_recordtype.environment_store.seldef.next cv_v = cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv$Num 0) -/
def cv_source_to_flat_recordtype.environment_store.seldef.next (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv.Num 0)

/- HOL4: ∀v0 v1.
    from_source_to_flat_source_to_flat_environment (environment v0 v1) =
    cv$Pair
      (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
         (from_pair cv$Num (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num))))) v0)
      (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
         from_source_to_flat_source_to_flat_var_name v1) -/
def from_source_to_flat_source_to_flat_environment : environment → cv
  | { c := v0, v := v1 } =>
    cv.Pair
      (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
        (from_pair cv.Num (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num))))) v0)
      (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
        from_source_to_flat_source_to_flat_var_name v1)

/- HOL4: ∀v0 v1.
    from_source_to_flat_source_to_flat_environment_store (environment_store v0 v1) =
    cv$Pair (cv$Num v0)
      (from_sptree_sptree_spt (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment) v1) -/
def from_source_to_flat_source_to_flat_environment_store : environment_store → cv
  | { next := v0, env_gens := v1 } =>
    cv.Pair (cv.Num v0)
      (from_sptree_sptree_spt (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment) v1)

/- HOL4: ∀cv_v.
    cv_source_to_flat_recordtype.environment_store.seldef.env_gens cv_v =
    cv_if (cv_ispair cv_v) (cv_snd cv_v) (cv$Num 0) -/
def cv_source_to_flat_recordtype.environment_store.seldef.env_gens (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_snd cv_v) (cv.Num 0)

/- HOL4: ∀cv_v. cv_source_to_flat_recordtype.environment.seldef.v cv_v = cv_if (cv_ispair cv_v) (cv_snd cv_v) (cv$Num 0) -/
def cv_source_to_flat_recordtype.environment.seldef.v (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_snd cv_v) (cv.Num 0)

/- HOL4: ∀cv_v. cv_source_to_flat_recordtype.environment.seldef.c cv_v = cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv$Num 0) -/
def cv_source_to_flat_recordtype.environment.seldef.c (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_source_to_flat_recordtype.environment_generation_store.seldef.next cv_v =
    cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv$Num 0) -/
def cv_source_to_flat_recordtype.environment_generation_store.seldef.next (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv.Num 0)

/- HOL4: ∀v0 v1 v2.
    from_source_to_flat_source_to_flat_environment_generation_store (environment_generation_store v0 v1 v2) =
    cv$Pair (cv$Num v0) (cv$Pair (cv$Num v1) (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment v2)) -/
def from_source_to_flat_source_to_flat_environment_generation_store : environment_generation_store → cv
  | { next := v0, generation := v1, envs := v2 } =>
    cv.Pair (cv.Num v0) (cv.Pair (cv.Num v1) (from_sptree_sptree_spt from_source_to_flat_source_to_flat_environment v2))

/- HOL4: ∀cv_v.
    cv_source_to_flat_recordtype.environment_generation_store.seldef.generation cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (cv$Num 0) -/
def cv_source_to_flat_recordtype.environment_generation_store.seldef.generation (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_source_to_flat_recordtype.environment_generation_store.seldef.envs cv_v =
    cv_if (cv_ispair cv_v) (cv_snd (cv_snd cv_v)) (cv$Num 0) -/
def cv_source_to_flat_recordtype.environment_generation_store.seldef.envs (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_snd (cv_snd cv_v)) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_source_to_flat_recordtype.config.seldef.pattern_cfg cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0) -/
def cv_source_to_flat_recordtype.config.seldef.pattern_cfg (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0)

/- HOL4: ∀v0 v1 v2 v3.
    from_source_to_flat_source_to_flat_config (config v0 v1 v2 v3) =
    cv$Pair (from_source_to_flat_source_to_flat_next_indices v0)
      (cv$Pair (from_source_to_flat_source_to_flat_environment v1)
         (cv$Pair (from_flat_pattern_flat_pattern_config v2) (from_source_to_flat_source_to_flat_environment_store v3))) -/
def from_source_to_flat_source_to_flat_config : source_to_flat.config → cv
  | { next := v0, mod_env := v1, pattern_cfg := v2, envs := v3 } =>
    cv.Pair (from_source_to_flat_source_to_flat_next_indices v0)
      (cv.Pair (from_source_to_flat_source_to_flat_environment v1)
        (cv.Pair (from_flat_pattern_flat_pattern_config v2) (from_source_to_flat_source_to_flat_environment_store v3)))

/- HOL4: ∀cv_v. cv_source_to_flat_recordtype.config.seldef.next cv_v = cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv$Num 0) -/
def cv_source_to_flat_recordtype.config.seldef.next (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_source_to_flat_recordtype.config.seldef.mod_env cv_v = cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (cv$Num 0) -/
def cv_source_to_flat_recordtype.config.seldef.mod_env (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_source_to_flat_recordtype.config.seldef.envs cv_v =
    cv_if (cv_ispair cv_v) (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 0) -/
def cv_source_to_flat_recordtype.config.seldef.envs (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 0)

/- HOL4: ∀cv_tr cv_n.
    cv_backend_common_mk_cons cv_tr cv_n = cv_if (cv_ispair cv_tr) (cv$Pair (cv$Num 1) (cv$Pair cv_tr cv_n)) (cv$Num 3) -/
def cv_backend_common_mk_cons (cv_tr : cv) (cv_n : cv) : cv :=
  cv_if (cv_ispair cv_tr) (cv.Pair (cv.Num 1) (cv.Pair cv_tr cv_n)) (cv.Num 3)

/- HOL4: ∀cv_v cv_t.
    cv_source_to_flat_pat_tups cv_t cv_v =
    cv_if (cv_ispair cv_v)
      (let
         cv0 = cv_backend_common_mk_cons cv_t (cv_add (cv_LENGTH (cv_snd cv_v)) (cv$Num 1))
       in
         cv$Pair (cv$Pair (cv_fst cv_v) (cv$Pair (cv$Num 1) (cv$Pair cv0 (cv_fst cv_v))))
           (cv_source_to_flat_pat_tups cv_t (cv_snd cv_v))) (cv$Num 0) -/
def cv_source_to_flat_pat_tups (cv_t : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (let cv0 := cv_backend_common_mk_cons cv_t (cv_add (cv_LENGTH (cv_snd cv_v)) (cv.Num 1));
    cv.Pair (cv.Pair (cv_fst cv_v) (cv.Pair (cv.Num 1) (cv.Pair cv0 (cv_fst cv_v))))
      (cv_source_to_flat_pat_tups cv_t (cv_snd cv_v)))
    (cv.Num 0)

/- HOL4: ∀cv_v0 cv_v.
    cv_namespace_nsLookupMod cv_v0 cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_ispair (cv_snd cv0))
               (let
                  cv1 = cv_ALOOKUP (cv_snd (cv_fst cv0)) (cv_fst (cv_snd cv0))
                in
                  cv_if (cv_ispair cv1) (cv_namespace_nsLookupMod (cv_snd cv1) (cv_snd (cv_snd cv0))) (cv$Num 0))
               (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_fst cv0)) (cv_snd (cv_fst cv0))))) (cv$Num 0)) (cv$Num 0)) -/
def cv_namespace_nsLookupMod (cv_v0 : cv) (cv_v : cv) : cv :=
  let cv0 := cv.Pair cv_v0 cv_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_fst cv0))
      (cv_if (cv_ispair (cv_snd cv0))
        (let cv1 := cv_ALOOKUP (cv_snd (cv_fst cv0)) (cv_fst (cv_snd cv0));
        cv_if (cv_ispair cv1) (cv_namespace_nsLookupMod (cv_snd cv1) (cv_snd (cv_snd cv0))) (cv.Num 0))
        (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_fst cv0)) (cv_snd (cv_fst cv0)))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_path cv_env.
    cv_namespace_nsOpen cv_path cv_env = cv_if (cv_NULL cv_path) (cv$Num 0) (cv_namespace_nsLookupMod cv_env cv_path) -/
def cv_namespace_nsOpen (cv_path : cv) (cv_env : cv) : cv :=
  cv_if (cv_NULL cv_path) (cv.Num 0) (cv_namespace_nsLookupMod cv_env cv_path)

/- HOL4: ∀cv_path cv_env.
    cv_source_to_flat_open_compile_env cv_path cv_env =
    (let
       cv0 = cv_namespace_nsOpen cv_path (cv_source_to_flat_recordtype.environment.seldef.v cv_env)
     in
       cv_if (cv_ispair cv0)
         (let
            cv1 = cv_namespace_nsOpen cv_path (cv_source_to_flat_recordtype.environment.seldef.c cv_env)
          in
            cv_if (cv_ispair cv1) (cv$Pair (cv$Num 1) (cv$Pair (cv_snd cv1) (cv_snd cv0))) (cv$Num 0)) (cv$Num 0)) -/
def cv_source_to_flat_open_compile_env (cv_path : cv) (cv_env : cv) : cv :=
  let cv0 := cv_namespace_nsOpen cv_path (cv_source_to_flat_recordtype.environment.seldef.v cv_env);
  cv_if (cv_ispair cv0)
    (let cv1 := cv_namespace_nsOpen cv_path (cv_source_to_flat_recordtype.environment.seldef.c cv_env);
    cv_if (cv_ispair cv1) (cv.Pair (cv.Num 1) (cv.Pair (cv_snd cv1) (cv_snd cv0))) (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv.
    cv_backend_common_orphan_trace cv =
    cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 1) (cv$Num 1)))) -/
def cv_backend_common_orphan_trace (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 0)
    (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 1))))

/- HOL4: ∀cv. cv_source_to_flat_om_tra cv = cv$Pair (cv$Num 1) (cv$Pair (cv_backend_common_orphan_trace (cv$Num 0)) (cv$Num 1)) -/
def cv_source_to_flat_om_tra (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Pair (cv_backend_common_orphan_trace (HOL.cv.Num 0)) (HOL.cv.Num 1))

/- HOL4: ∀cv_v cv_idx.
    cv_make_varls_alt cv_idx cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv$Pair (cv$Num 9)
            (cv$Pair (cv$Num 3)
               (cv$Pair (cv$Num 0)
                  (cv$Pair
                     (cv$Pair (cv$Num 6)
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Pair (cv$Num 2) cv_idx)
                              (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 3) (cv_fst cv_v))) (cv$Num 0)))))
                     (cv_make_varls_alt (cv_add cv_idx (cv$Num 1))
                        (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))))
         (cv$Pair (cv$Num 6)
            (cv$Pair (cv$Num 3)
               (cv$Pair (cv$Pair (cv$Num 2) cv_idx)
                  (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 3) (cv_fst cv_v))) (cv$Num 0))))))
      (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 0)))) -/
def cv_make_varls_alt (cv_idx : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv.Pair (cv.Num 9)
        (cv.Pair (cv.Num 3)
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 6)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Pair (cv.Num 2) cv_idx)
                    (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 3) (cv_fst cv_v))) (cv.Num 0)))))
              (cv_make_varls_alt (cv_add cv_idx (cv.Num 1)) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))))
      (cv.Pair (cv.Num 6)
        (cv.Pair (cv.Num 3)
          (cv.Pair (cv.Pair (cv.Num 2) cv_idx)
            (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 3) (cv_fst cv_v))) (cv.Num 0))))))
    (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 0))))

/- HOL4: ∀cv_n cv_tra cv_idx cv_xs. cv_source_to_flat_make_varls cv_n cv_tra cv_idx cv_xs = cv_make_varls_alt cv_idx cv_xs -/
def cv_source_to_flat_make_varls (cv_n : cv) (cv_tra : cv) (cv_idx : cv) (cv_xs : cv) : cv :=
  cv_make_varls_alt cv_idx cv_xs

/- HOL4: ∀cv_mn cv_env. cv_namespace_nsLift cv_mn cv_env = cv$Pair (cv$Num 0) (cv$Pair (cv$Pair cv_mn cv_env) (cv$Num 0)) -/
def cv_namespace_nsLift (cv_mn : cv) (cv_env : cv) : cv :=
  cv.Pair (cv.Num 0) (cv.Pair (cv.Pair cv_mn cv_env) (cv.Num 0))

/- HOL4: ∀cv_mn cv_e.
    cv_source_to_flat_lift_env cv_mn cv_e =
    cv$Pair (cv_namespace_nsLift cv_mn (cv_source_to_flat_recordtype.environment.seldef.c cv_e))
      (cv_namespace_nsLift cv_mn (cv_source_to_flat_recordtype.environment.seldef.v cv_e)) -/
def cv_source_to_flat_lift_env (cv_mn : cv) (cv_e : cv) : cv :=
  cv.Pair (cv_namespace_nsLift cv_mn (cv_source_to_flat_recordtype.environment.seldef.c cv_e))
    (cv_namespace_nsLift cv_mn (cv_source_to_flat_recordtype.environment.seldef.v cv_e))

/- HOL4: ∀cv_v cv_ys.
    cv_source_to_flat_join_all_names_aux cv_v cv_ys =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair cv_ys)
         (cv_source_to_flat_join_all_names_aux (cv_snd cv_v)
            (cv$Pair (cv_fst cv_v) (cv$Pair (cv_source_to_flat_str_sep (cv$Num 0)) cv_ys)))
         (cv_source_to_flat_join_all_names_aux (cv_snd cv_v) (cv$Pair (cv_fst cv_v) cv_ys))) cv_ys -/
def cv_source_to_flat_join_all_names_aux (cv_v : cv) (cv_ys : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair cv_ys)
      (cv_source_to_flat_join_all_names_aux (cv_snd cv_v)
        (cv.Pair (cv_fst cv_v) (cv.Pair (cv_source_to_flat_str_sep (cv.Num 0)) cv_ys)))
      (cv_source_to_flat_join_all_names_aux (cv_snd cv_v) (cv.Pair (cv_fst cv_v) cv_ys)))
    cv_ys

/- HOL4: ∀cv_xs.
    cv_source_to_flat_join_all_names cv_xs =
    cv_if (cv_ispair cv_xs)
      (cv_if (cv_ispair (cv_snd cv_xs)) (cv_mlstring_concat (cv_source_to_flat_join_all_names_aux cv_xs (cv$Num 0)))
         (cv_fst cv_xs)) (cv_mlstring_concat (cv_source_to_flat_join_all_names_aux cv_xs (cv$Num 0))) -/
def cv_source_to_flat_join_all_names (cv_xs : cv) : cv :=
  cv_if (cv_ispair cv_xs)
    (cv_if (cv_ispair (cv_snd cv_xs)) (cv_mlstring_concat (cv_source_to_flat_join_all_names_aux cv_xs (cv.Num 0)))
      (cv_fst cv_xs))
    (cv_mlstring_concat (cv_source_to_flat_join_all_names_aux cv_xs (cv.Num 0)))

/- HOL4: ∀cv_op.
    cv_source_to_flat_inline_op cv_op =
    cv_if (cv_sub (cv$Num 1) (cv_eq cv_op (cv$Num 8)))
      (cv_if (cv_sub (cv$Num 1) (cv_eq cv_op (cv$Num 57)))
         (cv_if (cv_sub (cv$Num 1) (cv_eq cv_op (cv$Pair (cv$Num 53) (cv$Num 2))))
            (cv_if (cv_sub (cv$Num 1) (cv_eq cv_op (cv$Num 6)))
               (cv_if (cv_sub (cv$Num 1) (cv_eq cv_op (cv$Num 40))) (cv_sub (cv$Num 1) (cv_eq cv_op (cv$Num 58)))
                  (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_source_to_flat_inline_op (cv_op : cv) : cv :=
  cv_if (cv_sub (cv.Num 1) (cv_eq cv_op (cv.Num 8)))
    (cv_if (cv_sub (cv.Num 1) (cv_eq cv_op (cv.Num 57)))
      (cv_if (cv_sub (cv.Num 1) (cv_eq cv_op (cv.Pair (cv.Num 53) (cv.Num 2))))
        (cv_if (cv_sub (cv.Num 1) (cv_eq cv_op (cv.Num 6)))
          (cv_if (cv_sub (cv.Num 1) (cv_eq cv_op (cv.Num 40))) (cv_sub (cv.Num 1) (cv_eq cv_op (cv.Num 58))) (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_op.
    cv_source_to_flat_astOp_to_flatOp cv_op =
    cv_if (cv_ispair cv_op) (cv$Pair (cv$Num 0) cv_op)
      (cv_if (cv_lt (cv$Num 30) cv_op) (cv$Pair (cv$Num 0) cv_op)
         (cv_if (cv_lt (cv$Num 17) cv_op) (cv$Pair (cv$Num 0) cv_op)
            (cv_if (cv_lt (cv$Num 10) cv_op)
               (cv_if (cv_lt (cv$Num 13) cv_op) (cv$Pair (cv$Num 0) cv_op)
                  (cv_if (cv_lt (cv$Num 11) cv_op) (cv$Pair (cv$Num 0) cv_op) (cv$Pair (cv$Num 6) (cv$Num 0))))
               (cv$Pair (cv$Num 0) cv_op)))) -/
def cv_source_to_flat_astOp_to_flatOp (cv_op : cv) : cv :=
  cv_if (cv_ispair cv_op) (cv.Pair (cv.Num 0) cv_op)
    (cv_if (cv_lt (cv.Num 30) cv_op) (cv.Pair (cv.Num 0) cv_op)
      (cv_if (cv_lt (cv.Num 17) cv_op) (cv.Pair (cv.Num 0) cv_op)
        (cv_if (cv_lt (cv.Num 10) cv_op)
          (cv_if (cv_lt (cv.Num 13) cv_op) (cv.Pair (cv.Num 0) cv_op)
            (cv_if (cv_lt (cv.Num 11) cv_op) (cv.Pair (cv.Num 0) cv_op) (cv.Pair (cv.Num 6) (cv.Num 0))))
          (cv.Pair (cv.Num 0) cv_op))))

/- HOL4: ∀cv_v.
    cv_source_to_flat_dest_call cv_v =
    cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                           (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) (cv$Num 0)) (cv$Num 0)))) (cv$Num 0) -/
def cv_source_to_flat_dest_call (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 8) (cv_fst cv_v)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v)) (cv.Num 0)
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 0)
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
            (cv.Num 0))
          (cv.Num 0))))
    (cv.Num 0)

/- HOL4: ∀cv_p cv_n cv_xs.
    cv_source_to_flat_inline_app cv_p cv_n cv_xs =
    cv_if (cv_ispair cv_xs)
      (cv_if (cv_ispair (cv_snd cv_xs))
         (cv_if (cv_ispair (cv_snd (cv_snd cv_xs)))
            (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 8)) cv_xs)))
            (cv_if (cv_eq cv_n (cv$Num 1))
               (cv$Pair (cv$Num 6)
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv_source_to_flat_astOp_to_flatOp cv_p)
                        (cv$Pair (cv_source_to_flat_tick_n (cv$Num 1) (cv_fst (cv_snd cv_xs))) (cv$Num 0)))))
               (let
                  cv0 = cv_source_to_flat_dest_call (cv_fst cv_xs)
                in
                  cv_if (cv_ispair cv0)
                    (cv_if (cv_ispair (cv_snd cv0))
                       (cv_if (cv_eq cv_n (cv$Num 2))
                          (cv$Pair (cv$Num 6)
                             (cv$Pair (cv$Num 3)
                                (cv$Pair (cv_source_to_flat_astOp_to_flatOp cv_p)
                                   (cv$Pair (cv_source_to_flat_tick_n (cv$Num 2) (cv_snd (cv_snd cv0)))
                                      (cv$Pair (cv_fst (cv_snd cv_xs)) (cv$Num 0))))))
                          (let
                             cv1 = cv_source_to_flat_dest_call (cv_fst (cv_snd cv0))
                           in
                             cv_if (cv_ispair cv1)
                               (cv_if (cv_ispair (cv_snd cv1))
                                  (cv$Pair (cv$Num 6)
                                     (cv$Pair (cv$Num 3)
                                        (cv$Pair (cv_source_to_flat_astOp_to_flatOp cv_p)
                                           (cv$Pair (cv_source_to_flat_tick_n (cv$Num 3) (cv_snd (cv_snd cv1)))
                                              (cv$Pair (cv_snd (cv_snd cv0))
                                                 (cv$Pair (cv_fst (cv_snd cv_xs)) (cv$Num 0))))))) (cv$Num 0))
                               (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 8)) cv_xs)))))
                       (cv$Num 0))
                    (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 8)) cv_xs))))))
         (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 8)) cv_xs))))
      (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 8)) cv_xs))) -/
def cv_source_to_flat_inline_app (cv_p : cv) (cv_n : cv) (cv_xs : cv) : cv :=
  cv_if (cv_ispair cv_xs)
    (cv_if (cv_ispair (cv_snd cv_xs))
      (cv_if (cv_ispair (cv_snd (cv_snd cv_xs)))
        (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 8)) cv_xs)))
        (cv_if (cv_eq cv_n (cv.Num 1))
          (cv.Pair (cv.Num 6)
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv_source_to_flat_astOp_to_flatOp cv_p)
                (cv.Pair (cv_source_to_flat_tick_n (cv.Num 1) (cv_fst (cv_snd cv_xs))) (cv.Num 0)))))
          (let cv0 := cv_source_to_flat_dest_call (cv_fst cv_xs);
          cv_if (cv_ispair cv0)
            (cv_if (cv_ispair (cv_snd cv0))
              (cv_if (cv_eq cv_n (cv.Num 2))
                (cv.Pair (cv.Num 6)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv_source_to_flat_astOp_to_flatOp cv_p)
                      (cv.Pair (cv_source_to_flat_tick_n (cv.Num 2) (cv_snd (cv_snd cv0)))
                        (cv.Pair (cv_fst (cv_snd cv_xs)) (cv.Num 0))))))
                (let cv1 := cv_source_to_flat_dest_call (cv_fst (cv_snd cv0));
                cv_if (cv_ispair cv1)
                  (cv_if (cv_ispair (cv_snd cv1))
                    (cv.Pair (cv.Num 6)
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv_source_to_flat_astOp_to_flatOp cv_p)
                          (cv.Pair (cv_source_to_flat_tick_n (cv.Num 3) (cv_snd (cv_snd cv1)))
                            (cv.Pair (cv_snd (cv_snd cv0)) (cv.Pair (cv_fst (cv_snd cv_xs)) (cv.Num 0)))))))
                    (cv.Num 0))
                  (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 8)) cv_xs)))))
              (cv.Num 0))
            (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 8)) cv_xs))))))
      (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 8)) cv_xs))))
    (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 8)) cv_xs)))

/- HOL4: ∀cv_next cv_c.
    cv_source_to_flat_glob_alloc cv_next cv_c =
    cv$Pair (cv$Num 9)
      (cv$Pair (cv_source_to_flat_om_tra (cv$Num 0))
         (cv$Pair (cv$Num 0)
            (cv$Pair
               (cv$Pair (cv$Num 6)
                  (cv$Pair (cv_source_to_flat_om_tra (cv$Num 0))
                     (cv$Pair
                        (cv$Pair (cv$Num 1)
                           (cv_sub (cv_source_to_flat_recordtype.next_indices.seldef.vidx cv_next)
                              (cv_source_to_flat_recordtype.next_indices.seldef.vidx
                                 (cv_source_to_flat_recordtype.config.seldef.next cv_c)))) (cv$Num 0))))
               (cv$Pair (cv$Num 3) (cv$Pair (cv_source_to_flat_om_tra (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Num 0))))))) -/
def cv_source_to_flat_glob_alloc (cv_next : cv) (cv_c : cv) : cv :=
  cv.Pair (cv.Num 9)
    (cv.Pair (cv_source_to_flat_om_tra (cv.Num 0))
      (cv.Pair (cv.Num 0)
        (cv.Pair
          (cv.Pair (cv.Num 6)
            (cv.Pair (cv_source_to_flat_om_tra (cv.Num 0))
              (cv.Pair
                (cv.Pair (cv.Num 1)
                  (cv_sub (cv_source_to_flat_recordtype.next_indices.seldef.vidx cv_next)
                    (cv_source_to_flat_recordtype.next_indices.seldef.vidx
                      (cv_source_to_flat_recordtype.config.seldef.next cv_c))))
                (cv.Num 0))))
          (cv.Pair (cv.Num 3) (cv.Pair (cv_source_to_flat_om_tra (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0)))))))

/- HOL4: ∀cv_e1 cv_e2.
    cv_source_to_flat_extend_env cv_e1 cv_e2 =
    cv$Pair
      (cv_namespace_nsAppend (cv_source_to_flat_recordtype.environment.seldef.c cv_e1)
         (cv_source_to_flat_recordtype.environment.seldef.c cv_e2))
      (cv_namespace_nsAppend (cv_source_to_flat_recordtype.environment.seldef.v cv_e1)
         (cv_source_to_flat_recordtype.environment.seldef.v cv_e2)) -/
def cv_source_to_flat_extend_env (cv_e1 : cv) (cv_e2 : cv) : cv :=
  cv.Pair
    (cv_namespace_nsAppend (cv_source_to_flat_recordtype.environment.seldef.c cv_e1)
      (cv_source_to_flat_recordtype.environment.seldef.c cv_e2))
    (cv_namespace_nsAppend (cv_source_to_flat_recordtype.environment.seldef.v cv_e1)
      (cv_source_to_flat_recordtype.environment.seldef.v cv_e2))

/- HOL4: ∀cv_e.
    cv_source_to_flat_exp_info cv_e =
    cv_if (cv_lt (cv$Num 7) (cv_fst cv_e)) (cv$Num 0)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_e))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_e)) (cv$Num 0)
            (cv_if (cv_lt (cv$Num 4) (cv_fst cv_e))
               (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd (cv_snd cv_e)))) (cv$Num 0)
                  (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd (cv_snd cv_e))))
                     (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd (cv_snd cv_e))))
                        (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd (cv_snd cv_e)))) (cv$Num 0)
                           (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))
                              (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))
                                 (cv$Num 0)
                                 (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))
                                    (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))
                                       (cv$Num 0)
                                       (cv_if
                                          (cv_lt (cv$Num 4) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))
                                          (cv$Num 0)
                                          (cv_if
                                             (cv_lt (cv$Num 0)
                                                (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))))
                                             (cv$Num 0)
                                             (cv_if
                                                (cv_ispair (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))
                                                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))
                                                   (cv$Num 0)
                                                   (cv_if
                                                      (cv_if
                                                         (cv_eq
                                                            (cv_snd
                                                               (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))
                                                            (cv_fst (cv_snd cv_e)))
                                                         (cv_source_to_flat_inline_op
                                                            (cv_fst (cv_snd (cv_snd (cv_snd cv_e))))) (cv$Num 0))
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_snd (cv_snd cv_e))))))
                                                      (cv$Num 0))) (cv$Num 0))))) (cv$Num 0))) (cv$Num 0)))
                        (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd (cv_snd cv_e))))
                           (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))) (cv$Num 0)
                              (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))
                                 (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))
                                    (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))
                                       (cv$Num 0)
                                       (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))
                                          (cv_if
                                             (cv_lt (cv$Num 7)
                                                (cv_fst
                                                   (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))))
                                             (cv$Num 0)
                                             (cv_if
                                                (cv_lt (cv$Num 3)
                                                   (cv_fst
                                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))))
                                                (cv_if
                                                   (cv_lt (cv$Num 5)
                                                      (cv_fst
                                                         (cv_fst
                                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))))
                                                   (cv$Num 0)
                                                   (cv_if
                                                      (cv_lt (cv$Num 4)
                                                         (cv_fst
                                                            (cv_fst
                                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))))
                                                      (cv$Num 0)
                                                      (cv_if
                                                         (cv_lt (cv$Num 0)
                                                            (cv_fst
                                                               (cv_snd
                                                                  (cv_fst
                                                                     (cv_snd
                                                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))))))
                                                         (cv$Num 0)
                                                         (cv_if
                                                            (cv_ispair
                                                               (cv_snd
                                                                  (cv_fst
                                                                     (cv_snd
                                                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))))
                                                            (cv_if
                                                               (cv_ispair
                                                                  (cv_snd
                                                                     (cv_snd
                                                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))))
                                                               (cv_if
                                                                  (cv_lt (cv$Num 7)
                                                                     (cv_fst
                                                                        (cv_fst
                                                                           (cv_snd
                                                                              (cv_snd
                                                                                 (cv_snd
                                                                                    (cv_snd
                                                                                       (cv_snd (cv_snd (cv_snd cv_e))))))))))
                                                                  (cv$Num 0)
                                                                  (cv_if
                                                                     (cv_lt (cv$Num 3)
                                                                        (cv_fst
                                                                           (cv_fst
                                                                              (cv_snd
                                                                                 (cv_snd
                                                                                    (cv_snd
                                                                                       (cv_snd
                                                                                          (cv_snd (cv_snd (cv_snd cv_e))))))))))
                                                                     (cv_if
                                                                        (cv_lt (cv$Num 5)
                                                                           (cv_fst
                                                                              (cv_fst
                                                                                 (cv_snd
                                                                                    (cv_snd
                                                                                       (cv_snd
                                                                                          (cv_snd
                                                                                             (cv_snd
                                                                                                (cv_snd (cv_snd cv_e))))))))))
                                                                        (cv$Num 0)
                                                                        (cv_if
                                                                           (cv_lt (cv$Num 4)
                                                                              (cv_fst
                                                                                 (cv_fst
                                                                                    (cv_snd
                                                                                       (cv_snd
                                                                                          (cv_snd
                                                                                             (cv_snd
                                                                                                (cv_snd
                                                                                                   (cv_snd (cv_snd cv_e))))))))))
                                                                           (cv$Num 0)
                                                                           (cv_if
                                                                              (cv_lt (cv$Num 0)
                                                                                 (cv_fst
                                                                                    (cv_snd
                                                                                       (cv_fst
                                                                                          (cv_snd
                                                                                             (cv_snd
                                                                                                (cv_snd
                                                                                                   (cv_snd
                                                                                                      (cv_snd
                                                                                                         (cv_snd
                                                                                                            (cv_snd cv_e)))))))))))
                                                                              (cv$Num 0)
                                                                              (cv_if
                                                                                 (cv_ispair
                                                                                    (cv_snd
                                                                                       (cv_fst
                                                                                          (cv_snd
                                                                                             (cv_snd
                                                                                                (cv_snd
                                                                                                   (cv_snd
                                                                                                      (cv_snd
                                                                                                         (cv_snd
                                                                                                            (cv_snd cv_e))))))))))
                                                                                 (cv_if
                                                                                    (cv_ispair
                                                                                       (cv_snd
                                                                                          (cv_snd
                                                                                             (cv_snd
                                                                                                (cv_snd
                                                                                                   (cv_snd
                                                                                                      (cv_snd
                                                                                                         (cv_snd
                                                                                                            (cv_snd cv_e)))))))))
                                                                                    (cv$Num 0)
                                                                                    (cv_if
                                                                                       (cv_if
                                                                                          (cv_eq
                                                                                             (cv_snd
                                                                                                (cv_snd
                                                                                                   (cv_fst
                                                                                                      (cv_snd
                                                                                                         (cv_snd
                                                                                                            (cv_snd
                                                                                                               (cv_snd
                                                                                                                  (cv_snd
                                                                                                                     (cv_snd
                                                                                                                        cv_e)))))))))
                                                                                             (cv_fst (cv_snd cv_e)))
                                                                                          (cv_if
                                                                                             (cv_eq
                                                                                                (cv_snd
                                                                                                   (cv_snd
                                                                                                      (cv_fst
                                                                                                         (cv_snd
                                                                                                            (cv_snd
                                                                                                               (cv_snd
                                                                                                                  (cv_snd
                                                                                                                     (cv_snd
                                                                                                                        (cv_snd
                                                                                                                           (cv_snd
                                                                                                                              cv_e))))))))))
                                                                                                (cv_fst
                                                                                                   (cv_snd
                                                                                                      (cv_snd
                                                                                                         (cv_snd cv_e)))))
                                                                                             (cv_if
                                                                                                (cv_sub (cv$Num 1)
                                                                                                   (cv_eq
                                                                                                      (cv_fst
                                                                                                         (cv_snd cv_e))
                                                                                                      (cv_fst
                                                                                                         (cv_snd
                                                                                                            (cv_snd
                                                                                                               (cv_snd
                                                                                                                  cv_e))))))
                                                                                                (cv_source_to_flat_inline_op
                                                                                                   (cv_fst
                                                                                                      (cv_snd
                                                                                                         (cv_snd
                                                                                                            (cv_snd
                                                                                                               (cv_snd
                                                                                                                  (cv_snd
                                                                                                                     cv_e)))))))
                                                                                                (cv$Num 0)) (cv$Num 0))
                                                                                          (cv$Num 0))
                                                                                       (cv$Pair (cv$Num 2)
                                                                                          (cv$Pair (cv$Num 2)
                                                                                             (cv_fst
                                                                                                (cv_snd
                                                                                                   (cv_snd
                                                                                                      (cv_snd
                                                                                                         (cv_snd
                                                                                                            (cv_snd cv_e))))))))
                                                                                       (cv$Num 0))) (cv$Num 0)))))
                                                                     (cv$Num 0))) (cv$Num 0)) (cv$Num 0))))) (cv$Num 0)))
                                          (cv$Num 0)))
                                    (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))
                                       (cv_if
                                          (cv_lt (cv$Num 7)
                                             (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))))
                                          (cv$Num 0)
                                          (cv_if
                                             (cv_lt (cv$Num 3)
                                                (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))))
                                             (cv_if
                                                (cv_lt (cv$Num 5)
                                                   (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))))
                                                (cv_if
                                                   (cv_lt (cv$Num 6)
                                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))))
                                                   (cv$Num 0)
                                                   (cv_if
                                                      (cv_ispair
                                                         (cv_snd
                                                            (cv_snd
                                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))))
                                                      (cv_if
                                                         (cv_lt (cv$Num 7)
                                                            (cv_fst
                                                               (cv_fst
                                                                  (cv_snd
                                                                     (cv_snd
                                                                        (cv_snd
                                                                           (cv_snd
                                                                              (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))))))
                                                         (cv$Num 0)
                                                         (cv_if
                                                            (cv_lt (cv$Num 3)
                                                               (cv_fst
                                                                  (cv_fst
                                                                     (cv_snd
                                                                        (cv_snd
                                                                           (cv_snd
                                                                              (cv_snd
                                                                                 (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))))))
                                                            (cv_if
                                                               (cv_lt (cv$Num 5)
                                                                  (cv_fst
                                                                     (cv_fst
                                                                        (cv_snd
                                                                           (cv_snd
                                                                              (cv_snd
                                                                                 (cv_snd
                                                                                    (cv_snd
                                                                                       (cv_snd (cv_snd (cv_snd cv_e)))))))))))
                                                               (cv$Num 0)
                                                               (cv_if
                                                                  (cv_lt (cv$Num 4)
                                                                     (cv_fst
                                                                        (cv_fst
                                                                           (cv_snd
                                                                              (cv_snd
                                                                                 (cv_snd
                                                                                    (cv_snd
                                                                                       (cv_snd
                                                                                          (cv_snd (cv_snd (cv_snd cv_e)))))))))))
                                                                  (cv$Num 0)
                                                                  (cv_if
                                                                     (cv_lt (cv$Num 0)
                                                                        (cv_fst
                                                                           (cv_snd
                                                                              (cv_fst
                                                                                 (cv_snd
                                                                                    (cv_snd
                                                                                       (cv_snd
                                                                                          (cv_snd
                                                                                             (cv_snd
                                                                                                (cv_snd
                                                                                                   (cv_snd (cv_snd cv_e))))))))))))
                                                                     (cv$Num 0)
                                                                     (cv_if
                                                                        (cv_ispair
                                                                           (cv_snd
                                                                              (cv_fst
                                                                                 (cv_snd
                                                                                    (cv_snd
                                                                                       (cv_snd
                                                                                          (cv_snd
                                                                                             (cv_snd
                                                                                                (cv_snd
                                                                                                   (cv_snd (cv_snd cv_e)))))))))))
                                                                        (cv_if
                                                                           (cv_ispair
                                                                              (cv_snd
                                                                                 (cv_snd
                                                                                    (cv_snd
                                                                                       (cv_snd
                                                                                          (cv_snd
                                                                                             (cv_snd
                                                                                                (cv_snd
                                                                                                   (cv_snd (cv_snd cv_e))))))))))
                                                                           (cv_if
                                                                              (cv_lt (cv$Num 7)
                                                                                 (cv_fst
                                                                                    (cv_fst
                                                                                       (cv_snd
                                                                                          (cv_snd
                                                                                             (cv_snd
                                                                                                (cv_snd
                                                                                                   (cv_snd
                                                                                                      (cv_snd
                                                                                                         (cv_snd
                                                                                                            (cv_snd
                                                                                                               (cv_snd
                                                                                                                  cv_e))))))))))))
                                                                              (cv$Num 0)
                                                                              (cv_if
                                                                                 (cv_lt (cv$Num 3)
                                                                                    (cv_fst
                                                                                       (cv_fst
                                                                                          (cv_snd
                                                                                             (cv_snd
                                                                                                (cv_snd
                                                                                                   (cv_snd
                                                                                                      (cv_snd
                                                                                                         (cv_snd
                                                                                                            (cv_snd
                                                                                                               (cv_snd
                                                                                                                  (cv_snd
                                                                                                                     cv_e))))))))))))
                                                                                 (cv_if
                                                                                    (cv_lt (cv$Num 5)
                                                                                       (cv_fst
                                                                                          (cv_fst
                                                                                             (cv_snd
                                                                                                (cv_snd
                                                                                                   (cv_snd
                                                                                                      (cv_snd
                                                                                                         (cv_snd
                                                                                                            (cv_snd
                                                                                                               (cv_snd
                                                                                                                  (cv_snd
                                                                                                                     (cv_snd
                                                                                                                        cv_e))))))))))))
                                                                                    (cv$Num 0)
                                                                                    (cv_if
                                                                                       (cv_lt (cv$Num 4)
                                                                                          (cv_fst
                                                                                             (cv_fst
                                                                                                (cv_snd
                                                                                                   (cv_snd
                                                                                                      (cv_snd
                                                                                                         (cv_snd
                                                                                                            (cv_snd
                                                                                                               (cv_snd
                                                                                                                  (cv_snd
                                                                                                                     (cv_snd
                                                                                                                        (cv_snd
                                                                                                                           cv_e))))))))))))
                                                                                       (cv$Num 0)
                                                                                       (cv_if
                                                                                          (cv_lt (cv$Num 0)
                                                                                             (cv_fst
                                                                                                (cv_snd
                                                                                                   (cv_fst
                                                                                                      (cv_snd
                                                                                                         (cv_snd
                                                                                                            (cv_snd
                                                                                                               (cv_snd
                                                                                                                  (cv_snd
                                                                                                                     (cv_snd
                                                                                                                        (cv_snd
                                                                                                                           (cv_snd
                                                                                                                              (cv_snd
                                                                                                                                 cv_e)))))))))))))
                                                                                          (cv$Num 0)
                                                                                          (cv_if
                                                                                             (cv_ispair
                                                                                                (cv_snd
                                                                                                   (cv_fst
                                                                                                      (cv_snd
                                                                                                         (cv_snd
                                                                                                            (cv_snd
                                                                                                               (cv_snd
                                                                                                                  (cv_snd
                                                                                                                     (cv_snd
                                                                                                                        (cv_snd
                                                                                                                           (cv_snd
                                                                                                                              (cv_snd
                                                                                                                                 cv_e))))))))))))
                                                                                             (cv_if
                                                                                                (cv_ispair
                                                                                                   (cv_snd
                                                                                                      (cv_snd
                                                                                                         (cv_snd
                                                                                                            (cv_snd
                                                                                                               (cv_snd
                                                                                                                  (cv_snd
                                                                                                                     (cv_snd
                                                                                                                        (cv_snd
                                                                                                                           (cv_snd
                                                                                                                              (cv_snd
                                                                                                                                 cv_e)))))))))))
                                                                                                (cv_if
                                                                                                   (cv_lt (cv$Num 7)
                                                                                                      (cv_fst
                                                                                                         (cv_fst
                                                                                                            (cv_snd
                                                                                                               (cv_snd
                                                                                                                  (cv_snd
                                                                                                                     (cv_snd
                                                                                                                        (cv_snd
                                                                                                                           (cv_snd
                                                                                                                              (cv_snd
                                                                                                                                 (cv_snd
                                                                                                                                    (cv_snd
                                                                                                                                       (cv_snd
                                                                                                                                          cv_e)))))))))))))
                                                                                                   (cv$Num 0)
                                                                                                   (cv_if
                                                                                                      (cv_lt (cv$Num 3)
                                                                                                         (cv_fst
                                                                                                            (cv_fst
                                                                                                               (cv_snd
                                                                                                                  (cv_snd
                                                                                                                     (cv_snd
                                                                                                                        (cv_snd
                                                                                                                           (cv_snd
                                                                                                                              (cv_snd
                                                                                                                                 (cv_snd
                                                                                                                                    (cv_snd
                                                                                                                                       (cv_snd
                                                                                                                                          (cv_snd
                                                                                                                                             cv_e)))))))))))))
                                                                                                      (cv_if
                                                                                                         (cv_lt
                                                                                                            (cv$Num 5)
                                                                                                            (cv_fst
                                                                                                               (cv_fst
                                                                                                                  (cv_snd
                                                                                                                     (cv_snd
                                                                                                                        (cv_snd
                                                                                                                           (cv_snd
                                                                                                                              (cv_snd
                                                                                                                                 (cv_snd
                                                                                                                                    (cv_snd
                                                                                                                                       (cv_snd
                                                                                                                                          (cv_snd
                                                                                                                                             (cv_snd
                                                                                                                                                cv_e)))))))))))))
                                                                                                         (cv$Num 0)
                                                                                                         (cv_if
                                                                                                            (cv_lt
                                                                                                               (cv$Num 4)
                                                                                                               (cv_fst
                                                                                                                  (cv_fst
                                                                                                                     (cv_snd
                                                                                                                        (cv_snd
                                                                                                                           (cv_snd
                                                                                                                              (cv_snd
                                                                                                                                 (cv_snd
                                                                                                                                    (cv_snd
                                                                                                                                       (cv_snd
                                                                                                                                          (cv_snd
                                                                                                                                             (cv_snd
                                                                                                                                                (cv_snd
                                                                                                                                                   cv_e)))))))))))))
                                                                                                            (cv$Num 0)
                                                                                                            (cv_if
                                                                                                               (cv_lt
                                                                                                                  (cv$Num
                                                                                                                     0)
                                                                                                                  (cv_fst
                                                                                                                     (cv_snd
                                                                                                                        (cv_fst
                                                                                                                           (cv_snd
                                                                                                                              (cv_snd
                                                                                                                                 (cv_snd
                                                                                                                                    (cv_snd
                                                                                                                                       (cv_snd
                                                                                                                                          (cv_snd
                                                                                                                                             (cv_snd
                                                                                                                                                (cv_snd
                                                                                                                                                   (cv_snd
                                                                                                                                                      (cv_snd
                                                                                                                                                         cv_e))))))))))))))
                                                                                                               (cv$Num 0)
                                                                                                               (cv_if
                                                                                                                  (cv_ispair
                                                                                                                     (cv_snd
                                                                                                                        (cv_fst
                                                                                                                           (cv_snd
                                                                                                                              (cv_snd
                                                                                                                                 (cv_snd
                                                                                                                                    (cv_snd
                                                                                                                                       (cv_snd
                                                                                                                                          (cv_snd
                                                                                                                                             (cv_snd
                                                                                                                                                (cv_snd
                                                                                                                                                   (cv_snd
                                                                                                                                                      (cv_snd
                                                                                                                                                         cv_e)))))))))))))
                                                                                                                  (cv_if
                                                                                                                     (cv_ispair
                                                                                                                        (cv_snd
                                                                                                                           (cv_snd
                                                                                                                              (cv_snd
                                                                                                                                 (cv_snd
                                                                                                                                    (cv_snd
                                                                                                                                       (cv_snd
                                                                                                                                          (cv_snd
                                                                                                                                             (cv_snd
                                                                                                                                                (cv_snd
                                                                                                                                                   (cv_snd
                                                                                                                                                      (cv_snd
                                                                                                                                                         cv_e))))))))))))
                                                                                                                     (cv$Num
                                                                                                                        0)
                                                                                                                     (cv_if
                                                                                                                        (cv_if
                                                                                                                           (cv_eq
                                                                                                                              (cv_snd
                                                                                                                                 (cv_snd
                                                                                                                                    (cv_fst
                                                                                                                                       (cv_snd
                                                                                                                                          (cv_snd
                                                                                                                                             (cv_snd
                                                                                                                                                (cv_snd
                                                                                                                                                   (cv_snd
                                                                                                                                                      (cv_snd
                                                                                                                                                         (cv_snd
                                                                                                                                                            (cv_snd
                                                                                                                                                               cv_e)))))))))))
                                                                                                                              (cv_fst
                                                                                                                                 (cv_snd
                                                                                                                                    cv_e)))
                                                                                                                           (cv_if
                                                                                                                              (cv_eq
                                                                                                                                 (cv_snd
                                                                                                                                    (cv_snd
                                                                                                                                       (cv_fst
                                                                                                                                          (cv_snd
                                                                                                                                             (cv_snd
                                                                                                                                                (cv_snd
                                                                                                                                                   (cv_snd
                                                                                                                                                      (cv_snd
                                                                                                                                                         (cv_snd
                                                                                                                                                            (cv_snd
                                                                                                                                                               (cv_snd
                                                                                                                                                                  (cv_snd
                                                                                                                                                                     cv_e))))))))))))
                                                                                                                                 (cv_fst
                                                                                                                                    (cv_snd
                                                                                                                                       (cv_snd
                                                                                                                                          (cv_snd
                                                                                                                                             cv_e)))))
                                                                                                                              (cv_if
                                                                                                                                 (cv_eq
                                                                                                                                    (cv_snd
                                                                                                                                       (cv_snd
                                                                                                                                          (cv_fst
                                                                                                                                             (cv_snd
                                                                                                                                                (cv_snd
                                                                                                                                                   (cv_snd
                                                                                                                                                      (cv_snd
                                                                                                                                                         (cv_snd
                                                                                                                                                            (cv_snd
                                                                                                                                                               (cv_snd
                                                                                                                                                                  (cv_snd
                                                                                                                                                                     (cv_snd
                                                                                                                                                                        (cv_snd
                                                                                                                                                                           cv_e)))))))))))))
                                                                                                                                    (cv_fst
                                                                                                                                       (cv_snd
                                                                                                                                          (cv_snd
                                                                                                                                             (cv_snd
                                                                                                                                                (cv_snd
                                                                                                                                                   (cv_snd
                                                                                                                                                      cv_e)))))))
                                                                                                                                 (cv_if
                                                                                                                                    (cv_ALL_DISTINCT
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv_fst
                                                                                                                                             (cv_snd
                                                                                                                                                cv_e))
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv_fst
                                                                                                                                                (cv_snd
                                                                                                                                                   (cv_snd
                                                                                                                                                      (cv_snd
                                                                                                                                                         cv_e))))
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv_fst
                                                                                                                                                   (cv_snd
                                                                                                                                                      (cv_snd
                                                                                                                                                         (cv_snd
                                                                                                                                                            (cv_snd
                                                                                                                                                               (cv_snd
                                                                                                                                                                  cv_e))))))
                                                                                                                                                (cv$Num
                                                                                                                                                   0)))))
                                                                                                                                    (cv_source_to_flat_inline_op
                                                                                                                                       (cv_fst
                                                                                                                                          (cv_snd
                                                                                                                                             (cv_snd
                                                                                                                                                (cv_snd
                                                                                                                                                   (cv_snd
                                                                                                                                                      (cv_snd
                                                                                                                                                         (cv_snd
                                                                                                                                                            (cv_snd
                                                                                                                                                               cv_e)))))))))
                                                                                                                                    (cv$Num
                                                                                                                                       0))
                                                                                                                                 (cv$Num
                                                                                                                                    0))
                                                                                                                              (cv$Num
                                                                                                                                 0))
                                                                                                                           (cv$Num
                                                                                                                              0))
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              2)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 3)
                                                                                                                              (cv_fst
                                                                                                                                 (cv_snd
                                                                                                                                    (cv_snd
                                                                                                                                       (cv_snd
                                                                                                                                          (cv_snd
                                                                                                                                             (cv_snd
                                                                                                                                                (cv_snd
                                                                                                                                                   (cv_snd
                                                                                                                                                      cv_e))))))))))
                                                                                                                        (cv$Num
                                                                                                                           0)))
                                                                                                                  (cv$Num
                                                                                                                     0)))))
                                                                                                      (cv$Num 0)))
                                                                                                (cv$Num 0)) (cv$Num 0)))))
                                                                                 (cv$Num 0))) (cv$Num 0)) (cv$Num 0)))))
                                                            (cv$Num 0))) (cv$Num 0))) (cv$Num 0)) (cv$Num 0)))
                                       (cv$Num 0))) (cv$Num 0))) (cv$Num 0))) (cv$Num 0))) (cv$Num 0)))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_e))
            (cv_if (cv_lt (cv$Num 2) (cv_fst cv_e)) (cv$Num 0)
               (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_e)))
                  (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_e))) (cv$Num 0)
                     (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv_snd (cv_snd cv_e)))))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_e))) (cv$Num 0)
                     (cv_if (cv_ispair (cv_snd cv_e))
                        (cv_if (cv_backend_common_small_enough_int (cv_snd (cv_snd cv_e)))
                           (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv_snd (cv_snd cv_e)))) (cv$Num 0)) (cv$Num 0)))))
            (cv$Num 0))) -/
def cv_source_to_flat_exp_info (cv_e : cv) : cv :=
  cv_if (cv_lt (cv.Num 7) (cv_fst cv_e)) (cv.Num 0)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_e))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_e)) (cv.Num 0)
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_e))
          (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd (cv_snd cv_e)))) (cv.Num 0)
            (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd (cv_snd cv_e))))
              (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd (cv_snd cv_e))))
                (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd (cv_snd cv_e)))) (cv.Num 0)
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))
                    (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))) (cv.Num 0)
                      (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))
                        (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))) (cv.Num 0)
                          (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))
                            (cv.Num 0)
                            (cv_if
                              (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))))
                              (cv.Num 0)
                              (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))
                                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))) (cv.Num 0)
                                  (cv_if
                                    (cv_if
                                      (cv_eq (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))
                                        (cv_fst (cv_snd cv_e)))
                                      (cv_source_to_flat_inline_op (cv_fst (cv_snd (cv_snd (cv_snd cv_e))))) (cv.Num 0))
                                    (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_snd (cv_snd cv_e))))))
                                    (cv.Num 0)))
                                (cv.Num 0)))))
                        (cv.Num 0)))
                    (cv.Num 0)))
                (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd (cv_snd cv_e))))
                  (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))) (cv.Num 0)
                    (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))
                      (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))
                        (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))) (cv.Num 0)
                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))
                            (cv_if
                              (cv_lt (cv.Num 7)
                                (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))))
                              (cv.Num 0)
                              (cv_if
                                (cv_lt (cv.Num 3)
                                  (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))))
                                (cv_if
                                  (cv_lt (cv.Num 5)
                                    (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_lt (cv.Num 4)
                                      (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))))
                                    (cv.Num 0)
                                    (cv_if
                                      (cv_lt (cv.Num 0)
                                        (cv_fst
                                          (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))))))
                                      (cv.Num 0)
                                      (cv_if
                                        (cv_ispair
                                          (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))))
                                        (cv_if
                                          (cv_ispair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))))
                                          (cv_if
                                            (cv_lt (cv.Num 7)
                                              (cv_fst
                                                (cv_fst
                                                  (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))))))
                                            (cv.Num 0)
                                            (cv_if
                                              (cv_lt (cv.Num 3)
                                                (cv_fst
                                                  (cv_fst
                                                    (cv_snd
                                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))))))
                                              (cv_if
                                                (cv_lt (cv.Num 5)
                                                  (cv_fst
                                                    (cv_fst
                                                      (cv_snd
                                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))))))
                                                (cv.Num 0)
                                                (cv_if
                                                  (cv_lt (cv.Num 4)
                                                    (cv_fst
                                                      (cv_fst
                                                        (cv_snd
                                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))))))
                                                  (cv.Num 0)
                                                  (cv_if
                                                    (cv_lt (cv.Num 0)
                                                      (cv_fst
                                                        (cv_snd
                                                          (cv_fst
                                                            (cv_snd
                                                              (cv_snd
                                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))))))
                                                    (cv.Num 0)
                                                    (cv_if
                                                      (cv_ispair
                                                        (cv_snd
                                                          (cv_fst
                                                            (cv_snd
                                                              (cv_snd
                                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))))))
                                                      (cv_if
                                                        (cv_ispair
                                                          (cv_snd
                                                            (cv_snd
                                                              (cv_snd
                                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))))
                                                        (cv.Num 0)
                                                        (cv_if
                                                          (cv_if
                                                            (cv_eq
                                                              (cv_snd
                                                                (cv_snd
                                                                  (cv_fst
                                                                    (cv_snd
                                                                      (cv_snd
                                                                        (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))))
                                                              (cv_fst (cv_snd cv_e)))
                                                            (cv_if
                                                              (cv_eq
                                                                (cv_snd
                                                                  (cv_snd
                                                                    (cv_fst
                                                                      (cv_snd
                                                                        (cv_snd
                                                                          (cv_snd
                                                                            (cv_snd
                                                                              (cv_snd (cv_snd (cv_snd cv_e))))))))))
                                                                (cv_fst (cv_snd (cv_snd (cv_snd cv_e)))))
                                                              (cv_if
                                                                (cv_sub (cv.Num 1)
                                                                  (cv_eq (cv_fst (cv_snd cv_e))
                                                                    (cv_fst (cv_snd (cv_snd (cv_snd cv_e))))))
                                                                (cv_source_to_flat_inline_op
                                                                  (cv_fst
                                                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))
                                                                (cv.Num 0))
                                                              (cv.Num 0))
                                                            (cv.Num 0))
                                                          (cv.Pair (cv.Num 2)
                                                            (cv.Pair (cv.Num 2)
                                                              (cv_fst
                                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))))
                                                          (cv.Num 0)))
                                                      (cv.Num 0)))))
                                              (cv.Num 0)))
                                          (cv.Num 0))
                                        (cv.Num 0)))))
                                (cv.Num 0)))
                            (cv.Num 0)))
                        (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))
                          (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))))
                            (cv.Num 0)
                            (cv_if
                              (cv_lt (cv.Num 3) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))))
                              (cv_if
                                (cv_lt (cv.Num 5) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))))
                                (cv_if
                                  (cv_lt (cv.Num 6) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair
                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))))
                                    (cv_if
                                      (cv_lt (cv.Num 7)
                                        (cv_fst
                                          (cv_fst
                                            (cv_snd
                                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))))))
                                      (cv.Num 0)
                                      (cv_if
                                        (cv_lt (cv.Num 3)
                                          (cv_fst
                                            (cv_fst
                                              (cv_snd
                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))))))
                                        (cv_if
                                          (cv_lt (cv.Num 5)
                                            (cv_fst
                                              (cv_fst
                                                (cv_snd
                                                  (cv_snd
                                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))))))
                                          (cv.Num 0)
                                          (cv_if
                                            (cv_lt (cv.Num 4)
                                              (cv_fst
                                                (cv_fst
                                                  (cv_snd
                                                    (cv_snd
                                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))))))
                                            (cv.Num 0)
                                            (cv_if
                                              (cv_lt (cv.Num 0)
                                                (cv_fst
                                                  (cv_snd
                                                    (cv_fst
                                                      (cv_snd
                                                        (cv_snd
                                                          (cv_snd
                                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))))))))
                                              (cv.Num 0)
                                              (cv_if
                                                (cv_ispair
                                                  (cv_snd
                                                    (cv_fst
                                                      (cv_snd
                                                        (cv_snd
                                                          (cv_snd
                                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e)))))))))))
                                                (cv_if
                                                  (cv_ispair
                                                    (cv_snd
                                                      (cv_snd
                                                        (cv_snd
                                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))))))
                                                  (cv_if
                                                    (cv_lt (cv.Num 7)
                                                      (cv_fst
                                                        (cv_fst
                                                          (cv_snd
                                                            (cv_snd
                                                              (cv_snd
                                                                (cv_snd
                                                                  (cv_snd
                                                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))))))))
                                                    (cv.Num 0)
                                                    (cv_if
                                                      (cv_lt (cv.Num 3)
                                                        (cv_fst
                                                          (cv_fst
                                                            (cv_snd
                                                              (cv_snd
                                                                (cv_snd
                                                                  (cv_snd
                                                                    (cv_snd
                                                                      (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))))))))
                                                      (cv_if
                                                        (cv_lt (cv.Num 5)
                                                          (cv_fst
                                                            (cv_fst
                                                              (cv_snd
                                                                (cv_snd
                                                                  (cv_snd
                                                                    (cv_snd
                                                                      (cv_snd
                                                                        (cv_snd (cv_snd (cv_snd (cv_snd cv_e))))))))))))
                                                        (cv.Num 0)
                                                        (cv_if
                                                          (cv_lt (cv.Num 4)
                                                            (cv_fst
                                                              (cv_fst
                                                                (cv_snd
                                                                  (cv_snd
                                                                    (cv_snd
                                                                      (cv_snd
                                                                        (cv_snd
                                                                          (cv_snd
                                                                            (cv_snd (cv_snd (cv_snd cv_e))))))))))))
                                                          (cv.Num 0)
                                                          (cv_if
                                                            (cv_lt (cv.Num 0)
                                                              (cv_fst
                                                                (cv_snd
                                                                  (cv_fst
                                                                    (cv_snd
                                                                      (cv_snd
                                                                        (cv_snd
                                                                          (cv_snd
                                                                            (cv_snd
                                                                              (cv_snd
                                                                                (cv_snd
                                                                                  (cv_snd (cv_snd cv_e)))))))))))))
                                                            (cv.Num 0)
                                                            (cv_if
                                                              (cv_ispair
                                                                (cv_snd
                                                                  (cv_fst
                                                                    (cv_snd
                                                                      (cv_snd
                                                                        (cv_snd
                                                                          (cv_snd
                                                                            (cv_snd
                                                                              (cv_snd
                                                                                (cv_snd (cv_snd (cv_snd cv_e))))))))))))
                                                              (cv_if
                                                                (cv_ispair
                                                                  (cv_snd
                                                                    (cv_snd
                                                                      (cv_snd
                                                                        (cv_snd
                                                                          (cv_snd
                                                                            (cv_snd
                                                                              (cv_snd
                                                                                (cv_snd (cv_snd (cv_snd cv_e)))))))))))
                                                                (cv_if
                                                                  (cv_lt (cv.Num 7)
                                                                    (cv_fst
                                                                      (cv_fst
                                                                        (cv_snd
                                                                          (cv_snd
                                                                            (cv_snd
                                                                              (cv_snd
                                                                                (cv_snd
                                                                                  (cv_snd
                                                                                    (cv_snd
                                                                                      (cv_snd
                                                                                        (cv_snd
                                                                                          (cv_snd cv_e)))))))))))))
                                                                  (cv.Num 0)
                                                                  (cv_if
                                                                    (cv_lt (cv.Num 3)
                                                                      (cv_fst
                                                                        (cv_fst
                                                                          (cv_snd
                                                                            (cv_snd
                                                                              (cv_snd
                                                                                (cv_snd
                                                                                  (cv_snd
                                                                                    (cv_snd
                                                                                      (cv_snd
                                                                                        (cv_snd
                                                                                          (cv_snd
                                                                                            (cv_snd cv_e)))))))))))))
                                                                    (cv_if
                                                                      (cv_lt (cv.Num 5)
                                                                        (cv_fst
                                                                          (cv_fst
                                                                            (cv_snd
                                                                              (cv_snd
                                                                                (cv_snd
                                                                                  (cv_snd
                                                                                    (cv_snd
                                                                                      (cv_snd
                                                                                        (cv_snd
                                                                                          (cv_snd
                                                                                            (cv_snd
                                                                                              (cv_snd cv_e)))))))))))))
                                                                      (cv.Num 0)
                                                                      (cv_if
                                                                        (cv_lt (cv.Num 4)
                                                                          (cv_fst
                                                                            (cv_fst
                                                                              (cv_snd
                                                                                (cv_snd
                                                                                  (cv_snd
                                                                                    (cv_snd
                                                                                      (cv_snd
                                                                                        (cv_snd
                                                                                          (cv_snd
                                                                                            (cv_snd
                                                                                              (cv_snd
                                                                                                (cv_snd
                                                                                                  cv_e)))))))))))))
                                                                        (cv.Num 0)
                                                                        (cv_if
                                                                          (cv_lt (cv.Num 0)
                                                                            (cv_fst
                                                                              (cv_snd
                                                                                (cv_fst
                                                                                  (cv_snd
                                                                                    (cv_snd
                                                                                      (cv_snd
                                                                                        (cv_snd
                                                                                          (cv_snd
                                                                                            (cv_snd
                                                                                              (cv_snd
                                                                                                (cv_snd
                                                                                                  (cv_snd
                                                                                                    (cv_snd
                                                                                                      cv_e))))))))))))))
                                                                          (cv.Num 0)
                                                                          (cv_if
                                                                            (cv_ispair
                                                                              (cv_snd
                                                                                (cv_fst
                                                                                  (cv_snd
                                                                                    (cv_snd
                                                                                      (cv_snd
                                                                                        (cv_snd
                                                                                          (cv_snd
                                                                                            (cv_snd
                                                                                              (cv_snd
                                                                                                (cv_snd
                                                                                                  (cv_snd
                                                                                                    (cv_snd
                                                                                                      cv_e)))))))))))))
                                                                            (cv_if
                                                                              (cv_ispair
                                                                                (cv_snd
                                                                                  (cv_snd
                                                                                    (cv_snd
                                                                                      (cv_snd
                                                                                        (cv_snd
                                                                                          (cv_snd
                                                                                            (cv_snd
                                                                                              (cv_snd
                                                                                                (cv_snd
                                                                                                  (cv_snd
                                                                                                    (cv_snd
                                                                                                      cv_e))))))))))))
                                                                              (cv.Num 0)
                                                                              (cv_if
                                                                                (cv_if
                                                                                  (cv_eq
                                                                                    (cv_snd
                                                                                      (cv_snd
                                                                                        (cv_fst
                                                                                          (cv_snd
                                                                                            (cv_snd
                                                                                              (cv_snd
                                                                                                (cv_snd
                                                                                                  (cv_snd
                                                                                                    (cv_snd
                                                                                                      (cv_snd
                                                                                                        (cv_snd
                                                                                                          cv_e)))))))))))
                                                                                    (cv_fst (cv_snd cv_e)))
                                                                                  (cv_if
                                                                                    (cv_eq
                                                                                      (cv_snd
                                                                                        (cv_snd
                                                                                          (cv_fst
                                                                                            (cv_snd
                                                                                              (cv_snd
                                                                                                (cv_snd
                                                                                                  (cv_snd
                                                                                                    (cv_snd
                                                                                                      (cv_snd
                                                                                                        (cv_snd
                                                                                                          (cv_snd
                                                                                                            (cv_snd
                                                                                                              cv_e))))))))))))
                                                                                      (cv_fst
                                                                                        (cv_snd
                                                                                          (cv_snd (cv_snd cv_e)))))
                                                                                    (cv_if
                                                                                      (cv_eq
                                                                                        (cv_snd
                                                                                          (cv_snd
                                                                                            (cv_fst
                                                                                              (cv_snd
                                                                                                (cv_snd
                                                                                                  (cv_snd
                                                                                                    (cv_snd
                                                                                                      (cv_snd
                                                                                                        (cv_snd
                                                                                                          (cv_snd
                                                                                                            (cv_snd
                                                                                                              (cv_snd
                                                                                                                (cv_snd
                                                                                                                  cv_e)))))))))))))
                                                                                        (cv_fst
                                                                                          (cv_snd
                                                                                            (cv_snd
                                                                                              (cv_snd
                                                                                                (cv_snd
                                                                                                  (cv_snd cv_e)))))))
                                                                                      (cv_if
                                                                                        (cv_ALL_DISTINCT
                                                                                          (cv.Pair
                                                                                            (cv_fst (cv_snd cv_e))
                                                                                            (cv.Pair
                                                                                              (cv_fst
                                                                                                (cv_snd
                                                                                                  (cv_snd
                                                                                                    (cv_snd cv_e))))
                                                                                              (cv.Pair
                                                                                                (cv_fst
                                                                                                  (cv_snd
                                                                                                    (cv_snd
                                                                                                      (cv_snd
                                                                                                        (cv_snd
                                                                                                          (cv_snd
                                                                                                            cv_e))))))
                                                                                                (cv.Num 0)))))
                                                                                        (cv_source_to_flat_inline_op
                                                                                          (cv_fst
                                                                                            (cv_snd
                                                                                              (cv_snd
                                                                                                (cv_snd
                                                                                                  (cv_snd
                                                                                                    (cv_snd
                                                                                                      (cv_snd
                                                                                                        (cv_snd
                                                                                                          cv_e)))))))))
                                                                                        (cv.Num 0))
                                                                                      (cv.Num 0))
                                                                                    (cv.Num 0))
                                                                                  (cv.Num 0))
                                                                                (cv.Pair (cv.Num 2)
                                                                                  (cv.Pair (cv.Num 3)
                                                                                    (cv_fst
                                                                                      (cv_snd
                                                                                        (cv_snd
                                                                                          (cv_snd
                                                                                            (cv_snd
                                                                                              (cv_snd
                                                                                                (cv_snd
                                                                                                  (cv_snd cv_e))))))))))
                                                                                (cv.Num 0)))
                                                                            (cv.Num 0)))))
                                                                    (cv.Num 0)))
                                                                (cv.Num 0))
                                                              (cv.Num 0)))))
                                                      (cv.Num 0)))
                                                  (cv.Num 0))
                                                (cv.Num 0)))))
                                        (cv.Num 0)))
                                    (cv.Num 0)))
                                (cv.Num 0))
                              (cv.Num 0)))
                          (cv.Num 0)))
                      (cv.Num 0)))
                  (cv.Num 0)))
              (cv.Num 0)))
          (cv.Num 0)))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_e))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_e)) (cv.Num 0)
          (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_e)))
            (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_e))) (cv.Num 0)
              (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv_snd (cv_snd cv_e)))))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_e))) (cv.Num 0)
              (cv_if (cv_ispair (cv_snd cv_e))
                (cv_if (cv_backend_common_small_enough_int (cv_snd (cv_snd cv_e)))
                  (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv_snd (cv_snd cv_e)))) (cv.Num 0))
                (cv.Num 0)))))
        (cv.Num 0)))

/- HOL4: ∀cv_gen cv_id.
    cv_source_to_flat_env_id_tuple cv_gen cv_id =
    cv$Pair (cv$Num 3)
      (cv$Pair (cv$Num 3)
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) cv_gen)))
               (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) cv_id))) (cv$Num 0))))) -/
def cv_source_to_flat_env_id_tuple (cv_gen : cv) (cv_id : cv) : cv :=
  cv.Pair (cv.Num 3)
    (cv.Pair (cv.Num 3)
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) cv_gen)))
          (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) cv_id))) (cv.Num 0)))))

/- HOL4: ∀cv. cv_source_to_flat_empty_env cv = cv$Pair (cv_namespace_nsEmpty (cv$Num 0)) (cv_namespace_nsEmpty (cv$Num 0)) -/
def cv_source_to_flat_empty_env (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (cv_namespace_nsEmpty (HOL.cv.Num 0)) (cv_namespace_nsEmpty (HOL.cv.Num 0))

/- HOL4: ∀cv_v0 cv_v.
    cv_namespace_nsLookup cv_v0 cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv0)))
               (let
                  cv1 = cv_ALOOKUP (cv_snd (cv_fst cv0)) (cv_fst (cv_snd (cv_snd cv0)))
                in
                  cv_if (cv_ispair cv1) (cv_namespace_nsLookup (cv_snd cv1) (cv_snd (cv_snd (cv_snd cv0)))) (cv$Num 0))
               (cv_if (cv_ispair (cv_snd cv0)) (cv_ALOOKUP (cv_fst (cv_fst cv0)) (cv_snd (cv_snd cv0))) (cv$Num 0)))
            (cv$Num 0)) (cv$Num 0)) -/
def cv_namespace_nsLookup (cv_v0 : cv) (cv_v : cv) : cv :=
  let cv0 := cv.Pair cv_v0 cv_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_fst cv0))
      (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv0)))
        (let cv1 := cv_ALOOKUP (cv_snd (cv_fst cv0)) (cv_fst (cv_snd (cv_snd cv0)));
        cv_if (cv_ispair cv1) (cv_namespace_nsLookup (cv_snd cv1) (cv_snd (cv_snd (cv_snd cv0)))) (cv.Num 0))
        (cv_if (cv_ispair (cv_snd cv0)) (cv_ALOOKUP (cv_fst (cv_fst cv0)) (cv_snd (cv_snd cv0))) (cv.Num 0)))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_env cv_k cv_v.
    cv_source_to_flat_dest_prim_call cv_env cv_k cv_v =
    cv_if (cv_lt (cv$Num 7) (cv_fst cv_v)) (cv$Num 0)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v)) (cv$Num 0)
               (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                        (cv_if (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 8)) (cv_lt cv_k (cv$Num 3)) (cv$Num 0))
                           (cv_source_to_flat_dest_prim_call cv_env (cv_add cv_k (cv$Num 1))
                              (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0))) (cv$Num 0)) (cv$Num 0)))
            (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv$Num 0)
               (let
                  cv0 = cv_namespace_nsLookup (cv_source_to_flat_recordtype.environment.seldef.v cv_env) (cv_snd cv_v)
                in
                  cv_if (cv_ispair cv0)
                    (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv0))) (cv$Num 0)
                       (cv_if (cv_ispair (cv_snd cv0))
                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                             (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                (cv_if (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))) cv_k)
                                   (cv$Pair (cv$Num 1)
                                      (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                         (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))) (cv$Num 0))
                                (cv$Num 0)) (cv$Num 0)) (cv$Num 0))) (cv$Num 0)))) (cv$Num 0)) -/
def cv_source_to_flat_dest_prim_call (cv_env : cv) (cv_k : cv) (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 7) (cv_fst cv_v)) (cv.Num 0)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v)) (cv.Num 0)
          (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)
                (cv_if (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 8)) (cv_lt cv_k (cv.Num 3)) (cv.Num 0))
                  (cv_source_to_flat_dest_prim_call cv_env (cv_add cv_k (cv.Num 1)) (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv.Num 0)))
              (cv.Num 0))
            (cv.Num 0)))
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv.Num 0)
          (let cv0 := cv_namespace_nsLookup (cv_source_to_flat_recordtype.environment.seldef.v cv_env) (cv_snd cv_v);
          cv_if (cv_ispair cv0)
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv0))) (cv.Num 0)
              (cv_if (cv_ispair (cv_snd cv0))
                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                  (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                    (cv_if (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))) cv_k)
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0)))
            (cv.Num 0))))
      (cv.Num 0))

/- HOL4: ∀cv_env cv_op cv_es.
    cv_source_to_flat_dest_inline cv_env cv_op cv_es =
    cv_if (cv_eq cv_op (cv$Num 8))
      (cv_if (cv_ispair cv_es)
         (cv_if (cv_ispair (cv_snd cv_es))
            (cv_if (cv_ispair (cv_snd (cv_snd cv_es))) (cv$Num 0)
               (cv_source_to_flat_dest_prim_call cv_env (cv$Num 1) (cv_fst cv_es))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_source_to_flat_dest_inline (cv_env : cv) (cv_op : cv) (cv_es : cv) : cv :=
  cv_if (cv_eq cv_op (cv.Num 8))
    (cv_if (cv_ispair cv_es)
      (cv_if (cv_ispair (cv_snd cv_es))
        (cv_if (cv_ispair (cv_snd (cv_snd cv_es))) (cv.Num 0)
          (cv_source_to_flat_dest_prim_call cv_env (cv.Num 1) (cv_fst cv_es)))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_t cv_v.
    cv_source_to_flat_compile_var cv_t cv_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Pair (cv$Num 4) (cv$Pair cv_t (cv_snd (cv_snd cv_v))))
      (cv_if (cv_ispair cv_v)
         (cv$Pair (cv$Num 6) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 3) (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0))))
         (cv$Num 0)) -/
def cv_source_to_flat_compile_var (cv_t : cv) (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Pair (cv.Num 4) (cv.Pair cv_t (cv_snd (cv_snd cv_v))))
    (cv_if (cv_ispair cv_v)
      (cv.Pair (cv.Num 6) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 3) (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 0))))
      (cv.Num 0))

/- HOL4: (∀cv_v.
     cv_flat_ticks_remove_ticks_exp cv_v =
     cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v)) (cv_flat_ticks_remove_ticks_exp (cv_snd (cv_snd cv_v)))
                (cv$Pair (cv$Num 10)
                   (cv$Pair (cv_fst (cv_snd cv_v))
                      (cv$Pair (cv_flat_ticks_remove_ticks_funs (cv_fst (cv_snd (cv_snd cv_v))))
                         (cv_flat_ticks_remove_ticks_exp (cv_snd (cv_snd (cv_snd cv_v))))))))
             (cv$Pair (cv$Num 9)
                (cv$Pair (cv_fst (cv_snd cv_v))
                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv$Pair (cv_flat_ticks_remove_ticks_exp (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                         (cv_flat_ticks_remove_ticks_exp (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
          (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                (cv$Pair (cv$Num 8)
                   (cv$Pair (cv_fst (cv_snd cv_v))
                      (cv$Pair (cv_flat_ticks_remove_ticks_exp (cv_fst (cv_snd (cv_snd cv_v))))
                         (cv_flat_ticks_remove_ticks_pes (cv_snd (cv_snd (cv_snd cv_v)))))))
                (cv$Pair (cv$Num 7)
                   (cv$Pair (cv_fst (cv_snd cv_v))
                      (cv$Pair (cv_flat_ticks_remove_ticks_exp (cv_fst (cv_snd (cv_snd cv_v))))
                         (cv$Pair (cv_flat_ticks_remove_ticks_exp (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv_flat_ticks_remove_ticks_exp (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
             (cv$Pair (cv$Num 6)
                (cv$Pair (cv_fst (cv_snd cv_v))
                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv_flat_ticks_remove_ticks_exps (cv_snd (cv_snd (cv_snd cv_v)))))))))
       (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
                (cv$Pair (cv$Num 5)
                   (cv$Pair (cv_fst (cv_snd cv_v))
                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                         (cv_flat_ticks_remove_ticks_exp (cv_snd (cv_snd (cv_snd cv_v)))))))
                (cv$Pair (cv$Num 4) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
             (cv$Pair (cv$Num 3)
                (cv$Pair (cv_fst (cv_snd cv_v))
                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv_flat_ticks_remove_ticks_exps (cv_snd (cv_snd (cv_snd cv_v))))))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
                (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                (cv$Pair (cv$Num 1)
                   (cv$Pair (cv_fst (cv_snd cv_v))
                      (cv$Pair (cv_flat_ticks_remove_ticks_exp (cv_fst (cv_snd (cv_snd cv_v))))
                         (cv_flat_ticks_remove_ticks_pes (cv_snd (cv_snd (cv_snd cv_v))))))))
             (cv_if (cv_ispair cv_v)
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv_fst (cv_snd cv_v)) (cv_flat_ticks_remove_ticks_exp (cv_snd (cv_snd cv_v))))) (cv$Num 0))))) ∧
  (∀cv_v.
     cv_flat_ticks_remove_ticks_exps cv_v =
     cv_if (cv_ispair cv_v)
       (cv$Pair (cv_flat_ticks_remove_ticks_exp (cv_fst cv_v)) (cv_flat_ticks_remove_ticks_exps (cv_snd cv_v)))
       (cv$Num 0)) ∧
  (∀cv_v.
     cv_flat_ticks_remove_ticks_pes cv_v =
     cv_if (cv_ispair cv_v)
       (cv_if (cv_ispair (cv_fst cv_v))
          (cv$Pair (cv$Pair (cv_fst (cv_fst cv_v)) (cv_flat_ticks_remove_ticks_exp (cv_snd (cv_fst cv_v))))
             (cv_flat_ticks_remove_ticks_pes (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0)) ∧
  ∀cv_v.
    cv_flat_ticks_remove_ticks_funs cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_ispair (cv_snd (cv_fst cv_v)))
            (cv$Pair
               (cv$Pair (cv_fst (cv_fst cv_v))
                  (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                     (cv_flat_ticks_remove_ticks_exp (cv_snd (cv_snd (cv_fst cv_v))))))
               (cv_flat_ticks_remove_ticks_funs (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
mutual
def cv_flat_ticks_remove_ticks_exp : cv → cv
  | cv_v =>
    if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 10) (cv_fst cv_v)) then cv_flat_ticks_remove_ticks_exp (cv_snd (cv_snd cv_v))
          else
            cv.Pair (cv.Num 10)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_flat_ticks_remove_ticks_funs (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv_flat_ticks_remove_ticks_exp (cv_snd (cv_snd (cv_snd cv_v))))))
        else
          cv.Pair (cv.Num 9)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                (cv.Pair (cv_flat_ticks_remove_ticks_exp (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv_flat_ticks_remove_ticks_exp (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
      else
        if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
            cv.Pair (cv.Num 8)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_flat_ticks_remove_ticks_exp (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv_flat_ticks_remove_ticks_pes (cv_snd (cv_snd (cv_snd cv_v))))))
          else
            cv.Pair (cv.Num 7)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_flat_ticks_remove_ticks_exp (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv.Pair (cv_flat_ticks_remove_ticks_exp (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_flat_ticks_remove_ticks_exp (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
        else
          cv.Pair (cv.Num 6)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_flat_ticks_remove_ticks_exps (cv_snd (cv_snd (cv_snd cv_v))))))
    else
      if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
            cv.Pair (cv.Num 5)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv_flat_ticks_remove_ticks_exp (cv_snd (cv_snd (cv_snd cv_v))))))
          else cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))
        else
          cv.Pair (cv.Num 3)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_flat_ticks_remove_ticks_exps (cv_snd (cv_snd (cv_snd cv_v))))))
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
            cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))
          else
            cv.Pair (cv.Num 1)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_flat_ticks_remove_ticks_exp (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv_flat_ticks_remove_ticks_pes (cv_snd (cv_snd (cv_snd cv_v))))))
        else
          if h : c2b (cv_ispair cv_v) then
            cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_flat_ticks_remove_ticks_exp (cv_snd (cv_snd cv_v))))
          else cv.Num 0
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_flat_ticks_remove_ticks_exps : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      cv.Pair (cv_flat_ticks_remove_ticks_exp (cv_fst cv_v)) (cv_flat_ticks_remove_ticks_exps (cv_snd cv_v))
    else cv.Num 0
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_flat_ticks_remove_ticks_pes : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        cv.Pair (cv.Pair (cv_fst (cv_fst cv_v)) (cv_flat_ticks_remove_ticks_exp (cv_snd (cv_fst cv_v))))
          (cv_flat_ticks_remove_ticks_pes (cv_snd cv_v))
      else cv.Num 0
    else cv.Num 0
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_flat_ticks_remove_ticks_funs : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        if h : c2b (cv_ispair (cv_snd (cv_fst cv_v))) then
          cv.Pair
            (cv.Pair (cv_fst (cv_fst cv_v))
              (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_flat_ticks_remove_ticks_exp (cv_snd (cv_snd (cv_fst cv_v))))))
            (cv_flat_ticks_remove_ticks_funs (cv_snd cv_v))
        else cv.Num 0
      else cv.Num 0
    else cv.Num 0
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_ds. cv_flat_ticks_remove_ticks_decs cv_ds = cv_flat_ticks_remove_ticks_exps cv_ds -/
def cv_flat_ticks_remove_ticks_decs (cv_ds : cv) : cv := cv_flat_ticks_remove_ticks_exps cv_ds

/- HOL4: ∀cv_pcfg cv_p.
    cv_source_to_flat_compile_flat cv_pcfg cv_p =
    cv_MAP_compile_dec_remove_ticks_d (cv_flat_ticks_remove_ticks_decs cv_p) cv_pcfg -/
def cv_source_to_flat_compile_flat (cv_pcfg : cv) (cv_p : cv) : cv :=
  cv_MAP_compile_dec_remove_ticks_d (cv_flat_ticks_remove_ticks_decs cv_p) cv_pcfg

/- HOL4: ∀cv.
    cv_source_to_flat_alloc_env_ref cv =
    cv$Pair (cv$Num 6)
      (cv$Pair (cv$Num 3)
         (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 0))
            (cv$Pair
               (cv$Pair (cv$Num 6)
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 10))
                        (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 0)))) (cv$Num 0)))))
               (cv$Num 0)))) -/
def cv_source_to_flat_alloc_env_ref (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 6)
    (HOL.cv.Pair (HOL.cv.Num 3)
      (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Num 0))
        (HOL.cv.Pair
          (HOL.cv.Pair (HOL.cv.Num 6)
            (HOL.cv.Pair (HOL.cv.Num 3)
              (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 10))
                (HOL.cv.Pair
                  (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0))))
                  (HOL.cv.Num 0)))))
          (HOL.cv.Num 0))))

/- HOL4: ∀cv_a. cv_namespace_alist_to_ns cv_a = cv$Pair cv_a (cv$Num 0) -/
def cv_namespace_alist_to_ns (cv_a : cv) : cv := cv.Pair cv_a (cv.Num 0)

/- HOL4: ∀cv_l cv_e. cv_namespace_nsBindList cv_l cv_e = cv_FOLDR_lam_lam_pair_CASE_lam_la cv_l cv_e -/
def cv_namespace_nsBindList (cv_l : cv) (cv_e : cv) : cv := cv_FOLDR_lam_lam_pair_CASE_lam_la cv_l cv_e

/- HOL4: ∀cv_n cv_x. cv_namespace_nsSing cv_n cv_x = cv$Pair (cv$Pair (cv$Pair cv_n cv_x) (cv$Num 0)) (cv$Num 0) -/
def cv_namespace_nsSing (cv_n : cv) (cv_x : cv) : cv :=
  cv.Pair (cv.Pair (cv.Pair cv_n cv_x) (cv.Num 0)) (cv.Num 0)

/- HOL4: ∀cv_v cv_next cv_n.
    cv_source_to_flat_alloc_defs cv_n cv_next cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair
         (cv$Pair (cv_fst cv_v)
            (cv$Pair (cv$Num 0) (cv$Pair (cv_source_to_flat_om_tra (cv$Num 0)) (cv$Pair cv_next (cv$Num 0)))))
         (cv_source_to_flat_alloc_defs (cv_add cv_n (cv$Num 1)) (cv_add cv_next (cv$Num 1)) (cv_snd cv_v))) (cv$Num 0) -/
def cv_source_to_flat_alloc_defs (cv_n : cv) (cv_next : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv.Pair
      (cv.Pair (cv_fst cv_v)
        (cv.Pair (cv.Num 0) (cv.Pair (cv_source_to_flat_om_tra (cv.Num 0)) (cv.Pair cv_next (cv.Num 0)))))
      (cv_source_to_flat_alloc_defs (cv_add cv_n (cv.Num 1)) (cv_add cv_next (cv.Num 1)) (cv_snd cv_v)))
    (cv.Num 0)

/- HOL4: ∀cv_v. cv_option_OPTION_JOIN cv_v = cv_if (cv_ispair cv_v) (cv_snd cv_v) (cv$Num 0) -/
def cv_option_OPTION_JOIN (cv_v : cv) : cv := cv_if (cv_ispair cv_v) (cv_snd cv_v) (cv.Num 0)

/- HOL4: (∀cv_v cv_env.
     cv_compile_pat_alt cv_env cv_v =
     cv_if (cv_ispair cv_v)
       (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v)) (cv_compile_pat_alt cv_env (cv_fst (cv_snd cv_v)))
                (cv$Pair (cv$Num 4) (cv$Pair (cv_compile_pat_alt cv_env (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v)))))
             (cv$Pair (cv$Num 5) (cv_compile_pat_alt cv_env (cv_snd cv_v))))
          (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
                (cv$Pair (cv$Num 3)
                   (cv$Pair
                      (cv_option_OPTION_JOIN
                         (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                            (cv$Pair (cv$Num 1)
                               (cv_namespace_nsLookup (cv_source_to_flat_recordtype.environment.seldef.c cv_env)
                                  (cv_snd (cv_fst (cv_snd cv_v))))) (cv$Num 0)))
                      (cv_compile_pats_alt cv_env (cv_snd (cv_snd cv_v))))) (cv$Pair (cv$Num 2) (cv_snd cv_v)))
             (cv$Pair (cv$Num 1) (cv_snd cv_v)))) (cv$Num 0)) ∧
  ∀cv_v cv_env.
    cv_compile_pats_alt cv_env cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair (cv_compile_pat_alt cv_env (cv_fst cv_v)) (cv_compile_pats_alt cv_env (cv_snd cv_v))) (cv$Num 0) -/
mutual
def cv_compile_pat_alt (cv_env : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v)) (cv_compile_pat_alt cv_env (cv_fst (cv_snd cv_v)))
          (cv.Pair (cv.Num 4) (cv.Pair (cv_compile_pat_alt cv_env (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v)))))
        (cv.Pair (cv.Num 5) (cv_compile_pat_alt cv_env (cv_snd cv_v))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
          (cv.Pair (cv.Num 3)
            (cv.Pair
              (cv_option_OPTION_JOIN
                (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                  (cv.Pair (cv.Num 1)
                    (cv_namespace_nsLookup (cv_source_to_flat_recordtype.environment.seldef.c cv_env)
                      (cv_snd (cv_fst (cv_snd cv_v)))))
                  (cv.Num 0)))
              (cv_compile_pats_alt cv_env (cv_snd (cv_snd cv_v)))))
          (cv.Pair (cv.Num 2) (cv_snd cv_v)))
        (cv.Pair (cv.Num 1) (cv_snd cv_v))))
    (cv.Num 0)
def cv_compile_pats_alt (cv_env : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv.Pair (cv_compile_pat_alt cv_env (cv_fst cv_v)) (cv_compile_pats_alt cv_env (cv_snd cv_v)))
    (cv.Num 0)
end

/- HOL4: ∀cv_env cv_v. cv_source_to_flat_compile_pat cv_env cv_v = cv_compile_pat_alt cv_env cv_v -/
def cv_source_to_flat_compile_pat (cv_env : cv) (cv_v : cv) : cv := cv_compile_pat_alt cv_env cv_v

/- HOL4: (∀cv_v cv_t cv_env.
     cv_source_to_flat_compile_exp cv_t cv_env cv_v =
     cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 13) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 14) (cv_fst cv_v)) (cv_source_to_flat_compile_exp cv_t cv_env (cv_fst (cv_snd cv_v)))
                (let
                   cv0 = cv_source_to_flat_open_compile_env (cv_fst (cv_snd cv_v)) cv_env
                 in
                   cv_if (cv_ispair cv0)
                     (cv_source_to_flat_compile_exp cv_t (cv_source_to_flat_extend_env (cv_snd cv0) cv_env)
                        (cv_snd (cv_snd cv_v)))
                     (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 0))))))
             (cv_source_to_flat_compile_exp cv_t cv_env (cv_fst (cv_snd cv_v))))
          (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
                (let
                   cv0 = cv_map_fst (cv_fst (cv_snd cv_v));
                   cv1 =
                     cv_namespace_nsBindList (cv_MAP_lam___Local_None cv0)
                       (cv_source_to_flat_recordtype.environment.seldef.v cv_env)
                 in
                   cv$Pair (cv$Num 10)
                     (cv$Pair (cv_source_to_flat_join_all_names cv_t)
                        (cv$Pair
                           (cv_source_to_flat_compile_funs cv_t
                              (cv_if (cv_ispair cv_env) (cv$Pair (cv_fst cv_env) cv1) (cv$Num 0)) (cv_fst (cv_snd cv_v)))
                           (cv_source_to_flat_compile_exp cv_t
                              (cv_if (cv_ispair cv_env) (cv$Pair (cv_fst cv_env) cv1) (cv$Num 0)) (cv_snd (cv_snd cv_v))))))
                (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                   (cv$Pair (cv$Num 9)
                      (cv$Pair (cv$Num 3)
                         (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_snd cv_v))))
                            (cv$Pair
                               (cv_source_to_flat_compile_exp (cv$Pair (cv_snd (cv_fst (cv_snd cv_v))) cv_t) cv_env
                                  (cv_fst (cv_snd (cv_snd cv_v))))
                               (cv_source_to_flat_compile_exp cv_t
                                  (cv_if (cv_ispair cv_env)
                                     (cv$Pair (cv_fst cv_env)
                                        (cv_namespace_nsBind (cv_snd (cv_fst (cv_snd cv_v)))
                                           (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv_snd (cv_fst (cv_snd cv_v)))))
                                           (cv_source_to_flat_recordtype.environment.seldef.v
                                              (cv$Pair (cv_fst cv_env) (cv_snd cv_env))))) (cv$Num 0))
                                  (cv_snd (cv_snd (cv_snd cv_v))))))))
                   (cv$Pair (cv$Num 9)
                      (cv$Pair (cv$Num 3)
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv_source_to_flat_compile_exp cv_t cv_env (cv_fst (cv_snd (cv_snd cv_v))))
                               (cv_source_to_flat_compile_exp cv_t cv_env (cv_snd (cv_snd (cv_snd cv_v))))))))))
             (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                (cv$Pair (cv$Num 8)
                   (cv$Pair (cv$Num 3)
                      (cv$Pair (cv_source_to_flat_compile_exp cv_t cv_env (cv_fst (cv_snd cv_v)))
                         (cv_source_to_flat_compile_pes cv_t cv_env (cv_snd (cv_snd cv_v))))))
                (cv$Pair (cv$Num 7)
                   (cv$Pair (cv$Num 3)
                      (cv$Pair (cv_source_to_flat_compile_exp cv_t cv_env (cv_fst (cv_snd cv_v)))
                         (cv$Pair (cv_source_to_flat_compile_exp cv_t cv_env (cv_fst (cv_snd (cv_snd cv_v))))
                            (cv_source_to_flat_compile_exp cv_t cv_env (cv_snd (cv_snd (cv_snd cv_v)))))))))))
       (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
                (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                   (cv$Pair (cv$Num 7)
                      (cv$Pair (cv$Num 3)
                         (cv$Pair (cv_source_to_flat_compile_exp cv_t cv_env (cv_fst (cv_snd (cv_snd cv_v))))
                            (cv$Pair (cv_flatLang_Bool (cv$Num 3) (cv$Num 1))
                               (cv_source_to_flat_compile_exp cv_t cv_env (cv_snd (cv_snd (cv_snd cv_v))))))))
                   (cv$Pair (cv$Num 7)
                      (cv$Pair (cv$Num 3)
                         (cv$Pair (cv_source_to_flat_compile_exp cv_t cv_env (cv_fst (cv_snd (cv_snd cv_v))))
                            (cv$Pair (cv_source_to_flat_compile_exp cv_t cv_env (cv_snd (cv_snd (cv_snd cv_v))))
                               (cv_flatLang_Bool (cv$Num 3) (cv$Num 0)))))))
                (let
                   cv0 = cv_source_to_flat_dest_inline cv_env (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (cv_source_to_flat_inline_app (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))
                           (cv_source_to_flat_compile_exps cv_t cv_env (cv_snd (cv_snd cv_v)))) (cv$Num 0))
                     (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 40))
                        (cv_FOLDR_Let_None_NONE_App_None_S
                           (cv_REVERSE (cv_source_to_flat_compile_exps cv_t cv_env (cv_snd (cv_snd cv_v))))
                           (cv$Pair (cv$Num 6)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 39))
                                    (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                          (cv$Num 0)))))))
                        (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 57))
                           (cv$Pair (cv$Num 8)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Num 0)
                                             (cv_source_to_flat_compile_exps cv_t cv_env (cv_snd (cv_snd cv_v))))))
                                    (cv$Pair
                                       (cv$Pair
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv$Pair (cv$Num 0)
                                                                     (cv$Pair (cv$Num 98)
                                                                        (cv$Pair (cv$Num 121)
                                                                           (cv$Pair (cv$Num 116)
                                                                              (cv$Pair (cv$Num 101)
                                                                                 (cv$Pair (cv$Num 115) (cv$Num 0))))))))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 1)
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv$Pair (cv$Num 119)
                                                                           (cv$Pair (cv$Num 111)
                                                                              (cv$Pair (cv$Num 114)
                                                                                 (cv$Pair (cv$Num 100)
                                                                                    (cv$Pair (cv$Num 115) (cv$Num 0))))))))
                                                                  (cv$Num 0)))))))))
                                          (cv$Pair (cv$Num 9)
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 6)
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 57))
                                                               (cv_MAP_Var_local_None_CONS_implod
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv$Pair (cv$Num 98)
                                                                           (cv$Pair (cv$Num 121)
                                                                              (cv$Pair (cv$Num 116)
                                                                                 (cv$Pair (cv$Num 101)
                                                                                    (cv$Pair (cv$Num 115) (cv$Num 0)))))))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv$Pair (cv$Num 119)
                                                                              (cv$Pair (cv$Num 111)
                                                                                 (cv$Pair (cv$Num 114)
                                                                                    (cv$Pair (cv$Num 100)
                                                                                       (cv$Pair (cv$Num 115) (cv$Num 0)))))))
                                                                        (cv$Num 0)))))))
                                                      (cv$Pair (cv$Num 9)
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 114) (cv$Num 0))))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 6)
                                                                     (cv$Pair (cv$Num 3)
                                                                        (cv$Pair (cv$Pair (cv$Num 3) (cv$Num 0))
                                                                           (cv$Num 0))))
                                                                  (cv$Pair (cv$Num 6)
                                                                     (cv$Pair (cv$Num 3)
                                                                        (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 0))
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 4)
                                                                                 (cv$Pair (cv$Num 3)
                                                                                    (cv$Pair (cv$Num 0)
                                                                                       (cv$Pair (cv$Num 114) (cv$Num 0)))))
                                                                              (cv$Num 0)))))))))))))) (cv$Num 0)))))
                           (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 58))
                              (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                                 (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv$Pair (cv$Num 6)
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 0))
                                             (cv_source_to_flat_compile_exps cv_t cv_env (cv_snd (cv_snd cv_v))))))
                                    (let
                                       cv1 = cv_source_to_flat_compile_exps cv_t cv_env (cv_snd (cv_snd cv_v))
                                     in
                                       cv_if (cv_ispair cv1) (cv_fst cv1)
                                         (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 0))))))
                                 (cv$Pair (cv$Num 6)
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 0))
                                          (cv_source_to_flat_compile_exps cv_t cv_env (cv_snd (cv_snd cv_v)))))))
                              (cv$Pair (cv$Num 6)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv_source_to_flat_astOp_to_flatOp (cv_fst (cv_snd cv_v)))
                                       (cv_source_to_flat_compile_exps cv_t cv_env (cv_snd (cv_snd cv_v)))))))))))
             (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
                (cv$Pair (cv$Num 5)
                   (cv$Pair (cv_source_to_flat_join_all_names cv_t)
                      (cv$Pair (cv_fst (cv_snd cv_v))
                         (cv_source_to_flat_compile_exp cv_t
                            (cv_if (cv_ispair cv_env)
                               (cv$Pair (cv_fst cv_env)
                                  (cv_namespace_nsBind (cv_fst (cv_snd cv_v))
                                     (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv_fst (cv_snd cv_v))))
                                     (cv_source_to_flat_recordtype.environment.seldef.v
                                        (cv$Pair (cv_fst cv_env) (cv_snd cv_env))))) (cv$Num 0)) (cv_snd (cv_snd cv_v))))))
                (let
                   cv0 = cv_namespace_nsLookup (cv_source_to_flat_recordtype.environment.seldef.v cv_env) (cv_snd cv_v)
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv0)))
                        (cv_source_to_flat_compile_var (cv$Num 3)
                           (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0))))))
                        (cv_if (cv_ispair (cv_snd cv0))
                           (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                              (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                 (cv_source_to_flat_compile_var (cv$Num 3)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                                   (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Num 3) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                              (cv_source_to_flat_compile_var (cv$Num 3)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv$Num 0)))))) (cv$Num 0)))
                     (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 0)))))))
          (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
                (cv$Pair (cv$Num 3)
                   (cv$Pair (cv$Num 3)
                      (cv$Pair
                         (cv_option_OPTION_JOIN
                            (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                               (cv$Pair (cv$Num 1)
                                  (cv_source_to_flat_type_group_id_type
                                     (cv_namespace_nsLookup (cv_source_to_flat_recordtype.environment.seldef.c cv_env)
                                        (cv_snd (cv_fst (cv_snd cv_v)))))) (cv$Num 0)))
                         (cv_source_to_flat_compile_exps cv_t cv_env (cv_snd (cv_snd cv_v))))))
                (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv_snd cv_v))))
             (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
                (cv$Pair (cv$Num 1)
                   (cv$Pair (cv$Num 3)
                      (cv$Pair (cv_source_to_flat_compile_exp cv_t cv_env (cv_fst (cv_snd cv_v)))
                         (cv_source_to_flat_compile_pes cv_t cv_env (cv_snd (cv_snd cv_v))))))
                (cv_if (cv_ispair cv_v)
                   (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv_source_to_flat_compile_exp cv_t cv_env (cv_snd cv_v))))
                   (cv$Num 0)))))) ∧
  (∀cv_v cv_t cv_env.
     cv_source_to_flat_compile_exps cv_t cv_env cv_v =
     cv_if (cv_ispair cv_v)
       (cv$Pair (cv_source_to_flat_compile_exp cv_t cv_env (cv_fst cv_v))
          (cv_source_to_flat_compile_exps cv_t cv_env (cv_snd cv_v))) (cv$Num 0)) ∧
  (∀cv_v cv_t cv_env.
     cv_source_to_flat_compile_pes cv_t cv_env cv_v =
     cv_if (cv_ispair cv_v)
       (cv_if (cv_ispair (cv_fst cv_v))
          (let
             cv0 = cv_ast_pat_bindings (cv_fst (cv_fst cv_v));
             cv1 = cv_source_to_flat_pat_tups (cv$Num 3) cv0
           in
             cv$Pair
               (cv$Pair (cv_source_to_flat_compile_pat cv_env (cv_fst (cv_fst cv_v)))
                  (cv_source_to_flat_compile_exp cv_t
                     (cv_if (cv_ispair cv_env)
                        (cv$Pair (cv_fst cv_env)
                           (cv_namespace_nsBindList cv1
                              (cv_source_to_flat_recordtype.environment.seldef.v
                                 (cv$Pair (cv_fst cv_env) (cv_snd cv_env))))) (cv$Num 0)) (cv_snd (cv_fst cv_v))))
               (cv_source_to_flat_compile_pes cv_t cv_env (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0)) ∧
  ∀cv_v cv_t cv_env.
    cv_source_to_flat_compile_funs cv_t cv_env cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_ispair (cv_snd (cv_fst cv_v)))
            (cv$Pair
               (cv$Pair (cv_fst (cv_fst cv_v))
                  (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                     (cv_source_to_flat_compile_exp (cv$Pair (cv_fst (cv_fst cv_v)) cv_t)
                        (cv_if (cv_ispair cv_env)
                           (cv$Pair (cv_fst cv_env)
                              (cv_namespace_nsBind (cv_fst (cv_snd (cv_fst cv_v)))
                                 (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv_fst (cv_snd (cv_fst cv_v)))))
                                 (cv_source_to_flat_recordtype.environment.seldef.v
                                    (cv$Pair (cv_fst cv_env) (cv_snd cv_env))))) (cv$Num 0))
                        (cv_snd (cv_snd (cv_fst cv_v)))))) (cv_source_to_flat_compile_funs cv_t cv_env (cv_snd cv_v)))
            (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
mutual
def cv_source_to_flat_compile_exp : cv → cv → cv → cv
  | cv_t, cv_env, cv_v =>
    if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 11) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 13) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 14) (cv_fst cv_v)) then
            cv_source_to_flat_compile_exp cv_t cv_env (cv_fst (cv_snd cv_v))
          else
            let cv0 := cv_source_to_flat_open_compile_env (cv_fst (cv_snd cv_v)) cv_env;
            if h : c2b (cv_ispair cv0) then
              cv_source_to_flat_compile_exp cv_t (cv_source_to_flat_extend_env (cv_snd cv0) cv_env) (cv_snd (cv_snd cv_v))
            else cv.Pair (cv.Num 4) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 0)))
        else cv_source_to_flat_compile_exp cv_t cv_env (cv_fst (cv_snd cv_v))
      else
        if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 10) (cv_fst cv_v)) then
            let cv0 := cv_map_fst (cv_fst (cv_snd cv_v));
            let cv1 :=
              cv_namespace_nsBindList (cv_MAP_lam___Local_None cv0)
                (cv_source_to_flat_recordtype.environment.seldef.v cv_env);
            cv.Pair (cv.Num 10)
              (cv.Pair (cv_source_to_flat_join_all_names cv_t)
                (cv.Pair
                  (cv_source_to_flat_compile_funs cv_t (cv_if (cv_ispair cv_env) (cv.Pair (cv_fst cv_env) cv1) (cv.Num 0))
                    (cv_fst (cv_snd cv_v)))
                  (cv_source_to_flat_compile_exp cv_t (cv_if (cv_ispair cv_env) (cv.Pair (cv_fst cv_env) cv1) (cv.Num 0))
                    (cv_snd (cv_snd cv_v)))))
          else
            if h : c2b (cv_ispair (cv_fst (cv_snd cv_v))) then
              cv.Pair (cv.Num 9)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd cv_v))))
                    (cv.Pair
                      (cv_source_to_flat_compile_exp (cv.Pair (cv_snd (cv_fst (cv_snd cv_v))) cv_t) cv_env
                        (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv_source_to_flat_compile_exp cv_t
                        (cv_if (cv_ispair cv_env)
                          (cv.Pair (cv_fst cv_env)
                            (cv_namespace_nsBind (cv_snd (cv_fst (cv_snd cv_v)))
                              (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv_snd (cv_fst (cv_snd cv_v)))))
                              (cv_source_to_flat_recordtype.environment.seldef.v
                                (cv.Pair (cv_fst cv_env) (cv_snd cv_env)))))
                          (cv.Num 0))
                        (cv_snd (cv_snd (cv_snd cv_v)))))))
            else
              cv.Pair (cv.Num 9)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv_source_to_flat_compile_exp cv_t cv_env (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv_source_to_flat_compile_exp cv_t cv_env (cv_snd (cv_snd (cv_snd cv_v)))))))
        else
          if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
            cv.Pair (cv.Num 8)
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv_source_to_flat_compile_exp cv_t cv_env (cv_fst (cv_snd cv_v)))
                  (cv_source_to_flat_compile_pes cv_t cv_env (cv_snd (cv_snd cv_v)))))
          else
            cv.Pair (cv.Num 7)
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv_source_to_flat_compile_exp cv_t cv_env (cv_fst (cv_snd cv_v)))
                  (cv.Pair (cv_source_to_flat_compile_exp cv_t cv_env (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv_source_to_flat_compile_exp cv_t cv_env (cv_snd (cv_snd (cv_snd cv_v)))))))
    else
      if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
            if h : c2b (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v))) then
              cv.Pair (cv.Num 7)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv_source_to_flat_compile_exp cv_t cv_env (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_flatLang_Bool (cv.Num 3) (cv.Num 1))
                      (cv_source_to_flat_compile_exp cv_t cv_env (cv_snd (cv_snd (cv_snd cv_v)))))))
            else
              cv.Pair (cv.Num 7)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv_source_to_flat_compile_exp cv_t cv_env (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_source_to_flat_compile_exp cv_t cv_env (cv_snd (cv_snd (cv_snd cv_v))))
                      (cv_flatLang_Bool (cv.Num 3) (cv.Num 0)))))
          else
            let cv0 := cv_source_to_flat_dest_inline cv_env (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v));
            if h : c2b (cv_ispair cv0) then
              if h : c2b (cv_ispair (cv_snd cv0)) then
                cv_source_to_flat_inline_app (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))
                  (cv_source_to_flat_compile_exps cv_t cv_env (cv_snd (cv_snd cv_v)))
              else cv.Num 0
            else
              if h : c2b (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 40)) then
                cv_FOLDR_Let_None_NONE_App_None_S
                  (cv_REVERSE (cv_source_to_flat_compile_exps cv_t cv_env (cv_snd (cv_snd cv_v))))
                  (cv.Pair (cv.Num 6)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 39))
                        (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 0))))
                          (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 0))))
                            (cv.Num 0))))))
              else
                if h : c2b (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 57)) then
                  cv.Pair (cv.Num 8)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Num 0) (cv_source_to_flat_compile_exps cv_t cv_env (cv_snd (cv_snd cv_v))))))
                        (cv.Pair
                          (cv.Pair
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair (cv.Num 0)
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair (cv.Num 0)
                                        (cv.Pair
                                          (cv.Pair (cv.Num 1)
                                            (cv.Pair (cv.Num 0)
                                              (cv.Pair (cv.Num 98)
                                                (cv.Pair (cv.Num 121)
                                                  (cv.Pair (cv.Num 116)
                                                    (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 115) (cv.Num 0))))))))
                                          (cv.Pair
                                            (cv.Pair (cv.Num 1)
                                              (cv.Pair (cv.Num 0)
                                                (cv.Pair (cv.Num 119)
                                                  (cv.Pair (cv.Num 111)
                                                    (cv.Pair (cv.Num 114)
                                                      (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 115) (cv.Num 0))))))))
                                            (cv.Num 0)))))))))
                            (cv.Pair (cv.Num 9)
                              (cv.Pair (cv.Num 3)
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 6)
                                      (cv.Pair (cv.Num 3)
                                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 57))
                                          (cv_MAP_Var_local_None_CONS_implod
                                            (cv.Pair
                                              (cv.Pair (cv.Num 0)
                                                (cv.Pair (cv.Num 98)
                                                  (cv.Pair (cv.Num 121)
                                                    (cv.Pair (cv.Num 116)
                                                      (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 115) (cv.Num 0)))))))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 0)
                                                  (cv.Pair (cv.Num 119)
                                                    (cv.Pair (cv.Num 111)
                                                      (cv.Pair (cv.Num 114)
                                                        (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 115) (cv.Num 0)))))))
                                                (cv.Num 0)))))))
                                    (cv.Pair (cv.Num 9)
                                      (cv.Pair (cv.Num 3)
                                        (cv.Pair
                                          (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 114) (cv.Num 0))))
                                          (cv.Pair
                                            (cv.Pair (cv.Num 6)
                                              (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 3) (cv.Num 0)) (cv.Num 0))))
                                            (cv.Pair (cv.Num 6)
                                              (cv.Pair (cv.Num 3)
                                                (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 0))
                                                  (cv.Pair
                                                    (cv.Pair (cv.Num 4)
                                                      (cv.Pair (cv.Num 3)
                                                        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 114) (cv.Num 0)))))
                                                    (cv.Num 0))))))))))))))
                          (cv.Num 0))))
                else
                  if h : c2b (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 58)) then
                    if h : c2b (cv_ispair (cv_snd (cv_snd cv_v))) then
                      if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) then
                        cv.Pair (cv.Num 6)
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 0))
                              (cv_source_to_flat_compile_exps cv_t cv_env (cv_snd (cv_snd cv_v)))))
                      else
                        let cv1 := cv_source_to_flat_compile_exps cv_t cv_env (cv_snd (cv_snd cv_v));
                        cv_if (cv_ispair cv1) (cv_fst cv1)
                          (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 0))))
                    else
                      cv.Pair (cv.Num 6)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 0))
                            (cv_source_to_flat_compile_exps cv_t cv_env (cv_snd (cv_snd cv_v)))))
                  else
                    cv.Pair (cv.Num 6)
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv_source_to_flat_astOp_to_flatOp (cv_fst (cv_snd cv_v)))
                          (cv_source_to_flat_compile_exps cv_t cv_env (cv_snd (cv_snd cv_v)))))
        else
          if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
            cv.Pair (cv.Num 5)
              (cv.Pair (cv_source_to_flat_join_all_names cv_t)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv_source_to_flat_compile_exp cv_t
                    (cv_if (cv_ispair cv_env)
                      (cv.Pair (cv_fst cv_env)
                        (cv_namespace_nsBind (cv_fst (cv_snd cv_v))
                          (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv_fst (cv_snd cv_v))))
                          (cv_source_to_flat_recordtype.environment.seldef.v (cv.Pair (cv_fst cv_env) (cv_snd cv_env)))))
                      (cv.Num 0))
                    (cv_snd (cv_snd cv_v)))))
          else
            let cv0 := cv_namespace_nsLookup (cv_source_to_flat_recordtype.environment.seldef.v cv_env) (cv_snd cv_v);
            cv_if (cv_ispair cv0)
              (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv0)))
                (cv_source_to_flat_compile_var (cv.Num 3)
                  (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0))))))
                (cv_if (cv_ispair (cv_snd cv0))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                    (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                      (cv_source_to_flat_compile_var (cv.Num 3)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                              (cv.Pair (cv.Num 2)
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                  (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))
                      (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                    (cv_source_to_flat_compile_var (cv.Num 3)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv.Num 0))))))
                  (cv.Num 0)))
              (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 0))))
      else
        if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
            cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 3)
                (cv.Pair
                  (cv_option_OPTION_JOIN
                    (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                      (cv.Pair (cv.Num 1)
                        (cv_source_to_flat_type_group_id_type
                          (cv_namespace_nsLookup (cv_source_to_flat_recordtype.environment.seldef.c cv_env)
                            (cv_snd (cv_fst (cv_snd cv_v))))))
                      (cv.Num 0)))
                  (cv_source_to_flat_compile_exps cv_t cv_env (cv_snd (cv_snd cv_v)))))
          else cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv_snd cv_v))
        else
          if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
            cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv_source_to_flat_compile_exp cv_t cv_env (cv_fst (cv_snd cv_v)))
                  (cv_source_to_flat_compile_pes cv_t cv_env (cv_snd (cv_snd cv_v)))))
          else
            if h : c2b (cv_ispair cv_v) then
              cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv_source_to_flat_compile_exp cv_t cv_env (cv_snd cv_v)))
            else cv.Num 0
  termination_by _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_source_to_flat_compile_exps : cv → cv → cv → cv
  | cv_t, cv_env, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      cv.Pair (cv_source_to_flat_compile_exp cv_t cv_env (cv_fst cv_v))
        (cv_source_to_flat_compile_exps cv_t cv_env (cv_snd cv_v))
    else cv.Num 0
  termination_by _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_source_to_flat_compile_pes : cv → cv → cv → cv
  | cv_t, cv_env, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        let cv0 := cv_ast_pat_bindings (cv_fst (cv_fst cv_v));
        let cv1 := cv_source_to_flat_pat_tups (cv.Num 3) cv0;
        cv.Pair
          (cv.Pair (cv_source_to_flat_compile_pat cv_env (cv_fst (cv_fst cv_v)))
            (cv_source_to_flat_compile_exp cv_t
              (cv_if (cv_ispair cv_env)
                (cv.Pair (cv_fst cv_env)
                  (cv_namespace_nsBindList cv1
                    (cv_source_to_flat_recordtype.environment.seldef.v (cv.Pair (cv_fst cv_env) (cv_snd cv_env)))))
                (cv.Num 0))
              (cv_snd (cv_fst cv_v))))
          (cv_source_to_flat_compile_pes cv_t cv_env (cv_snd cv_v))
      else cv.Num 0
    else cv.Num 0
  termination_by _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_source_to_flat_compile_funs : cv → cv → cv → cv
  | cv_t, cv_env, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        if h : c2b (cv_ispair (cv_snd (cv_fst cv_v))) then
          cv.Pair
            (cv.Pair (cv_fst (cv_fst cv_v))
              (cv.Pair (cv_fst (cv_snd (cv_fst cv_v)))
                (cv_source_to_flat_compile_exp (cv.Pair (cv_fst (cv_fst cv_v)) cv_t)
                  (cv_if (cv_ispair cv_env)
                    (cv.Pair (cv_fst cv_env)
                      (cv_namespace_nsBind (cv_fst (cv_snd (cv_fst cv_v)))
                        (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv_fst (cv_snd (cv_fst cv_v)))))
                        (cv_source_to_flat_recordtype.environment.seldef.v (cv.Pair (cv_fst cv_env) (cv_snd cv_env)))))
                    (cv.Num 0))
                  (cv_snd (cv_snd (cv_fst cv_v))))))
            (cv_source_to_flat_compile_funs cv_t cv_env (cv_snd cv_v))
        else cv.Num 0
      else cv.Num 0
    else cv.Num 0
  termination_by _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: (∀cv_v cv_t0 cv_next cv_n cv_envs cv_env.
     cv_compile_dec_alt cv_t0 cv_n cv_next cv_env cv_envs cv_v =
     cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                (let
                   cv0 = cv_source_to_flat_open_compile_env (cv_snd (cv_snd cv_v)) cv_env
                 in
                   cv_if (cv_ispair cv0)
                     (cv$Pair cv_n (cv$Pair cv_next (cv$Pair (cv_snd cv0) (cv$Pair cv_envs (cv$Num 0)))))
                     (cv$Pair cv_n
                        (cv$Pair cv_next (cv$Pair (cv_source_to_flat_empty_env (cv$Num 0)) (cv$Pair cv_envs (cv$Num 0))))))
                (cv$Pair (cv_add cv_n (cv$Num 1))
                   (cv$Pair
                      (cv_if (cv_ispair cv_next)
                         (cv$Pair
                            (cv_add
                               (cv_source_to_flat_recordtype.next_indices.seldef.vidx
                                  (cv$Pair (cv_fst cv_next)
                                     (cv$Pair (cv_fst (cv_snd cv_next)) (cv_snd (cv_snd cv_next))))) (cv$Num 1))
                            (cv$Pair (cv_fst (cv_snd cv_next)) (cv_snd (cv_snd cv_next)))) (cv$Num 0))
                      (cv$Pair
                         (cv$Pair (cv_namespace_nsEmpty (cv$Num 0))
                            (cv_namespace_nsBind (cv_snd cv_v)
                               (cv$Pair (cv$Num 0)
                                  (cv$Pair (cv$Num 3)
                                     (cv$Pair (cv_source_to_flat_recordtype.next_indices.seldef.vidx cv_next) (cv$Num 0))))
                               (cv_namespace_nsEmpty (cv$Num 0))))
                         (cv$Pair
                            (cv_if (cv_ispair cv_envs)
                               (cv$Pair
                                  (cv_add
                                     (cv_source_to_flat_recordtype.environment_generation_store.seldef.next
                                        (cv$Pair (cv_fst cv_envs)
                                           (cv$Pair (cv_fst (cv_snd cv_envs)) (cv_snd (cv_snd cv_envs))))) (cv$Num 1))
                                  (cv$Pair (cv_fst (cv_snd cv_envs))
                                     (cv_insert
                                        (cv_source_to_flat_recordtype.environment_generation_store.seldef.next
                                           (cv$Pair (cv_fst cv_envs)
                                              (cv$Pair (cv_fst (cv_snd cv_envs)) (cv_snd (cv_snd cv_envs))))) cv_env
                                        (cv_source_to_flat_recordtype.environment_generation_store.seldef.envs
                                           (cv$Pair (cv_fst cv_envs)
                                              (cv$Pair (cv_fst (cv_snd cv_envs)) (cv_snd (cv_snd cv_envs))))))))
                               (cv$Num 0))
                            (cv$Pair
                               (cv$Pair (cv$Num 6)
                                  (cv$Pair (cv$Num 3)
                                     (cv$Pair
                                        (cv$Pair (cv$Num 2)
                                           (cv_source_to_flat_recordtype.next_indices.seldef.vidx cv_next))
                                        (cv$Pair
                                           (cv_source_to_flat_env_id_tuple
                                              (cv_source_to_flat_recordtype.environment_generation_store.seldef.generation
                                                 cv_envs)
                                              (cv_source_to_flat_recordtype.environment_generation_store.seldef.next
                                                 cv_envs)) (cv$Num 0))))) (cv$Num 0)))))))
             (let
                cv0 = cv_compile_decs_alt cv_t0 cv_n cv_next cv_env cv_envs (cv_fst (cv_snd cv_v))
              in
                cv_if (cv_ispair cv0)
                  (cv_if (cv_ispair (cv_snd cv0))
                     (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0))))
                           (let
                              cv1 =
                                cv_compile_decs_alt cv_t0 (cv_fst cv0) (cv_fst (cv_snd cv0))
                                  (cv_source_to_flat_extend_env (cv_fst (cv_snd (cv_snd cv0))) cv_env)
                                  (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv_snd (cv_snd cv_v))
                            in
                              cv_if (cv_ispair cv1)
                                (cv_if (cv_ispair (cv_snd cv1))
                                   (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
                                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv1))))
                                         (cv$Pair (cv_fst cv1)
                                            (cv$Pair (cv_fst (cv_snd cv1))
                                               (cv$Pair (cv_fst (cv_snd (cv_snd cv1)))
                                                  (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv1))))
                                                     (cv_APPEND (cv_snd (cv_snd (cv_snd (cv_snd cv0))))
                                                        (cv_snd (cv_snd (cv_snd (cv_snd cv1))))))))) (cv$Num 0))
                                      (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
             (let
                cv0 =
                  cv_compile_decs_alt (cv$Pair (cv_fst (cv_snd cv_v)) cv_t0) cv_n cv_next cv_env cv_envs
                    (cv_snd (cv_snd cv_v))
              in
                cv_if (cv_ispair cv0)
                  (cv_if (cv_ispair (cv_snd cv0))
                     (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0))))
                           (cv$Pair (cv_fst cv0)
                              (cv$Pair (cv_fst (cv_snd cv0))
                                 (cv$Pair
                                    (cv_source_to_flat_lift_env (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv0))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                  (cv$Num 0))
             (cv$Pair cv_n
                (cv$Pair
                   (cv_if (cv_ispair cv_next)
                      (cv$Pair (cv_fst cv_next)
                         (cv$Pair (cv_fst (cv_snd cv_next))
                            (cv_add
                               (cv_source_to_flat_recordtype.next_indices.seldef.eidx
                                  (cv$Pair (cv_fst cv_next)
                                     (cv$Pair (cv_fst (cv_snd cv_next)) (cv_snd (cv_snd cv_next))))) (cv$Num 1))))
                      (cv$Num 0))
                   (cv$Pair
                      (cv$Pair
                         (cv_namespace_nsSing (cv_fst (cv_snd (cv_snd cv_v)))
                            (cv$Pair (cv_source_to_flat_recordtype.next_indices.seldef.eidx cv_next) (cv$Num 0)))
                         (cv_namespace_nsEmpty (cv$Num 0))) (cv$Pair cv_envs (cv$Num 0)))))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv$Pair cv_n
                (cv$Pair cv_next (cv$Pair (cv_source_to_flat_empty_env (cv$Num 0)) (cv$Pair cv_envs (cv$Num 0)))))
             (let
                cv0 = cv_list_mapi_0_lam_lam_pair_CASE_ (cv_snd (cv_snd cv_v)) cv_next (cv$Num 0)
              in
                cv$Pair cv_n
                  (cv$Pair
                     (cv_if (cv_ispair cv_next)
                        (cv$Pair (cv_fst cv_next)
                           (cv$Pair
                              (cv_add
                                 (cv_source_to_flat_recordtype.next_indices.seldef.tidx
                                    (cv$Pair (cv_fst cv_next)
                                       (cv$Pair (cv_fst (cv_snd cv_next)) (cv_snd (cv_snd cv_next)))))
                                 (cv_LENGTH (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd cv_next)))) (cv$Num 0))
                     (cv$Pair
                        (cv$Pair (cv_FOLDL_lam_lam_pair_CASE_lam_la' cv0 (cv_namespace_nsEmpty (cv$Num 0)))
                           (cv_namespace_nsEmpty (cv$Num 0))) (cv$Pair cv_envs (cv$Num 0))))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (let
                cv0 = cv_map_fst (cv_snd (cv_snd cv_v));
                cv1 =
                  cv_namespace_nsBindList (cv_MAP_lam___Local_None cv0)
                    (cv_source_to_flat_recordtype.environment.seldef.v cv_env);
                cv2 =
                  cv_source_to_flat_compile_funs cv_t0
                    (cv_if (cv_ispair cv_env) (cv$Pair (cv_fst cv_env) cv1) (cv$Num 0)) (cv_snd (cv_snd cv_v));
                cv3 = cv_add cv_n (cv$Num 1);
                cv4 =
                  cv$Pair (cv_namespace_nsEmpty (cv$Num 0))
                    (cv_namespace_alist_to_ns
                       (cv_source_to_flat_alloc_defs cv3 (cv_source_to_flat_recordtype.next_indices.seldef.vidx cv_next)
                          (cv_REVERSE cv0)))
              in
                cv$Pair (cv_add cv3 (cv_LENGTH (cv_snd (cv_snd cv_v))))
                  (cv$Pair
                     (cv_if (cv_ispair cv_next)
                        (cv$Pair
                           (cv_add
                              (cv_source_to_flat_recordtype.next_indices.seldef.vidx
                                 (cv$Pair (cv_fst cv_next) (cv$Pair (cv_fst (cv_snd cv_next)) (cv_snd (cv_snd cv_next)))))
                              (cv_LENGTH (cv_snd (cv_snd cv_v))))
                           (cv$Pair (cv_fst (cv_snd cv_next)) (cv_snd (cv_snd cv_next)))) (cv$Num 0))
                     (cv$Pair cv4
                        (cv$Pair cv_envs
                           (cv$Pair
                              (cv$Pair (cv$Num 10)
                                 (cv$Pair (cv_source_to_flat_join_all_names cv_t0)
                                    (cv$Pair cv2
                                       (cv_source_to_flat_make_varls (cv$Num 0) (cv$Num 3)
                                          (cv_source_to_flat_recordtype.next_indices.seldef.vidx cv_next)
                                          (cv_REVERSE cv0))))) (cv$Num 0))))))
             (cv_if (cv_ispair cv_v)
                (let
                   cv0 = cv_source_to_flat_simple_dlet (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (let
                           cv1 =
                             cv_namespace_nsLookup (cv_source_to_flat_recordtype.environment.seldef.v cv_env)
                               (cv_snd (cv_snd cv0))
                         in
                           cv_if (cv_ispair cv1)
                             (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv1)))
                                (cv$Pair cv_n
                                   (cv$Pair cv_next
                                      (cv$Pair
                                         (cv$Pair (cv_namespace_nsEmpty (cv$Num 0)) (cv_namespace_nsEmpty (cv$Num 0)))
                                         (cv$Pair cv_envs (cv$Num 0)))))
                                (cv_if (cv_ispair (cv_snd cv1))
                                   (cv$Pair cv_n
                                      (cv$Pair cv_next
                                         (cv$Pair
                                            (cv$Pair (cv_namespace_nsEmpty (cv$Num 0))
                                               (cv_namespace_alist_to_ns
                                                  (cv$Pair
                                                     (cv$Pair (cv_fst (cv_snd cv0))
                                                        (cv$Pair (cv$Num 0)
                                                           (cv$Pair (cv_fst (cv_snd (cv_snd cv1)))
                                                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv1))))
                                                                 (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))) (cv$Num 0))))
                                            (cv$Pair cv_envs (cv$Num 0))))) (cv$Num 0)))
                             (cv$Pair cv_n
                                (cv$Pair cv_next
                                   (cv$Pair
                                      (cv$Pair (cv_namespace_nsEmpty (cv$Num 0)) (cv_namespace_nsEmpty (cv$Num 0)))
                                      (cv$Pair cv_envs (cv$Num 0)))))) (cv$Num 0))
                     (let
                        cv1 = cv_add cv_n (cv$Num 4);
                        cv2 = cv_REVERSE (cv_ast_pat_bindings (cv_fst (cv_snd (cv_snd cv_v))));
                        cv3 = cv_source_to_flat_compile_exp (cv_APPEND cv2 cv_t0) cv_env (cv_snd (cv_snd (cv_snd cv_v)));
                        cv4 = cv_LENGTH cv2;
                        cv5 = cv_add cv1 cv4
                      in
                        cv$Pair cv5
                          (cv$Pair
                             (cv_if (cv_ispair cv_next)
                                (cv$Pair
                                   (cv_add
                                      (cv_source_to_flat_recordtype.next_indices.seldef.vidx
                                         (cv$Pair (cv_fst cv_next)
                                            (cv$Pair (cv_fst (cv_snd cv_next)) (cv_snd (cv_snd cv_next))))) cv4)
                                   (cv$Pair (cv_fst (cv_snd cv_next)) (cv_snd (cv_snd cv_next)))) (cv$Num 0))
                             (cv$Pair
                                (cv$Pair (cv_namespace_nsEmpty (cv$Num 0))
                                   (cv_namespace_alist_to_ns
                                      (let
                                         cv6 =
                                           cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                             (cv_source_to_flat_alloc_defs cv1
                                                (cv_source_to_flat_recordtype.next_indices.seldef.vidx cv_next) cv2)
                                       in
                                         cv_if (cv_ispair cv6)
                                           (cv_if (cv_ispair (cv_fst cv6))
                                              (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst cv6))) (cv_snd cv6)
                                                 (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst cv6))) (cv_snd cv6)
                                                    (cv_if (cv_ispair (cv_snd cv6))
                                                       (cv_if (cv_ispair (cv_fst (cv_snd cv6)))
                                                          (cv_if
                                                             (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_fst (cv_snd cv6)))))
                                                             (cv$Pair
                                                                (cv$Pair (cv_fst (cv_fst (cv_snd cv6)))
                                                                   (cv$Pair (cv$Num 1)
                                                                      (cv$Pair
                                                                         (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv6)))))
                                                                         (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv6))))))))
                                                                (cv_snd (cv_snd cv6)))
                                                             (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv6))))
                                                                (cv_if (cv_ispair (cv_snd (cv_snd cv6)))
                                                                   (cv$Pair
                                                                      (cv$Pair (cv_fst (cv_fst (cv_snd cv6)))
                                                                         (cv$Pair (cv$Num 0)
                                                                            (cv$Pair
                                                                               (cv_fst
                                                                                  (cv_snd (cv_snd (cv_fst (cv_snd cv6)))))
                                                                               (cv$Pair
                                                                                  (cv_fst
                                                                                     (cv_snd
                                                                                        (cv_snd
                                                                                           (cv_snd (cv_fst (cv_snd cv6))))))
                                                                                  (cv_snd
                                                                                     (cv_snd
                                                                                        (cv_snd
                                                                                           (cv_snd (cv_fst (cv_snd cv6))))))))))
                                                                      (cv$Pair (cv_fst (cv_snd (cv_snd cv6)))
                                                                         (cv_snd (cv_snd (cv_snd cv6)))))
                                                                   (cv$Pair
                                                                      (cv$Pair (cv_fst (cv_fst (cv_snd cv6)))
                                                                         (cv$Pair (cv$Num 0)
                                                                            (cv$Pair
                                                                               (cv_fst
                                                                                  (cv_snd (cv_snd (cv_fst (cv_snd cv6)))))
                                                                               (cv$Pair
                                                                                  (cv_fst
                                                                                     (cv_snd
                                                                                        (cv_snd
                                                                                           (cv_snd (cv_fst (cv_snd cv6))))))
                                                                                  (cv_source_to_flat_exp_info
                                                                                     (cv_snd (cv_snd (cv_snd cv_v))))))))
                                                                      (cv$Num 0))) (cv$Num 0))) (cv$Num 0)) (cv$Num 0))))
                                              (cv_snd cv6)) (cv$Num 0))))
                                (cv$Pair cv_envs
                                   (cv$Pair
                                      (cv$Pair (cv$Num 8)
                                         (cv$Pair (cv$Num 3)
                                            (cv$Pair cv3
                                               (cv$Pair
                                                  (cv$Pair
                                                     (cv_source_to_flat_compile_pat cv_env
                                                        (cv_fst (cv_snd (cv_snd cv_v))))
                                                     (cv_source_to_flat_make_varls (cv$Num 0) (cv$Num 3)
                                                        (cv_source_to_flat_recordtype.next_indices.seldef.vidx cv_next)
                                                        cv2)) (cv$Num 0))))) (cv$Num 0))))))) (cv$Num 0))))) ∧
  ∀cv_v cv_t cv_next cv_n cv_envs cv_env.
    cv_compile_decs_alt cv_t cv_n cv_next cv_env cv_envs cv_v =
    cv_if (cv_ispair cv_v)
      (let
         cv0 = cv_compile_dec_alt cv_t cv_n cv_next cv_env cv_envs (cv_fst cv_v)
       in
         cv_if (cv_ispair cv0)
           (cv_if (cv_ispair (cv_snd cv0))
              (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                 (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0))))
                    (let
                       cv1 =
                         cv_compile_decs_alt cv_t (cv_fst cv0) (cv_fst (cv_snd cv0))
                           (cv_source_to_flat_extend_env (cv_fst (cv_snd (cv_snd cv0))) cv_env)
                           (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv_snd cv_v)
                     in
                       cv_if (cv_ispair cv1)
                         (cv_if (cv_ispair (cv_snd cv1))
                            (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv1))))
                                  (cv$Pair (cv_fst cv1)
                                     (cv$Pair (cv_fst (cv_snd cv1))
                                        (cv$Pair
                                           (cv_source_to_flat_extend_env (cv_fst (cv_snd (cv_snd cv1)))
                                              (cv_fst (cv_snd (cv_snd cv0))))
                                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv1))))
                                              (cv_APPEND (cv_snd (cv_snd (cv_snd (cv_snd cv0))))
                                                 (cv_snd (cv_snd (cv_snd (cv_snd cv1))))))))) (cv$Num 0)) (cv$Num 0))
                            (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
      (cv$Pair cv_n (cv$Pair cv_next (cv$Pair (cv_source_to_flat_empty_env (cv$Num 0)) (cv$Pair cv_envs (cv$Num 0))))) -/
mutual
def cv_compile_dec_alt : cv → cv → cv → cv → cv → cv → cv
  | cv_t0, cv_n, cv_next, cv_env, cv_envs, cv_v =>
    if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
          cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
            (let cv0 := cv_source_to_flat_open_compile_env (cv_snd (cv_snd cv_v)) cv_env;
            cv_if (cv_ispair cv0) (cv.Pair cv_n (cv.Pair cv_next (cv.Pair (cv_snd cv0) (cv.Pair cv_envs (cv.Num 0)))))
              (cv.Pair cv_n
                (cv.Pair cv_next (cv.Pair (cv_source_to_flat_empty_env (cv.Num 0)) (cv.Pair cv_envs (cv.Num 0))))))
            (cv.Pair (cv_add cv_n (cv.Num 1))
              (cv.Pair
                (cv_if (cv_ispair cv_next)
                  (cv.Pair
                    (cv_add
                      (cv_source_to_flat_recordtype.next_indices.seldef.vidx
                        (cv.Pair (cv_fst cv_next) (cv.Pair (cv_fst (cv_snd cv_next)) (cv_snd (cv_snd cv_next)))))
                      (cv.Num 1))
                    (cv.Pair (cv_fst (cv_snd cv_next)) (cv_snd (cv_snd cv_next))))
                  (cv.Num 0))
                (cv.Pair
                  (cv.Pair (cv_namespace_nsEmpty (cv.Num 0))
                    (cv_namespace_nsBind (cv_snd cv_v)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv_source_to_flat_recordtype.next_indices.seldef.vidx cv_next) (cv.Num 0))))
                      (cv_namespace_nsEmpty (cv.Num 0))))
                  (cv.Pair
                    (cv_if (cv_ispair cv_envs)
                      (cv.Pair
                        (cv_add
                          (cv_source_to_flat_recordtype.environment_generation_store.seldef.next
                            (cv.Pair (cv_fst cv_envs) (cv.Pair (cv_fst (cv_snd cv_envs)) (cv_snd (cv_snd cv_envs)))))
                          (cv.Num 1))
                        (cv.Pair (cv_fst (cv_snd cv_envs))
                          (cv_insert
                            (cv_source_to_flat_recordtype.environment_generation_store.seldef.next
                              (cv.Pair (cv_fst cv_envs) (cv.Pair (cv_fst (cv_snd cv_envs)) (cv_snd (cv_snd cv_envs)))))
                            cv_env
                            (cv_source_to_flat_recordtype.environment_generation_store.seldef.envs
                              (cv.Pair (cv_fst cv_envs) (cv.Pair (cv_fst (cv_snd cv_envs)) (cv_snd (cv_snd cv_envs))))))))
                      (cv.Num 0))
                    (cv.Pair
                      (cv.Pair (cv.Num 6)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Pair (cv.Num 2) (cv_source_to_flat_recordtype.next_indices.seldef.vidx cv_next))
                            (cv.Pair
                              (cv_source_to_flat_env_id_tuple
                                (cv_source_to_flat_recordtype.environment_generation_store.seldef.generation cv_envs)
                                (cv_source_to_flat_recordtype.environment_generation_store.seldef.next cv_envs))
                              (cv.Num 0)))))
                      (cv.Num 0))))))
        else
          let cv0 := cv_compile_decs_alt cv_t0 cv_n cv_next cv_env cv_envs (cv_fst (cv_snd cv_v));
          if h : c2b (cv_ispair cv0) then
            if h : c2b (cv_ispair (cv_snd cv0)) then
              if h : c2b (cv_ispair (cv_snd (cv_snd cv0))) then
                if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd cv0)))) then
                  let cv1 :=
                    cv_compile_decs_alt cv_t0 (cv_fst cv0) (cv_fst (cv_snd cv0))
                      (cv_source_to_flat_extend_env (cv_fst (cv_snd (cv_snd cv0))) cv_env)
                      (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv_snd (cv_snd cv_v));
                  cv_if (cv_ispair cv1)
                    (cv_if (cv_ispair (cv_snd cv1))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv1))))
                          (cv.Pair (cv_fst cv1)
                            (cv.Pair (cv_fst (cv_snd cv1))
                              (cv.Pair (cv_fst (cv_snd (cv_snd cv1)))
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv1))))
                                  (cv_APPEND (cv_snd (cv_snd (cv_snd (cv_snd cv0))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))))
                          (cv.Num 0))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv.Num 0)
                else cv.Num 0
              else cv.Num 0
            else cv.Num 0
          else cv.Num 0
      else
        if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
          let cv0 :=
            cv_compile_decs_alt (cv.Pair (cv_fst (cv_snd cv_v)) cv_t0) cv_n cv_next cv_env cv_envs (cv_snd (cv_snd cv_v));
          cv_if (cv_ispair cv0)
            (cv_if (cv_ispair (cv_snd cv0))
              (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0))))
                  (cv.Pair (cv_fst cv0)
                    (cv.Pair (cv_fst (cv_snd cv0))
                      (cv.Pair (cv_source_to_flat_lift_env (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv0))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0)
        else
          cv.Pair cv_n
            (cv.Pair
              (cv_if (cv_ispair cv_next)
                (cv.Pair (cv_fst cv_next)
                  (cv.Pair (cv_fst (cv_snd cv_next))
                    (cv_add
                      (cv_source_to_flat_recordtype.next_indices.seldef.eidx
                        (cv.Pair (cv_fst cv_next) (cv.Pair (cv_fst (cv_snd cv_next)) (cv_snd (cv_snd cv_next)))))
                      (cv.Num 1))))
                (cv.Num 0))
              (cv.Pair
                (cv.Pair
                  (cv_namespace_nsSing (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_source_to_flat_recordtype.next_indices.seldef.eidx cv_next) (cv.Num 0)))
                  (cv_namespace_nsEmpty (cv.Num 0)))
                (cv.Pair cv_envs (cv.Num 0))))
    else
      cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
          (cv.Pair cv_n (cv.Pair cv_next (cv.Pair (cv_source_to_flat_empty_env (cv.Num 0)) (cv.Pair cv_envs (cv.Num 0)))))
          (let cv0 := cv_list_mapi_0_lam_lam_pair_CASE_ (cv_snd (cv_snd cv_v)) cv_next (cv.Num 0);
          cv.Pair cv_n
            (cv.Pair
              (cv_if (cv_ispair cv_next)
                (cv.Pair (cv_fst cv_next)
                  (cv.Pair
                    (cv_add
                      (cv_source_to_flat_recordtype.next_indices.seldef.tidx
                        (cv.Pair (cv_fst cv_next) (cv.Pair (cv_fst (cv_snd cv_next)) (cv_snd (cv_snd cv_next)))))
                      (cv_LENGTH (cv_snd (cv_snd cv_v))))
                    (cv_snd (cv_snd cv_next))))
                (cv.Num 0))
              (cv.Pair
                (cv.Pair (cv_FOLDL_lam_lam_pair_CASE_lam_la' cv0 (cv_namespace_nsEmpty (cv.Num 0)))
                  (cv_namespace_nsEmpty (cv.Num 0)))
                (cv.Pair cv_envs (cv.Num 0))))))
        (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
          (let cv0 := cv_map_fst (cv_snd (cv_snd cv_v));
          let cv1 :=
            cv_namespace_nsBindList (cv_MAP_lam___Local_None cv0)
              (cv_source_to_flat_recordtype.environment.seldef.v cv_env);
          let cv2 :=
            cv_source_to_flat_compile_funs cv_t0 (cv_if (cv_ispair cv_env) (cv.Pair (cv_fst cv_env) cv1) (cv.Num 0))
              (cv_snd (cv_snd cv_v));
          let cv3 := cv_add cv_n (cv.Num 1);
          let cv4 :=
            cv.Pair (cv_namespace_nsEmpty (cv.Num 0))
              (cv_namespace_alist_to_ns
                (cv_source_to_flat_alloc_defs cv3 (cv_source_to_flat_recordtype.next_indices.seldef.vidx cv_next)
                  (cv_REVERSE cv0)));
          cv.Pair (cv_add cv3 (cv_LENGTH (cv_snd (cv_snd cv_v))))
            (cv.Pair
              (cv_if (cv_ispair cv_next)
                (cv.Pair
                  (cv_add
                    (cv_source_to_flat_recordtype.next_indices.seldef.vidx
                      (cv.Pair (cv_fst cv_next) (cv.Pair (cv_fst (cv_snd cv_next)) (cv_snd (cv_snd cv_next)))))
                    (cv_LENGTH (cv_snd (cv_snd cv_v))))
                  (cv.Pair (cv_fst (cv_snd cv_next)) (cv_snd (cv_snd cv_next))))
                (cv.Num 0))
              (cv.Pair cv4
                (cv.Pair cv_envs
                  (cv.Pair
                    (cv.Pair (cv.Num 10)
                      (cv.Pair (cv_source_to_flat_join_all_names cv_t0)
                        (cv.Pair cv2
                          (cv_source_to_flat_make_varls (cv.Num 0) (cv.Num 3)
                            (cv_source_to_flat_recordtype.next_indices.seldef.vidx cv_next) (cv_REVERSE cv0)))))
                    (cv.Num 0))))))
          (cv_if (cv_ispair cv_v)
            (let cv0 := cv_source_to_flat_simple_dlet (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)));
            cv_if (cv_ispair cv0)
              (cv_if (cv_ispair (cv_snd cv0))
                (let cv1 :=
                  cv_namespace_nsLookup (cv_source_to_flat_recordtype.environment.seldef.v cv_env) (cv_snd (cv_snd cv0));
                cv_if (cv_ispair cv1)
                  (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv1)))
                    (cv.Pair cv_n
                      (cv.Pair cv_next
                        (cv.Pair (cv.Pair (cv_namespace_nsEmpty (cv.Num 0)) (cv_namespace_nsEmpty (cv.Num 0)))
                          (cv.Pair cv_envs (cv.Num 0)))))
                    (cv_if (cv_ispair (cv_snd cv1))
                      (cv.Pair cv_n
                        (cv.Pair cv_next
                          (cv.Pair
                            (cv.Pair (cv_namespace_nsEmpty (cv.Num 0))
                              (cv_namespace_alist_to_ns
                                (cv.Pair
                                  (cv.Pair (cv_fst (cv_snd cv0))
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair (cv_fst (cv_snd (cv_snd cv1)))
                                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv1))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd cv1))))))))
                                  (cv.Num 0))))
                            (cv.Pair cv_envs (cv.Num 0)))))
                      (cv.Num 0)))
                  (cv.Pair cv_n
                    (cv.Pair cv_next
                      (cv.Pair (cv.Pair (cv_namespace_nsEmpty (cv.Num 0)) (cv_namespace_nsEmpty (cv.Num 0)))
                        (cv.Pair cv_envs (cv.Num 0))))))
                (cv.Num 0))
              (let cv1 := cv_add cv_n (cv.Num 4);
              let cv2 := cv_REVERSE (cv_ast_pat_bindings (cv_fst (cv_snd (cv_snd cv_v))));
              let cv3 := cv_source_to_flat_compile_exp (cv_APPEND cv2 cv_t0) cv_env (cv_snd (cv_snd (cv_snd cv_v)));
              let cv4 := cv_LENGTH cv2;
              let cv5 := cv_add cv1 cv4;
              cv.Pair cv5
                (cv.Pair
                  (cv_if (cv_ispair cv_next)
                    (cv.Pair
                      (cv_add
                        (cv_source_to_flat_recordtype.next_indices.seldef.vidx
                          (cv.Pair (cv_fst cv_next) (cv.Pair (cv_fst (cv_snd cv_next)) (cv_snd (cv_snd cv_next)))))
                        cv4)
                      (cv.Pair (cv_fst (cv_snd cv_next)) (cv_snd (cv_snd cv_next))))
                    (cv.Num 0))
                  (cv.Pair
                    (cv.Pair (cv_namespace_nsEmpty (cv.Num 0))
                      (cv_namespace_alist_to_ns
                        (let cv6 :=
                          cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                            (cv_source_to_flat_alloc_defs cv1
                              (cv_source_to_flat_recordtype.next_indices.seldef.vidx cv_next) cv2);
                        cv_if (cv_ispair cv6)
                          (cv_if (cv_ispair (cv_fst cv6))
                            (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst cv6))) (cv_snd cv6)
                              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst cv6))) (cv_snd cv6)
                                (cv_if (cv_ispair (cv_snd cv6))
                                  (cv_if (cv_ispair (cv_fst (cv_snd cv6)))
                                    (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_fst (cv_snd cv6)))))
                                      (cv.Pair
                                        (cv.Pair (cv_fst (cv_fst (cv_snd cv6)))
                                          (cv.Pair (cv.Num 1)
                                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv6)))))
                                              (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv6))))))))
                                        (cv_snd (cv_snd cv6)))
                                      (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv6))))
                                        (cv_if (cv_ispair (cv_snd (cv_snd cv6)))
                                          (cv.Pair
                                            (cv.Pair (cv_fst (cv_fst (cv_snd cv6)))
                                              (cv.Pair (cv.Num 0)
                                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv6)))))
                                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv6))))))
                                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv6))))))))))
                                            (cv.Pair (cv_fst (cv_snd (cv_snd cv6))) (cv_snd (cv_snd (cv_snd cv6)))))
                                          (cv.Pair
                                            (cv.Pair (cv_fst (cv_fst (cv_snd cv6)))
                                              (cv.Pair (cv.Num 0)
                                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv6)))))
                                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv6))))))
                                                    (cv_source_to_flat_exp_info (cv_snd (cv_snd (cv_snd cv_v))))))))
                                            (cv.Num 0)))
                                        (cv.Num 0)))
                                    (cv.Num 0))
                                  (cv.Num 0))))
                            (cv_snd cv6))
                          (cv.Num 0))))
                    (cv.Pair cv_envs
                      (cv.Pair
                        (cv.Pair (cv.Num 8)
                          (cv.Pair (cv.Num 3)
                            (cv.Pair cv3
                              (cv.Pair
                                (cv.Pair (cv_source_to_flat_compile_pat cv_env (cv_fst (cv_snd (cv_snd cv_v))))
                                  (cv_source_to_flat_make_varls (cv.Num 0) (cv.Num 3)
                                    (cv_source_to_flat_recordtype.next_indices.seldef.vidx cv_next) cv2))
                                (cv.Num 0)))))
                        (cv.Num 0)))))))
            (cv.Num 0)))
  termination_by _ _ _ _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_compile_decs_alt : cv → cv → cv → cv → cv → cv → cv
  | cv_t, cv_n, cv_next, cv_env, cv_envs, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      let cv0 := cv_compile_dec_alt cv_t cv_n cv_next cv_env cv_envs (cv_fst cv_v);
      if h : c2b (cv_ispair cv0) then
        if h : c2b (cv_ispair (cv_snd cv0)) then
          if h : c2b (cv_ispair (cv_snd (cv_snd cv0))) then
            if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd cv0)))) then
              let cv1 :=
                cv_compile_decs_alt cv_t (cv_fst cv0) (cv_fst (cv_snd cv0))
                  (cv_source_to_flat_extend_env (cv_fst (cv_snd (cv_snd cv0))) cv_env)
                  (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv_snd cv_v);
              cv_if (cv_ispair cv1)
                (cv_if (cv_ispair (cv_snd cv1))
                  (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv1))))
                      (cv.Pair (cv_fst cv1)
                        (cv.Pair (cv_fst (cv_snd cv1))
                          (cv.Pair
                            (cv_source_to_flat_extend_env (cv_fst (cv_snd (cv_snd cv1))) (cv_fst (cv_snd (cv_snd cv0))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv1))))
                              (cv_APPEND (cv_snd (cv_snd (cv_snd (cv_snd cv0))))
                                (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0)
            else cv.Num 0
          else cv.Num 0
        else cv.Num 0
      else cv.Num 0
    else cv.Pair cv_n (cv.Pair cv_next (cv.Pair (cv_source_to_flat_empty_env (cv.Num 0)) (cv.Pair cv_envs (cv.Num 0))))
  termination_by _ _ _ _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_t cv_n cv_next cv_env cv_envs cv_xs.
    cv_source_to_flat_compile_decs cv_t cv_n cv_next cv_env cv_envs cv_xs =
    cv_compile_decs_alt cv_t cv_n cv_next cv_env cv_envs cv_xs -/
def cv_source_to_flat_compile_decs (cv_t : cv) (cv_n : cv) (cv_next : cv) (cv_env : cv) (cv_envs : cv) (cv_xs : cv) : cv :=
  cv_compile_decs_alt cv_t cv_n cv_next cv_env cv_envs cv_xs

/- HOL4: ∀cv_c cv_p.
    cv_source_to_flat_compile_prog cv_c cv_p =
    (let
       cv0 =
         (let
            cv0 = cv_source_to_flat_recordtype.config.seldef.next cv_c
          in
            cv_if (cv_ispair cv0)
              (cv$Pair
                 (cv_add
                    (cv_source_to_flat_recordtype.next_indices.seldef.vidx
                       (cv$Pair (cv_fst cv0) (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))) (cv$Num 1))
                 (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))) (cv$Num 0));
       cv1 =
         cv$Pair (cv$Num 0)
           (cv$Pair
              (cv_source_to_flat_recordtype.environment_store.seldef.next
                 (cv_source_to_flat_recordtype.config.seldef.envs cv_c)) (cv$Num 0));
       cv2 =
         cv_source_to_flat_compile_decs (cv$Num 0) (cv$Num 1) cv0
           (cv_source_to_flat_recordtype.config.seldef.mod_env cv_c) cv1 cv_p
     in
       cv_if (cv_ispair cv2)
         (cv_if (cv_ispair (cv_snd cv2))
            (cv_if (cv_ispair (cv_snd (cv_snd cv2)))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv2))))
                  (let
                     cv3 =
                       cv$Pair
                         (cv_add
                            (cv_source_to_flat_recordtype.environment_store.seldef.next
                               (cv_source_to_flat_recordtype.config.seldef.envs cv_c)) (cv$Num 1))
                         (cv_insert
                            (cv_source_to_flat_recordtype.environment_store.seldef.next
                               (cv_source_to_flat_recordtype.config.seldef.envs cv_c))
                            (cv_source_to_flat_recordtype.environment_generation_store.seldef.envs
                               (cv_fst (cv_snd (cv_snd (cv_snd cv2)))))
                            (cv_source_to_flat_recordtype.environment_store.seldef.env_gens
                               (cv_source_to_flat_recordtype.config.seldef.envs cv_c)))
                   in
                     cv$Pair
                       (cv_if (cv_ispair cv_c)
                          (cv$Pair (cv_fst (cv_snd cv2))
                             (cv$Pair (cv_fst (cv_snd (cv_snd cv2))) (cv$Pair (cv_fst (cv_snd (cv_snd cv_c))) cv3)))
                          (cv$Num 0))
                       (cv$Pair (cv_source_to_flat_glob_alloc (cv_fst (cv_snd cv2)) cv_c)
                          (cv$Pair (cv_source_to_flat_alloc_env_ref (cv$Num 0)) (cv_snd (cv_snd (cv_snd (cv_snd cv2)))))))
                  (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) -/
def cv_source_to_flat_compile_prog (cv_c : cv) (cv_p : cv) : cv :=
  let cv0 :=
    let cv0 := cv_source_to_flat_recordtype.config.seldef.next cv_c;
    cv_if (cv_ispair cv0)
      (cv.Pair
        (cv_add
          (cv_source_to_flat_recordtype.next_indices.seldef.vidx
            (cv.Pair (cv_fst cv0) (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))))
          (cv.Num 1))
        (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
      (cv.Num 0);
  let cv1 :=
    cv.Pair (cv.Num 0)
      (cv.Pair
        (cv_source_to_flat_recordtype.environment_store.seldef.next
          (cv_source_to_flat_recordtype.config.seldef.envs cv_c))
        (cv.Num 0));
  let cv2 :=
    cv_source_to_flat_compile_decs (cv.Num 0) (cv.Num 1) cv0 (cv_source_to_flat_recordtype.config.seldef.mod_env cv_c)
      cv1 cv_p;
  cv_if (cv_ispair cv2)
    (cv_if (cv_ispair (cv_snd cv2))
      (cv_if (cv_ispair (cv_snd (cv_snd cv2)))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv2))))
          (let cv3 :=
            cv.Pair
              (cv_add
                (cv_source_to_flat_recordtype.environment_store.seldef.next
                  (cv_source_to_flat_recordtype.config.seldef.envs cv_c))
                (cv.Num 1))
              (cv_insert
                (cv_source_to_flat_recordtype.environment_store.seldef.next
                  (cv_source_to_flat_recordtype.config.seldef.envs cv_c))
                (cv_source_to_flat_recordtype.environment_generation_store.seldef.envs
                  (cv_fst (cv_snd (cv_snd (cv_snd cv2)))))
                (cv_source_to_flat_recordtype.environment_store.seldef.env_gens
                  (cv_source_to_flat_recordtype.config.seldef.envs cv_c)));
          cv.Pair
            (cv_if (cv_ispair cv_c)
              (cv.Pair (cv_fst (cv_snd cv2))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv2))) (cv.Pair (cv_fst (cv_snd (cv_snd cv_c))) cv3)))
              (cv.Num 0))
            (cv.Pair (cv_source_to_flat_glob_alloc (cv_fst (cv_snd cv2)) cv_c)
              (cv.Pair (cv_source_to_flat_alloc_env_ref (cv.Num 0)) (cv_snd (cv_snd (cv_snd (cv_snd cv2)))))))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_c cv_p.
    cv_source_to_flat_compile cv_c cv_p =
    (let
       cv0 = cv_source_to_flat_compile_prog cv_c cv_p
     in
       cv_if (cv_ispair cv0)
         (let
            cv1 =
              cv_source_to_flat_compile_flat (cv_source_to_flat_recordtype.config.seldef.pattern_cfg (cv_fst cv0))
                (cv_snd cv0)
          in
            cv$Pair (cv_fst cv0) cv1) (cv$Num 0)) -/
def cv_source_to_flat_compile (cv_c : cv) (cv_p : cv) : cv :=
  let cv0 := cv_source_to_flat_compile_prog cv_c cv_p;
  cv_if (cv_ispair cv0)
    (let cv1 :=
      cv_source_to_flat_compile_flat (cv_source_to_flat_recordtype.config.seldef.pattern_cfg (cv_fst cv0)) (cv_snd cv0);
    cv.Pair (cv_fst cv0) cv1)
    (cv.Num 0)

/- HOL4: from_source_lift_consts_source_lift_consts_lift_tree (Lift v0 v1 v2 v3) =
  cv$Pair (from_ast_ast_exp v0)
    (cv$Pair (from_mlstring_fmap from_unit v1)
       (cv$Pair (b2c v2) (from_list from_source_lift_consts_source_lift_consts_lift_tree v3))) -/
def from_source_lift_consts_source_lift_consts_lift_tree : lift_tree → cv
  | Lift v0 v1 v2 v3 =>
    cv.Pair (from_ast_ast_exp v0)
      (cv.Pair (from_mlstring_fmap from_unit v1)
        (cv.Pair (b2c v2) (from_list from_source_lift_consts_source_lift_consts_lift_tree v3)))

/- HOL4: ∀cv_n.
    cv_source_eval_init_rename cv_n =
    cv_if (let cv0 = cv_mlstring_explode cv_n in cv_if (cv_ispair cv0) (cv_eq (cv_fst cv0) (cv$Num 36)) (cv$Num 0))
      (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 36) (cv_mlstring_explode cv_n))) cv_n -/
def cv_source_eval_init_rename (cv_n : cv) : cv :=
  cv_if
    (let cv0 := cv_mlstring_explode cv_n;
    cv_if (cv_ispair cv0) (cv_eq (cv_fst cv0) (cv.Num 36)) (cv.Num 0))
    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 36) (cv_mlstring_explode cv_n))) cv_n

/- HOL4: ∀cv_v.
    cv_source_eval_init_rename_id cv_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
      (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_source_eval_init_rename_id (cv_snd (cv_snd cv_v)))))
      (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv_source_eval_init_rename (cv_snd cv_v))) (cv$Num 0)) -/
def cv_source_eval_init_rename_id (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
    (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_source_eval_init_rename_id (cv_snd (cv_snd cv_v)))))
    (cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 0) (cv_source_eval_init_rename (cv_snd cv_v))) (cv.Num 0))

/- HOL4: ∀cv.
    cv_source_eval_init_eval_fail cv =
    cv$Pair (cv$Num 3)
      (cv$Pair (cv$Num 0)
         (cv$Pair
            (cv$Pair (cv$Num 4)
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 118) (cv$Num 0)))))))
            (cv$Pair
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv$Num 2)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 67)
                           (cv$Pair (cv$Num 111)
                              (cv$Pair (cv$Num 109)
                                 (cv$Pair (cv$Num 112)
                                    (cv$Pair (cv$Num 105)
                                       (cv$Pair (cv$Num 108)
                                          (cv$Pair (cv$Num 101)
                                             (cv$Pair (cv$Num 114)
                                                (cv$Pair (cv$Num 32)
                                                   (cv$Pair (cv$Num 101)
                                                      (cv$Pair (cv$Num 114)
                                                         (cv$Pair (cv$Num 114)
                                                            (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 114) (cv$Num 0))))))))))))))))))
               (cv$Num 0)))) -/
def cv_source_eval_init_eval_fail (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 3)
    (HOL.cv.Pair (HOL.cv.Num 0)
      (HOL.cv.Pair
        (HOL.cv.Pair (HOL.cv.Num 4)
          (HOL.cv.Pair (HOL.cv.Num 0)
            (HOL.cv.Pair (HOL.cv.Num 0)
              (HOL.cv.Pair (HOL.cv.Num 101)
                (HOL.cv.Pair (HOL.cv.Num 110) (HOL.cv.Pair (HOL.cv.Num 118) (HOL.cv.Num 0)))))))
        (HOL.cv.Pair
          (HOL.cv.Pair (HOL.cv.Num 2)
            (HOL.cv.Pair (HOL.cv.Num 2)
              (HOL.cv.Pair (HOL.cv.Num 0)
                (HOL.cv.Pair (HOL.cv.Num 67)
                  (HOL.cv.Pair (HOL.cv.Num 111)
                    (HOL.cv.Pair (HOL.cv.Num 109)
                      (HOL.cv.Pair (HOL.cv.Num 112)
                        (HOL.cv.Pair (HOL.cv.Num 105)
                          (HOL.cv.Pair (HOL.cv.Num 108)
                            (HOL.cv.Pair (HOL.cv.Num 101)
                              (HOL.cv.Pair (HOL.cv.Num 114)
                                (HOL.cv.Pair (HOL.cv.Num 32)
                                  (HOL.cv.Pair (HOL.cv.Num 101)
                                    (HOL.cv.Pair (HOL.cv.Num 114)
                                      (HOL.cv.Pair (HOL.cv.Num 114)
                                        (HOL.cv.Pair (HOL.cv.Num 111)
                                          (HOL.cv.Pair (HOL.cv.Num 114) (HOL.cv.Num 0))))))))))))))))))
          (HOL.cv.Num 0))))

/- HOL4: ∀cv.
    cv_source_eval_init_eval_body cv =
    cv$Pair (cv$Num 9)
      (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 120) (cv$Num 0)))))
         (cv$Pair
            (cv$Pair
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv$Num 0)
                     (cv$Pair
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 118) (cv$Num 0))))))
                        (cv$Pair
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 100)
                                    (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 99) (cv$Pair (cv$Num 115) (cv$Num 0)))))))
                           (cv$Num 0)))))
               (cv$Pair (cv$Num 9)
                  (cv$Pair
                     (cv$Pair (cv$Num 6)
                        (cv$Pair (cv$Num 11)
                           (cv$Pair
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 112)
                                          (cv$Pair (cv$Num 101)
                                             (cv$Pair (cv$Num 110)
                                                (cv$Pair (cv$Num 100)
                                                   (cv$Pair (cv$Num 105)
                                                      (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 103) (cv$Num 0)))))))))))
                              (cv$Num 0))))
                     (cv$Pair
                        (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0)))
                           (cv$Pair (cv$Num 10)
                              (cv$Pair
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 116) (cv$Num 0)))))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 6)
                                       (cv$Pair (cv$Num 11)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Num 115)
                                                         (cv$Pair (cv$Num 116)
                                                            (cv$Pair (cv$Num 97)
                                                               (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 101) (cv$Num 0)))))))))
                                             (cv$Num 0))))
                                    (cv$Pair (cv$Num 9)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 6)
                                                               (cv$Pair (cv$Num 8)
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 6)
                                                                        (cv$Pair (cv$Num 11)
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 4)
                                                                                 (cv$Pair (cv$Num 0)
                                                                                    (cv$Pair (cv$Num 0)
                                                                                       (cv$Pair (cv$Num 99)
                                                                                          (cv$Pair (cv$Num 111)
                                                                                             (cv$Pair (cv$Num 109)
                                                                                                (cv$Pair (cv$Num 112)
                                                                                                   (cv$Pair (cv$Num 105)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 108)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 101)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  114)
                                                                                                               (cv$Num 0))))))))))))
                                                                              (cv$Num 0))))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 3)
                                                                           (cv$Pair (cv$Num 0)
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 6)
                                                                                    (cv$Pair (cv$Num 58)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 4)
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv$Pair (cv$Num 101)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 110)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 118)
                                                                                                            (cv$Num 0)))))))
                                                                                          (cv$Num 0))))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 4)
                                                                                       (cv$Pair (cv$Num 0)
                                                                                          (cv$Pair (cv$Num 0)
                                                                                             (cv$Pair (cv$Num 115)
                                                                                                (cv$Pair (cv$Num 116)
                                                                                                   (cv$Num 0))))))
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 4)
                                                                                          (cv$Pair (cv$Num 0)
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Pair (cv$Num 100)
                                                                                                   (cv$Pair (cv$Num 101)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 99)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 115)
                                                                                                            (cv$Num 0))))))))
                                                                                       (cv$Num 0)))))) (cv$Num 0)))))
                                                            (cv$Num 0)))))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 1)))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 3)
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 2)
                                                                              (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 2)
                                                                                 (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 2)
                                                                                    (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                                 (cv$Num 0)))))) (cv$Num 0))))))
                                                   (cv$Num 0))))
                                          (cv$Pair
                                             (cv$Pair
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv$Pair (cv$Num 115)
                                                                              (cv$Pair (cv$Num 116)
                                                                                 (cv$Pair (cv$Num 50) (cv$Num 0))))))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv$Pair (cv$Num 0)
                                                                              (cv$Pair (cv$Num 98)
                                                                                 (cv$Pair (cv$Num 115) (cv$Num 0)))))
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 1)
                                                                              (cv$Pair (cv$Num 0)
                                                                                 (cv$Pair (cv$Num 119)
                                                                                    (cv$Pair (cv$Num 115) (cv$Num 0)))))
                                                                           (cv$Num 0)))))) (cv$Num 0)))))
                                                (cv$Pair (cv$Num 10)
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 6)
                                                            (cv$Pair (cv$Num 9)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 4)
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv$Pair (cv$Num 115)
                                                                              (cv$Pair (cv$Num 116)
                                                                                 (cv$Pair (cv$Num 97)
                                                                                    (cv$Pair (cv$Num 116)
                                                                                       (cv$Pair (cv$Num 101) (cv$Num 0)))))))))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 4)
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv$Pair (cv$Num 0)
                                                                              (cv$Pair (cv$Num 115)
                                                                                 (cv$Pair (cv$Num 116)
                                                                                    (cv$Pair (cv$Num 50) (cv$Num 0)))))))
                                                                     (cv$Num 0)))))
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 6)
                                                                     (cv$Pair (cv$Num 57)
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 4)
                                                                              (cv$Pair (cv$Num 0)
                                                                                 (cv$Pair (cv$Num 0)
                                                                                    (cv$Pair (cv$Num 101)
                                                                                       (cv$Pair (cv$Num 110)
                                                                                          (cv$Pair (cv$Num 118)
                                                                                             (cv$Num 0)))))))
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 4)
                                                                                 (cv$Pair (cv$Num 0)
                                                                                    (cv$Pair (cv$Num 0)
                                                                                       (cv$Pair (cv$Num 115)
                                                                                          (cv$Pair (cv$Num 116)
                                                                                             (cv$Num 0))))))
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 4)
                                                                                    (cv$Pair (cv$Num 0)
                                                                                       (cv$Pair (cv$Num 0)
                                                                                          (cv$Pair (cv$Num 100)
                                                                                             (cv$Pair (cv$Num 101)
                                                                                                (cv$Pair (cv$Num 99)
                                                                                                   (cv$Pair (cv$Num 115)
                                                                                                      (cv$Num 0))))))))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 4)
                                                                                       (cv$Pair (cv$Num 0)
                                                                                          (cv$Pair (cv$Num 0)
                                                                                             (cv$Pair (cv$Num 115)
                                                                                                (cv$Pair (cv$Num 116)
                                                                                                   (cv$Pair (cv$Num 50)
                                                                                                      (cv$Num 0)))))))
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 4)
                                                                                          (cv$Pair (cv$Num 0)
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Pair (cv$Num 98)
                                                                                                   (cv$Pair (cv$Num 115)
                                                                                                      (cv$Num 0))))))
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 4)
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv$Pair (cv$Num 119)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 115)
                                                                                                         (cv$Num 0))))))
                                                                                          (cv$Num 0)))))))))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 2)
                                                                        (cv$Pair (cv$Num 2)
                                                                           (cv$Pair (cv$Num 0) (cv$Num 0)))) (cv$Num 0)))))))))
                                             (cv$Pair (cv$Pair (cv$Num 0) (cv_source_eval_init_eval_fail (cv$Num 0)))
                                                (cv$Num 0)))))))))
                        (cv$Pair (cv$Pair (cv$Num 0) (cv_source_eval_init_eval_fail (cv$Num 0))) (cv$Num 0))))))
            (cv$Num 0))) -/
def cv_source_eval_init_eval_body (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 9)
    (HOL.cv.Pair
      (HOL.cv.Pair (HOL.cv.Num 4)
        (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 120) (HOL.cv.Num 0)))))
      (HOL.cv.Pair
        (HOL.cv.Pair
          (HOL.cv.Pair (HOL.cv.Num 3)
            (HOL.cv.Pair (HOL.cv.Num 0)
              (HOL.cv.Pair
                (HOL.cv.Pair (HOL.cv.Num 1)
                  (HOL.cv.Pair (HOL.cv.Num 0)
                    (HOL.cv.Pair (HOL.cv.Num 101)
                      (HOL.cv.Pair (HOL.cv.Num 110) (HOL.cv.Pair (HOL.cv.Num 118) (HOL.cv.Num 0))))))
                (HOL.cv.Pair
                  (HOL.cv.Pair (HOL.cv.Num 1)
                    (HOL.cv.Pair (HOL.cv.Num 0)
                      (HOL.cv.Pair (HOL.cv.Num 100)
                        (HOL.cv.Pair (HOL.cv.Num 101)
                          (HOL.cv.Pair (HOL.cv.Num 99) (HOL.cv.Pair (HOL.cv.Num 115) (HOL.cv.Num 0)))))))
                  (HOL.cv.Num 0)))))
          (HOL.cv.Pair (HOL.cv.Num 9)
            (HOL.cv.Pair
              (HOL.cv.Pair (HOL.cv.Num 6)
                (HOL.cv.Pair (HOL.cv.Num 11)
                  (HOL.cv.Pair
                    (HOL.cv.Pair (HOL.cv.Num 4)
                      (HOL.cv.Pair (HOL.cv.Num 0)
                        (HOL.cv.Pair (HOL.cv.Num 0)
                          (HOL.cv.Pair (HOL.cv.Num 112)
                            (HOL.cv.Pair (HOL.cv.Num 101)
                              (HOL.cv.Pair (HOL.cv.Num 110)
                                (HOL.cv.Pair (HOL.cv.Num 100)
                                  (HOL.cv.Pair (HOL.cv.Num 105)
                                    (HOL.cv.Pair (HOL.cv.Num 110) (HOL.cv.Pair (HOL.cv.Num 103) (HOL.cv.Num 0)))))))))))
                    (HOL.cv.Num 0))))
              (HOL.cv.Pair
                (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                  (HOL.cv.Pair (HOL.cv.Num 10)
                    (HOL.cv.Pair
                      (HOL.cv.Pair (HOL.cv.Num 1)
                        (HOL.cv.Pair (HOL.cv.Num 0)
                          (HOL.cv.Pair (HOL.cv.Num 115) (HOL.cv.Pair (HOL.cv.Num 116) (HOL.cv.Num 0)))))
                      (HOL.cv.Pair
                        (HOL.cv.Pair (HOL.cv.Num 6)
                          (HOL.cv.Pair (HOL.cv.Num 11)
                            (HOL.cv.Pair
                              (HOL.cv.Pair (HOL.cv.Num 4)
                                (HOL.cv.Pair (HOL.cv.Num 0)
                                  (HOL.cv.Pair (HOL.cv.Num 0)
                                    (HOL.cv.Pair (HOL.cv.Num 115)
                                      (HOL.cv.Pair (HOL.cv.Num 116)
                                        (HOL.cv.Pair (HOL.cv.Num 97)
                                          (HOL.cv.Pair (HOL.cv.Num 116)
                                            (HOL.cv.Pair (HOL.cv.Num 101) (HOL.cv.Num 0)))))))))
                              (HOL.cv.Num 0))))
                        (HOL.cv.Pair (HOL.cv.Num 9)
                          (HOL.cv.Pair
                            (HOL.cv.Pair (HOL.cv.Num 1)
                              (HOL.cv.Pair
                                (HOL.cv.Pair (HOL.cv.Num 3)
                                  (HOL.cv.Pair (HOL.cv.Num 0)
                                    (HOL.cv.Pair
                                      (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                                      (HOL.cv.Pair
                                        (HOL.cv.Pair (HOL.cv.Num 6)
                                          (HOL.cv.Pair (HOL.cv.Num 8)
                                            (HOL.cv.Pair
                                              (HOL.cv.Pair (HOL.cv.Num 6)
                                                (HOL.cv.Pair (HOL.cv.Num 11)
                                                  (HOL.cv.Pair
                                                    (HOL.cv.Pair (HOL.cv.Num 4)
                                                      (HOL.cv.Pair (HOL.cv.Num 0)
                                                        (HOL.cv.Pair (HOL.cv.Num 0)
                                                          (HOL.cv.Pair (HOL.cv.Num 99)
                                                            (HOL.cv.Pair (HOL.cv.Num 111)
                                                              (HOL.cv.Pair (HOL.cv.Num 109)
                                                                (HOL.cv.Pair (HOL.cv.Num 112)
                                                                  (HOL.cv.Pair (HOL.cv.Num 105)
                                                                    (HOL.cv.Pair (HOL.cv.Num 108)
                                                                      (HOL.cv.Pair (HOL.cv.Num 101)
                                                                        (HOL.cv.Pair (HOL.cv.Num 114)
                                                                          (HOL.cv.Num 0))))))))))))
                                                    (HOL.cv.Num 0))))
                                              (HOL.cv.Pair
                                                (HOL.cv.Pair (HOL.cv.Num 3)
                                                  (HOL.cv.Pair (HOL.cv.Num 0)
                                                    (HOL.cv.Pair
                                                      (HOL.cv.Pair (HOL.cv.Num 6)
                                                        (HOL.cv.Pair (HOL.cv.Num 58)
                                                          (HOL.cv.Pair
                                                            (HOL.cv.Pair (HOL.cv.Num 4)
                                                              (HOL.cv.Pair (HOL.cv.Num 0)
                                                                (HOL.cv.Pair (HOL.cv.Num 0)
                                                                  (HOL.cv.Pair (HOL.cv.Num 101)
                                                                    (HOL.cv.Pair (HOL.cv.Num 110)
                                                                      (HOL.cv.Pair (HOL.cv.Num 118) (HOL.cv.Num 0)))))))
                                                            (HOL.cv.Num 0))))
                                                      (HOL.cv.Pair
                                                        (HOL.cv.Pair (HOL.cv.Num 4)
                                                          (HOL.cv.Pair (HOL.cv.Num 0)
                                                            (HOL.cv.Pair (HOL.cv.Num 0)
                                                              (HOL.cv.Pair (HOL.cv.Num 115)
                                                                (HOL.cv.Pair (HOL.cv.Num 116) (HOL.cv.Num 0))))))
                                                        (HOL.cv.Pair
                                                          (HOL.cv.Pair (HOL.cv.Num 4)
                                                            (HOL.cv.Pair (HOL.cv.Num 0)
                                                              (HOL.cv.Pair (HOL.cv.Num 0)
                                                                (HOL.cv.Pair (HOL.cv.Num 100)
                                                                  (HOL.cv.Pair (HOL.cv.Num 101)
                                                                    (HOL.cv.Pair (HOL.cv.Num 99)
                                                                      (HOL.cv.Pair (HOL.cv.Num 115)
                                                                        (HOL.cv.Num 0))))))))
                                                          (HOL.cv.Num 0))))))
                                                (HOL.cv.Num 0)))))
                                        (HOL.cv.Num 0)))))
                                (HOL.cv.Pair
                                  (HOL.cv.Pair (HOL.cv.Num 0)
                                    (HOL.cv.Pair (HOL.cv.Num 3)
                                      (HOL.cv.Pair (HOL.cv.Num 0)
                                        (HOL.cv.Pair
                                          (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1)))
                                          (HOL.cv.Pair
                                            (HOL.cv.Pair (HOL.cv.Num 3)
                                              (HOL.cv.Pair (HOL.cv.Num 0)
                                                (HOL.cv.Pair
                                                  (HOL.cv.Pair (HOL.cv.Num 2)
                                                    (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                                                  (HOL.cv.Pair
                                                    (HOL.cv.Pair (HOL.cv.Num 2)
                                                      (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                                                    (HOL.cv.Pair
                                                      (HOL.cv.Pair (HOL.cv.Num 2)
                                                        (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                                                      (HOL.cv.Num 0))))))
                                            (HOL.cv.Num 0))))))
                                  (HOL.cv.Num 0))))
                            (HOL.cv.Pair
                              (HOL.cv.Pair
                                (HOL.cv.Pair (HOL.cv.Num 3)
                                  (HOL.cv.Pair (HOL.cv.Num 0)
                                    (HOL.cv.Pair
                                      (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                                      (HOL.cv.Pair
                                        (HOL.cv.Pair (HOL.cv.Num 3)
                                          (HOL.cv.Pair (HOL.cv.Num 0)
                                            (HOL.cv.Pair
                                              (HOL.cv.Pair (HOL.cv.Num 1)
                                                (HOL.cv.Pair (HOL.cv.Num 0)
                                                  (HOL.cv.Pair (HOL.cv.Num 115)
                                                    (HOL.cv.Pair (HOL.cv.Num 116)
                                                      (HOL.cv.Pair (HOL.cv.Num 50) (HOL.cv.Num 0))))))
                                              (HOL.cv.Pair
                                                (HOL.cv.Pair (HOL.cv.Num 1)
                                                  (HOL.cv.Pair (HOL.cv.Num 0)
                                                    (HOL.cv.Pair (HOL.cv.Num 98)
                                                      (HOL.cv.Pair (HOL.cv.Num 115) (HOL.cv.Num 0)))))
                                                (HOL.cv.Pair
                                                  (HOL.cv.Pair (HOL.cv.Num 1)
                                                    (HOL.cv.Pair (HOL.cv.Num 0)
                                                      (HOL.cv.Pair (HOL.cv.Num 119)
                                                        (HOL.cv.Pair (HOL.cv.Num 115) (HOL.cv.Num 0)))))
                                                  (HOL.cv.Num 0))))))
                                        (HOL.cv.Num 0)))))
                                (HOL.cv.Pair (HOL.cv.Num 10)
                                  (HOL.cv.Pair (HOL.cv.Num 0)
                                    (HOL.cv.Pair
                                      (HOL.cv.Pair (HOL.cv.Num 6)
                                        (HOL.cv.Pair (HOL.cv.Num 9)
                                          (HOL.cv.Pair
                                            (HOL.cv.Pair (HOL.cv.Num 4)
                                              (HOL.cv.Pair (HOL.cv.Num 0)
                                                (HOL.cv.Pair (HOL.cv.Num 0)
                                                  (HOL.cv.Pair (HOL.cv.Num 115)
                                                    (HOL.cv.Pair (HOL.cv.Num 116)
                                                      (HOL.cv.Pair (HOL.cv.Num 97)
                                                        (HOL.cv.Pair (HOL.cv.Num 116)
                                                          (HOL.cv.Pair (HOL.cv.Num 101) (HOL.cv.Num 0)))))))))
                                            (HOL.cv.Pair
                                              (HOL.cv.Pair (HOL.cv.Num 4)
                                                (HOL.cv.Pair (HOL.cv.Num 0)
                                                  (HOL.cv.Pair (HOL.cv.Num 0)
                                                    (HOL.cv.Pair (HOL.cv.Num 115)
                                                      (HOL.cv.Pair (HOL.cv.Num 116)
                                                        (HOL.cv.Pair (HOL.cv.Num 50) (HOL.cv.Num 0)))))))
                                              (HOL.cv.Num 0)))))
                                      (HOL.cv.Pair (HOL.cv.Num 3)
                                        (HOL.cv.Pair (HOL.cv.Num 0)
                                          (HOL.cv.Pair
                                            (HOL.cv.Pair (HOL.cv.Num 6)
                                              (HOL.cv.Pair (HOL.cv.Num 57)
                                                (HOL.cv.Pair
                                                  (HOL.cv.Pair (HOL.cv.Num 4)
                                                    (HOL.cv.Pair (HOL.cv.Num 0)
                                                      (HOL.cv.Pair (HOL.cv.Num 0)
                                                        (HOL.cv.Pair (HOL.cv.Num 101)
                                                          (HOL.cv.Pair (HOL.cv.Num 110)
                                                            (HOL.cv.Pair (HOL.cv.Num 118) (HOL.cv.Num 0)))))))
                                                  (HOL.cv.Pair
                                                    (HOL.cv.Pair (HOL.cv.Num 4)
                                                      (HOL.cv.Pair (HOL.cv.Num 0)
                                                        (HOL.cv.Pair (HOL.cv.Num 0)
                                                          (HOL.cv.Pair (HOL.cv.Num 115)
                                                            (HOL.cv.Pair (HOL.cv.Num 116) (HOL.cv.Num 0))))))
                                                    (HOL.cv.Pair
                                                      (HOL.cv.Pair (HOL.cv.Num 4)
                                                        (HOL.cv.Pair (HOL.cv.Num 0)
                                                          (HOL.cv.Pair (HOL.cv.Num 0)
                                                            (HOL.cv.Pair (HOL.cv.Num 100)
                                                              (HOL.cv.Pair (HOL.cv.Num 101)
                                                                (HOL.cv.Pair (HOL.cv.Num 99)
                                                                  (HOL.cv.Pair (HOL.cv.Num 115) (HOL.cv.Num 0))))))))
                                                      (HOL.cv.Pair
                                                        (HOL.cv.Pair (HOL.cv.Num 4)
                                                          (HOL.cv.Pair (HOL.cv.Num 0)
                                                            (HOL.cv.Pair (HOL.cv.Num 0)
                                                              (HOL.cv.Pair (HOL.cv.Num 115)
                                                                (HOL.cv.Pair (HOL.cv.Num 116)
                                                                  (HOL.cv.Pair (HOL.cv.Num 50) (HOL.cv.Num 0)))))))
                                                        (HOL.cv.Pair
                                                          (HOL.cv.Pair (HOL.cv.Num 4)
                                                            (HOL.cv.Pair (HOL.cv.Num 0)
                                                              (HOL.cv.Pair (HOL.cv.Num 0)
                                                                (HOL.cv.Pair (HOL.cv.Num 98)
                                                                  (HOL.cv.Pair (HOL.cv.Num 115) (HOL.cv.Num 0))))))
                                                          (HOL.cv.Pair
                                                            (HOL.cv.Pair (HOL.cv.Num 4)
                                                              (HOL.cv.Pair (HOL.cv.Num 0)
                                                                (HOL.cv.Pair (HOL.cv.Num 0)
                                                                  (HOL.cv.Pair (HOL.cv.Num 119)
                                                                    (HOL.cv.Pair (HOL.cv.Num 115) (HOL.cv.Num 0))))))
                                                            (HOL.cv.Num 0)))))))))
                                            (HOL.cv.Pair
                                              (HOL.cv.Pair (HOL.cv.Num 2)
                                                (HOL.cv.Pair (HOL.cv.Num 2)
                                                  (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0))))
                                              (HOL.cv.Num 0)))))))))
                              (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (cv_source_eval_init_eval_fail (HOL.cv.Num 0)))
                                (HOL.cv.Num 0)))))))))
                (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (cv_source_eval_init_eval_fail (HOL.cv.Num 0)))
                  (HOL.cv.Num 0))))))
        (HOL.cv.Num 0)))

/- HOL4: ∀cv.
    cv_source_eval_init_init_body cv =
    cv$Pair (cv$Num 9)
      (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 120) (cv$Num 0)))))
         (cv$Pair
            (cv$Pair
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 115) (cv$Num 0))))
                        (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 99) (cv$Num 0)))) (cv$Num 0)))))
               (cv$Pair (cv$Num 10)
                  (cv$Pair (cv$Num 0)
                     (cv$Pair
                        (cv$Pair (cv$Num 6)
                           (cv$Pair (cv$Num 9)
                              (cv$Pair
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 112)
                                             (cv$Pair (cv$Num 101)
                                                (cv$Pair (cv$Num 110)
                                                   (cv$Pair (cv$Num 100)
                                                      (cv$Pair (cv$Num 105)
                                                         (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 103) (cv$Num 0)))))))))))
                                 (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))))
                        (cv$Pair (cv$Num 10)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair
                                 (cv$Pair (cv$Num 6)
                                    (cv$Pair (cv$Num 9)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 115)
                                                      (cv$Pair (cv$Num 116)
                                                         (cv$Pair (cv$Num 97)
                                                            (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 101) (cv$Num 0)))))))))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 115) (cv$Num 0))))) (cv$Num 0)))))
                                 (cv$Pair (cv$Num 6)
                                    (cv$Pair (cv$Num 9)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 99)
                                                      (cv$Pair (cv$Num 111)
                                                         (cv$Pair (cv$Num 109)
                                                            (cv$Pair (cv$Num 112)
                                                               (cv$Pair (cv$Num 105)
                                                                  (cv$Pair (cv$Num 108)
                                                                     (cv$Pair (cv$Num 101)
                                                                        (cv$Pair (cv$Num 114) (cv$Num 0))))))))))))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 99) (cv$Num 0))))) (cv$Num 0))))))))))))
            (cv$Num 0))) -/
def cv_source_eval_init_init_body (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 9)
    (HOL.cv.Pair
      (HOL.cv.Pair (HOL.cv.Num 4)
        (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 120) (HOL.cv.Num 0)))))
      (HOL.cv.Pair
        (HOL.cv.Pair
          (HOL.cv.Pair (HOL.cv.Num 3)
            (HOL.cv.Pair (HOL.cv.Num 0)
              (HOL.cv.Pair
                (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 115) (HOL.cv.Num 0))))
                (HOL.cv.Pair
                  (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 99) (HOL.cv.Num 0))))
                  (HOL.cv.Num 0)))))
          (HOL.cv.Pair (HOL.cv.Num 10)
            (HOL.cv.Pair (HOL.cv.Num 0)
              (HOL.cv.Pair
                (HOL.cv.Pair (HOL.cv.Num 6)
                  (HOL.cv.Pair (HOL.cv.Num 9)
                    (HOL.cv.Pair
                      (HOL.cv.Pair (HOL.cv.Num 4)
                        (HOL.cv.Pair (HOL.cv.Num 0)
                          (HOL.cv.Pair (HOL.cv.Num 0)
                            (HOL.cv.Pair (HOL.cv.Num 112)
                              (HOL.cv.Pair (HOL.cv.Num 101)
                                (HOL.cv.Pair (HOL.cv.Num 110)
                                  (HOL.cv.Pair (HOL.cv.Num 100)
                                    (HOL.cv.Pair (HOL.cv.Num 105)
                                      (HOL.cv.Pair (HOL.cv.Num 110)
                                        (HOL.cv.Pair (HOL.cv.Num 103) (HOL.cv.Num 0)))))))))))
                      (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                        (HOL.cv.Num 0)))))
                (HOL.cv.Pair (HOL.cv.Num 10)
                  (HOL.cv.Pair (HOL.cv.Num 0)
                    (HOL.cv.Pair
                      (HOL.cv.Pair (HOL.cv.Num 6)
                        (HOL.cv.Pair (HOL.cv.Num 9)
                          (HOL.cv.Pair
                            (HOL.cv.Pair (HOL.cv.Num 4)
                              (HOL.cv.Pair (HOL.cv.Num 0)
                                (HOL.cv.Pair (HOL.cv.Num 0)
                                  (HOL.cv.Pair (HOL.cv.Num 115)
                                    (HOL.cv.Pair (HOL.cv.Num 116)
                                      (HOL.cv.Pair (HOL.cv.Num 97)
                                        (HOL.cv.Pair (HOL.cv.Num 116)
                                          (HOL.cv.Pair (HOL.cv.Num 101) (HOL.cv.Num 0)))))))))
                            (HOL.cv.Pair
                              (HOL.cv.Pair (HOL.cv.Num 4)
                                (HOL.cv.Pair (HOL.cv.Num 0)
                                  (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 115) (HOL.cv.Num 0)))))
                              (HOL.cv.Num 0)))))
                      (HOL.cv.Pair (HOL.cv.Num 6)
                        (HOL.cv.Pair (HOL.cv.Num 9)
                          (HOL.cv.Pair
                            (HOL.cv.Pair (HOL.cv.Num 4)
                              (HOL.cv.Pair (HOL.cv.Num 0)
                                (HOL.cv.Pair (HOL.cv.Num 0)
                                  (HOL.cv.Pair (HOL.cv.Num 99)
                                    (HOL.cv.Pair (HOL.cv.Num 111)
                                      (HOL.cv.Pair (HOL.cv.Num 109)
                                        (HOL.cv.Pair (HOL.cv.Num 112)
                                          (HOL.cv.Pair (HOL.cv.Num 105)
                                            (HOL.cv.Pair (HOL.cv.Num 108)
                                              (HOL.cv.Pair (HOL.cv.Num 101)
                                                (HOL.cv.Pair (HOL.cv.Num 114) (HOL.cv.Num 0))))))))))))
                            (HOL.cv.Pair
                              (HOL.cv.Pair (HOL.cv.Num 4)
                                (HOL.cv.Pair (HOL.cv.Num 0)
                                  (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 99) (HOL.cv.Num 0)))))
                              (HOL.cv.Num 0))))))))))))
        (HOL.cv.Num 0)))

/- HOL4: ∀cv.
    cv_source_eval_init_prelude cv =
    cv$Pair (cv$Num 6)
      (cv$Pair
         (cv$Pair
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 0)
                  (cv$Pair
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 112)
                              (cv$Pair (cv$Num 101)
                                 (cv$Pair (cv$Num 110)
                                    (cv$Pair (cv$Num 100)
                                       (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 103) (cv$Num 0))))))))))
                     (cv$Pair (cv$Num 6)
                        (cv$Pair (cv$Num 10) (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 1))) (cv$Num 0)))))))
            (cv$Pair
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 0)
                     (cv$Pair
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 115)
                                 (cv$Pair (cv$Num 116)
                                    (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 101) (cv$Num 0))))))))
                        (cv$Pair (cv$Num 6)
                           (cv$Pair (cv$Num 10)
                              (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))))))
               (cv$Pair
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 99)
                                    (cv$Pair (cv$Num 111)
                                       (cv$Pair (cv$Num 109)
                                          (cv$Pair (cv$Num 112)
                                             (cv$Pair (cv$Num 105)
                                                (cv$Pair (cv$Num 108)
                                                   (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 114) (cv$Num 0)))))))))))
                           (cv$Pair (cv$Num 6)
                              (cv$Pair (cv$Num 10)
                                 (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))))))
                  (cv$Num 0))))
         (cv$Pair
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 0)
                  (cv$Pair
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 36)
                                       (cv$Pair (cv$Num 105)
                                          (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 116) (cv$Num 0))))))))
                              (cv$Pair
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 36)
                                          (cv$Pair (cv$Num 101)
                                             (cv$Pair (cv$Num 118)
                                                (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Num 0)))))))) (cv$Num 0)))))
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 120) (cv$Num 0)))
                                    (cv_source_eval_init_init_body (cv$Num 0))))
                              (cv$Pair
                                 (cv$Pair (cv$Num 5)
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 120) (cv$Num 0)))
                                       (cv_source_eval_init_eval_body (cv$Num 0)))) (cv$Num 0)))))))) (cv$Num 0))) -/
def cv_source_eval_init_prelude (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 6)
    (HOL.cv.Pair
      (HOL.cv.Pair
        (HOL.cv.Pair (HOL.cv.Num 0)
          (HOL.cv.Pair (HOL.cv.Num 0)
            (HOL.cv.Pair
              (HOL.cv.Pair (HOL.cv.Num 1)
                (HOL.cv.Pair (HOL.cv.Num 0)
                  (HOL.cv.Pair (HOL.cv.Num 112)
                    (HOL.cv.Pair (HOL.cv.Num 101)
                      (HOL.cv.Pair (HOL.cv.Num 110)
                        (HOL.cv.Pair (HOL.cv.Num 100)
                          (HOL.cv.Pair (HOL.cv.Num 105)
                            (HOL.cv.Pair (HOL.cv.Num 110) (HOL.cv.Pair (HOL.cv.Num 103) (HOL.cv.Num 0))))))))))
              (HOL.cv.Pair (HOL.cv.Num 6)
                (HOL.cv.Pair (HOL.cv.Num 10)
                  (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1)))
                    (HOL.cv.Num 0)))))))
        (HOL.cv.Pair
          (HOL.cv.Pair (HOL.cv.Num 0)
            (HOL.cv.Pair (HOL.cv.Num 0)
              (HOL.cv.Pair
                (HOL.cv.Pair (HOL.cv.Num 1)
                  (HOL.cv.Pair (HOL.cv.Num 0)
                    (HOL.cv.Pair (HOL.cv.Num 115)
                      (HOL.cv.Pair (HOL.cv.Num 116)
                        (HOL.cv.Pair (HOL.cv.Num 97)
                          (HOL.cv.Pair (HOL.cv.Num 116) (HOL.cv.Pair (HOL.cv.Num 101) (HOL.cv.Num 0))))))))
                (HOL.cv.Pair (HOL.cv.Num 6)
                  (HOL.cv.Pair (HOL.cv.Num 10)
                    (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                      (HOL.cv.Num 0)))))))
          (HOL.cv.Pair
            (HOL.cv.Pair (HOL.cv.Num 0)
              (HOL.cv.Pair (HOL.cv.Num 0)
                (HOL.cv.Pair
                  (HOL.cv.Pair (HOL.cv.Num 1)
                    (HOL.cv.Pair (HOL.cv.Num 0)
                      (HOL.cv.Pair (HOL.cv.Num 99)
                        (HOL.cv.Pair (HOL.cv.Num 111)
                          (HOL.cv.Pair (HOL.cv.Num 109)
                            (HOL.cv.Pair (HOL.cv.Num 112)
                              (HOL.cv.Pair (HOL.cv.Num 105)
                                (HOL.cv.Pair (HOL.cv.Num 108)
                                  (HOL.cv.Pair (HOL.cv.Num 101) (HOL.cv.Pair (HOL.cv.Num 114) (HOL.cv.Num 0)))))))))))
                  (HOL.cv.Pair (HOL.cv.Num 6)
                    (HOL.cv.Pair (HOL.cv.Num 10)
                      (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))
                        (HOL.cv.Num 0)))))))
            (HOL.cv.Num 0))))
      (HOL.cv.Pair
        (HOL.cv.Pair (HOL.cv.Num 0)
          (HOL.cv.Pair (HOL.cv.Num 0)
            (HOL.cv.Pair
              (HOL.cv.Pair (HOL.cv.Num 3)
                (HOL.cv.Pair (HOL.cv.Num 0)
                  (HOL.cv.Pair
                    (HOL.cv.Pair (HOL.cv.Num 1)
                      (HOL.cv.Pair (HOL.cv.Num 0)
                        (HOL.cv.Pair (HOL.cv.Num 36)
                          (HOL.cv.Pair (HOL.cv.Num 105)
                            (HOL.cv.Pair (HOL.cv.Num 110)
                              (HOL.cv.Pair (HOL.cv.Num 105) (HOL.cv.Pair (HOL.cv.Num 116) (HOL.cv.Num 0))))))))
                    (HOL.cv.Pair
                      (HOL.cv.Pair (HOL.cv.Num 1)
                        (HOL.cv.Pair (HOL.cv.Num 0)
                          (HOL.cv.Pair (HOL.cv.Num 36)
                            (HOL.cv.Pair (HOL.cv.Num 101)
                              (HOL.cv.Pair (HOL.cv.Num 118)
                                (HOL.cv.Pair (HOL.cv.Num 97) (HOL.cv.Pair (HOL.cv.Num 108) (HOL.cv.Num 0))))))))
                      (HOL.cv.Num 0)))))
              (HOL.cv.Pair (HOL.cv.Num 3)
                (HOL.cv.Pair (HOL.cv.Num 0)
                  (HOL.cv.Pair
                    (HOL.cv.Pair (HOL.cv.Num 5)
                      (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 120) (HOL.cv.Num 0)))
                        (cv_source_eval_init_init_body (HOL.cv.Num 0))))
                    (HOL.cv.Pair
                      (HOL.cv.Pair (HOL.cv.Num 5)
                        (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 120) (HOL.cv.Num 0)))
                          (cv_source_eval_init_eval_body (HOL.cv.Num 0))))
                      (HOL.cv.Num 0))))))))
        (HOL.cv.Num 0)))

/- HOL4: ∀cv_op.
    cv_sei_is_eval cv_op =
    cv_if (cv_ispair cv_op) (cv$Num 0)
      (cv_if (cv_lt (cv$Num 30) cv_op)
         (cv_if (cv_lt (cv$Num 43) cv_op)
            (cv_if (cv_lt (cv$Num 49) cv_op)
               (cv_if (cv_lt (cv$Num 52) cv_op)
                  (cv_if (cv_lt (cv$Num 55) cv_op) (cv_if (cv_lt (cv$Num 57) cv_op) (cv$Num 0) (cv$Num 1)) (cv$Num 0))
                  (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) -/
def cv_sei_is_eval (cv_op : cv) : cv :=
  cv_if (cv_ispair cv_op) (cv.Num 0)
    (cv_if (cv_lt (cv.Num 30) cv_op)
      (cv_if (cv_lt (cv.Num 43) cv_op)
        (cv_if (cv_lt (cv.Num 49) cv_op)
          (cv_if (cv_lt (cv.Num 52) cv_op)
            (cv_if (cv_lt (cv.Num 55) cv_op) (cv_if (cv_lt (cv.Num 57) cv_op) (cv.Num 0) (cv.Num 1)) (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))

/- HOL4: ∀cv_op cv_ces.
    cv_sei_app cv_op cv_ces =
    cv_if (cv_sei_is_eval cv_op)
      (cv_if (cv_ispair cv_ces)
         (cv_if (cv_ispair (cv_snd cv_ces))
            (cv_if (cv_ispair (cv_snd (cv_snd cv_ces))) (cv$Pair (cv$Num 6) (cv$Pair cv_op cv_ces))
               (cv$Pair (cv$Num 6)
                  (cv$Pair (cv$Num 8)
                     (cv$Pair
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 36)
                                    (cv$Pair (cv$Num 101)
                                       (cv$Pair (cv$Num 118) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Num 0)))))))))
                        (cv$Pair
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv_fst cv_ces) (cv$Pair (cv_fst (cv_snd cv_ces)) (cv$Num 0))))) (cv$Num 0))))))
            (cv$Pair (cv$Num 6)
               (cv$Pair (cv$Num 8)
                  (cv$Pair
                     (cv$Pair (cv$Num 4)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 36)
                                 (cv$Pair (cv$Num 105)
                                    (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 116) (cv$Num 0)))))))))
                     (cv$Pair (cv_fst cv_ces) (cv$Num 0)))))) (cv$Pair (cv$Num 6) (cv$Pair cv_op cv_ces)))
      (cv$Pair (cv$Num 6) (cv$Pair cv_op cv_ces)) -/
def cv_sei_app (cv_op : cv) (cv_ces : cv) : cv :=
  cv_if (cv_sei_is_eval cv_op)
    (cv_if (cv_ispair cv_ces)
      (cv_if (cv_ispair (cv_snd cv_ces))
        (cv_if (cv_ispair (cv_snd (cv_snd cv_ces))) (cv.Pair (cv.Num 6) (cv.Pair cv_op cv_ces))
          (cv.Pair (cv.Num 6)
            (cv.Pair (cv.Num 8)
              (cv.Pair
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 36)
                        (cv.Pair (cv.Num 101)
                          (cv.Pair (cv.Num 118) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Num 0)))))))))
                (cv.Pair
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 0) (cv.Pair (cv_fst cv_ces) (cv.Pair (cv_fst (cv_snd cv_ces)) (cv.Num 0)))))
                  (cv.Num 0))))))
        (cv.Pair (cv.Num 6)
          (cv.Pair (cv.Num 8)
            (cv.Pair
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 36)
                      (cv.Pair (cv.Num 105)
                        (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 116) (cv.Num 0)))))))))
              (cv.Pair (cv_fst cv_ces) (cv.Num 0))))))
      (cv.Pair (cv.Num 6) (cv.Pair cv_op cv_ces)))
    (cv.Pair (cv.Num 6) (cv.Pair cv_op cv_ces))

/- HOL4: (∀cv_v.
     cv_sei_compile_pat_alt cv_v =
     cv_if (cv_ispair cv_v)
       (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
                (cv$Pair (cv$Num 6) (cv$Pair (cv_sei_compile_pat_alt (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v))))
                (cv$Pair (cv$Num 5)
                   (cv$Pair (cv_sei_compile_pat_alt (cv_fst (cv_snd cv_v)))
                      (cv_source_eval_init_rename (cv_snd (cv_snd cv_v))))))
             (cv$Pair (cv$Num 4) (cv_sei_compile_pat_alt (cv_snd cv_v))))
          (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
                (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_sei_compile_pats_alt (cv_snd (cv_snd cv_v)))))
                (cv$Pair (cv$Num 2) (cv_snd cv_v))) (cv$Pair (cv$Num 1) (cv_source_eval_init_rename (cv_snd cv_v)))))
       (cv$Num 0)) ∧
  ∀cv_v.
    cv_sei_compile_pats_alt cv_v =
    cv_if (cv_ispair cv_v) (cv$Pair (cv_sei_compile_pat_alt (cv_fst cv_v)) (cv_sei_compile_pats_alt (cv_snd cv_v)))
      (cv$Num 0) -/
mutual
def cv_sei_compile_pat_alt (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
          (cv.Pair (cv.Num 6) (cv.Pair (cv_sei_compile_pat_alt (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v))))
          (cv.Pair (cv.Num 5)
            (cv.Pair (cv_sei_compile_pat_alt (cv_fst (cv_snd cv_v)))
              (cv_source_eval_init_rename (cv_snd (cv_snd cv_v))))))
        (cv.Pair (cv.Num 4) (cv_sei_compile_pat_alt (cv_snd cv_v))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
          (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_sei_compile_pats_alt (cv_snd (cv_snd cv_v)))))
          (cv.Pair (cv.Num 2) (cv_snd cv_v)))
        (cv.Pair (cv.Num 1) (cv_source_eval_init_rename (cv_snd cv_v)))))
    (cv.Num 0)
def cv_sei_compile_pats_alt (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv.Pair (cv_sei_compile_pat_alt (cv_fst cv_v)) (cv_sei_compile_pats_alt (cv_snd cv_v)))
    (cv.Num 0)
end

/- HOL4: ∀cv_v.
    cv_sei_rename_opt cv_v =
    cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 1) (cv_source_eval_init_rename (cv_snd cv_v))) (cv$Num 0) -/
def cv_sei_rename_opt (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 1) (cv_source_eval_init_rename (cv_snd cv_v))) (cv.Num 0)

/- HOL4: (∀cv_v.
     cv_sei_compile_exp_alt cv_v =
     cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 13) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 14) (cv_fst cv_v))
                (cv$Pair (cv$Num 15) (cv$Pair (cv_sei_compile_exp_alt (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v))))
                (cv$Pair (cv$Num 14) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_sei_compile_exp_alt (cv_snd (cv_snd cv_v))))))
             (cv_sei_compile_exp_alt (cv_fst (cv_snd cv_v))))
          (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
                (cv$Pair (cv$Num 11)
                   (cv$Pair (cv_sei_compile_funs_alt (cv_fst (cv_snd cv_v)))
                      (cv_sei_compile_exp_alt (cv_snd (cv_snd cv_v)))))
                (cv$Pair (cv$Num 10)
                   (cv$Pair (cv_sei_rename_opt (cv_fst (cv_snd cv_v)))
                      (cv$Pair (cv_sei_compile_exp_alt (cv_fst (cv_snd (cv_snd cv_v))))
                         (cv_sei_compile_exp_alt (cv_snd (cv_snd (cv_snd cv_v))))))))
             (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                (cv$Pair (cv$Num 9)
                   (cv$Pair (cv_sei_compile_exp_alt (cv_fst (cv_snd cv_v)))
                      (cv_sei_compile_pes_alt (cv_snd (cv_snd cv_v)))))
                (cv$Pair (cv$Num 8)
                   (cv$Pair (cv_sei_compile_exp_alt (cv_fst (cv_snd cv_v)))
                      (cv$Pair (cv_sei_compile_exp_alt (cv_fst (cv_snd (cv_snd cv_v))))
                         (cv_sei_compile_exp_alt (cv_snd (cv_snd (cv_snd cv_v))))))))))
       (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
                (cv$Pair (cv$Num 7)
                   (cv$Pair (cv_fst (cv_snd cv_v))
                      (cv$Pair (cv_sei_compile_exp_alt (cv_fst (cv_snd (cv_snd cv_v))))
                         (cv_sei_compile_exp_alt (cv_snd (cv_snd (cv_snd cv_v)))))))
                (cv_sei_app (cv_fst (cv_snd cv_v)) (cv_sei_compile_exps_alt (cv_snd (cv_snd cv_v)))))
             (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
                (cv$Pair (cv$Num 5)
                   (cv$Pair (cv_source_eval_init_rename (cv_fst (cv_snd cv_v)))
                      (cv_sei_compile_exp_alt (cv_snd (cv_snd cv_v)))))
                (cv$Pair (cv$Num 4) (cv_source_eval_init_rename_id (cv_snd cv_v)))))
          (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
                (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_sei_compile_exps_alt (cv_snd (cv_snd cv_v)))))
                (cv$Pair (cv$Num 2) (cv_snd cv_v)))
             (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
                (cv$Pair (cv$Num 1)
                   (cv$Pair (cv_sei_compile_exp_alt (cv_fst (cv_snd cv_v)))
                      (cv_sei_compile_pes_alt (cv_snd (cv_snd cv_v)))))
                (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv_sei_compile_exp_alt (cv_snd cv_v))) (cv$Num 0)))))) ∧
  (∀cv_v.
     cv_sei_compile_exps_alt cv_v =
     cv_if (cv_ispair cv_v) (cv$Pair (cv_sei_compile_exp_alt (cv_fst cv_v)) (cv_sei_compile_exps_alt (cv_snd cv_v)))
       (cv$Num 0)) ∧
  (∀cv_v.
     cv_sei_compile_pes_alt cv_v =
     cv_if (cv_ispair cv_v)
       (cv_if (cv_ispair (cv_fst cv_v))
          (cv$Pair
             (cv$Pair (cv_sei_compile_pat_alt (cv_fst (cv_fst cv_v))) (cv_sei_compile_exp_alt (cv_snd (cv_fst cv_v))))
             (cv_sei_compile_pes_alt (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0)) ∧
  ∀cv_v.
    cv_sei_compile_funs_alt cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_ispair (cv_snd (cv_fst cv_v)))
            (cv$Pair
               (cv$Pair (cv_source_eval_init_rename (cv_fst (cv_fst cv_v)))
                  (cv$Pair (cv_source_eval_init_rename (cv_fst (cv_snd (cv_fst cv_v))))
                     (cv_sei_compile_exp_alt (cv_snd (cv_snd (cv_fst cv_v)))))) (cv_sei_compile_funs_alt (cv_snd cv_v)))
            (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
mutual
def cv_sei_compile_exp_alt : cv → cv
  | cv_v =>
    if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 11) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 13) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 14) (cv_fst cv_v)) then
            cv.Pair (cv.Num 15) (cv.Pair (cv_sei_compile_exp_alt (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v)))
          else cv.Pair (cv.Num 14) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_sei_compile_exp_alt (cv_snd (cv_snd cv_v))))
        else cv_sei_compile_exp_alt (cv_fst (cv_snd cv_v))
      else
        if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 10) (cv_fst cv_v)) then
            cv.Pair (cv.Num 11)
              (cv.Pair (cv_sei_compile_funs_alt (cv_fst (cv_snd cv_v))) (cv_sei_compile_exp_alt (cv_snd (cv_snd cv_v))))
          else
            cv.Pair (cv.Num 10)
              (cv.Pair (cv_sei_rename_opt (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv_sei_compile_exp_alt (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv_sei_compile_exp_alt (cv_snd (cv_snd (cv_snd cv_v))))))
        else
          if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
            cv.Pair (cv.Num 9)
              (cv.Pair (cv_sei_compile_exp_alt (cv_fst (cv_snd cv_v))) (cv_sei_compile_pes_alt (cv_snd (cv_snd cv_v))))
          else
            cv.Pair (cv.Num 8)
              (cv.Pair (cv_sei_compile_exp_alt (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv_sei_compile_exp_alt (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv_sei_compile_exp_alt (cv_snd (cv_snd (cv_snd cv_v))))))
    else
      if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
            cv.Pair (cv.Num 7)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_sei_compile_exp_alt (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv_sei_compile_exp_alt (cv_snd (cv_snd (cv_snd cv_v))))))
          else cv_sei_app (cv_fst (cv_snd cv_v)) (cv_sei_compile_exps_alt (cv_snd (cv_snd cv_v)))
        else
          if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
            cv.Pair (cv.Num 5)
              (cv.Pair (cv_source_eval_init_rename (cv_fst (cv_snd cv_v)))
                (cv_sei_compile_exp_alt (cv_snd (cv_snd cv_v))))
          else cv.Pair (cv.Num 4) (cv_source_eval_init_rename_id (cv_snd cv_v))
      else
        if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
            cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_sei_compile_exps_alt (cv_snd (cv_snd cv_v))))
          else cv.Pair (cv.Num 2) (cv_snd cv_v)
        else
          if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
            cv.Pair (cv.Num 1)
              (cv.Pair (cv_sei_compile_exp_alt (cv_fst (cv_snd cv_v))) (cv_sei_compile_pes_alt (cv_snd (cv_snd cv_v))))
          else if h : c2b (cv_ispair cv_v) then cv.Pair (cv.Num 0) (cv_sei_compile_exp_alt (cv_snd cv_v)) else cv.Num 0
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_sei_compile_exps_alt : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      cv.Pair (cv_sei_compile_exp_alt (cv_fst cv_v)) (cv_sei_compile_exps_alt (cv_snd cv_v))
    else cv.Num 0
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_sei_compile_pes_alt : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        cv.Pair (cv.Pair (cv_sei_compile_pat_alt (cv_fst (cv_fst cv_v))) (cv_sei_compile_exp_alt (cv_snd (cv_fst cv_v))))
          (cv_sei_compile_pes_alt (cv_snd cv_v))
      else cv.Num 0
    else cv.Num 0
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_sei_compile_funs_alt : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        if h : c2b (cv_ispair (cv_snd (cv_fst cv_v))) then
          cv.Pair
            (cv.Pair (cv_source_eval_init_rename (cv_fst (cv_fst cv_v)))
              (cv.Pair (cv_source_eval_init_rename (cv_fst (cv_snd (cv_fst cv_v))))
                (cv_sei_compile_exp_alt (cv_snd (cv_snd (cv_fst cv_v))))))
            (cv_sei_compile_funs_alt (cv_snd cv_v))
        else cv.Num 0
      else cv.Num 0
    else cv.Num 0
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: (∀cv_v.
     cv_sei_compile_dec_alt cv_v =
     cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                (cv$Pair (cv$Num 8) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                (cv$Pair (cv$Num 7) (cv_source_eval_init_rename (cv_snd cv_v))))
             (cv$Pair (cv$Num 6)
                (cv$Pair (cv_sei_compile_decs_alt (cv_fst (cv_snd cv_v)))
                   (cv_sei_compile_decs_alt (cv_snd (cv_snd cv_v))))))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
             (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_sei_compile_decs_alt (cv_snd (cv_snd cv_v)))))
             (cv$Pair (cv$Num 4)
                (cv$Pair (cv_fst (cv_snd cv_v))
                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv$Pair (cv$Num 3)
                (cv$Pair (cv_fst (cv_snd cv_v))
                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
             (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_sei_compile_funs_alt (cv_snd (cv_snd cv_v)))))
             (cv_if (cv_ispair cv_v)
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv_fst (cv_snd cv_v))
                      (cv$Pair (cv_sei_compile_pat_alt (cv_fst (cv_snd (cv_snd cv_v))))
                         (cv_sei_compile_exp_alt (cv_snd (cv_snd (cv_snd cv_v))))))) (cv$Num 0))))) ∧
  ∀cv_v.
    cv_sei_compile_decs_alt cv_v =
    cv_if (cv_ispair cv_v) (cv$Pair (cv_sei_compile_dec_alt (cv_fst cv_v)) (cv_sei_compile_decs_alt (cv_snd cv_v)))
      (cv$Num 0) -/
mutual
def cv_sei_compile_dec_alt (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
          (cv.Pair (cv.Num 8) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
          (cv.Pair (cv.Num 7) (cv_source_eval_init_rename (cv_snd cv_v))))
        (cv.Pair (cv.Num 6)
          (cv.Pair (cv_sei_compile_decs_alt (cv_fst (cv_snd cv_v))) (cv_sei_compile_decs_alt (cv_snd (cv_snd cv_v))))))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
        (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_sei_compile_decs_alt (cv_snd (cv_snd cv_v)))))
        (cv.Pair (cv.Num 4)
          (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv.Pair (cv.Num 3)
          (cv.Pair (cv_fst (cv_snd cv_v))
            (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
        (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_sei_compile_funs_alt (cv_snd (cv_snd cv_v)))))
        (cv_if (cv_ispair cv_v)
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_sei_compile_pat_alt (cv_fst (cv_snd (cv_snd cv_v))))
                (cv_sei_compile_exp_alt (cv_snd (cv_snd (cv_snd cv_v)))))))
          (cv.Num 0))))
def cv_sei_compile_decs_alt (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv.Pair (cv_sei_compile_dec_alt (cv_fst cv_v)) (cv_sei_compile_decs_alt (cv_snd cv_v)))
    (cv.Num 0)
end

/- HOL4: ∀cv_p.
    cv_source_eval_init_compile_decs cv_p =
    cv$Pair (cv_source_eval_init_prelude (cv$Num 0)) (cv_sei_compile_decs_alt cv_p) -/
def cv_source_eval_init_compile_decs (cv_p : cv) : cv :=
  cv.Pair (cv_source_eval_init_prelude (cv.Num 0)) (cv_sei_compile_decs_alt cv_p)

/- HOL4: ∀cv_n. cv_rich_list_COUNT_LIST cv_n = cv_genlist_0_I cv_n (cv$Num 0) -/
def cv_rich_list_COUNT_LIST (cv_n : cv) : cv := cv_genlist_0_I cv_n (cv.Num 0)

/- HOL4: ∀cv_b.
    cv_presLang_bool_to_display cv_b =
    cv_presLang_empty_item
      (cv_if cv_b
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 84) (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 101) (cv$Num 0))))))
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 70)
               (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 101) (cv$Num 0)))))))) -/
def cv_presLang_bool_to_display (cv_b : cv) : cv :=
  cv_presLang_empty_item
    (cv_if cv_b
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 84) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 101) (cv.Num 0))))))
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 70)
          (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 101) (cv.Num 0))))))))

/- HOL4: ∀cv_v.
    cv_presLang_ws_to_display cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv$Pair
            (cv$Pair (cv$Num 2)
               (cv$Pair (cv_presLang_bool_to_display (cv_fst (cv_fst cv_v)))
                  (cv$Pair (cv_presLang_int_to_display (cv_snd (cv_fst cv_v))) (cv$Num 0))))
            (cv_presLang_ws_to_display (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0) -/
def cv_presLang_ws_to_display (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv.Pair
        (cv.Pair (cv.Num 2)
          (cv.Pair (cv_presLang_bool_to_display (cv_fst (cv_fst cv_v)))
            (cv.Pair (cv_presLang_int_to_display (cv_snd (cv_fst cv_v))) (cv.Num 0))))
        (cv_presLang_ws_to_display (cv_snd cv_v)))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_presLang_word_size_to_display cv_v =
    cv_if (cv_lt (cv$Num 0) cv_v)
      (cv_presLang_empty_item
         (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 87) (cv$Pair (cv$Num 54) (cv$Pair (cv$Num 52) (cv$Num 0))))))
      (cv_presLang_empty_item (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 87) (cv$Pair (cv$Num 56) (cv$Num 0))))) -/
def cv_presLang_word_size_to_display (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_v)
    (cv_presLang_empty_item
      (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 87) (cv.Pair (cv.Num 54) (cv.Pair (cv.Num 52) (cv.Num 0))))))
    (cv_presLang_empty_item (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 87) (cv.Pair (cv.Num 56) (cv.Num 0)))))

/- HOL4: ∀cv_z.
    cv_presLang_word_seqs cv_z =
    cv_if (cv_ispair cv_z)
      (cv_if (cv_lt (cv$Num 12) (cv_fst cv_z)) (cv$Pair (cv$Num 0) (cv$Pair cv_z (cv$Num 0)))
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_z))
            (cv_if (cv_lt (cv$Num 9) (cv_fst cv_z)) (cv$Pair (cv$Num 0) (cv$Pair cv_z (cv$Num 0)))
               (cv_if (cv_lt (cv$Num 7) (cv_fst cv_z))
                  (cv_if (cv_lt (cv$Num 8) (cv_fst cv_z))
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv_presLang_word_seqs (cv_fst (cv_snd cv_z)))
                           (cv_presLang_word_seqs (cv_snd (cv_snd cv_z)))))
                     (cv$Pair (cv$Num 0) (cv$Pair cv_z (cv$Num 0)))) (cv$Pair (cv$Num 0) (cv$Pair cv_z (cv$Num 0)))))
            (cv$Pair (cv$Num 0) (cv$Pair cv_z (cv$Num 0))))) (cv$Pair (cv$Num 0) (cv$Pair cv_z (cv$Num 0))) -/
def cv_presLang_word_seqs (cv_z : cv) : cv :=
  cv_if (cv_ispair cv_z)
    (cv_if (cv_lt (cv.Num 12) (cv_fst cv_z)) (cv.Pair (cv.Num 0) (cv.Pair cv_z (cv.Num 0)))
      (cv_if (cv_lt (cv.Num 6) (cv_fst cv_z))
        (cv_if (cv_lt (cv.Num 9) (cv_fst cv_z)) (cv.Pair (cv.Num 0) (cv.Pair cv_z (cv.Num 0)))
          (cv_if (cv_lt (cv.Num 7) (cv_fst cv_z))
            (cv_if (cv_lt (cv.Num 8) (cv_fst cv_z))
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv_presLang_word_seqs (cv_fst (cv_snd cv_z))) (cv_presLang_word_seqs (cv_snd (cv_snd cv_z)))))
              (cv.Pair (cv.Num 0) (cv.Pair cv_z (cv.Num 0))))
            (cv.Pair (cv.Num 0) (cv.Pair cv_z (cv.Num 0)))))
        (cv.Pair (cv.Num 0) (cv.Pair cv_z (cv.Num 0)))))
    (cv.Pair (cv.Num 0) (cv.Pair cv_z (cv.Num 0)))

/- HOL4: from_asm_asm_binop Add = cv$Num 0 ∧ from_asm_asm_binop Sub = cv$Num 1 ∧ from_asm_asm_binop And = cv$Num 2 ∧
  from_asm_asm_binop Or = cv$Num 3 ∧ from_asm_asm_binop Xor = cv$Num 4 -/
def from_asm_asm_binop : binop → cv
  | asm.Add => cv.Num 0
  | asm.Sub => cv.Num 1
  | asm.And => cv.Num 2
  | asm.Or => cv.Num 3
  | asm.Xor => cv.Num 4

/- HOL4: from_asm_asm_cmp Equal = cv$Num 0 ∧ from_asm_asm_cmp Lower = cv$Num 1 ∧ from_asm_asm_cmp Less = cv$Num 2 ∧
  from_asm_asm_cmp Test = cv$Num 3 ∧ from_asm_asm_cmp NotEqual = cv$Num 4 ∧ from_asm_asm_cmp NotLower = cv$Num 5 ∧
  from_asm_asm_cmp NotLess = cv$Num 6 ∧ from_asm_asm_cmp NotTest = cv$Num 7 -/
def from_asm_asm_cmp : cmp → cv
  | asm.Equal => cv.Num 0
  | Lower => cv.Num 1
  | asm.Less => cv.Num 2
  | Test => cv.Num 3
  | NotEqual => cv.Num 4
  | NotLower => cv.Num 5
  | NotLess => cv.Num 6
  | NotTest => cv.Num 7

/- HOL4: ∀v0 v1. from_asm_asm_addr (Addr v0 v1) = cv$Pair (cv$Num v0) (from_int v1) -/
def from_asm_asm_addr : addr → cv
  | Addr v0 v1 => cv.Pair (cv.Num v0) (from_int v1)

/- HOL4: (∀v0. from_asm_asm_reg_imm (Reg v0) = cv$Pair (cv$Num 0) (cv$Num v0)) ∧
  ∀v0. from_asm_asm_reg_imm (Imm v0) = cv$Pair (cv$Num 1) (from_int v0) -/
def from_asm_asm_reg_imm : reg_imm → cv
  | Reg v0 => cv.Pair (cv.Num 0) (cv.Num v0)
  | Imm v0 => cv.Pair (cv.Num 1) (from_int v0)

/- HOL4: (∀v0 v1 v2 v3.
     from_asm_asm_arith (Binop v0 v1 v2 v3) =
     cv$Pair (cv$Num 0)
       (cv$Pair (from_asm_asm_binop v0) (cv$Pair (cv$Num v1) (cv$Pair (cv$Num v2) (from_asm_asm_reg_imm v3))))) ∧
  (∀v0 v1 v2 v3.
     from_asm_asm_arith (Shift v0 v1 v2 v3) =
     cv$Pair (cv$Num 1)
       (cv$Pair (from_ast_ast_shift v0) (cv$Pair (cv$Num v1) (cv$Pair (cv$Num v2) (from_asm_asm_reg_imm v3))))) ∧
  (∀v0 v1 v2.
     from_asm_asm_arith (Div v0 v1 v2) = cv$Pair (cv$Num 2) (cv$Pair (cv$Num v0) (cv$Pair (cv$Num v1) (cv$Num v2)))) ∧
  (∀v0 v1 v2 v3.
     from_asm_asm_arith (LongMul v0 v1 v2 v3) =
     cv$Pair (cv$Num 3) (cv$Pair (cv$Num v0) (cv$Pair (cv$Num v1) (cv$Pair (cv$Num v2) (cv$Num v3))))) ∧
  (∀v0 v1 v2 v3 v4.
     from_asm_asm_arith (LongDiv v0 v1 v2 v3 v4) =
     cv$Pair (cv$Num 4)
       (cv$Pair (cv$Num v0) (cv$Pair (cv$Num v1) (cv$Pair (cv$Num v2) (cv$Pair (cv$Num v3) (cv$Num v4)))))) ∧
  (∀v0 v1 v2 v3.
     from_asm_asm_arith (AddCarry v0 v1 v2 v3) =
     cv$Pair (cv$Num 5) (cv$Pair (cv$Num v0) (cv$Pair (cv$Num v1) (cv$Pair (cv$Num v2) (cv$Num v3))))) ∧
  (∀v0 v1 v2 v3.
     from_asm_asm_arith (AddOverflow v0 v1 v2 v3) =
     cv$Pair (cv$Num 6) (cv$Pair (cv$Num v0) (cv$Pair (cv$Num v1) (cv$Pair (cv$Num v2) (cv$Num v3))))) ∧
  (∀v0 v1 v2 v3.
     from_asm_asm_arith (SubOverflow v0 v1 v2 v3) =
     cv$Pair (cv$Num 7) (cv$Pair (cv$Num v0) (cv$Pair (cv$Num v1) (cv$Pair (cv$Num v2) (cv$Num v3))))) ∧
  (∀v0 v1 v2 v3.
     from_asm_asm_arith (IMul v0 v1 v2 v3) =
     cv$Pair (cv$Num 8) (cv$Pair (cv$Num v0) (cv$Pair (cv$Num v1) (cv$Pair (cv$Num v2) (cv$Num v3))))) ∧
  ∀v0 v1 v2 v3.
    from_asm_asm_arith (IDiv v0 v1 v2 v3) =
    cv$Pair (cv$Num 9) (cv$Pair (cv$Num v0) (cv$Pair (cv$Num v1) (cv$Pair (cv$Num v2) (cv$Num v3)))) -/
def from_asm_asm_arith : asm.arith → cv
  | Binop v0 v1 v2 v3 =>
    cv.Pair (cv.Num 0)
      (cv.Pair (from_asm_asm_binop v0) (cv.Pair (cv.Num v1) (cv.Pair (cv.Num v2) (from_asm_asm_reg_imm v3))))
  | asm.Shift v0 v1 v2 v3 =>
    cv.Pair (cv.Num 1)
      (cv.Pair (from_ast_ast_shift v0) (cv.Pair (cv.Num v1) (cv.Pair (cv.Num v2) (from_asm_asm_reg_imm v3))))
  | asm.Div v0 v1 v2 => cv.Pair (cv.Num 2) (cv.Pair (cv.Num v0) (cv.Pair (cv.Num v1) (cv.Num v2)))
  | LongMul v0 v1 v2 v3 =>
    cv.Pair (cv.Num 3) (cv.Pair (cv.Num v0) (cv.Pair (cv.Num v1) (cv.Pair (cv.Num v2) (cv.Num v3))))
  | LongDiv v0 v1 v2 v3 v4 =>
    cv.Pair (cv.Num 4) (cv.Pair (cv.Num v0) (cv.Pair (cv.Num v1) (cv.Pair (cv.Num v2) (cv.Pair (cv.Num v3) (cv.Num v4)))))
  | AddCarry v0 v1 v2 v3 =>
    cv.Pair (cv.Num 5) (cv.Pair (cv.Num v0) (cv.Pair (cv.Num v1) (cv.Pair (cv.Num v2) (cv.Num v3))))
  | AddOverflow v0 v1 v2 v3 =>
    cv.Pair (cv.Num 6) (cv.Pair (cv.Num v0) (cv.Pair (cv.Num v1) (cv.Pair (cv.Num v2) (cv.Num v3))))
  | SubOverflow v0 v1 v2 v3 =>
    cv.Pair (cv.Num 7) (cv.Pair (cv.Num v0) (cv.Pair (cv.Num v1) (cv.Pair (cv.Num v2) (cv.Num v3))))
  | IMul v0 v1 v2 v3 =>
    cv.Pair (cv.Num 8) (cv.Pair (cv.Num v0) (cv.Pair (cv.Num v1) (cv.Pair (cv.Num v2) (cv.Num v3))))
  | IDiv v0 v1 v2 v3 =>
    cv.Pair (cv.Num 9) (cv.Pair (cv.Num v0) (cv.Pair (cv.Num v1) (cv.Pair (cv.Num v2) (cv.Num v3))))

/- HOL4: (∀v0 v1 v2.
     from_asm_asm_fp (FPLess v0 v1 v2) = cv$Pair (cv$Num 0) (cv$Pair (cv$Num v0) (cv$Pair (cv$Num v1) (cv$Num v2)))) ∧
  (∀v0 v1 v2.
     from_asm_asm_fp (FPLessEqual v0 v1 v2) = cv$Pair (cv$Num 1) (cv$Pair (cv$Num v0) (cv$Pair (cv$Num v1) (cv$Num v2)))) ∧
  (∀v0 v1 v2.
     from_asm_asm_fp (FPEqual v0 v1 v2) = cv$Pair (cv$Num 2) (cv$Pair (cv$Num v0) (cv$Pair (cv$Num v1) (cv$Num v2)))) ∧
  (∀v0 v1. from_asm_asm_fp (FPAbs v0 v1) = cv$Pair (cv$Num 3) (cv$Pair (cv$Num v0) (cv$Num v1))) ∧
  (∀v0 v1. from_asm_asm_fp (FPNeg v0 v1) = cv$Pair (cv$Num 4) (cv$Pair (cv$Num v0) (cv$Num v1))) ∧
  (∀v0 v1. from_asm_asm_fp (FPSqrt v0 v1) = cv$Pair (cv$Num 5) (cv$Pair (cv$Num v0) (cv$Num v1))) ∧
  (∀v0 v1 v2.
     from_asm_asm_fp (FPAdd v0 v1 v2) = cv$Pair (cv$Num 6) (cv$Pair (cv$Num v0) (cv$Pair (cv$Num v1) (cv$Num v2)))) ∧
  (∀v0 v1 v2.
     from_asm_asm_fp (FPSub v0 v1 v2) = cv$Pair (cv$Num 7) (cv$Pair (cv$Num v0) (cv$Pair (cv$Num v1) (cv$Num v2)))) ∧
  (∀v0 v1 v2.
     from_asm_asm_fp (FPMul v0 v1 v2) = cv$Pair (cv$Num 8) (cv$Pair (cv$Num v0) (cv$Pair (cv$Num v1) (cv$Num v2)))) ∧
  (∀v0 v1 v2.
     from_asm_asm_fp (FPDiv v0 v1 v2) = cv$Pair (cv$Num 9) (cv$Pair (cv$Num v0) (cv$Pair (cv$Num v1) (cv$Num v2)))) ∧
  (∀v0 v1 v2.
     from_asm_asm_fp (FPFma v0 v1 v2) = cv$Pair (cv$Num 10) (cv$Pair (cv$Num v0) (cv$Pair (cv$Num v1) (cv$Num v2)))) ∧
  (∀v0 v1. from_asm_asm_fp (FPMov v0 v1) = cv$Pair (cv$Num 11) (cv$Pair (cv$Num v0) (cv$Num v1))) ∧
  (∀v0 v1 v2.
     from_asm_asm_fp (FPMovToReg v0 v1 v2) = cv$Pair (cv$Num 12) (cv$Pair (cv$Num v0) (cv$Pair (cv$Num v1) (cv$Num v2)))) ∧
  (∀v0 v1 v2.
     from_asm_asm_fp (FPMovFromReg v0 v1 v2) =
     cv$Pair (cv$Num 13) (cv$Pair (cv$Num v0) (cv$Pair (cv$Num v1) (cv$Num v2)))) ∧
  (∀v0 v1. from_asm_asm_fp (FPToInt v0 v1) = cv$Pair (cv$Num 14) (cv$Pair (cv$Num v0) (cv$Num v1))) ∧
  ∀v0 v1. from_asm_asm_fp (FPFromInt v0 v1) = cv$Pair (cv$Num 15) (cv$Pair (cv$Num v0) (cv$Num v1)) -/
def from_asm_asm_fp : fp → cv
  | FPLess v0 v1 v2 => cv.Pair (cv.Num 0) (cv.Pair (cv.Num v0) (cv.Pair (cv.Num v1) (cv.Num v2)))
  | FPLessEqual v0 v1 v2 => cv.Pair (cv.Num 1) (cv.Pair (cv.Num v0) (cv.Pair (cv.Num v1) (cv.Num v2)))
  | FPEqual v0 v1 v2 => cv.Pair (cv.Num 2) (cv.Pair (cv.Num v0) (cv.Pair (cv.Num v1) (cv.Num v2)))
  | FPAbs v0 v1 => cv.Pair (cv.Num 3) (cv.Pair (cv.Num v0) (cv.Num v1))
  | FPNeg v0 v1 => cv.Pair (cv.Num 4) (cv.Pair (cv.Num v0) (cv.Num v1))
  | FPSqrt v0 v1 => cv.Pair (cv.Num 5) (cv.Pair (cv.Num v0) (cv.Num v1))
  | FPAdd v0 v1 v2 => cv.Pair (cv.Num 6) (cv.Pair (cv.Num v0) (cv.Pair (cv.Num v1) (cv.Num v2)))
  | FPSub v0 v1 v2 => cv.Pair (cv.Num 7) (cv.Pair (cv.Num v0) (cv.Pair (cv.Num v1) (cv.Num v2)))
  | FPMul v0 v1 v2 => cv.Pair (cv.Num 8) (cv.Pair (cv.Num v0) (cv.Pair (cv.Num v1) (cv.Num v2)))
  | FPDiv v0 v1 v2 => cv.Pair (cv.Num 9) (cv.Pair (cv.Num v0) (cv.Pair (cv.Num v1) (cv.Num v2)))
  | FPFma v0 v1 v2 => cv.Pair (cv.Num 10) (cv.Pair (cv.Num v0) (cv.Pair (cv.Num v1) (cv.Num v2)))
  | FPMov v0 v1 => cv.Pair (cv.Num 11) (cv.Pair (cv.Num v0) (cv.Num v1))
  | FPMovToReg v0 v1 v2 => cv.Pair (cv.Num 12) (cv.Pair (cv.Num v0) (cv.Pair (cv.Num v1) (cv.Num v2)))
  | FPMovFromReg v0 v1 v2 => cv.Pair (cv.Num 13) (cv.Pair (cv.Num v0) (cv.Pair (cv.Num v1) (cv.Num v2)))
  | FPToInt v0 v1 => cv.Pair (cv.Num 14) (cv.Pair (cv.Num v0) (cv.Num v1))
  | FPFromInt v0 v1 => cv.Pair (cv.Num 15) (cv.Pair (cv.Num v0) (cv.Num v1))

/- HOL4: from_asm_asm_memop Load = cv$Num 0 ∧ from_asm_asm_memop Load8 = cv$Num 1 ∧ from_asm_asm_memop Load16 = cv$Num 2 ∧
  from_asm_asm_memop Load32 = cv$Num 3 ∧ from_asm_asm_memop Store = cv$Num 4 ∧ from_asm_asm_memop Store8 = cv$Num 5 ∧
  from_asm_asm_memop Store16 = cv$Num 6 ∧ from_asm_asm_memop Store32 = cv$Num 7 -/
def from_asm_asm_memop : memop → cv
  | asm.Load => cv.Num 0
  | Load8 => cv.Num 1
  | Load16 => cv.Num 2
  | Load32 => cv.Num 3
  | asm.Store => cv.Num 4
  | Store8 => cv.Num 5
  | Store16 => cv.Num 6
  | Store32 => cv.Num 7

/- HOL4: from_asm_asm_inst Skip = cv$Num 0 ∧
  (∀v0 v1. from_asm_asm_inst (Const v0 v1) = cv$Pair (cv$Num 1) (cv$Pair (cv$Num v0) (from_int v1))) ∧
  (∀v0. from_asm_asm_inst (Arith v0) = cv$Pair (cv$Num 2) (from_asm_asm_arith v0)) ∧
  (∀v0 v1 v2.
     from_asm_asm_inst (Mem v0 v1 v2) =
     cv$Pair (cv$Num 3) (cv$Pair (from_asm_asm_memop v0) (cv$Pair (cv$Num v1) (from_asm_asm_addr v2)))) ∧
  ∀v0. from_asm_asm_inst (FP v0) = cv$Pair (cv$Num 4) (from_asm_asm_fp v0) -/
def from_asm_asm_inst : inst → cv
  | asm.Skip => cv.Num 0
  | asm.Const v0 v1 => cv.Pair (cv.Num 1) (cv.Pair (cv.Num v0) (from_int v1))
  | Arith v0 => cv.Pair (cv.Num 2) (from_asm_asm_arith v0)
  | Mem v0 v1 v2 =>
    cv.Pair (cv.Num 3) (cv.Pair (from_asm_asm_memop v0) (cv.Pair (cv.Num v1) (from_asm_asm_addr v2)))
  | FP v0 => cv.Pair (cv.Num 4) (from_asm_asm_fp v0)

/- HOL4: from_stackLang_stackLang_store_name NextFree = cv$Num 0 ∧ from_stackLang_stackLang_store_name EndOfHeap = cv$Num 1 ∧
  from_stackLang_stackLang_store_name TriggerGC = cv$Num 2 ∧ from_stackLang_stackLang_store_name HeapLength = cv$Num 3 ∧
  from_stackLang_stackLang_store_name ProgStart = cv$Num 4 ∧ from_stackLang_stackLang_store_name BitmapBase = cv$Num 5 ∧
  from_stackLang_stackLang_store_name CurrHeap = cv$Num 6 ∧ from_stackLang_stackLang_store_name OtherHeap = cv$Num 7 ∧
  from_stackLang_stackLang_store_name AllocSize = cv$Num 8 ∧ from_stackLang_stackLang_store_name Globals = cv$Num 9 ∧
  from_stackLang_stackLang_store_name GlobReal = cv$Num 10 ∧ from_stackLang_stackLang_store_name Handler = cv$Num 11 ∧
  from_stackLang_stackLang_store_name GenStart = cv$Num 12 ∧
  from_stackLang_stackLang_store_name CodeBuffer = cv$Num 13 ∧
  from_stackLang_stackLang_store_name CodeBufferEnd = cv$Num 14 ∧
  from_stackLang_stackLang_store_name BitmapBuffer = cv$Num 15 ∧
  from_stackLang_stackLang_store_name BitmapBufferEnd = cv$Num 16 ∧
  ∀v0. from_stackLang_stackLang_store_name (Temp v0) = cv$Pair (cv$Num 17) (from_word v0) -/
def from_stackLang_stackLang_store_name : store_name → cv
  | NextFree => cv.Num 0
  | EndOfHeap => cv.Num 1
  | TriggerGC => cv.Num 2
  | HeapLength => cv.Num 3
  | ProgStart => cv.Num 4
  | BitmapBase => cv.Num 5
  | CurrHeap => cv.Num 6
  | OtherHeap => cv.Num 7
  | AllocSize => cv.Num 8
  | Globals => cv.Num 9
  | GlobReal => cv.Num 10
  | Handler => cv.Num 11
  | GenStart => cv.Num 12
  | CodeBuffer => cv.Num 13
  | CodeBufferEnd => cv.Num 14
  | BitmapBuffer => cv.Num 15
  | BitmapBufferEnd => cv.Num 16
  | Temp v0 => cv.Pair (cv.Num 17) (from_word v0)

/- HOL4: from_wordLang_wordLang_exp (Const v0) = cv$Pair (cv$Num 0) (from_int v0) ∧
  from_wordLang_wordLang_exp (Var v0) = cv$Pair (cv$Num 1) (cv$Num v0) ∧
  from_wordLang_wordLang_exp (Lookup v0) = cv$Pair (cv$Num 2) (from_stackLang_stackLang_store_name v0) ∧
  from_wordLang_wordLang_exp (Load v0) = cv$Pair (cv$Num 3) (from_wordLang_wordLang_exp v0) ∧
  from_wordLang_wordLang_exp (Op v0 v1) =
  cv$Pair (cv$Num 4) (cv$Pair (from_asm_asm_binop v0) (from_list from_wordLang_wordLang_exp v1)) ∧
  from_wordLang_wordLang_exp (Shift v0 v1 v2) =
  cv$Pair (cv$Num 5)
    (cv$Pair (from_ast_ast_shift v0) (cv$Pair (from_wordLang_wordLang_exp v1) (from_wordLang_wordLang_exp v2))) -/
def from_wordLang_wordLang_exp : wordLang.exp → cv
  | wordLang.Const v0 => cv.Pair (cv.Num 0) (from_int v0)
  | wordLang.Var v0 => cv.Pair (cv.Num 1) (cv.Num v0)
  | Lookup v0 => cv.Pair (cv.Num 2) (from_stackLang_stackLang_store_name v0)
  | wordLang.Load v0 => cv.Pair (cv.Num 3) (from_wordLang_wordLang_exp v0)
  | wordLang.Op v0 v1 =>
    cv.Pair (cv.Num 4) (cv.Pair (from_asm_asm_binop v0) (from_list from_wordLang_wordLang_exp v1))
  | wordLang.Shift v0 v1 v2 =>
    cv.Pair (cv.Num 5)
      (cv.Pair (from_ast_ast_shift v0) (cv.Pair (from_wordLang_wordLang_exp v1) (from_wordLang_wordLang_exp v2)))

/- HOL4: from_wordLang_wordLang_prog Skip = cv$Num 0 ∧
  from_wordLang_wordLang_prog (Move v0 v1) =
  cv$Pair (cv$Num 1) (cv$Pair (cv$Num v0) (from_list (from_pair cv$Num cv$Num) v1)) ∧
  from_wordLang_wordLang_prog (Inst v0) = cv$Pair (cv$Num 2) (from_asm_asm_inst v0) ∧
  from_wordLang_wordLang_prog (Assign v0 v1) = cv$Pair (cv$Num 3) (cv$Pair (cv$Num v0) (from_wordLang_wordLang_exp v1)) ∧
  from_wordLang_wordLang_prog (Get v0 v1) =
  cv$Pair (cv$Num 4) (cv$Pair (cv$Num v0) (from_stackLang_stackLang_store_name v1)) ∧
  from_wordLang_wordLang_prog (Set v0 v1) =
  cv$Pair (cv$Num 5) (cv$Pair (from_stackLang_stackLang_store_name v0) (from_wordLang_wordLang_exp v1)) ∧
  from_wordLang_wordLang_prog (Store v0 v1) = cv$Pair (cv$Num 6) (cv$Pair (from_wordLang_wordLang_exp v0) (cv$Num v1)) ∧
  from_wordLang_wordLang_prog (MustTerminate v0) = cv$Pair (cv$Num 7) (from_wordLang_wordLang_prog v0) ∧
  from_wordLang_wordLang_prog (Call v0 v1 v2 v3) =
  cv$Pair (cv$Num 8)
    (cv$Pair
       (from_option
          (from_pair (from_list cv$Num)
             (from_pair (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit))
                (from_pair from_wordLang_wordLang_prog (from_pair cv$Num cv$Num)))) v0)
       (cv$Pair (from_option cv$Num v1)
          (cv$Pair (from_list cv$Num v2)
             (from_option (from_pair cv$Num (from_pair from_wordLang_wordLang_prog (from_pair cv$Num cv$Num))) v3)))) ∧
  from_wordLang_wordLang_prog (Seq v0 v1) =
  cv$Pair (cv$Num 9) (cv$Pair (from_wordLang_wordLang_prog v0) (from_wordLang_wordLang_prog v1)) ∧
  from_wordLang_wordLang_prog (If v0 v1 v2 v3 v4) =
  cv$Pair (cv$Num 10)
    (cv$Pair (from_asm_asm_cmp v0)
       (cv$Pair (cv$Num v1)
          (cv$Pair (from_asm_asm_reg_imm v2) (cv$Pair (from_wordLang_wordLang_prog v3) (from_wordLang_wordLang_prog v4))))) ∧
  from_wordLang_wordLang_prog (Loop v0 v1 v2) =
  cv$Pair (cv$Num 11)
    (cv$Pair (from_sptree_sptree_spt from_unit v0)
       (cv$Pair (from_wordLang_wordLang_prog v1) (from_sptree_sptree_spt from_unit v2))) ∧
  from_wordLang_wordLang_prog (Alloc v0 v1) =
  cv$Pair (cv$Num 12)
    (cv$Pair (cv$Num v0) (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit) v1)) ∧
  from_wordLang_wordLang_prog (StoreConsts v0 v1 v2 v3 v4) =
  cv$Pair (cv$Num 13)
    (cv$Pair (cv$Num v0)
       (cv$Pair (cv$Num v1) (cv$Pair (cv$Num v2) (cv$Pair (cv$Num v3) (from_list (from_pair b2c from_int) v4))))) ∧
  from_wordLang_wordLang_prog (Raise v0) = cv$Pair (cv$Num 14) (cv$Num v0) ∧
  from_wordLang_wordLang_prog (Return v0 v1) = cv$Pair (cv$Num 15) (cv$Pair (cv$Num v0) (from_list cv$Num v1)) ∧
  from_wordLang_wordLang_prog (Break v0) = cv$Pair (cv$Num 16) (cv$Num v0) ∧
  from_wordLang_wordLang_prog (Continue v0) = cv$Pair (cv$Num 17) (cv$Num v0) ∧
  from_wordLang_wordLang_prog Tick = cv$Num 18 ∧
  from_wordLang_wordLang_prog (OpCurrHeap v0 v1 v2) =
  cv$Pair (cv$Num 19) (cv$Pair (from_asm_asm_binop v0) (cv$Pair (cv$Num v1) (cv$Num v2))) ∧
  from_wordLang_wordLang_prog (LocValue v0 v1) = cv$Pair (cv$Num 20) (cv$Pair (cv$Num v0) (cv$Num v1)) ∧
  from_wordLang_wordLang_prog (Install v0 v1 v2 v3 v4 v5) =
  cv$Pair (cv$Num 21)
    (cv$Pair (cv$Num v0)
       (cv$Pair (cv$Num v1)
          (cv$Pair (cv$Num v2)
             (cv$Pair (cv$Num v3)
                (cv$Pair (cv$Num v4)
                   (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit) v5)))))) ∧
  from_wordLang_wordLang_prog (DataBufferWrite v0 v1) = cv$Pair (cv$Num 22) (cv$Pair (cv$Num v0) (cv$Num v1)) ∧
  from_wordLang_wordLang_prog (FFI v0 v1 v2 v3 v4 v5) =
  cv$Pair (cv$Num 23)
    (cv$Pair (from_mlstring_mlstring_mlstring v0)
       (cv$Pair (cv$Num v1)
          (cv$Pair (cv$Num v2)
             (cv$Pair (cv$Num v3)
                (cv$Pair (cv$Num v4)
                   (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit) v5)))))) ∧
  from_wordLang_wordLang_prog (ShareInst v0 v1 v2) =
  cv$Pair (cv$Num 24) (cv$Pair (from_asm_asm_memop v0) (cv$Pair (cv$Num v1) (from_wordLang_wordLang_exp v2))) ∧
  from_wordLang_wordLang_prog (PtrEq v0 v1 v2 v3 v4) =
  cv$Pair (cv$Num 25)
    (cv$Pair (cv$Num v0) (cv$Pair (cv$Num v1) (cv$Pair (cv$Num v2) (cv$Pair (from_int v3) (from_int v4))))) -/
def from_wordLang_wordLang_prog : wordLang.prog → cv
  | wordLang.Skip => cv.Num 0
  | wordLang.Move v0 v1 =>
    cv.Pair (cv.Num 1) (cv.Pair (cv.Num v0) (from_list (from_pair cv.Num cv.Num) v1))
  | wordLang.Inst v0 => cv.Pair (cv.Num 2) (from_asm_asm_inst v0)
  | wordLang.Assign v0 v1 => cv.Pair (cv.Num 3) (cv.Pair (cv.Num v0) (from_wordLang_wordLang_exp v1))
  | wordLang.Get v0 v1 => cv.Pair (cv.Num 4) (cv.Pair (cv.Num v0) (from_stackLang_stackLang_store_name v1))
  | wordLang.Set v0 v1 =>
    cv.Pair (cv.Num 5) (cv.Pair (from_stackLang_stackLang_store_name v0) (from_wordLang_wordLang_exp v1))
  | wordLang.Store v0 v1 => cv.Pair (cv.Num 6) (cv.Pair (from_wordLang_wordLang_exp v0) (cv.Num v1))
  | MustTerminate v0 => cv.Pair (cv.Num 7) (from_wordLang_wordLang_prog v0)
  | wordLang.Call v0 v1 v2 v3 =>
    cv.Pair (cv.Num 8)
      (cv.Pair
        (from_option
          (from_pair (from_list cv.Num)
            (from_pair (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit))
              (from_pair from_wordLang_wordLang_prog (from_pair cv.Num cv.Num))))
          v0)
        (cv.Pair (from_option cv.Num v1)
          (cv.Pair (from_list cv.Num v2)
            (from_option (from_pair cv.Num (from_pair from_wordLang_wordLang_prog (from_pair cv.Num cv.Num))) v3))))
  | wordLang.Seq v0 v1 =>
    cv.Pair (cv.Num 9) (cv.Pair (from_wordLang_wordLang_prog v0) (from_wordLang_wordLang_prog v1))
  | wordLang.If v0 v1 v2 v3 v4 =>
    cv.Pair (cv.Num 10)
      (cv.Pair (from_asm_asm_cmp v0)
        (cv.Pair (cv.Num v1)
          (cv.Pair (from_asm_asm_reg_imm v2)
            (cv.Pair (from_wordLang_wordLang_prog v3) (from_wordLang_wordLang_prog v4)))))
  | wordLang.Loop v0 v1 v2 =>
    cv.Pair (cv.Num 11)
      (cv.Pair (from_sptree_sptree_spt from_unit v0)
        (cv.Pair (from_wordLang_wordLang_prog v1) (from_sptree_sptree_spt from_unit v2)))
  | wordLang.Alloc v0 v1 =>
    cv.Pair (cv.Num 12)
      (cv.Pair (cv.Num v0) (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit) v1))
  | wordLang.StoreConsts v0 v1 v2 v3 v4 =>
    cv.Pair (cv.Num 13)
      (cv.Pair (cv.Num v0)
        (cv.Pair (cv.Num v1) (cv.Pair (cv.Num v2) (cv.Pair (cv.Num v3) (from_list (from_pair b2c from_int) v4)))))
  | wordLang.Raise v0 => cv.Pair (cv.Num 14) (cv.Num v0)
  | wordLang.Return v0 v1 => cv.Pair (cv.Num 15) (cv.Pair (cv.Num v0) (from_list cv.Num v1))
  | wordLang.Break v0 => cv.Pair (cv.Num 16) (cv.Num v0)
  | wordLang.Continue v0 => cv.Pair (cv.Num 17) (cv.Num v0)
  | wordLang.Tick => cv.Num 18
  | wordLang.OpCurrHeap v0 v1 v2 =>
    cv.Pair (cv.Num 19) (cv.Pair (from_asm_asm_binop v0) (cv.Pair (cv.Num v1) (cv.Num v2)))
  | wordLang.LocValue v0 v1 => cv.Pair (cv.Num 20) (cv.Pair (cv.Num v0) (cv.Num v1))
  | wordLang.Install v0 v1 v2 v3 v4 v5 =>
    cv.Pair (cv.Num 21)
      (cv.Pair (cv.Num v0)
        (cv.Pair (cv.Num v1)
          (cv.Pair (cv.Num v2)
            (cv.Pair (cv.Num v3)
              (cv.Pair (cv.Num v4)
                (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit) v5))))))
  | wordLang.DataBufferWrite v0 v1 => cv.Pair (cv.Num 22) (cv.Pair (cv.Num v0) (cv.Num v1))
  | wordLang.FFI v0 v1 v2 v3 v4 v5 =>
    cv.Pair (cv.Num 23)
      (cv.Pair (from_mlstring_mlstring_mlstring v0)
        (cv.Pair (cv.Num v1)
          (cv.Pair (cv.Num v2)
            (cv.Pair (cv.Num v3)
              (cv.Pair (cv.Num v4)
                (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit) v5))))))
  | ShareInst v0 v1 v2 =>
    cv.Pair (cv.Num 24) (cv.Pair (from_asm_asm_memop v0) (cv.Pair (cv.Num v1) (from_wordLang_wordLang_exp v2)))
  | PtrEq v0 v1 v2 v3 v4 =>
    cv.Pair (cv.Num 25)
      (cv.Pair (cv.Num v0) (cv.Pair (cv.Num v1) (cv.Pair (cv.Num v2) (cv.Pair (from_int v3) (from_int v4)))))

/- HOL4: ∀cv_op.
    cv_presLang_asm_binop_to_display cv_op =
    cv_if (cv_lt (cv$Num 1) cv_op)
      (cv_if (cv_lt (cv$Num 2) cv_op)
         (cv_if (cv_lt (cv$Num 3) cv_op)
            (cv_presLang_empty_item
               (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 88) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 114) (cv$Num 0))))))
            (cv_presLang_empty_item (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 79) (cv$Pair (cv$Num 114) (cv$Num 0))))))
         (cv_presLang_empty_item
            (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 65) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 100) (cv$Num 0)))))))
      (cv_if (cv_lt (cv$Num 0) cv_op)
         (cv_presLang_empty_item
            (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 83) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 98) (cv$Num 0))))))
         (cv_presLang_empty_item
            (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 65) (cv$Pair (cv$Num 100) (cv$Pair (cv$Num 100) (cv$Num 0))))))) -/
def cv_presLang_asm_binop_to_display (cv_op : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) cv_op)
    (cv_if (cv_lt (cv.Num 2) cv_op)
      (cv_if (cv_lt (cv.Num 3) cv_op)
        (cv_presLang_empty_item
          (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 88) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 114) (cv.Num 0))))))
        (cv_presLang_empty_item (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 79) (cv.Pair (cv.Num 114) (cv.Num 0))))))
      (cv_presLang_empty_item
        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 65) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 100) (cv.Num 0)))))))
    (cv_if (cv_lt (cv.Num 0) cv_op)
      (cv_presLang_empty_item
        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 83) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 98) (cv.Num 0))))))
      (cv_presLang_empty_item
        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 65) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 100) (cv.Num 0)))))))

/- HOL4: ∀cv_op.
    cv_presLang_asm_cmp_to_display cv_op =
    cv_if (cv_lt (cv$Num 3) cv_op)
      (cv_if (cv_lt (cv$Num 5) cv_op)
         (cv_if (cv_lt (cv$Num 6) cv_op)
            (cv_presLang_empty_item
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 78)
                     (cv$Pair (cv$Num 111)
                        (cv$Pair (cv$Num 116)
                           (cv$Pair (cv$Num 84)
                              (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 116) (cv$Num 0))))))))))
            (cv_presLang_empty_item
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 78)
                     (cv$Pair (cv$Num 111)
                        (cv$Pair (cv$Num 116)
                           (cv$Pair (cv$Num 76)
                              (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 115) (cv$Num 0)))))))))))
         (cv_if (cv_lt (cv$Num 4) cv_op)
            (cv_presLang_empty_item
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 78)
                     (cv$Pair (cv$Num 111)
                        (cv$Pair (cv$Num 116)
                           (cv$Pair (cv$Num 76)
                              (cv$Pair (cv$Num 111)
                                 (cv$Pair (cv$Num 119) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 114) (cv$Num 0)))))))))))
            (cv_presLang_empty_item
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 78)
                     (cv$Pair (cv$Num 111)
                        (cv$Pair (cv$Num 116)
                           (cv$Pair (cv$Num 69)
                              (cv$Pair (cv$Num 113)
                                 (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Num 0)))))))))))))
      (cv_if (cv_lt (cv$Num 1) cv_op)
         (cv_if (cv_lt (cv$Num 2) cv_op)
            (cv_presLang_empty_item
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 84) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 116) (cv$Num 0)))))))
            (cv_presLang_empty_item
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 76) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 115) (cv$Num 0))))))))
         (cv_if (cv_lt (cv$Num 0) cv_op)
            (cv_presLang_empty_item
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 76)
                     (cv$Pair (cv$Num 111)
                        (cv$Pair (cv$Num 119) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 114) (cv$Num 0))))))))
            (cv_presLang_empty_item
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 69)
                     (cv$Pair (cv$Num 113)
                        (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Num 0)))))))))) -/
def cv_presLang_asm_cmp_to_display (cv_op : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) cv_op)
    (cv_if (cv_lt (cv.Num 5) cv_op)
      (cv_if (cv_lt (cv.Num 6) cv_op)
        (cv_presLang_empty_item
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 78)
              (cv.Pair (cv.Num 111)
                (cv.Pair (cv.Num 116)
                  (cv.Pair (cv.Num 84)
                    (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 116) (cv.Num 0))))))))))
        (cv_presLang_empty_item
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 78)
              (cv.Pair (cv.Num 111)
                (cv.Pair (cv.Num 116)
                  (cv.Pair (cv.Num 76)
                    (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 115) (cv.Num 0)))))))))))
      (cv_if (cv_lt (cv.Num 4) cv_op)
        (cv_presLang_empty_item
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 78)
              (cv.Pair (cv.Num 111)
                (cv.Pair (cv.Num 116)
                  (cv.Pair (cv.Num 76)
                    (cv.Pair (cv.Num 111)
                      (cv.Pair (cv.Num 119) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 114) (cv.Num 0)))))))))))
        (cv_presLang_empty_item
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 78)
              (cv.Pair (cv.Num 111)
                (cv.Pair (cv.Num 116)
                  (cv.Pair (cv.Num 69)
                    (cv.Pair (cv.Num 113)
                      (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Num 0)))))))))))))
    (cv_if (cv_lt (cv.Num 1) cv_op)
      (cv_if (cv_lt (cv.Num 2) cv_op)
        (cv_presLang_empty_item
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 84) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 116) (cv.Num 0)))))))
        (cv_presLang_empty_item
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 76) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 115) (cv.Num 0))))))))
      (cv_if (cv_lt (cv.Num 0) cv_op)
        (cv_presLang_empty_item
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 76)
              (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 119) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 114) (cv.Num 0))))))))
        (cv_presLang_empty_item
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 69)
              (cv.Pair (cv.Num 113) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Num 0))))))))))

/- HOL4: ∀cv_addr.
    cv_presLang_asm_addr_to_display cv_addr =
    cv_if (cv_ispair cv_addr)
      (cv$Pair (cv$Num 0)
         (cv$Pair (cv$Num 0)
            (cv$Pair
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 65) (cv$Pair (cv$Num 100) (cv$Pair (cv$Num 100) (cv$Pair (cv$Num 114) (cv$Num 0))))))
               (cv$Pair (cv_presLang_num_to_display (cv_fst cv_addr))
                  (cv$Pair (cv_presLang_int_to_display (cv_snd cv_addr)) (cv$Num 0)))))) (cv$Num 0) -/
def cv_presLang_asm_addr_to_display (cv_addr : cv) : cv :=
  cv_if (cv_ispair cv_addr)
    (cv.Pair (cv.Num 0)
      (cv.Pair (cv.Num 0)
        (cv.Pair
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 65) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 114) (cv.Num 0))))))
          (cv.Pair (cv_presLang_num_to_display (cv_fst cv_addr))
            (cv.Pair (cv_presLang_int_to_display (cv_snd cv_addr)) (cv.Num 0))))))
    (cv.Num 0)

/- HOL4: ∀cv_name cv_n.
    cv_presLang_item_with_num cv_name cv_n =
    cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair cv_name (cv$Pair (cv_presLang_num_to_display cv_n) (cv$Num 0)))) -/
def cv_presLang_item_with_num (cv_name : cv) (cv_n : cv) : cv :=
  cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair cv_name (cv.Pair (cv_presLang_num_to_display cv_n) (cv.Num 0))))

/- HOL4: ∀cv_reg_imm.
    cv_presLang_asm_reg_imm_to_display cv_reg_imm =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_reg_imm))
      (cv$Pair (cv$Num 0)
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 73) (cv$Pair (cv$Num 109) (cv$Pair (cv$Num 109) (cv$Num 0)))))
               (cv$Pair (cv_presLang_int_to_display (cv_snd cv_reg_imm)) (cv$Num 0)))))
      (cv_if (cv_ispair cv_reg_imm)
         (cv_presLang_item_with_num
            (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 82) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 103) (cv$Num 0)))))
            (cv_snd cv_reg_imm)) (cv$Num 0)) -/
def cv_presLang_asm_reg_imm_to_display (cv_reg_imm : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_reg_imm))
    (cv.Pair (cv.Num 0)
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 73) (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 109) (cv.Num 0)))))
          (cv.Pair (cv_presLang_int_to_display (cv_snd cv_reg_imm)) (cv.Num 0)))))
    (cv_if (cv_ispair cv_reg_imm)
      (cv_presLang_item_with_num
        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 82) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 103) (cv.Num 0)))))
        (cv_snd cv_reg_imm))
      (cv.Num 0))

/- HOL4: ∀cv_name cv_ns.
    cv_presLang_item_with_nums cv_name cv_ns =
    cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair cv_name (cv_MAP_num_to_display cv_ns))) -/
def cv_presLang_item_with_nums (cv_name : cv) (cv_ns : cv) : cv :=
  cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair cv_name (cv_MAP_num_to_display cv_ns)))

/- HOL4: ∀cv_op.
    cv_presLang_asm_arith_to_display cv_op =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_op))
      (cv_if (cv_lt (cv$Num 6) (cv_fst cv_op))
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_op))
            (cv_if (cv_lt (cv$Num 8) (cv_fst cv_op))
               (cv_presLang_item_with_nums
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 73) (cv$Pair (cv$Num 68) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 118) (cv$Num 0))))))
                  (cv$Pair (cv_fst (cv_snd cv_op))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_op)))
                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_op))))
                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_op)))) (cv$Num 0))))))
               (cv_presLang_item_with_nums
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 73) (cv$Pair (cv$Num 77) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 108) (cv$Num 0))))))
                  (cv$Pair (cv_fst (cv_snd cv_op))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_op)))
                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_op))))
                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_op)))) (cv$Num 0)))))))
            (cv_presLang_item_with_nums
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 83)
                     (cv$Pair (cv$Num 117)
                        (cv$Pair (cv$Num 98)
                           (cv$Pair (cv$Num 79)
                              (cv$Pair (cv$Num 118)
                                 (cv$Pair (cv$Num 101)
                                    (cv$Pair (cv$Num 114)
                                       (cv$Pair (cv$Num 102)
                                          (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 119) (cv$Num 0)))))))))))))
               (cv$Pair (cv_fst (cv_snd cv_op))
                  (cv$Pair (cv_fst (cv_snd (cv_snd cv_op)))
                     (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_op))))
                        (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_op)))) (cv$Num 0)))))))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_op))
            (cv_presLang_item_with_nums
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 65)
                     (cv$Pair (cv$Num 100)
                        (cv$Pair (cv$Num 100)
                           (cv$Pair (cv$Num 79)
                              (cv$Pair (cv$Num 118)
                                 (cv$Pair (cv$Num 101)
                                    (cv$Pair (cv$Num 114)
                                       (cv$Pair (cv$Num 102)
                                          (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 119) (cv$Num 0)))))))))))))
               (cv$Pair (cv_fst (cv_snd cv_op))
                  (cv$Pair (cv_fst (cv_snd (cv_snd cv_op)))
                     (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_op))))
                        (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_op)))) (cv$Num 0))))))
            (cv_presLang_item_with_nums
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 65)
                     (cv$Pair (cv$Num 100)
                        (cv$Pair (cv$Num 100)
                           (cv$Pair (cv$Num 67)
                              (cv$Pair (cv$Num 97)
                                 (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 121) (cv$Num 0))))))))))
               (cv$Pair (cv_fst (cv_snd cv_op))
                  (cv$Pair (cv_fst (cv_snd (cv_snd cv_op)))
                     (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_op))))
                        (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_op)))) (cv$Num 0))))))))
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_op))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_op))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_op))
               (cv_presLang_item_with_nums
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 76)
                        (cv$Pair (cv$Num 111)
                           (cv$Pair (cv$Num 110)
                              (cv$Pair (cv$Num 103)
                                 (cv$Pair (cv$Num 68) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 118) (cv$Num 0)))))))))
                  (cv$Pair (cv_fst (cv_snd cv_op))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_op)))
                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_op))))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_op)))))
                              (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_op))))) (cv$Num 0)))))))
               (cv_presLang_item_with_nums
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 76)
                        (cv$Pair (cv$Num 111)
                           (cv$Pair (cv$Num 110)
                              (cv$Pair (cv$Num 103)
                                 (cv$Pair (cv$Num 77) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 108) (cv$Num 0)))))))))
                  (cv$Pair (cv_fst (cv_snd cv_op))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_op)))
                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_op))))
                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_op)))) (cv$Num 0)))))))
            (cv_presLang_item_with_nums
               (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 68) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 118) (cv$Num 0)))))
               (cv$Pair (cv_fst (cv_snd cv_op))
                  (cv$Pair (cv_fst (cv_snd (cv_snd cv_op))) (cv$Pair (cv_snd (cv_snd (cv_snd cv_op))) (cv$Num 0))))))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_op))
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 0)
                  (cv$Pair
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 83)
                           (cv$Pair (cv$Num 104)
                              (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 102) (cv$Pair (cv$Num 116) (cv$Num 0)))))))
                     (cv$Pair (cv_presLang_shift_to_display (cv_fst (cv_snd cv_op)))
                        (cv$Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd cv_op))))
                           (cv$Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv_op)))))
                              (cv$Pair (cv_presLang_asm_reg_imm_to_display (cv_snd (cv_snd (cv_snd (cv_snd cv_op)))))
                                 (cv$Num 0))))))))
            (cv_if (cv_ispair cv_op)
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 0)
                     (cv$Pair
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 66)
                              (cv$Pair (cv$Num 105)
                                 (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 112) (cv$Num 0)))))))
                        (cv$Pair (cv_presLang_asm_binop_to_display (cv_fst (cv_snd cv_op)))
                           (cv$Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd cv_op))))
                              (cv$Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv_op)))))
                                 (cv$Pair (cv_presLang_asm_reg_imm_to_display (cv_snd (cv_snd (cv_snd (cv_snd cv_op)))))
                                    (cv$Num 0)))))))) (cv$Num 0)))) -/
def cv_presLang_asm_arith_to_display (cv_op : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_op))
    (cv_if (cv_lt (cv.Num 6) (cv_fst cv_op))
      (cv_if (cv_lt (cv.Num 7) (cv_fst cv_op))
        (cv_if (cv_lt (cv.Num 8) (cv_fst cv_op))
          (cv_presLang_item_with_nums
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 73) (cv.Pair (cv.Num 68) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 118) (cv.Num 0))))))
            (cv.Pair (cv_fst (cv_snd cv_op))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_op)))
                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_op))))
                  (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_op)))) (cv.Num 0))))))
          (cv_presLang_item_with_nums
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 73) (cv.Pair (cv.Num 77) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 108) (cv.Num 0))))))
            (cv.Pair (cv_fst (cv_snd cv_op))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_op)))
                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_op))))
                  (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_op)))) (cv.Num 0)))))))
        (cv_presLang_item_with_nums
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 83)
              (cv.Pair (cv.Num 117)
                (cv.Pair (cv.Num 98)
                  (cv.Pair (cv.Num 79)
                    (cv.Pair (cv.Num 118)
                      (cv.Pair (cv.Num 101)
                        (cv.Pair (cv.Num 114)
                          (cv.Pair (cv.Num 102)
                            (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 119) (cv.Num 0)))))))))))))
          (cv.Pair (cv_fst (cv_snd cv_op))
            (cv.Pair (cv_fst (cv_snd (cv_snd cv_op)))
              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_op))))
                (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_op)))) (cv.Num 0)))))))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_op))
        (cv_presLang_item_with_nums
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 65)
              (cv.Pair (cv.Num 100)
                (cv.Pair (cv.Num 100)
                  (cv.Pair (cv.Num 79)
                    (cv.Pair (cv.Num 118)
                      (cv.Pair (cv.Num 101)
                        (cv.Pair (cv.Num 114)
                          (cv.Pair (cv.Num 102)
                            (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 119) (cv.Num 0)))))))))))))
          (cv.Pair (cv_fst (cv_snd cv_op))
            (cv.Pair (cv_fst (cv_snd (cv_snd cv_op)))
              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_op))))
                (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_op)))) (cv.Num 0))))))
        (cv_presLang_item_with_nums
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 65)
              (cv.Pair (cv.Num 100)
                (cv.Pair (cv.Num 100)
                  (cv.Pair (cv.Num 67)
                    (cv.Pair (cv.Num 97)
                      (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 121) (cv.Num 0))))))))))
          (cv.Pair (cv_fst (cv_snd cv_op))
            (cv.Pair (cv_fst (cv_snd (cv_snd cv_op)))
              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_op))))
                (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_op)))) (cv.Num 0))))))))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_op))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_op))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_op))
          (cv_presLang_item_with_nums
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 76)
                (cv.Pair (cv.Num 111)
                  (cv.Pair (cv.Num 110)
                    (cv.Pair (cv.Num 103)
                      (cv.Pair (cv.Num 68) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 118) (cv.Num 0)))))))))
            (cv.Pair (cv_fst (cv_snd cv_op))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_op)))
                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_op))))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_op)))))
                    (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_op))))) (cv.Num 0)))))))
          (cv_presLang_item_with_nums
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 76)
                (cv.Pair (cv.Num 111)
                  (cv.Pair (cv.Num 110)
                    (cv.Pair (cv.Num 103)
                      (cv.Pair (cv.Num 77) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 108) (cv.Num 0)))))))))
            (cv.Pair (cv_fst (cv_snd cv_op))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_op)))
                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_op))))
                  (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_op)))) (cv.Num 0)))))))
        (cv_presLang_item_with_nums
          (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 68) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 118) (cv.Num 0)))))
          (cv.Pair (cv_fst (cv_snd cv_op))
            (cv.Pair (cv_fst (cv_snd (cv_snd cv_op))) (cv.Pair (cv_snd (cv_snd (cv_snd cv_op))) (cv.Num 0))))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_op))
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 83)
                  (cv.Pair (cv.Num 104)
                    (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 102) (cv.Pair (cv.Num 116) (cv.Num 0)))))))
              (cv.Pair (cv_presLang_shift_to_display (cv_fst (cv_snd cv_op)))
                (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd cv_op))))
                  (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv_op)))))
                    (cv.Pair (cv_presLang_asm_reg_imm_to_display (cv_snd (cv_snd (cv_snd (cv_snd cv_op)))))
                      (cv.Num 0))))))))
        (cv_if (cv_ispair cv_op)
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 66)
                    (cv.Pair (cv.Num 105)
                      (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 112) (cv.Num 0)))))))
                (cv.Pair (cv_presLang_asm_binop_to_display (cv_fst (cv_snd cv_op)))
                  (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd cv_op))))
                    (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv_op)))))
                      (cv.Pair (cv_presLang_asm_reg_imm_to_display (cv_snd (cv_snd (cv_snd (cv_snd cv_op)))))
                        (cv.Num 0))))))))
          (cv.Num 0))))

/- HOL4: ∀cv_op.
    cv_presLang_asm_fp_to_display cv_op =
    cv_if (cv_lt (cv$Num 7) (cv_fst cv_op))
      (cv_if (cv_lt (cv$Num 11) (cv_fst cv_op))
         (cv_if (cv_lt (cv$Num 13) (cv_fst cv_op))
            (cv_if (cv_lt (cv$Num 14) (cv_fst cv_op))
               (cv_presLang_item_with_nums
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 70)
                        (cv$Pair (cv$Num 80)
                           (cv$Pair (cv$Num 70)
                              (cv$Pair (cv$Num 114)
                                 (cv$Pair (cv$Num 111)
                                    (cv$Pair (cv$Num 109)
                                       (cv$Pair (cv$Num 73) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 116) (cv$Num 0)))))))))))
                  (cv$Pair (cv_fst (cv_snd cv_op)) (cv$Pair (cv_snd (cv_snd cv_op)) (cv$Num 0))))
               (cv_presLang_item_with_nums
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 70)
                        (cv$Pair (cv$Num 80)
                           (cv$Pair (cv$Num 84)
                              (cv$Pair (cv$Num 111)
                                 (cv$Pair (cv$Num 73) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 116) (cv$Num 0)))))))))
                  (cv$Pair (cv_fst (cv_snd cv_op)) (cv$Pair (cv_snd (cv_snd cv_op)) (cv$Num 0)))))
            (cv_if (cv_lt (cv$Num 12) (cv_fst cv_op))
               (cv_presLang_item_with_nums
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 70)
                        (cv$Pair (cv$Num 80)
                           (cv$Pair (cv$Num 77)
                              (cv$Pair (cv$Num 111)
                                 (cv$Pair (cv$Num 118)
                                    (cv$Pair (cv$Num 70)
                                       (cv$Pair (cv$Num 114)
                                          (cv$Pair (cv$Num 111)
                                             (cv$Pair (cv$Num 109)
                                                (cv$Pair (cv$Num 82)
                                                   (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 103) (cv$Num 0))))))))))))))
                  (cv$Pair (cv_fst (cv_snd cv_op))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_op))) (cv$Pair (cv_snd (cv_snd (cv_snd cv_op))) (cv$Num 0)))))
               (cv_presLang_item_with_nums
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 70)
                        (cv$Pair (cv$Num 80)
                           (cv$Pair (cv$Num 77)
                              (cv$Pair (cv$Num 111)
                                 (cv$Pair (cv$Num 118)
                                    (cv$Pair (cv$Num 84)
                                       (cv$Pair (cv$Num 111)
                                          (cv$Pair (cv$Num 82) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 103) (cv$Num 0))))))))))))
                  (cv$Pair (cv_fst (cv_snd cv_op))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_op))) (cv$Pair (cv_snd (cv_snd (cv_snd cv_op))) (cv$Num 0)))))))
         (cv_if (cv_lt (cv$Num 9) (cv_fst cv_op))
            (cv_if (cv_lt (cv$Num 10) (cv_fst cv_op))
               (cv_presLang_item_with_nums
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 70)
                        (cv$Pair (cv$Num 80)
                           (cv$Pair (cv$Num 77) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 118) (cv$Num 0)))))))
                  (cv$Pair (cv_fst (cv_snd cv_op)) (cv$Pair (cv_snd (cv_snd cv_op)) (cv$Num 0))))
               (cv_presLang_item_with_nums
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 70)
                        (cv$Pair (cv$Num 80)
                           (cv$Pair (cv$Num 70) (cv$Pair (cv$Num 109) (cv$Pair (cv$Num 97) (cv$Num 0)))))))
                  (cv$Pair (cv_fst (cv_snd cv_op))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_op))) (cv$Pair (cv_snd (cv_snd (cv_snd cv_op))) (cv$Num 0))))))
            (cv_if (cv_lt (cv$Num 8) (cv_fst cv_op))
               (cv_presLang_item_with_nums
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 70)
                        (cv$Pair (cv$Num 80)
                           (cv$Pair (cv$Num 68) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 118) (cv$Num 0)))))))
                  (cv$Pair (cv_fst (cv_snd cv_op))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_op))) (cv$Pair (cv_snd (cv_snd (cv_snd cv_op))) (cv$Num 0)))))
               (cv_presLang_item_with_nums
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 70)
                        (cv$Pair (cv$Num 80)
                           (cv$Pair (cv$Num 77) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 108) (cv$Num 0)))))))
                  (cv$Pair (cv_fst (cv_snd cv_op))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_op))) (cv$Pair (cv_snd (cv_snd (cv_snd cv_op))) (cv$Num 0))))))))
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_op))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_op))
            (cv_if (cv_lt (cv$Num 6) (cv_fst cv_op))
               (cv_presLang_item_with_nums
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 70)
                        (cv$Pair (cv$Num 80)
                           (cv$Pair (cv$Num 83) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 98) (cv$Num 0)))))))
                  (cv$Pair (cv_fst (cv_snd cv_op))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_op))) (cv$Pair (cv_snd (cv_snd (cv_snd cv_op))) (cv$Num 0)))))
               (cv_presLang_item_with_nums
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 70)
                        (cv$Pair (cv$Num 80)
                           (cv$Pair (cv$Num 65) (cv$Pair (cv$Num 100) (cv$Pair (cv$Num 100) (cv$Num 0)))))))
                  (cv$Pair (cv_fst (cv_snd cv_op))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_op))) (cv$Pair (cv_snd (cv_snd (cv_snd cv_op))) (cv$Num 0))))))
            (cv_if (cv_lt (cv$Num 4) (cv_fst cv_op))
               (cv_presLang_item_with_nums
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 70)
                        (cv$Pair (cv$Num 80)
                           (cv$Pair (cv$Num 83)
                              (cv$Pair (cv$Num 113) (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 116) (cv$Num 0))))))))
                  (cv$Pair (cv_fst (cv_snd cv_op)) (cv$Pair (cv_snd (cv_snd cv_op)) (cv$Num 0))))
               (cv_presLang_item_with_nums
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 70)
                        (cv$Pair (cv$Num 80)
                           (cv$Pair (cv$Num 78) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 103) (cv$Num 0)))))))
                  (cv$Pair (cv_fst (cv_snd cv_op)) (cv$Pair (cv_snd (cv_snd cv_op)) (cv$Num 0))))))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_op))
            (cv_if (cv_lt (cv$Num 2) (cv_fst cv_op))
               (cv_presLang_item_with_nums
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 70)
                        (cv$Pair (cv$Num 80)
                           (cv$Pair (cv$Num 65) (cv$Pair (cv$Num 98) (cv$Pair (cv$Num 115) (cv$Num 0)))))))
                  (cv$Pair (cv_fst (cv_snd cv_op)) (cv$Pair (cv_snd (cv_snd cv_op)) (cv$Num 0))))
               (cv_presLang_item_with_nums
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 70)
                        (cv$Pair (cv$Num 80)
                           (cv$Pair (cv$Num 69)
                              (cv$Pair (cv$Num 113)
                                 (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Num 0)))))))))
                  (cv$Pair (cv_fst (cv_snd cv_op))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_op))) (cv$Pair (cv_snd (cv_snd (cv_snd cv_op))) (cv$Num 0))))))
            (cv_if (cv_lt (cv$Num 0) (cv_fst cv_op))
               (cv_presLang_item_with_nums
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 70)
                        (cv$Pair (cv$Num 80)
                           (cv$Pair (cv$Num 76)
                              (cv$Pair (cv$Num 101)
                                 (cv$Pair (cv$Num 115)
                                    (cv$Pair (cv$Num 115)
                                       (cv$Pair (cv$Num 69)
                                          (cv$Pair (cv$Num 113)
                                             (cv$Pair (cv$Num 117)
                                                (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Num 0)))))))))))))
                  (cv$Pair (cv_fst (cv_snd cv_op))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_op))) (cv$Pair (cv_snd (cv_snd (cv_snd cv_op))) (cv$Num 0)))))
               (cv_if (cv_ispair cv_op)
                  (cv_presLang_item_with_nums
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 70)
                           (cv$Pair (cv$Num 80)
                              (cv$Pair (cv$Num 76)
                                 (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 115) (cv$Num 0))))))))
                     (cv$Pair (cv_fst (cv_snd cv_op))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_op))) (cv$Pair (cv_snd (cv_snd (cv_snd cv_op))) (cv$Num 0)))))
                  (cv$Num 0))))) -/
def cv_presLang_asm_fp_to_display (cv_op : cv) : cv :=
  cv_if (cv_lt (cv.Num 7) (cv_fst cv_op))
    (cv_if (cv_lt (cv.Num 11) (cv_fst cv_op))
      (cv_if (cv_lt (cv.Num 13) (cv_fst cv_op))
        (cv_if (cv_lt (cv.Num 14) (cv_fst cv_op))
          (cv_presLang_item_with_nums
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 70)
                (cv.Pair (cv.Num 80)
                  (cv.Pair (cv.Num 70)
                    (cv.Pair (cv.Num 114)
                      (cv.Pair (cv.Num 111)
                        (cv.Pair (cv.Num 109)
                          (cv.Pair (cv.Num 73) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 116) (cv.Num 0)))))))))))
            (cv.Pair (cv_fst (cv_snd cv_op)) (cv.Pair (cv_snd (cv_snd cv_op)) (cv.Num 0))))
          (cv_presLang_item_with_nums
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 70)
                (cv.Pair (cv.Num 80)
                  (cv.Pair (cv.Num 84)
                    (cv.Pair (cv.Num 111)
                      (cv.Pair (cv.Num 73) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 116) (cv.Num 0)))))))))
            (cv.Pair (cv_fst (cv_snd cv_op)) (cv.Pair (cv_snd (cv_snd cv_op)) (cv.Num 0)))))
        (cv_if (cv_lt (cv.Num 12) (cv_fst cv_op))
          (cv_presLang_item_with_nums
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 70)
                (cv.Pair (cv.Num 80)
                  (cv.Pair (cv.Num 77)
                    (cv.Pair (cv.Num 111)
                      (cv.Pair (cv.Num 118)
                        (cv.Pair (cv.Num 70)
                          (cv.Pair (cv.Num 114)
                            (cv.Pair (cv.Num 111)
                              (cv.Pair (cv.Num 109)
                                (cv.Pair (cv.Num 82) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 103) (cv.Num 0))))))))))))))
            (cv.Pair (cv_fst (cv_snd cv_op))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_op))) (cv.Pair (cv_snd (cv_snd (cv_snd cv_op))) (cv.Num 0)))))
          (cv_presLang_item_with_nums
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 70)
                (cv.Pair (cv.Num 80)
                  (cv.Pair (cv.Num 77)
                    (cv.Pair (cv.Num 111)
                      (cv.Pair (cv.Num 118)
                        (cv.Pair (cv.Num 84)
                          (cv.Pair (cv.Num 111)
                            (cv.Pair (cv.Num 82) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 103) (cv.Num 0))))))))))))
            (cv.Pair (cv_fst (cv_snd cv_op))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_op))) (cv.Pair (cv_snd (cv_snd (cv_snd cv_op))) (cv.Num 0)))))))
      (cv_if (cv_lt (cv.Num 9) (cv_fst cv_op))
        (cv_if (cv_lt (cv.Num 10) (cv_fst cv_op))
          (cv_presLang_item_with_nums
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 70)
                (cv.Pair (cv.Num 80) (cv.Pair (cv.Num 77) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 118) (cv.Num 0)))))))
            (cv.Pair (cv_fst (cv_snd cv_op)) (cv.Pair (cv_snd (cv_snd cv_op)) (cv.Num 0))))
          (cv_presLang_item_with_nums
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 70)
                (cv.Pair (cv.Num 80) (cv.Pair (cv.Num 70) (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 97) (cv.Num 0)))))))
            (cv.Pair (cv_fst (cv_snd cv_op))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_op))) (cv.Pair (cv_snd (cv_snd (cv_snd cv_op))) (cv.Num 0))))))
        (cv_if (cv_lt (cv.Num 8) (cv_fst cv_op))
          (cv_presLang_item_with_nums
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 70)
                (cv.Pair (cv.Num 80) (cv.Pair (cv.Num 68) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 118) (cv.Num 0)))))))
            (cv.Pair (cv_fst (cv_snd cv_op))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_op))) (cv.Pair (cv_snd (cv_snd (cv_snd cv_op))) (cv.Num 0)))))
          (cv_presLang_item_with_nums
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 70)
                (cv.Pair (cv.Num 80) (cv.Pair (cv.Num 77) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 108) (cv.Num 0)))))))
            (cv.Pair (cv_fst (cv_snd cv_op))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_op))) (cv.Pair (cv_snd (cv_snd (cv_snd cv_op))) (cv.Num 0))))))))
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_op))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_op))
        (cv_if (cv_lt (cv.Num 6) (cv_fst cv_op))
          (cv_presLang_item_with_nums
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 70)
                (cv.Pair (cv.Num 80) (cv.Pair (cv.Num 83) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 98) (cv.Num 0)))))))
            (cv.Pair (cv_fst (cv_snd cv_op))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_op))) (cv.Pair (cv_snd (cv_snd (cv_snd cv_op))) (cv.Num 0)))))
          (cv_presLang_item_with_nums
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 70)
                (cv.Pair (cv.Num 80) (cv.Pair (cv.Num 65) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 100) (cv.Num 0)))))))
            (cv.Pair (cv_fst (cv_snd cv_op))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_op))) (cv.Pair (cv_snd (cv_snd (cv_snd cv_op))) (cv.Num 0))))))
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_op))
          (cv_presLang_item_with_nums
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 70)
                (cv.Pair (cv.Num 80)
                  (cv.Pair (cv.Num 83)
                    (cv.Pair (cv.Num 113) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 116) (cv.Num 0))))))))
            (cv.Pair (cv_fst (cv_snd cv_op)) (cv.Pair (cv_snd (cv_snd cv_op)) (cv.Num 0))))
          (cv_presLang_item_with_nums
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 70)
                (cv.Pair (cv.Num 80) (cv.Pair (cv.Num 78) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 103) (cv.Num 0)))))))
            (cv.Pair (cv_fst (cv_snd cv_op)) (cv.Pair (cv_snd (cv_snd cv_op)) (cv.Num 0))))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_op))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_op))
          (cv_presLang_item_with_nums
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 70)
                (cv.Pair (cv.Num 80) (cv.Pair (cv.Num 65) (cv.Pair (cv.Num 98) (cv.Pair (cv.Num 115) (cv.Num 0)))))))
            (cv.Pair (cv_fst (cv_snd cv_op)) (cv.Pair (cv_snd (cv_snd cv_op)) (cv.Num 0))))
          (cv_presLang_item_with_nums
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 70)
                (cv.Pair (cv.Num 80)
                  (cv.Pair (cv.Num 69)
                    (cv.Pair (cv.Num 113)
                      (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Num 0)))))))))
            (cv.Pair (cv_fst (cv_snd cv_op))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_op))) (cv.Pair (cv_snd (cv_snd (cv_snd cv_op))) (cv.Num 0))))))
        (cv_if (cv_lt (cv.Num 0) (cv_fst cv_op))
          (cv_presLang_item_with_nums
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 70)
                (cv.Pair (cv.Num 80)
                  (cv.Pair (cv.Num 76)
                    (cv.Pair (cv.Num 101)
                      (cv.Pair (cv.Num 115)
                        (cv.Pair (cv.Num 115)
                          (cv.Pair (cv.Num 69)
                            (cv.Pair (cv.Num 113)
                              (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Num 0)))))))))))))
            (cv.Pair (cv_fst (cv_snd cv_op))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_op))) (cv.Pair (cv_snd (cv_snd (cv_snd cv_op))) (cv.Num 0)))))
          (cv_if (cv_ispair cv_op)
            (cv_presLang_item_with_nums
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 70)
                  (cv.Pair (cv.Num 80)
                    (cv.Pair (cv.Num 76)
                      (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 115) (cv.Num 0))))))))
              (cv.Pair (cv_fst (cv_snd cv_op))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv_op))) (cv.Pair (cv_snd (cv_snd (cv_snd cv_op))) (cv.Num 0)))))
            (cv.Num 0)))))

/- HOL4: ∀cv_op.
    cv_presLang_asm_memop_to_display cv_op =
    cv_if (cv_lt (cv$Num 3) cv_op)
      (cv_if (cv_lt (cv$Num 5) cv_op)
         (cv_if (cv_lt (cv$Num 6) cv_op)
            (cv_presLang_empty_item
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 83)
                     (cv$Pair (cv$Num 116)
                        (cv$Pair (cv$Num 111)
                           (cv$Pair (cv$Num 114)
                              (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 51) (cv$Pair (cv$Num 50) (cv$Num 0))))))))))
            (cv_presLang_empty_item
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 83)
                     (cv$Pair (cv$Num 116)
                        (cv$Pair (cv$Num 111)
                           (cv$Pair (cv$Num 114)
                              (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 49) (cv$Pair (cv$Num 54) (cv$Num 0)))))))))))
         (cv_if (cv_lt (cv$Num 4) cv_op)
            (cv_presLang_empty_item
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 83)
                     (cv$Pair (cv$Num 116)
                        (cv$Pair (cv$Num 111)
                           (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 56) (cv$Num 0)))))))))
            (cv_presLang_empty_item
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 83)
                     (cv$Pair (cv$Num 116)
                        (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 101) (cv$Num 0))))))))))
      (cv_if (cv_lt (cv$Num 1) cv_op)
         (cv_if (cv_lt (cv$Num 2) cv_op)
            (cv_presLang_empty_item
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 76)
                     (cv$Pair (cv$Num 111)
                        (cv$Pair (cv$Num 97)
                           (cv$Pair (cv$Num 100) (cv$Pair (cv$Num 51) (cv$Pair (cv$Num 50) (cv$Num 0)))))))))
            (cv_presLang_empty_item
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 76)
                     (cv$Pair (cv$Num 111)
                        (cv$Pair (cv$Num 97)
                           (cv$Pair (cv$Num 100) (cv$Pair (cv$Num 49) (cv$Pair (cv$Num 54) (cv$Num 0))))))))))
         (cv_if (cv_lt (cv$Num 0) cv_op)
            (cv_presLang_empty_item
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 76)
                     (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 100) (cv$Pair (cv$Num 56) (cv$Num 0))))))))
            (cv_presLang_empty_item
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 76) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 100) (cv$Num 0))))))))) -/
def cv_presLang_asm_memop_to_display (cv_op : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) cv_op)
    (cv_if (cv_lt (cv.Num 5) cv_op)
      (cv_if (cv_lt (cv.Num 6) cv_op)
        (cv_presLang_empty_item
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 83)
              (cv.Pair (cv.Num 116)
                (cv.Pair (cv.Num 111)
                  (cv.Pair (cv.Num 114)
                    (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 51) (cv.Pair (cv.Num 50) (cv.Num 0))))))))))
        (cv_presLang_empty_item
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 83)
              (cv.Pair (cv.Num 116)
                (cv.Pair (cv.Num 111)
                  (cv.Pair (cv.Num 114)
                    (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 49) (cv.Pair (cv.Num 54) (cv.Num 0)))))))))))
      (cv_if (cv_lt (cv.Num 4) cv_op)
        (cv_presLang_empty_item
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 83)
              (cv.Pair (cv.Num 116)
                (cv.Pair (cv.Num 111)
                  (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 56) (cv.Num 0)))))))))
        (cv_presLang_empty_item
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 83)
              (cv.Pair (cv.Num 116)
                (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))
    (cv_if (cv_lt (cv.Num 1) cv_op)
      (cv_if (cv_lt (cv.Num 2) cv_op)
        (cv_presLang_empty_item
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 76)
              (cv.Pair (cv.Num 111)
                (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 51) (cv.Pair (cv.Num 50) (cv.Num 0)))))))))
        (cv_presLang_empty_item
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 76)
              (cv.Pair (cv.Num 111)
                (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 49) (cv.Pair (cv.Num 54) (cv.Num 0))))))))))
      (cv_if (cv_lt (cv.Num 0) cv_op)
        (cv_presLang_empty_item
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 76)
              (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 56) (cv.Num 0))))))))
        (cv_presLang_empty_item
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 76) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 100) (cv.Num 0)))))))))

/- HOL4: ∀cv_inst.
    cv_presLang_asm_inst_to_display cv_inst =
    cv_if (cv_ispair cv_inst)
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_inst))
         (cv_if (cv_lt (cv$Num 3) (cv_fst cv_inst))
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 70) (cv$Pair (cv$Num 80) (cv$Num 0))))
                     (cv$Pair (cv_presLang_asm_fp_to_display (cv_snd cv_inst)) (cv$Num 0)))))
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 0)
                  (cv$Pair
                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 77) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 109) (cv$Num 0)))))
                     (cv$Pair (cv_presLang_asm_memop_to_display (cv_fst (cv_snd cv_inst)))
                        (cv$Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd cv_inst))))
                           (cv$Pair (cv_presLang_asm_addr_to_display (cv_snd (cv_snd (cv_snd cv_inst)))) (cv$Num 0))))))))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_inst))
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 0)
                  (cv$Pair
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 65)
                           (cv$Pair (cv$Num 114)
                              (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 104) (cv$Num 0)))))))
                     (cv$Pair (cv_presLang_asm_arith_to_display (cv_snd cv_inst)) (cv$Num 0)))))
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 0)
                  (cv$Pair
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 67)
                           (cv$Pair (cv$Num 111)
                              (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 116) (cv$Num 0)))))))
                     (cv$Pair (cv_presLang_num_to_display (cv_fst (cv_snd cv_inst)))
                        (cv$Pair (cv_presLang_int_to_display (cv_snd (cv_snd cv_inst))) (cv$Num 0))))))))
      (cv_presLang_empty_item
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 83) (cv$Pair (cv$Num 107) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 112) (cv$Num 0))))))) -/
def cv_presLang_asm_inst_to_display (cv_inst : cv) : cv :=
  cv_if (cv_ispair cv_inst)
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_inst))
      (cv_if (cv_lt (cv.Num 3) (cv_fst cv_inst))
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 70) (cv.Pair (cv.Num 80) (cv.Num 0))))
              (cv.Pair (cv_presLang_asm_fp_to_display (cv_snd cv_inst)) (cv.Num 0)))))
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 77) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 109) (cv.Num 0)))))
              (cv.Pair (cv_presLang_asm_memop_to_display (cv_fst (cv_snd cv_inst)))
                (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd cv_inst))))
                  (cv.Pair (cv_presLang_asm_addr_to_display (cv_snd (cv_snd (cv_snd cv_inst)))) (cv.Num 0))))))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_inst))
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 65)
                  (cv.Pair (cv.Num 114)
                    (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 104) (cv.Num 0)))))))
              (cv.Pair (cv_presLang_asm_arith_to_display (cv_snd cv_inst)) (cv.Num 0)))))
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 67)
                  (cv.Pair (cv.Num 111)
                    (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 116) (cv.Num 0)))))))
              (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd cv_inst)))
                (cv.Pair (cv_presLang_int_to_display (cv_snd (cv_snd cv_inst))) (cv.Num 0))))))))
    (cv_presLang_empty_item
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 83) (cv.Pair (cv.Num 107) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 112) (cv.Num 0)))))))

/- HOL4: ∀cv_ns cv_v.
    cv_presLang_attach_name cv_ns cv_v =
    cv_if (cv_ispair cv_v)
      (let
         cv0 = cv_lookup (cv_snd cv_v) cv_ns
       in
         cv_if (cv_ispair cv0)
           (cv_mlstring_concat
              (cv$Pair (cv_snd cv0)
                 (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 64) (cv$Num 0)))
                    (cv$Pair (cv_mlint_num_to_str (cv_snd cv_v)) (cv$Num 0))))) (cv_mlint_num_to_str (cv_snd cv_v)))
      (cv$Pair (cv$Num 0)
         (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 101) (cv$Num 0)))))) -/
def cv_presLang_attach_name (cv_ns : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (let cv0 := cv_lookup (cv_snd cv_v) cv_ns;
    cv_if (cv_ispair cv0)
      (cv_mlstring_concat
        (cv.Pair (cv_snd cv0)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 64) (cv.Num 0)))
            (cv.Pair (cv_mlint_num_to_str (cv_snd cv_v)) (cv.Num 0)))))
      (cv_mlint_num_to_str (cv_snd cv_v)))
    (cv.Pair (cv.Num 0)
      (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 101) (cv.Num 0))))))

/- HOL4: ∀cv_v.
    cv_presLang_commas cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv_mlstring_strcat (cv_mlstring_strcat (cv_fst cv_v) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 44) (cv$Num 0))))
            (cv_presLang_commas (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))) (cv_fst cv_v))
      (cv$Pair (cv$Num 0) (cv$Num 0)) -/
def cv_presLang_commas (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv_mlstring_strcat (cv_mlstring_strcat (cv_fst cv_v) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 44) (cv.Num 0))))
        (cv_presLang_commas (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
      (cv_fst cv_v))
    (cv.Pair (cv.Num 0) (cv.Num 0))

/- HOL4: ∀cv_ns.
    cv_presLang_num_set_to_display cv_ns =
    cv$Pair (cv$Num 1)
      (cv_mlstring_concat
         (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 123) (cv$Num 0)))
            (cv$Pair (cv_presLang_commas (cv_MAP_num_to_str_MAP_FST_toSorte (cv_map_fst (cv_toSortedAList cv_ns))))
               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 125) (cv$Num 0))) (cv$Num 0))))) -/
def cv_presLang_num_set_to_display (cv_ns : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv_mlstring_concat
      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 123) (cv.Num 0)))
        (cv.Pair (cv_presLang_commas (cv_MAP_num_to_str_MAP_FST_toSorte (cv_map_fst (cv_toSortedAList cv_ns))))
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 125) (cv.Num 0))) (cv.Num 0)))))

/- HOL4: ∀cv_v.
    cv_presLang_num_sets_to_display cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair (cv$Num 2)
         (cv$Pair (cv_presLang_num_set_to_display (cv_fst cv_v))
            (cv$Pair (cv_presLang_num_set_to_display (cv_snd cv_v)) (cv$Num 0)))) (cv$Num 0) -/
def cv_presLang_num_sets_to_display (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv.Pair (cv.Num 2)
      (cv.Pair (cv_presLang_num_set_to_display (cv_fst cv_v))
        (cv.Pair (cv_presLang_num_set_to_display (cv_snd cv_v)) (cv.Num 0))))
    (cv.Num 0)

/- HOL4: ∀cv_name cv_xs.
    cv_presLang_separate_lines cv_name cv_xs = cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 1) cv_name) cv_xs) -/
def cv_presLang_separate_lines (cv_name : cv) (cv_xs : cv) : cv :=
  cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 1) cv_name) cv_xs)

/- HOL4: ∀cv_name cv_n.
    cv_presLang_item_with_word cv_name cv_n =
    cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair cv_name (cv$Pair (cv_presLang_word_to_display cv_n) (cv$Num 0)))) -/
def cv_presLang_item_with_word (cv_name : cv) (cv_n : cv) : cv :=
  cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair cv_name (cv.Pair (cv_presLang_word_to_display cv_n) (cv.Num 0))))

/- HOL4: ∀cv_st.
    cv_presLang_store_name_to_display cv_st =
    cv_if (cv_ispair cv_st)
      (cv_presLang_item_with_word
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 84) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 109) (cv$Pair (cv$Num 112) (cv$Num 0))))))
         (cv_snd cv_st))
      (cv_if (cv_lt (cv$Num 7) cv_st)
         (cv_if (cv_lt (cv$Num 11) cv_st)
            (cv_if (cv_lt (cv$Num 13) cv_st)
               (cv_if (cv_lt (cv$Num 14) cv_st)
                  (cv_if (cv_lt (cv$Num 15) cv_st)
                     (cv_presLang_empty_item
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 66)
                              (cv$Pair (cv$Num 105)
                                 (cv$Pair (cv$Num 116)
                                    (cv$Pair (cv$Num 109)
                                       (cv$Pair (cv$Num 97)
                                          (cv$Pair (cv$Num 112)
                                             (cv$Pair (cv$Num 66)
                                                (cv$Pair (cv$Num 117)
                                                   (cv$Pair (cv$Num 102)
                                                      (cv$Pair (cv$Num 102)
                                                         (cv$Pair (cv$Num 101)
                                                            (cv$Pair (cv$Num 114)
                                                               (cv$Pair (cv$Num 69)
                                                                  (cv$Pair (cv$Num 110)
                                                                     (cv$Pair (cv$Num 100) (cv$Num 0))))))))))))))))))
                     (cv_presLang_empty_item
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 66)
                              (cv$Pair (cv$Num 105)
                                 (cv$Pair (cv$Num 116)
                                    (cv$Pair (cv$Num 109)
                                       (cv$Pair (cv$Num 97)
                                          (cv$Pair (cv$Num 112)
                                             (cv$Pair (cv$Num 66)
                                                (cv$Pair (cv$Num 117)
                                                   (cv$Pair (cv$Num 102)
                                                      (cv$Pair (cv$Num 102)
                                                         (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 114) (cv$Num 0))))))))))))))))
                  (cv_presLang_empty_item
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 67)
                           (cv$Pair (cv$Num 111)
                              (cv$Pair (cv$Num 100)
                                 (cv$Pair (cv$Num 101)
                                    (cv$Pair (cv$Num 66)
                                       (cv$Pair (cv$Num 117)
                                          (cv$Pair (cv$Num 102)
                                             (cv$Pair (cv$Num 102)
                                                (cv$Pair (cv$Num 101)
                                                   (cv$Pair (cv$Num 114)
                                                      (cv$Pair (cv$Num 69)
                                                         (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 100) (cv$Num 0)))))))))))))))))
               (cv_if (cv_lt (cv$Num 12) cv_st)
                  (cv_presLang_empty_item
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 67)
                           (cv$Pair (cv$Num 111)
                              (cv$Pair (cv$Num 100)
                                 (cv$Pair (cv$Num 101)
                                    (cv$Pair (cv$Num 66)
                                       (cv$Pair (cv$Num 117)
                                          (cv$Pair (cv$Num 102)
                                             (cv$Pair (cv$Num 102)
                                                (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 114) (cv$Num 0)))))))))))))
                  (cv_presLang_empty_item
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 71)
                           (cv$Pair (cv$Num 101)
                              (cv$Pair (cv$Num 110)
                                 (cv$Pair (cv$Num 83)
                                    (cv$Pair (cv$Num 116)
                                       (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 116) (cv$Num 0)))))))))))))
            (cv_if (cv_lt (cv$Num 9) cv_st)
               (cv_if (cv_lt (cv$Num 10) cv_st)
                  (cv_presLang_empty_item
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 72)
                           (cv$Pair (cv$Num 97)
                              (cv$Pair (cv$Num 110)
                                 (cv$Pair (cv$Num 100)
                                    (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 114) (cv$Num 0))))))))))
                  (cv_presLang_empty_item
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 71)
                           (cv$Pair (cv$Num 108)
                              (cv$Pair (cv$Num 111)
                                 (cv$Pair (cv$Num 98)
                                    (cv$Pair (cv$Num 82)
                                       (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Num 0))))))))))))
               (cv_if (cv_lt (cv$Num 8) cv_st)
                  (cv_presLang_empty_item
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 71)
                           (cv$Pair (cv$Num 108)
                              (cv$Pair (cv$Num 111)
                                 (cv$Pair (cv$Num 98)
                                    (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 115) (cv$Num 0))))))))))
                  (cv_presLang_empty_item
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 65)
                           (cv$Pair (cv$Num 108)
                              (cv$Pair (cv$Num 108)
                                 (cv$Pair (cv$Num 111)
                                    (cv$Pair (cv$Num 99)
                                       (cv$Pair (cv$Num 83)
                                          (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 122) (cv$Pair (cv$Num 101) (cv$Num 0)))))))))))))))
         (cv_if (cv_lt (cv$Num 3) cv_st)
            (cv_if (cv_lt (cv$Num 5) cv_st)
               (cv_if (cv_lt (cv$Num 6) cv_st)
                  (cv_presLang_empty_item
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 79)
                           (cv$Pair (cv$Num 116)
                              (cv$Pair (cv$Num 104)
                                 (cv$Pair (cv$Num 101)
                                    (cv$Pair (cv$Num 114)
                                       (cv$Pair (cv$Num 72)
                                          (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 112) (cv$Num 0))))))))))))
                  (cv_presLang_empty_item
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 67)
                           (cv$Pair (cv$Num 117)
                              (cv$Pair (cv$Num 114)
                                 (cv$Pair (cv$Num 114)
                                    (cv$Pair (cv$Num 72)
                                       (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 112) (cv$Num 0))))))))))))
               (cv_if (cv_lt (cv$Num 4) cv_st)
                  (cv_presLang_empty_item
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 66)
                           (cv$Pair (cv$Num 105)
                              (cv$Pair (cv$Num 116)
                                 (cv$Pair (cv$Num 109)
                                    (cv$Pair (cv$Num 97)
                                       (cv$Pair (cv$Num 112)
                                          (cv$Pair (cv$Num 66)
                                             (cv$Pair (cv$Num 97)
                                                (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 101) (cv$Num 0)))))))))))))
                  (cv_presLang_empty_item
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 80)
                           (cv$Pair (cv$Num 114)
                              (cv$Pair (cv$Num 111)
                                 (cv$Pair (cv$Num 103)
                                    (cv$Pair (cv$Num 83)
                                       (cv$Pair (cv$Num 116)
                                          (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 116) (cv$Num 0))))))))))))))
            (cv_if (cv_lt (cv$Num 1) cv_st)
               (cv_if (cv_lt (cv$Num 2) cv_st)
                  (cv_presLang_empty_item
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 72)
                           (cv$Pair (cv$Num 101)
                              (cv$Pair (cv$Num 97)
                                 (cv$Pair (cv$Num 112)
                                    (cv$Pair (cv$Num 76)
                                       (cv$Pair (cv$Num 101)
                                          (cv$Pair (cv$Num 110)
                                             (cv$Pair (cv$Num 103)
                                                (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 104) (cv$Num 0)))))))))))))
                  (cv_presLang_empty_item
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 84)
                           (cv$Pair (cv$Num 114)
                              (cv$Pair (cv$Num 105)
                                 (cv$Pair (cv$Num 103)
                                    (cv$Pair (cv$Num 103)
                                       (cv$Pair (cv$Num 101)
                                          (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 71) (cv$Pair (cv$Num 67) (cv$Num 0)))))))))))))
               (cv_if (cv_lt (cv$Num 0) cv_st)
                  (cv_presLang_empty_item
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 69)
                           (cv$Pair (cv$Num 110)
                              (cv$Pair (cv$Num 100)
                                 (cv$Pair (cv$Num 79)
                                    (cv$Pair (cv$Num 102)
                                       (cv$Pair (cv$Num 72)
                                          (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 112) (cv$Num 0))))))))))))
                  (cv_presLang_empty_item
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 78)
                           (cv$Pair (cv$Num 101)
                              (cv$Pair (cv$Num 120)
                                 (cv$Pair (cv$Num 116)
                                    (cv$Pair (cv$Num 70)
                                       (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 101) (cv$Num 0))))))))))))))) -/
def cv_presLang_store_name_to_display (cv_st : cv) : cv :=
  cv_if (cv_ispair cv_st)
    (cv_presLang_item_with_word
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 84) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 112) (cv.Num 0))))))
      (cv_snd cv_st))
    (cv_if (cv_lt (cv.Num 7) cv_st)
      (cv_if (cv_lt (cv.Num 11) cv_st)
        (cv_if (cv_lt (cv.Num 13) cv_st)
          (cv_if (cv_lt (cv.Num 14) cv_st)
            (cv_if (cv_lt (cv.Num 15) cv_st)
              (cv_presLang_empty_item
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 66)
                    (cv.Pair (cv.Num 105)
                      (cv.Pair (cv.Num 116)
                        (cv.Pair (cv.Num 109)
                          (cv.Pair (cv.Num 97)
                            (cv.Pair (cv.Num 112)
                              (cv.Pair (cv.Num 66)
                                (cv.Pair (cv.Num 117)
                                  (cv.Pair (cv.Num 102)
                                    (cv.Pair (cv.Num 102)
                                      (cv.Pair (cv.Num 101)
                                        (cv.Pair (cv.Num 114)
                                          (cv.Pair (cv.Num 69)
                                            (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 100) (cv.Num 0))))))))))))))))))
              (cv_presLang_empty_item
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 66)
                    (cv.Pair (cv.Num 105)
                      (cv.Pair (cv.Num 116)
                        (cv.Pair (cv.Num 109)
                          (cv.Pair (cv.Num 97)
                            (cv.Pair (cv.Num 112)
                              (cv.Pair (cv.Num 66)
                                (cv.Pair (cv.Num 117)
                                  (cv.Pair (cv.Num 102)
                                    (cv.Pair (cv.Num 102)
                                      (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 114) (cv.Num 0))))))))))))))))
            (cv_presLang_empty_item
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 67)
                  (cv.Pair (cv.Num 111)
                    (cv.Pair (cv.Num 100)
                      (cv.Pair (cv.Num 101)
                        (cv.Pair (cv.Num 66)
                          (cv.Pair (cv.Num 117)
                            (cv.Pair (cv.Num 102)
                              (cv.Pair (cv.Num 102)
                                (cv.Pair (cv.Num 101)
                                  (cv.Pair (cv.Num 114)
                                    (cv.Pair (cv.Num 69)
                                      (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 100) (cv.Num 0)))))))))))))))))
          (cv_if (cv_lt (cv.Num 12) cv_st)
            (cv_presLang_empty_item
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 67)
                  (cv.Pair (cv.Num 111)
                    (cv.Pair (cv.Num 100)
                      (cv.Pair (cv.Num 101)
                        (cv.Pair (cv.Num 66)
                          (cv.Pair (cv.Num 117)
                            (cv.Pair (cv.Num 102)
                              (cv.Pair (cv.Num 102) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 114) (cv.Num 0)))))))))))))
            (cv_presLang_empty_item
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 71)
                  (cv.Pair (cv.Num 101)
                    (cv.Pair (cv.Num 110)
                      (cv.Pair (cv.Num 83)
                        (cv.Pair (cv.Num 116)
                          (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 116) (cv.Num 0)))))))))))))
        (cv_if (cv_lt (cv.Num 9) cv_st)
          (cv_if (cv_lt (cv.Num 10) cv_st)
            (cv_presLang_empty_item
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 72)
                  (cv.Pair (cv.Num 97)
                    (cv.Pair (cv.Num 110)
                      (cv.Pair (cv.Num 100)
                        (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 114) (cv.Num 0))))))))))
            (cv_presLang_empty_item
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 71)
                  (cv.Pair (cv.Num 108)
                    (cv.Pair (cv.Num 111)
                      (cv.Pair (cv.Num 98)
                        (cv.Pair (cv.Num 82)
                          (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Num 0))))))))))))
          (cv_if (cv_lt (cv.Num 8) cv_st)
            (cv_presLang_empty_item
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 71)
                  (cv.Pair (cv.Num 108)
                    (cv.Pair (cv.Num 111)
                      (cv.Pair (cv.Num 98)
                        (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 115) (cv.Num 0))))))))))
            (cv_presLang_empty_item
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 65)
                  (cv.Pair (cv.Num 108)
                    (cv.Pair (cv.Num 108)
                      (cv.Pair (cv.Num 111)
                        (cv.Pair (cv.Num 99)
                          (cv.Pair (cv.Num 83)
                            (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 122) (cv.Pair (cv.Num 101) (cv.Num 0)))))))))))))))
      (cv_if (cv_lt (cv.Num 3) cv_st)
        (cv_if (cv_lt (cv.Num 5) cv_st)
          (cv_if (cv_lt (cv.Num 6) cv_st)
            (cv_presLang_empty_item
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 79)
                  (cv.Pair (cv.Num 116)
                    (cv.Pair (cv.Num 104)
                      (cv.Pair (cv.Num 101)
                        (cv.Pair (cv.Num 114)
                          (cv.Pair (cv.Num 72)
                            (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 112) (cv.Num 0))))))))))))
            (cv_presLang_empty_item
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 67)
                  (cv.Pair (cv.Num 117)
                    (cv.Pair (cv.Num 114)
                      (cv.Pair (cv.Num 114)
                        (cv.Pair (cv.Num 72)
                          (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 112) (cv.Num 0))))))))))))
          (cv_if (cv_lt (cv.Num 4) cv_st)
            (cv_presLang_empty_item
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 66)
                  (cv.Pair (cv.Num 105)
                    (cv.Pair (cv.Num 116)
                      (cv.Pair (cv.Num 109)
                        (cv.Pair (cv.Num 97)
                          (cv.Pair (cv.Num 112)
                            (cv.Pair (cv.Num 66)
                              (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 101) (cv.Num 0)))))))))))))
            (cv_presLang_empty_item
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 80)
                  (cv.Pair (cv.Num 114)
                    (cv.Pair (cv.Num 111)
                      (cv.Pair (cv.Num 103)
                        (cv.Pair (cv.Num 83)
                          (cv.Pair (cv.Num 116)
                            (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 116) (cv.Num 0))))))))))))))
        (cv_if (cv_lt (cv.Num 1) cv_st)
          (cv_if (cv_lt (cv.Num 2) cv_st)
            (cv_presLang_empty_item
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 72)
                  (cv.Pair (cv.Num 101)
                    (cv.Pair (cv.Num 97)
                      (cv.Pair (cv.Num 112)
                        (cv.Pair (cv.Num 76)
                          (cv.Pair (cv.Num 101)
                            (cv.Pair (cv.Num 110)
                              (cv.Pair (cv.Num 103) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 104) (cv.Num 0)))))))))))))
            (cv_presLang_empty_item
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 84)
                  (cv.Pair (cv.Num 114)
                    (cv.Pair (cv.Num 105)
                      (cv.Pair (cv.Num 103)
                        (cv.Pair (cv.Num 103)
                          (cv.Pair (cv.Num 101)
                            (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 71) (cv.Pair (cv.Num 67) (cv.Num 0)))))))))))))
          (cv_if (cv_lt (cv.Num 0) cv_st)
            (cv_presLang_empty_item
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 69)
                  (cv.Pair (cv.Num 110)
                    (cv.Pair (cv.Num 100)
                      (cv.Pair (cv.Num 79)
                        (cv.Pair (cv.Num 102)
                          (cv.Pair (cv.Num 72)
                            (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 112) (cv.Num 0))))))))))))
            (cv_presLang_empty_item
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 78)
                  (cv.Pair (cv.Num 101)
                    (cv.Pair (cv.Num 120)
                      (cv.Pair (cv.Num 116)
                        (cv.Pair (cv.Num 70)
                          (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 101) (cv.Num 0)))))))))))))))

/- HOL4: (∀cv_v.
     cv_presLang_word_exp_to_display cv_v =
     cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Num 0)
                   (cv$Pair
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv$Num 83)
                            (cv$Pair (cv$Num 104)
                               (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 102) (cv$Pair (cv$Num 116) (cv$Num 0)))))))
                      (cv$Pair (cv_presLang_shift_to_display (cv_fst (cv_snd cv_v)))
                         (cv$Pair (cv_presLang_word_exp_to_display (cv_fst (cv_snd (cv_snd cv_v))))
                            (cv$Pair (cv_presLang_word_exp_to_display (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)))))))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 79) (cv$Pair (cv$Num 112) (cv$Num 0))))
                      (cv$Pair (cv_presLang_asm_binop_to_display (cv_fst (cv_snd cv_v)))
                         (cv_presLang_word_exp_to_display_list (cv_snd (cv_snd cv_v))))))))
          (cv$Pair (cv$Num 0)
             (cv$Pair (cv$Num 0)
                (cv$Pair
                   (cv$Pair (cv$Num 0)
                      (cv$Pair (cv$Num 77)
                         (cv$Pair (cv$Num 101)
                            (cv$Pair (cv$Num 109)
                               (cv$Pair (cv$Num 76)
                                  (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 100) (cv$Num 0)))))))))
                   (cv$Pair (cv_presLang_word_exp_to_display (cv_snd cv_v)) (cv$Num 0))))))
       (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Num 0)
                   (cv$Pair
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv$Num 76)
                            (cv$Pair (cv$Num 111)
                               (cv$Pair (cv$Num 111)
                                  (cv$Pair (cv$Num 107) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 112) (cv$Num 0))))))))
                      (cv$Pair (cv_presLang_store_name_to_display (cv_snd cv_v)) (cv$Num 0)))))
             (cv_presLang_item_with_num
                (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 86) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 114) (cv$Num 0)))))
                (cv_snd cv_v)))
          (cv_if (cv_ispair cv_v)
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Num 0)
                   (cv$Pair
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv$Num 67)
                            (cv$Pair (cv$Num 111)
                               (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 116) (cv$Num 0)))))))
                      (cv$Pair (cv_presLang_int_to_display (cv_snd cv_v)) (cv$Num 0))))) (cv$Num 0)))) ∧
  ∀cv_v.
    cv_presLang_word_exp_to_display_list cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair (cv_presLang_word_exp_to_display (cv_fst cv_v)) (cv_presLang_word_exp_to_display_list (cv_snd cv_v)))
      (cv$Num 0) -/
mutual
def cv_presLang_word_exp_to_display : cv → cv
  | cv_v =>
    if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
          cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 83)
                    (cv.Pair (cv.Num 104)
                      (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 102) (cv.Pair (cv.Num 116) (cv.Num 0)))))))
                (cv.Pair (cv_presLang_shift_to_display (cv_fst (cv_snd cv_v)))
                  (cv.Pair (cv_presLang_word_exp_to_display (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_presLang_word_exp_to_display (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))))))
        else
          cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 79) (cv.Pair (cv.Num 112) (cv.Num 0))))
                (cv.Pair (cv_presLang_asm_binop_to_display (cv_fst (cv_snd cv_v)))
                  (cv_presLang_word_exp_to_display_list (cv_snd (cv_snd cv_v))))))
      else
        cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 77)
                  (cv.Pair (cv.Num 101)
                    (cv.Pair (cv.Num 109)
                      (cv.Pair (cv.Num 76)
                        (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 100) (cv.Num 0)))))))))
              (cv.Pair (cv_presLang_word_exp_to_display (cv_snd cv_v)) (cv.Num 0))))
    else
      cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 76)
                    (cv.Pair (cv.Num 111)
                      (cv.Pair (cv.Num 111)
                        (cv.Pair (cv.Num 107) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 112) (cv.Num 0))))))))
                (cv.Pair (cv_presLang_store_name_to_display (cv_snd cv_v)) (cv.Num 0)))))
          (cv_presLang_item_with_num
            (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 86) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 114) (cv.Num 0)))))
            (cv_snd cv_v)))
        (cv_if (cv_ispair cv_v)
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 67)
                    (cv.Pair (cv.Num 111)
                      (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 116) (cv.Num 0)))))))
                (cv.Pair (cv_presLang_int_to_display (cv_snd cv_v)) (cv.Num 0)))))
          (cv.Num 0))
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_presLang_word_exp_to_display_list : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      cv.Pair (cv_presLang_word_exp_to_display (cv_fst cv_v)) (cv_presLang_word_exp_to_display_list (cv_snd cv_v))
    else cv.Num 0
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: (∀cv_v0 cv_v cv_ns.
     cv_presLang_word_prog_to_display cv_v0 cv_ns cv_v =
     (let
        cv0 = cv$Pair cv_v0 cv_v
      in
        cv_if (cv_ispair cv0)
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv0))
             (let
                cv1 = cv_sub (cv_fst cv0) (cv$Num 1)
              in
                cv_if (cv_ispair (cv_snd cv0))
                  (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_snd cv0)))
                     (cv_if (cv_lt (cv$Num 19) (cv_fst (cv_snd cv0)))
                        (cv_if (cv_lt (cv$Num 22) (cv_fst (cv_snd cv0)))
                           (cv_if (cv_lt (cv$Num 23) (cv_fst (cv_snd cv0)))
                              (cv_if (cv_lt (cv$Num 24) (cv_fst (cv_snd cv0)))
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 112)
                                                (cv$Pair (cv$Num 116)
                                                   (cv$Pair (cv$Num 114)
                                                      (cv$Pair (cv$Num 95)
                                                         (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 113) (cv$Num 0))))))))
                                          (cv$Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd cv0))))
                                             (cv$Pair
                                                (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                                                (cv$Pair
                                                   (cv_presLang_num_to_display
                                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                                   (cv$Pair
                                                      (cv_presLang_int_to_display
                                                         (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                                      (cv$Pair
                                                         (cv_presLang_int_to_display
                                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                                         (cv$Num 0)))))))))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 115)
                                                (cv$Pair (cv$Num 104)
                                                   (cv$Pair (cv$Num 97)
                                                      (cv$Pair (cv$Num 114)
                                                         (cv$Pair (cv$Num 101)
                                                            (cv$Pair (cv$Num 95)
                                                               (cv$Pair (cv$Num 109)
                                                                  (cv$Pair (cv$Num 101)
                                                                     (cv$Pair (cv$Num 109) (cv$Num 0))))))))))))
                                       (cv$Pair (cv_presLang_asm_memop_to_display (cv_fst (cv_snd (cv_snd cv0))))
                                          (cv$Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                                             (cv$Pair
                                                (cv_presLang_word_exp_to_display (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                                (cv$Num 0)))))))
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 102) (cv$Pair (cv$Num 102) (cv$Pair (cv$Num 105) (cv$Num 0)))))
                                       (cv_APPEND
                                          (cv$Pair (cv_presLang_string_imp (cv_fst (cv_snd (cv_snd cv0))))
                                             (cv_MAP_num_to_display
                                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                                         (cv$Pair
                                                            (cv_fst
                                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                                            (cv$Num 0)))))))
                                          (cv$Pair
                                             (cv_presLang_num_sets_to_display
                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                                             (cv$Num 0)))))))
                           (cv_if (cv_lt (cv$Num 20) (cv_fst (cv_snd cv0)))
                              (cv_if (cv_lt (cv$Num 21) (cv_fst (cv_snd cv0)))
                                 (cv_presLang_item_with_nums
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 100)
                                          (cv$Pair (cv$Num 97)
                                             (cv$Pair (cv$Num 116)
                                                (cv$Pair (cv$Num 97)
                                                   (cv$Pair (cv$Num 95)
                                                      (cv$Pair (cv$Num 98)
                                                         (cv$Pair (cv$Num 117)
                                                            (cv$Pair (cv$Num 102)
                                                               (cv$Pair (cv$Num 102)
                                                                  (cv$Pair (cv$Num 101)
                                                                     (cv$Pair (cv$Num 114)
                                                                        (cv$Pair (cv$Num 95)
                                                                           (cv$Pair (cv$Num 119)
                                                                              (cv$Pair (cv$Num 114)
                                                                                 (cv$Pair (cv$Num 105)
                                                                                    (cv$Pair (cv$Num 116)
                                                                                       (cv$Pair (cv$Num 101) (cv$Num 0)))))))))))))))))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                       (cv$Pair (cv_snd (cv_snd (cv_snd cv0))) (cv$Num 0))))
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 105)
                                                (cv$Pair (cv$Num 110)
                                                   (cv$Pair (cv$Num 115)
                                                      (cv$Pair (cv$Num 116)
                                                         (cv$Pair (cv$Num 97)
                                                            (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 108) (cv$Num 0)))))))))
                                          (cv_APPEND
                                             (cv_MAP_num_to_display
                                                (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                                         (cv$Pair
                                                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                                            (cv$Pair
                                                               (cv_fst
                                                                  (cv_snd
                                                                     (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                                               (cv$Num 0)))))))
                                             (cv$Pair
                                                (cv_presLang_num_sets_to_display
                                                   (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                                                (cv$Num 0)))))))
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 108)
                                             (cv$Pair (cv$Num 111)
                                                (cv$Pair (cv$Num 99)
                                                   (cv$Pair (cv$Num 95)
                                                      (cv$Pair (cv$Num 118)
                                                         (cv$Pair (cv$Num 97)
                                                            (cv$Pair (cv$Num 108)
                                                               (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 101) (cv$Num 0)))))))))))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 1)
                                             (cv_presLang_attach_name cv_ns
                                                (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_snd cv0))))))
                                          (cv$Pair (cv_presLang_num_to_display (cv_snd (cv_snd (cv_snd cv0))))
                                             (cv$Num 0))))))))
                        (cv_if (cv_lt (cv$Num 15) (cv_fst (cv_snd cv0)))
                           (cv_if (cv_lt (cv$Num 16) (cv_fst (cv_snd cv0)))
                              (cv_if (cv_lt (cv$Num 17) (cv_fst (cv_snd cv0)))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 58) (cv$Pair (cv$Num 61) (cv$Num 0)))))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 67)
                                                      (cv$Pair (cv$Num 117)
                                                         (cv$Pair (cv$Num 114)
                                                            (cv$Pair (cv$Num 114)
                                                               (cv$Pair (cv$Num 72)
                                                                  (cv$Pair (cv$Num 101)
                                                                     (cv$Pair (cv$Num 97)
                                                                        (cv$Pair (cv$Num 112) (cv$Num 0)))))))))))
                                             (cv$Pair (cv_presLang_asm_binop_to_display (cv_fst (cv_snd (cv_snd cv0))))
                                                (cv$Pair
                                                   (cv_presLang_num_to_display (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                                   (cv$Num 0)))))))
                                 (cv_presLang_item_with_num
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 99)
                                          (cv$Pair (cv$Num 111)
                                             (cv$Pair (cv$Num 110)
                                                (cv$Pair (cv$Num 116)
                                                   (cv$Pair (cv$Num 105)
                                                      (cv$Pair (cv$Num 110)
                                                         (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 101) (cv$Num 0))))))))))
                                    (cv_snd (cv_snd cv0))))
                              (cv_presLang_item_with_num
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 98)
                                       (cv$Pair (cv$Num 114)
                                          (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 107) (cv$Num 0)))))))
                                 (cv_snd (cv_snd cv0))))
                           (cv_if (cv_lt (cv$Num 13) (cv_fst (cv_snd cv0)))
                              (cv_if (cv_lt (cv$Num 14) (cv_fst (cv_snd cv0)))
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 114)
                                                (cv$Pair (cv$Num 101)
                                                   (cv$Pair (cv$Num 116)
                                                      (cv$Pair (cv$Num 117)
                                                         (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 110) (cv$Num 0))))))))
                                          (cv$Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd cv0))))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 2)
                                                   (cv_MAP_num_to_display (cv_snd (cv_snd (cv_snd cv0))))) (cv$Num 0))))))
                                 (cv_presLang_item_with_num
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 114)
                                          (cv$Pair (cv$Num 97)
                                             (cv$Pair (cv$Num 105)
                                                (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 101) (cv$Num 0)))))))
                                    (cv_snd (cv_snd cv0))))
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 115)
                                             (cv$Pair (cv$Num 116)
                                                (cv$Pair (cv$Num 111)
                                                   (cv$Pair (cv$Num 114)
                                                      (cv$Pair (cv$Num 101)
                                                         (cv$Pair (cv$Num 95)
                                                            (cv$Pair (cv$Num 99)
                                                               (cv$Pair (cv$Num 111)
                                                                  (cv$Pair (cv$Num 110)
                                                                     (cv$Pair (cv$Num 115)
                                                                        (cv$Pair (cv$Num 116)
                                                                           (cv$Pair (cv$Num 115) (cv$Num 0))))))))))))))
                                       (cv$Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd cv0))))
                                          (cv$Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                                             (cv$Pair
                                                (cv_presLang_num_to_display
                                                   (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                                (cv$Pair
                                                   (cv_presLang_num_to_display
                                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 2)
                                                         (cv_presLang_ws_to_display
                                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                                                      (cv$Num 0))))))))))))
                     (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv0)))
                        (cv_if (cv_lt (cv$Num 9) (cv_fst (cv_snd cv0)))
                           (cv_if (cv_lt (cv$Num 10) (cv_fst (cv_snd cv0)))
                              (cv_if (cv_lt (cv$Num 11) (cv_fst (cv_snd cv0)))
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 97)
                                                (cv$Pair (cv$Num 108)
                                                   (cv$Pair (cv$Num 108)
                                                      (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 99) (cv$Num 0)))))))
                                          (cv$Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd cv0))))
                                             (cv$Pair (cv_presLang_num_sets_to_display (cv_snd (cv_snd (cv_snd cv0))))
                                                (cv$Num 0))))))
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 76)
                                                (cv$Pair (cv$Num 111)
                                                   (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 112) (cv$Num 0))))))
                                          (cv$Pair (cv_presLang_num_set_to_display (cv_fst (cv_snd (cv_snd cv0))))
                                             (cv$Pair
                                                (cv_presLang_word_prog_to_display cv1 cv_ns
                                                   (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                                                (cv$Pair
                                                   (cv_presLang_num_set_to_display
                                                      (cv_snd (cv_snd (cv_snd (cv_snd cv0))))) (cv$Num 0))))))))
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 102) (cv$Num 0))))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 2)
                                             (cv$Pair (cv_presLang_asm_cmp_to_display (cv_fst (cv_snd (cv_snd cv0))))
                                                (cv$Pair
                                                   (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                                                   (cv$Pair
                                                      (cv_presLang_asm_reg_imm_to_display
                                                         (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))) (cv$Num 0)))))
                                          (cv$Pair
                                             (cv_presLang_word_prog_to_display cv1 cv_ns
                                                (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                             (cv$Pair
                                                (cv_presLang_word_prog_to_display cv1 cv_ns
                                                   (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))) (cv$Num 0))))))))
                           (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv0)))
                              (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_snd cv0)))
                                 (let
                                    cv2 =
                                      cv_misc_append
                                        (cv$Pair (cv$Num 1)
                                           (cv$Pair (cv_presLang_word_seqs (cv_fst (cv_snd (cv_snd cv0))))
                                              (cv_presLang_word_seqs (cv_snd (cv_snd (cv_snd cv0))))))
                                  in
                                    cv_presLang_separate_lines
                                      (cv$Pair (cv$Num 0)
                                         (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 113) (cv$Num 0)))))
                                      (cv_presLang_word_prog_to_display_list cv1 cv_ns cv2))
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 99)
                                                (cv$Pair (cv$Num 97)
                                                   (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 108) (cv$Num 0))))))
                                          (cv$Pair
                                             (cv_presLang_word_prog_to_display_ret cv1 cv_ns
                                                (cv_fst (cv_snd (cv_snd cv0))))
                                             (cv$Pair
                                                (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair (cv$Num 115)
                                                                  (cv$Pair (cv$Num 111)
                                                                     (cv$Pair (cv$Num 109)
                                                                        (cv$Pair (cv$Num 101) (cv$Num 0))))))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv_presLang_attach_name cv_ns
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv0))))))))
                                                               (cv$Num 0)))))
                                                   (cv_presLang_empty_item
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Num 110)
                                                            (cv$Pair (cv$Num 111)
                                                               (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 101) (cv$Num 0))))))))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 2)
                                                      (cv_MAP_num_to_display
                                                         (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                                   (cv$Pair
                                                      (cv_presLang_word_prog_to_display_handler cv1 cv_ns
                                                         (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))) (cv$Num 0)))))))))
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 109)
                                             (cv$Pair (cv$Num 117)
                                                (cv$Pair (cv$Num 115)
                                                   (cv$Pair (cv$Num 116)
                                                      (cv$Pair (cv$Num 95)
                                                         (cv$Pair (cv$Num 116)
                                                            (cv$Pair (cv$Num 101)
                                                               (cv$Pair (cv$Num 114)
                                                                  (cv$Pair (cv$Num 109)
                                                                     (cv$Pair (cv$Num 105)
                                                                        (cv$Pair (cv$Num 110)
                                                                           (cv$Pair (cv$Num 97)
                                                                              (cv$Pair (cv$Num 116)
                                                                                 (cv$Pair (cv$Num 101) (cv$Num 0))))))))))))))))
                                       (cv$Pair (cv_presLang_word_prog_to_display cv1 cv_ns (cv_snd (cv_snd cv0)))
                                          (cv$Num 0)))))))
                        (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv0)))
                           (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv0)))
                              (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv0)))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 109)
                                                (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 109) (cv$Num 0))))))
                                       (cv$Pair (cv_presLang_word_exp_to_display (cv_fst (cv_snd (cv_snd cv0))))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 58) (cv$Pair (cv$Num 61) (cv$Num 0)))))
                                             (cv$Pair (cv_presLang_num_to_display (cv_snd (cv_snd (cv_snd cv0))))
                                                (cv$Num 0))))))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv_presLang_store_name_to_display (cv_fst (cv_snd (cv_snd cv0))))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 60) (cv$Pair (cv$Num 45) (cv$Num 0)))))
                                          (cv$Pair (cv_presLang_word_exp_to_display (cv_snd (cv_snd (cv_snd cv0))))
                                             (cv$Num 0))))))
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd cv0))))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 60) (cv$Pair (cv$Num 45) (cv$Num 0)))))
                                       (cv$Pair (cv_presLang_store_name_to_display (cv_snd (cv_snd (cv_snd cv0))))
                                          (cv$Num 0))))))
                           (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv0)))
                              (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv0)))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd cv0))))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 58) (cv$Pair (cv$Num 61) (cv$Num 0)))))
                                          (cv$Pair (cv_presLang_word_exp_to_display (cv_snd (cv_snd (cv_snd cv0))))
                                             (cv$Num 0)))))
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 105)
                                                (cv$Pair (cv$Num 110)
                                                   (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 116) (cv$Num 0))))))
                                          (cv$Pair (cv_presLang_asm_inst_to_display (cv_snd (cv_snd cv0))) (cv$Num 0))))))
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 109)
                                             (cv$Pair (cv$Num 111)
                                                (cv$Pair (cv$Num 118) (cv$Pair (cv$Num 101) (cv$Num 0))))))
                                       (cv$Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd cv0))))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 2)
                                                (cv_MAP_lam_pair_CASE_lam_lam_Tupl_1 (cv_snd (cv_snd (cv_snd cv0)))))
                                             (cv$Num 0))))))))))
                  (cv_if (cv_lt (cv$Num 0) (cv_snd cv0))
                     (cv_presLang_empty_item
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 116)
                              (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 99) (cv$Pair (cv$Num 107) (cv$Num 0)))))))
                     (cv_presLang_empty_item
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 115)
                              (cv$Pair (cv$Num 107) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 112) (cv$Num 0)))))))))
             (cv_presLang_empty_item
                (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 46) (cv$Pair (cv$Num 46) (cv$Pair (cv$Num 46) (cv$Num 0)))))))
          (cv$Num 0))) ∧
  (∀cv_v cv_ns cv_k.
     cv_presLang_word_prog_to_display_list cv_k cv_ns cv_v =
     cv_if (cv_ispair cv_v)
       (cv_if (cv_lt (cv$Num 0) cv_k)
          (let
             cv0 = cv_sub cv_k (cv$Num 1)
           in
             cv$Pair (cv_presLang_word_prog_to_display cv0 cv_ns (cv_fst cv_v))
               (cv_presLang_word_prog_to_display_list cv0 cv_ns (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0)) ∧
  (∀cv_v cv_ns cv_k.
     cv_presLang_word_prog_to_display_ret cv_k cv_ns cv_v =
     cv_if (cv_ispair cv_v)
       (cv_if (cv_ispair (cv_snd cv_v))
          (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
             (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                   (cv_if (cv_lt (cv$Num 0) cv_k)
                      (let
                         cv0 = cv_sub cv_k (cv$Num 1)
                       in
                         cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 114)
                                       (cv$Pair (cv$Num 101)
                                          (cv$Pair (cv$Num 116)
                                             (cv$Pair (cv$Num 117)
                                                (cv$Pair (cv$Num 114)
                                                   (cv$Pair (cv$Num 110)
                                                      (cv$Pair (cv$Num 105)
                                                         (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 103) (cv$Num 0)))))))))))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Pair (cv$Num 2) (cv_MAP_num_to_display (cv_fst (cv_snd cv_v))))
                                          (cv$Pair (cv_presLang_num_sets_to_display (cv_fst (cv_snd (cv_snd cv_v))))
                                             (cv$Pair
                                                (cv_presLang_word_prog_to_display cv0 cv_ns
                                                   (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 1)
                                                      (cv_presLang_attach_name cv_ns
                                                         (cv$Pair (cv$Num 1)
                                                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                                   (cv$Pair
                                                      (cv_presLang_num_to_display
                                                         (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)))))))
                                    (cv$Num 0)))))
                      (cv_presLang_empty_item
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 46) (cv$Pair (cv$Num 46) (cv$Pair (cv$Num 46) (cv$Num 0))))))) (cv$Num 0))
                (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
       (cv_presLang_empty_item
          (cv$Pair (cv$Num 0)
             (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 108) (cv$Num 0)))))))) ∧
  ∀cv_v cv_ns cv_k.
    cv_presLang_word_prog_to_display_handler cv_k cv_ns cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
               (cv_if (cv_lt (cv$Num 0) cv_k)
                  (let
                     cv0 = cv_sub cv_k (cv$Num 1)
                   in
                     cv$Pair (cv$Num 0)
                       (cv$Pair (cv$Num 0)
                          (cv$Pair
                             (cv$Pair (cv$Num 0)
                                (cv$Pair (cv$Num 104)
                                   (cv$Pair (cv$Num 97)
                                      (cv$Pair (cv$Num 110)
                                         (cv$Pair (cv$Num 100)
                                            (cv$Pair (cv$Num 108)
                                               (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 114) (cv$Num 0)))))))))
                             (cv$Pair
                                (cv$Pair (cv$Num 2)
                                   (cv$Pair (cv_presLang_num_to_display (cv_fst (cv_snd cv_v)))
                                      (cv$Pair
                                         (cv_presLang_word_prog_to_display cv0 cv_ns (cv_fst (cv_snd (cv_snd cv_v))))
                                         (cv$Pair
                                            (cv$Pair (cv$Num 1)
                                               (cv_presLang_attach_name cv_ns
                                                  (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))
                                            (cv$Pair
                                               (cv_presLang_num_to_display (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                               (cv$Num 0)))))) (cv$Num 0)))))
                  (cv_presLang_empty_item
                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 46) (cv$Pair (cv$Num 46) (cv$Pair (cv$Num 46) (cv$Num 0)))))))
               (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
      (cv_presLang_empty_item
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 110)
               (cv$Pair (cv$Num 111)
                  (cv$Pair (cv$Num 95)
                     (cv$Pair (cv$Num 104)
                        (cv$Pair (cv$Num 97)
                           (cv$Pair (cv$Num 110)
                              (cv$Pair (cv$Num 100)
                                 (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 114) (cv$Num 0))))))))))))) -/
mutual
def cv_presLang_word_prog_to_display (cv_v0 : cv) (cv_ns : cv) (cv_v : cv) : cv :=
  let cv0 := cv.Pair cv_v0 cv_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv0))
      (let cv1 := cv_sub (cv_fst cv0) (cv.Num 1);
      cv_if (cv_ispair (cv_snd cv0))
        (cv_if (cv_lt (cv.Num 12) (cv_fst (cv_snd cv0)))
          (cv_if (cv_lt (cv.Num 19) (cv_fst (cv_snd cv0)))
            (cv_if (cv_lt (cv.Num 22) (cv_fst (cv_snd cv0)))
              (cv_if (cv_lt (cv.Num 23) (cv_fst (cv_snd cv0)))
                (cv_if (cv_lt (cv.Num 24) (cv_fst (cv_snd cv0)))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 112)
                            (cv.Pair (cv.Num 116)
                              (cv.Pair (cv.Num 114)
                                (cv.Pair (cv.Num 95) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 113) (cv.Num 0))))))))
                        (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd cv0))))
                          (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                            (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                              (cv.Pair
                                (cv_presLang_int_to_display (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                (cv.Pair
                                  (cv_presLang_int_to_display (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                  (cv.Num 0)))))))))
                  (cv.Pair (cv.Num 2)
                    (cv.Pair
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 115)
                            (cv.Pair (cv.Num 104)
                              (cv.Pair (cv.Num 97)
                                (cv.Pair (cv.Num 114)
                                  (cv.Pair (cv.Num 101)
                                    (cv.Pair (cv.Num 95)
                                      (cv.Pair (cv.Num 109)
                                        (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 109) (cv.Num 0))))))))))))
                      (cv.Pair (cv_presLang_asm_memop_to_display (cv_fst (cv_snd (cv_snd cv0))))
                        (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                          (cv.Pair (cv_presLang_word_exp_to_display (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                            (cv.Num 0)))))))
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 102) (cv.Pair (cv.Num 102) (cv.Pair (cv.Num 105) (cv.Num 0)))))
                      (cv_APPEND
                        (cv.Pair (cv_presLang_string_imp (cv_fst (cv_snd (cv_snd cv0))))
                          (cv_MAP_num_to_display
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                    (cv.Num 0)))))))
                        (cv.Pair
                          (cv_presLang_num_sets_to_display
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                          (cv.Num 0)))))))
              (cv_if (cv_lt (cv.Num 20) (cv_fst (cv_snd cv0)))
                (cv_if (cv_lt (cv.Num 21) (cv_fst (cv_snd cv0)))
                  (cv_presLang_item_with_nums
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 100)
                        (cv.Pair (cv.Num 97)
                          (cv.Pair (cv.Num 116)
                            (cv.Pair (cv.Num 97)
                              (cv.Pair (cv.Num 95)
                                (cv.Pair (cv.Num 98)
                                  (cv.Pair (cv.Num 117)
                                    (cv.Pair (cv.Num 102)
                                      (cv.Pair (cv.Num 102)
                                        (cv.Pair (cv.Num 101)
                                          (cv.Pair (cv.Num 114)
                                            (cv.Pair (cv.Num 95)
                                              (cv.Pair (cv.Num 119)
                                                (cv.Pair (cv.Num 114)
                                                  (cv.Pair (cv.Num 105)
                                                    (cv.Pair (cv.Num 116)
                                                      (cv.Pair (cv.Num 101) (cv.Num 0)))))))))))))))))))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv0))) (cv.Pair (cv_snd (cv_snd (cv_snd cv0))) (cv.Num 0))))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 105)
                            (cv.Pair (cv.Num 110)
                              (cv.Pair (cv.Num 115)
                                (cv.Pair (cv.Num 116)
                                  (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 108) (cv.Num 0)))))))))
                        (cv_APPEND
                          (cv_MAP_num_to_display
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                      (cv.Num 0)))))))
                          (cv.Pair
                            (cv_presLang_num_sets_to_display
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                            (cv.Num 0)))))))
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 108)
                          (cv.Pair (cv.Num 111)
                            (cv.Pair (cv.Num 99)
                              (cv.Pair (cv.Num 95)
                                (cv.Pair (cv.Num 118)
                                  (cv.Pair (cv.Num 97)
                                    (cv.Pair (cv.Num 108)
                                      (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 101) (cv.Num 0)))))))))))
                      (cv.Pair
                        (cv.Pair (cv.Num 1)
                          (cv_presLang_attach_name cv_ns (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_snd cv0))))))
                        (cv.Pair (cv_presLang_num_to_display (cv_snd (cv_snd (cv_snd cv0)))) (cv.Num 0))))))))
            (cv_if (cv_lt (cv.Num 15) (cv_fst (cv_snd cv0)))
              (cv_if (cv_lt (cv.Num 16) (cv_fst (cv_snd cv0)))
                (cv_if (cv_lt (cv.Num 17) (cv_fst (cv_snd cv0)))
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                      (cv.Pair
                        (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 58) (cv.Pair (cv.Num 61) (cv.Num 0)))))
                        (cv.Pair
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Num 67)
                                (cv.Pair (cv.Num 117)
                                  (cv.Pair (cv.Num 114)
                                    (cv.Pair (cv.Num 114)
                                      (cv.Pair (cv.Num 72)
                                        (cv.Pair (cv.Num 101)
                                          (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 112) (cv.Num 0)))))))))))
                          (cv.Pair (cv_presLang_asm_binop_to_display (cv_fst (cv_snd (cv_snd cv0))))
                            (cv.Pair (cv_presLang_num_to_display (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                              (cv.Num 0)))))))
                  (cv_presLang_item_with_num
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 99)
                        (cv.Pair (cv.Num 111)
                          (cv.Pair (cv.Num 110)
                            (cv.Pair (cv.Num 116)
                              (cv.Pair (cv.Num 105)
                                (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))
                    (cv_snd (cv_snd cv0))))
                (cv_presLang_item_with_num
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 98)
                      (cv.Pair (cv.Num 114)
                        (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 107) (cv.Num 0)))))))
                  (cv_snd (cv_snd cv0))))
              (cv_if (cv_lt (cv.Num 13) (cv_fst (cv_snd cv0)))
                (cv_if (cv_lt (cv.Num 14) (cv_fst (cv_snd cv0)))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 114)
                            (cv.Pair (cv.Num 101)
                              (cv.Pair (cv.Num 116)
                                (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 110) (cv.Num 0))))))))
                        (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd cv0))))
                          (cv.Pair (cv.Pair (cv.Num 2) (cv_MAP_num_to_display (cv_snd (cv_snd (cv_snd cv0)))))
                            (cv.Num 0))))))
                  (cv_presLang_item_with_num
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 114)
                        (cv.Pair (cv.Num 97)
                          (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 101) (cv.Num 0)))))))
                    (cv_snd (cv_snd cv0))))
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 115)
                          (cv.Pair (cv.Num 116)
                            (cv.Pair (cv.Num 111)
                              (cv.Pair (cv.Num 114)
                                (cv.Pair (cv.Num 101)
                                  (cv.Pair (cv.Num 95)
                                    (cv.Pair (cv.Num 99)
                                      (cv.Pair (cv.Num 111)
                                        (cv.Pair (cv.Num 110)
                                          (cv.Pair (cv.Num 115)
                                            (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 115) (cv.Num 0))))))))))))))
                      (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd cv0))))
                        (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                          (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                            (cv.Pair
                              (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                              (cv.Pair
                                (cv.Pair (cv.Num 2)
                                  (cv_presLang_ws_to_display (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                                (cv.Num 0))))))))))))
          (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv0)))
            (cv_if (cv_lt (cv.Num 9) (cv_fst (cv_snd cv0)))
              (cv_if (cv_lt (cv.Num 10) (cv_fst (cv_snd cv0)))
                (cv_if (cv_lt (cv.Num 11) (cv_fst (cv_snd cv0)))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 97)
                            (cv.Pair (cv.Num 108)
                              (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 99) (cv.Num 0)))))))
                        (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd cv0))))
                          (cv.Pair (cv_presLang_num_sets_to_display (cv_snd (cv_snd (cv_snd cv0)))) (cv.Num 0))))))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 76)
                            (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 112) (cv.Num 0))))))
                        (cv.Pair (cv_presLang_num_set_to_display (cv_fst (cv_snd (cv_snd cv0))))
                          (cv.Pair (cv_presLang_word_prog_to_display cv1 cv_ns (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                            (cv.Pair (cv_presLang_num_set_to_display (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                              (cv.Num 0))))))))
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 102) (cv.Num 0))))
                      (cv.Pair
                        (cv.Pair (cv.Num 2)
                          (cv.Pair (cv_presLang_asm_cmp_to_display (cv_fst (cv_snd (cv_snd cv0))))
                            (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                              (cv.Pair
                                (cv_presLang_asm_reg_imm_to_display (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                (cv.Num 0)))))
                        (cv.Pair
                          (cv_presLang_word_prog_to_display cv1 cv_ns
                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                          (cv.Pair
                            (cv_presLang_word_prog_to_display cv1 cv_ns
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                            (cv.Num 0))))))))
              (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv0)))
                (cv_if (cv_lt (cv.Num 8) (cv_fst (cv_snd cv0)))
                  (let cv2 :=
                    cv_misc_append
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv_presLang_word_seqs (cv_fst (cv_snd (cv_snd cv0))))
                          (cv_presLang_word_seqs (cv_snd (cv_snd (cv_snd cv0))))));
                  cv_presLang_separate_lines
                    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 113) (cv.Num 0)))))
                    (cv_presLang_word_prog_to_display_list cv1 cv_ns cv2))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 99)
                            (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 108) (cv.Num 0))))))
                        (cv.Pair (cv_presLang_word_prog_to_display_ret cv1 cv_ns (cv_fst (cv_snd (cv_snd cv0))))
                          (cv.Pair
                            (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair (cv.Num 115)
                                        (cv.Pair (cv.Num 111)
                                          (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 101) (cv.Num 0))))))
                                    (cv.Pair
                                      (cv.Pair (cv.Num 1)
                                        (cv_presLang_attach_name cv_ns
                                          (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv0))))))))
                                      (cv.Num 0)))))
                              (cv_presLang_empty_item
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair (cv.Num 110)
                                    (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 101) (cv.Num 0))))))))
                            (cv.Pair
                              (cv.Pair (cv.Num 2)
                                (cv_MAP_num_to_display (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                              (cv.Pair
                                (cv_presLang_word_prog_to_display_handler cv1 cv_ns
                                  (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                (cv.Num 0)))))))))
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 109)
                          (cv.Pair (cv.Num 117)
                            (cv.Pair (cv.Num 115)
                              (cv.Pair (cv.Num 116)
                                (cv.Pair (cv.Num 95)
                                  (cv.Pair (cv.Num 116)
                                    (cv.Pair (cv.Num 101)
                                      (cv.Pair (cv.Num 114)
                                        (cv.Pair (cv.Num 109)
                                          (cv.Pair (cv.Num 105)
                                            (cv.Pair (cv.Num 110)
                                              (cv.Pair (cv.Num 97)
                                                (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))))))))
                      (cv.Pair (cv_presLang_word_prog_to_display cv1 cv_ns (cv_snd (cv_snd cv0))) (cv.Num 0)))))))
            (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv0)))
              (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv0)))
                (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv0)))
                  (cv.Pair (cv.Num 2)
                    (cv.Pair
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 109) (cv.Num 0))))))
                      (cv.Pair (cv_presLang_word_exp_to_display (cv_fst (cv_snd (cv_snd cv0))))
                        (cv.Pair
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 58) (cv.Pair (cv.Num 61) (cv.Num 0)))))
                          (cv.Pair (cv_presLang_num_to_display (cv_snd (cv_snd (cv_snd cv0)))) (cv.Num 0))))))
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv_presLang_store_name_to_display (cv_fst (cv_snd (cv_snd cv0))))
                      (cv.Pair
                        (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 60) (cv.Pair (cv.Num 45) (cv.Num 0)))))
                        (cv.Pair (cv_presLang_word_exp_to_display (cv_snd (cv_snd (cv_snd cv0)))) (cv.Num 0))))))
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd cv0))))
                    (cv.Pair
                      (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 60) (cv.Pair (cv.Num 45) (cv.Num 0)))))
                      (cv.Pair (cv_presLang_store_name_to_display (cv_snd (cv_snd (cv_snd cv0)))) (cv.Num 0))))))
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv0)))
                (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv0)))
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd cv0))))
                      (cv.Pair
                        (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 58) (cv.Pair (cv.Num 61) (cv.Num 0)))))
                        (cv.Pair (cv_presLang_word_exp_to_display (cv_snd (cv_snd (cv_snd cv0)))) (cv.Num 0)))))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 105)
                            (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 116) (cv.Num 0))))))
                        (cv.Pair (cv_presLang_asm_inst_to_display (cv_snd (cv_snd cv0))) (cv.Num 0))))))
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 109)
                          (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 118) (cv.Pair (cv.Num 101) (cv.Num 0))))))
                      (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd cv0))))
                        (cv.Pair
                          (cv.Pair (cv.Num 2) (cv_MAP_lam_pair_CASE_lam_lam_Tupl_1 (cv_snd (cv_snd (cv_snd cv0)))))
                          (cv.Num 0))))))))))
        (cv_if (cv_lt (cv.Num 0) (cv_snd cv0))
          (cv_presLang_empty_item
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 107) (cv.Num 0)))))))
          (cv_presLang_empty_item
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 107) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 112) (cv.Num 0)))))))))
      (cv_presLang_empty_item
        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 46) (cv.Pair (cv.Num 46) (cv.Pair (cv.Num 46) (cv.Num 0)))))))
    (cv.Num 0)
def cv_presLang_word_prog_to_display_list (cv_k : cv) (cv_ns : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 0) cv_k)
      (let cv0 := cv_sub cv_k (cv.Num 1);
      cv.Pair (cv_presLang_word_prog_to_display cv0 cv_ns (cv_fst cv_v))
        (cv_presLang_word_prog_to_display_list cv0 cv_ns (cv_snd cv_v)))
      (cv.Num 0))
    (cv.Num 0)
def cv_presLang_word_prog_to_display_ret (cv_k : cv) (cv_ns : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
            (cv_if (cv_lt (cv.Num 0) cv_k)
              (let cv0 := cv_sub cv_k (cv.Num 1);
              cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 0)
                  (cv.Pair
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 114)
                        (cv.Pair (cv.Num 101)
                          (cv.Pair (cv.Num 116)
                            (cv.Pair (cv.Num 117)
                              (cv.Pair (cv.Num 114)
                                (cv.Pair (cv.Num 110)
                                  (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 103) (cv.Num 0)))))))))))
                    (cv.Pair
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Pair (cv.Num 2) (cv_MAP_num_to_display (cv_fst (cv_snd cv_v))))
                          (cv.Pair (cv_presLang_num_sets_to_display (cv_fst (cv_snd (cv_snd cv_v))))
                            (cv.Pair
                              (cv_presLang_word_prog_to_display cv0 cv_ns (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv.Pair
                                (cv.Pair (cv.Num 1)
                                  (cv_presLang_attach_name cv_ns
                                    (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                (cv.Pair (cv_presLang_num_to_display (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                  (cv.Num 0)))))))
                      (cv.Num 0)))))
              (cv_presLang_empty_item
                (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 46) (cv.Pair (cv.Num 46) (cv.Pair (cv.Num 46) (cv.Num 0)))))))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv_presLang_empty_item
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 108) (cv.Num 0)))))))
def cv_presLang_word_prog_to_display_handler (cv_k : cv) (cv_ns : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
          (cv_if (cv_lt (cv.Num 0) cv_k)
            (let cv0 := cv_sub cv_k (cv.Num 1);
            cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 0)
                (cv.Pair
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 104)
                      (cv.Pair (cv.Num 97)
                        (cv.Pair (cv.Num 110)
                          (cv.Pair (cv.Num 100)
                            (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 114) (cv.Num 0)))))))))
                  (cv.Pair
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd cv_v)))
                        (cv.Pair (cv_presLang_word_prog_to_display cv0 cv_ns (cv_fst (cv_snd (cv_snd cv_v))))
                          (cv.Pair
                            (cv.Pair (cv.Num 1)
                              (cv_presLang_attach_name cv_ns
                                (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))
                            (cv.Pair (cv_presLang_num_to_display (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv.Num 0))))))
                    (cv.Num 0)))))
            (cv_presLang_empty_item
              (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 46) (cv.Pair (cv.Num 46) (cv.Pair (cv.Num 46) (cv.Num 0)))))))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv_presLang_empty_item
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 110)
          (cv.Pair (cv.Num 111)
            (cv.Pair (cv.Num 95)
              (cv.Pair (cv.Num 104)
                (cv.Pair (cv.Num 97)
                  (cv.Pair (cv.Num 110)
                    (cv.Pair (cv.Num 100)
                      (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 114) (cv.Num 0)))))))))))))
end

/- HOL4: ∀cv_z.
    cv_presLang_stack_seqs cv_z =
    cv_if (cv_ispair cv_z)
      (cv_if (cv_lt (cv$Num 15) (cv_fst cv_z)) (cv$Pair (cv$Num 0) (cv$Pair cv_z (cv$Num 0)))
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_z)) (cv$Pair (cv$Num 0) (cv$Pair cv_z (cv$Num 0)))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_z))
               (cv_if (cv_lt (cv$Num 5) (cv_fst cv_z))
                  (cv_if (cv_lt (cv$Num 6) (cv_fst cv_z)) (cv$Pair (cv$Num 0) (cv$Pair cv_z (cv$Num 0)))
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv_presLang_stack_seqs (cv_fst (cv_snd cv_z)))
                           (cv_presLang_stack_seqs (cv_snd (cv_snd cv_z))))))
                  (cv$Pair (cv$Num 0) (cv$Pair cv_z (cv$Num 0)))) (cv$Pair (cv$Num 0) (cv$Pair cv_z (cv$Num 0))))))
      (cv$Pair (cv$Num 0) (cv$Pair cv_z (cv$Num 0))) -/
def cv_presLang_stack_seqs (cv_z : cv) : cv :=
  cv_if (cv_ispair cv_z)
    (cv_if (cv_lt (cv.Num 15) (cv_fst cv_z)) (cv.Pair (cv.Num 0) (cv.Pair cv_z (cv.Num 0)))
      (cv_if (cv_lt (cv.Num 7) (cv_fst cv_z)) (cv.Pair (cv.Num 0) (cv.Pair cv_z (cv.Num 0)))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_z))
          (cv_if (cv_lt (cv.Num 5) (cv_fst cv_z))
            (cv_if (cv_lt (cv.Num 6) (cv_fst cv_z)) (cv.Pair (cv.Num 0) (cv.Pair cv_z (cv.Num 0)))
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv_presLang_stack_seqs (cv_fst (cv_snd cv_z)))
                  (cv_presLang_stack_seqs (cv_snd (cv_snd cv_z))))))
            (cv.Pair (cv.Num 0) (cv.Pair cv_z (cv.Num 0))))
          (cv.Pair (cv.Num 0) (cv.Pair cv_z (cv.Num 0))))))
    (cv.Pair (cv.Num 0) (cv.Pair cv_z (cv.Num 0)))

/- HOL4: from_stackLang_stackLang_prog Skip = cv$Num 0 ∧
  from_stackLang_stackLang_prog (Inst v0) = cv$Pair (cv$Num 1) (from_asm_asm_inst v0) ∧
  from_stackLang_stackLang_prog (Get v0 v1) =
  cv$Pair (cv$Num 2) (cv$Pair (cv$Num v0) (from_stackLang_stackLang_store_name v1)) ∧
  from_stackLang_stackLang_prog (Set v0 v1) =
  cv$Pair (cv$Num 3) (cv$Pair (from_stackLang_stackLang_store_name v0) (cv$Num v1)) ∧
  from_stackLang_stackLang_prog (OpCurrHeap v0 v1 v2) =
  cv$Pair (cv$Num 4) (cv$Pair (from_asm_asm_binop v0) (cv$Pair (cv$Num v1) (cv$Num v2))) ∧
  from_stackLang_stackLang_prog (Call v0 v1 v2) =
  cv$Pair (cv$Num 5)
    (cv$Pair (from_option (from_pair from_stackLang_stackLang_prog (from_pair cv$Num (from_pair cv$Num cv$Num))) v0)
       (cv$Pair (from_sum cv$Num cv$Num v1)
          (from_option (from_pair from_stackLang_stackLang_prog (from_pair cv$Num cv$Num)) v2))) ∧
  from_stackLang_stackLang_prog (Seq v0 v1) =
  cv$Pair (cv$Num 6) (cv$Pair (from_stackLang_stackLang_prog v0) (from_stackLang_stackLang_prog v1)) ∧
  from_stackLang_stackLang_prog (If v0 v1 v2 v3 v4) =
  cv$Pair (cv$Num 7)
    (cv$Pair (from_asm_asm_cmp v0)
       (cv$Pair (cv$Num v1)
          (cv$Pair (from_asm_asm_reg_imm v2)
             (cv$Pair (from_stackLang_stackLang_prog v3) (from_stackLang_stackLang_prog v4))))) ∧
  from_stackLang_stackLang_prog (Loop v0) = cv$Pair (cv$Num 8) (from_stackLang_stackLang_prog v0) ∧
  from_stackLang_stackLang_prog (JumpLower v0 v1 v2) =
  cv$Pair (cv$Num 9) (cv$Pair (cv$Num v0) (cv$Pair (cv$Num v1) (cv$Num v2))) ∧
  from_stackLang_stackLang_prog (Alloc v0) = cv$Pair (cv$Num 10) (cv$Num v0) ∧
  from_stackLang_stackLang_prog (StoreConsts v0 v1 v2) =
  cv$Pair (cv$Num 11) (cv$Pair (cv$Num v0) (cv$Pair (cv$Num v1) (from_option cv$Num v2))) ∧
  from_stackLang_stackLang_prog (Raise v0) = cv$Pair (cv$Num 12) (cv$Num v0) ∧
  from_stackLang_stackLang_prog (Return v0) = cv$Pair (cv$Num 13) (cv$Num v0) ∧
  from_stackLang_stackLang_prog (Break v0) = cv$Pair (cv$Num 14) (cv$Num v0) ∧
  from_stackLang_stackLang_prog (Continue v0) = cv$Pair (cv$Num 15) (cv$Num v0) ∧
  from_stackLang_stackLang_prog (FFI v0 v1 v2 v3 v4 v5) =
  cv$Pair (cv$Num 16)
    (cv$Pair (from_mlstring_mlstring_mlstring v0)
       (cv$Pair (cv$Num v1) (cv$Pair (cv$Num v2) (cv$Pair (cv$Num v3) (cv$Pair (cv$Num v4) (cv$Num v5)))))) ∧
  from_stackLang_stackLang_prog Tick = cv$Num 17 ∧
  from_stackLang_stackLang_prog (LocValue v0 v1 v2) =
  cv$Pair (cv$Num 18) (cv$Pair (cv$Num v0) (cv$Pair (cv$Num v1) (cv$Num v2))) ∧
  from_stackLang_stackLang_prog (Install v0 v1 v2 v3 v4 v5) =
  cv$Pair (cv$Num 19)
    (cv$Pair (cv$Num v0)
       (cv$Pair (cv$Num v1) (cv$Pair (cv$Num v2) (cv$Pair (cv$Num v3) (cv$Pair (cv$Num v4) (cv$Num v5)))))) ∧
  from_stackLang_stackLang_prog (ShMemOp v0 v1 v2) =
  cv$Pair (cv$Num 20) (cv$Pair (from_asm_asm_memop v0) (cv$Pair (cv$Num v1) (from_asm_asm_addr v2))) ∧
  from_stackLang_stackLang_prog (DataBufferWrite v0 v1) = cv$Pair (cv$Num 21) (cv$Pair (cv$Num v0) (cv$Num v1)) ∧
  from_stackLang_stackLang_prog (RawCall v0) = cv$Pair (cv$Num 22) (cv$Num v0) ∧
  from_stackLang_stackLang_prog (StackAlloc v0) = cv$Pair (cv$Num 23) (cv$Num v0) ∧
  from_stackLang_stackLang_prog (StackFree v0) = cv$Pair (cv$Num 24) (cv$Num v0) ∧
  from_stackLang_stackLang_prog (StackStore v0 v1) = cv$Pair (cv$Num 25) (cv$Pair (cv$Num v0) (cv$Num v1)) ∧
  from_stackLang_stackLang_prog (StackStoreAny v0 v1) = cv$Pair (cv$Num 26) (cv$Pair (cv$Num v0) (cv$Num v1)) ∧
  from_stackLang_stackLang_prog (StackLoad v0 v1) = cv$Pair (cv$Num 27) (cv$Pair (cv$Num v0) (cv$Num v1)) ∧
  from_stackLang_stackLang_prog (StackLoadAny v0 v1) = cv$Pair (cv$Num 28) (cv$Pair (cv$Num v0) (cv$Num v1)) ∧
  from_stackLang_stackLang_prog (StackGetSize v0) = cv$Pair (cv$Num 29) (cv$Num v0) ∧
  from_stackLang_stackLang_prog (StackSetSize v0) = cv$Pair (cv$Num 30) (cv$Num v0) ∧
  from_stackLang_stackLang_prog (BitmapLoad v0 v1) = cv$Pair (cv$Num 31) (cv$Pair (cv$Num v0) (cv$Num v1)) ∧
  from_stackLang_stackLang_prog (Halt v0) = cv$Pair (cv$Num 32) (cv$Num v0) -/
def from_stackLang_stackLang_prog : stackLang.prog → cv
  | stackLang.Skip => cv.Num 0
  | stackLang.Inst v0 => cv.Pair (cv.Num 1) (from_asm_asm_inst v0)
  | stackLang.Get v0 v1 =>
    cv.Pair (cv.Num 2) (cv.Pair (cv.Num v0) (from_stackLang_stackLang_store_name v1))
  | stackLang.Set v0 v1 =>
    cv.Pair (cv.Num 3) (cv.Pair (from_stackLang_stackLang_store_name v0) (cv.Num v1))
  | stackLang.OpCurrHeap v0 v1 v2 =>
    cv.Pair (cv.Num 4) (cv.Pair (from_asm_asm_binop v0) (cv.Pair (cv.Num v1) (cv.Num v2)))
  | stackLang.Call v0 v1 v2 =>
    cv.Pair (cv.Num 5)
      (cv.Pair (from_option (from_pair from_stackLang_stackLang_prog (from_pair cv.Num (from_pair cv.Num cv.Num))) v0)
        (cv.Pair (from_sum cv.Num cv.Num v1)
          (from_option (from_pair from_stackLang_stackLang_prog (from_pair cv.Num cv.Num)) v2)))
  | stackLang.Seq v0 v1 =>
    cv.Pair (cv.Num 6) (cv.Pair (from_stackLang_stackLang_prog v0) (from_stackLang_stackLang_prog v1))
  | stackLang.If v0 v1 v2 v3 v4 =>
    cv.Pair (cv.Num 7)
      (cv.Pair (from_asm_asm_cmp v0)
        (cv.Pair (cv.Num v1)
          (cv.Pair (from_asm_asm_reg_imm v2)
            (cv.Pair (from_stackLang_stackLang_prog v3) (from_stackLang_stackLang_prog v4)))))
  | stackLang.Loop v0 => cv.Pair (cv.Num 8) (from_stackLang_stackLang_prog v0)
  | JumpLower v0 v1 v2 => cv.Pair (cv.Num 9) (cv.Pair (cv.Num v0) (cv.Pair (cv.Num v1) (cv.Num v2)))
  | stackLang.Alloc v0 => cv.Pair (cv.Num 10) (cv.Num v0)
  | stackLang.StoreConsts v0 v1 v2 =>
    cv.Pair (cv.Num 11) (cv.Pair (cv.Num v0) (cv.Pair (cv.Num v1) (from_option cv.Num v2)))
  | stackLang.Raise v0 => cv.Pair (cv.Num 12) (cv.Num v0)
  | stackLang.Return v0 => cv.Pair (cv.Num 13) (cv.Num v0)
  | stackLang.Break v0 => cv.Pair (cv.Num 14) (cv.Num v0)
  | stackLang.Continue v0 => cv.Pair (cv.Num 15) (cv.Num v0)
  | stackLang.FFI v0 v1 v2 v3 v4 v5 =>
    cv.Pair (cv.Num 16)
      (cv.Pair (from_mlstring_mlstring_mlstring v0)
        (cv.Pair (cv.Num v1) (cv.Pair (cv.Num v2) (cv.Pair (cv.Num v3) (cv.Pair (cv.Num v4) (cv.Num v5))))))
  | stackLang.Tick => cv.Num 17
  | stackLang.LocValue v0 v1 v2 =>
    cv.Pair (cv.Num 18) (cv.Pair (cv.Num v0) (cv.Pair (cv.Num v1) (cv.Num v2)))
  | stackLang.Install v0 v1 v2 v3 v4 v5 =>
    cv.Pair (cv.Num 19)
      (cv.Pair (cv.Num v0)
        (cv.Pair (cv.Num v1) (cv.Pair (cv.Num v2) (cv.Pair (cv.Num v3) (cv.Pair (cv.Num v4) (cv.Num v5))))))
  | ShMemOp v0 v1 v2 =>
    cv.Pair (cv.Num 20) (cv.Pair (from_asm_asm_memop v0) (cv.Pair (cv.Num v1) (from_asm_asm_addr v2)))
  | stackLang.DataBufferWrite v0 v1 => cv.Pair (cv.Num 21) (cv.Pair (cv.Num v0) (cv.Num v1))
  | RawCall v0 => cv.Pair (cv.Num 22) (cv.Num v0)
  | StackAlloc v0 => cv.Pair (cv.Num 23) (cv.Num v0)
  | StackFree v0 => cv.Pair (cv.Num 24) (cv.Num v0)
  | StackStore v0 v1 => cv.Pair (cv.Num 25) (cv.Pair (cv.Num v0) (cv.Num v1))
  | StackStoreAny v0 v1 => cv.Pair (cv.Num 26) (cv.Pair (cv.Num v0) (cv.Num v1))
  | StackLoad v0 v1 => cv.Pair (cv.Num 27) (cv.Pair (cv.Num v0) (cv.Num v1))
  | StackLoadAny v0 v1 => cv.Pair (cv.Num 28) (cv.Pair (cv.Num v0) (cv.Num v1))
  | StackGetSize v0 => cv.Pair (cv.Num 29) (cv.Num v0)
  | StackSetSize v0 => cv.Pair (cv.Num 30) (cv.Num v0)
  | BitmapLoad v0 v1 => cv.Pair (cv.Num 31) (cv.Pair (cv.Num v0) (cv.Num v1))
  | stackLang.Halt v0 => cv.Pair (cv.Num 32) (cv.Num v0)

/- HOL4: (∀cv_v0 cv_v cv_ns.
     cv_presLang_stack_prog_to_display cv_v0 cv_ns cv_v =
     (let
        cv0 = cv$Pair cv_v0 cv_v
      in
        cv_if (cv_ispair cv0)
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv0))
             (let
                cv1 = cv_sub (cv_fst cv0) (cv$Num 1)
              in
                cv_if (cv_ispair (cv_snd cv0))
                  (cv_if (cv_lt (cv$Num 15) (cv_fst (cv_snd cv0)))
                     (cv_if (cv_lt (cv$Num 24) (cv_fst (cv_snd cv0)))
                        (cv_if (cv_lt (cv$Num 28) (cv_fst (cv_snd cv0)))
                           (cv_if (cv_lt (cv$Num 30) (cv_fst (cv_snd cv0)))
                              (cv_if (cv_lt (cv$Num 31) (cv_fst (cv_snd cv0)))
                                 (cv_presLang_item_with_num
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 104)
                                          (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 116) (cv$Num 0))))))
                                    (cv_snd (cv_snd cv0)))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 1)
                                          (cv_mlstring_concat
                                             (cv$Pair (cv_mlint_num_to_str (cv_fst (cv_snd (cv_snd cv0))))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Num 32)
                                                         (cv$Pair (cv$Num 58)
                                                            (cv$Pair (cv$Num 61)
                                                               (cv$Pair (cv$Num 32)
                                                                  (cv$Pair (cv$Num 98)
                                                                     (cv$Pair (cv$Num 105)
                                                                        (cv$Pair (cv$Num 116)
                                                                           (cv$Pair (cv$Num 109)
                                                                              (cv$Pair (cv$Num 97)
                                                                                 (cv$Pair (cv$Num 112)
                                                                                    (cv$Pair (cv$Num 91) (cv$Num 0)))))))))))))
                                                   (cv$Pair
                                                      (cv_presLang_num_to_hex_mlstring (cv_snd (cv_snd (cv_snd cv0))))
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 93) (cv$Num 0)))
                                                         (cv$Num 0))))))) (cv$Num 0))))
                              (cv_if (cv_lt (cv$Num 29) (cv_fst (cv_snd cv0)))
                                 (cv_presLang_item_with_num
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 115)
                                          (cv$Pair (cv$Num 116)
                                             (cv$Pair (cv$Num 97)
                                                (cv$Pair (cv$Num 99)
                                                   (cv$Pair (cv$Num 107)
                                                      (cv$Pair (cv$Num 95)
                                                         (cv$Pair (cv$Num 115)
                                                            (cv$Pair (cv$Num 101)
                                                               (cv$Pair (cv$Num 116)
                                                                  (cv$Pair (cv$Num 95)
                                                                     (cv$Pair (cv$Num 115)
                                                                        (cv$Pair (cv$Num 105)
                                                                           (cv$Pair (cv$Num 122)
                                                                              (cv$Pair (cv$Num 101) (cv$Num 0))))))))))))))))
                                    (cv_snd (cv_snd cv0)))
                                 (cv_presLang_item_with_num
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 115)
                                          (cv$Pair (cv$Num 116)
                                             (cv$Pair (cv$Num 97)
                                                (cv$Pair (cv$Num 99)
                                                   (cv$Pair (cv$Num 107)
                                                      (cv$Pair (cv$Num 95)
                                                         (cv$Pair (cv$Num 103)
                                                            (cv$Pair (cv$Num 101)
                                                               (cv$Pair (cv$Num 116)
                                                                  (cv$Pair (cv$Num 95)
                                                                     (cv$Pair (cv$Num 115)
                                                                        (cv$Pair (cv$Num 105)
                                                                           (cv$Pair (cv$Num 122)
                                                                              (cv$Pair (cv$Num 101) (cv$Num 0))))))))))))))))
                                    (cv_snd (cv_snd cv0)))))
                           (cv_if (cv_lt (cv$Num 26) (cv_fst (cv_snd cv0)))
                              (cv_if (cv_lt (cv$Num 27) (cv_fst (cv_snd cv0)))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 1)
                                          (cv_mlstring_concat
                                             (cv$Pair (cv_mlint_num_to_str (cv_fst (cv_snd (cv_snd cv0))))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Num 32)
                                                         (cv$Pair (cv$Num 58)
                                                            (cv$Pair (cv$Num 61)
                                                               (cv$Pair (cv$Num 32)
                                                                  (cv$Pair (cv$Num 115)
                                                                     (cv$Pair (cv$Num 116)
                                                                        (cv$Pair (cv$Num 97)
                                                                           (cv$Pair (cv$Num 99)
                                                                              (cv$Pair (cv$Num 107)
                                                                                 (cv$Pair (cv$Num 91)
                                                                                    (cv$Pair (cv$Num 118)
                                                                                       (cv$Pair (cv$Num 97)
                                                                                          (cv$Pair (cv$Num 114)
                                                                                             (cv$Pair (cv$Num 32)
                                                                                                (cv$Num 0))))))))))))))))
                                                   (cv$Pair (cv_mlint_num_to_str (cv_snd (cv_snd (cv_snd cv0))))
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 93) (cv$Num 0)))
                                                         (cv$Num 0))))))) (cv$Num 0)))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 1)
                                          (cv_mlstring_concat
                                             (cv$Pair (cv_mlint_num_to_str (cv_fst (cv_snd (cv_snd cv0))))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Num 32)
                                                         (cv$Pair (cv$Num 58)
                                                            (cv$Pair (cv$Num 61)
                                                               (cv$Pair (cv$Num 32)
                                                                  (cv$Pair (cv$Num 115)
                                                                     (cv$Pair (cv$Num 116)
                                                                        (cv$Pair (cv$Num 97)
                                                                           (cv$Pair (cv$Num 99)
                                                                              (cv$Pair (cv$Num 107)
                                                                                 (cv$Pair (cv$Num 91) (cv$Num 0))))))))))))
                                                   (cv$Pair
                                                      (cv_presLang_num_to_hex_mlstring (cv_snd (cv_snd (cv_snd cv0))))
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 93) (cv$Num 0)))
                                                         (cv$Num 0))))))) (cv$Num 0))))
                              (cv_if (cv_lt (cv$Num 25) (cv_fst (cv_snd cv0)))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 1)
                                          (cv_mlstring_strcat
                                             (cv_mlstring_strcat
                                                (cv_mlstring_strcat
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Num 115)
                                                         (cv$Pair (cv$Num 116)
                                                            (cv$Pair (cv$Num 97)
                                                               (cv$Pair (cv$Num 99)
                                                                  (cv$Pair (cv$Num 107)
                                                                     (cv$Pair (cv$Num 91)
                                                                        (cv$Pair (cv$Num 118)
                                                                           (cv$Pair (cv$Num 97)
                                                                              (cv$Pair (cv$Num 114)
                                                                                 (cv$Pair (cv$Num 32) (cv$Num 0))))))))))))
                                                   (cv_mlint_num_to_str (cv_fst (cv_snd (cv_snd cv0)))))
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 93)
                                                      (cv$Pair (cv$Num 32)
                                                         (cv$Pair (cv$Num 58)
                                                            (cv$Pair (cv$Num 61) (cv$Pair (cv$Num 32) (cv$Num 0))))))))
                                             (cv_mlint_num_to_str (cv_snd (cv_snd (cv_snd cv0)))))) (cv$Num 0)))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 1)
                                          (cv_mlstring_strcat
                                             (cv_mlstring_strcat
                                                (cv_mlstring_strcat
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Num 115)
                                                         (cv$Pair (cv$Num 116)
                                                            (cv$Pair (cv$Num 97)
                                                               (cv$Pair (cv$Num 99)
                                                                  (cv$Pair (cv$Num 107) (cv$Pair (cv$Num 91) (cv$Num 0))))))))
                                                   (cv_presLang_num_to_hex_mlstring (cv_fst (cv_snd (cv_snd cv0)))))
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 93)
                                                      (cv$Pair (cv$Num 32)
                                                         (cv$Pair (cv$Num 58)
                                                            (cv$Pair (cv$Num 61) (cv$Pair (cv$Num 32) (cv$Num 0))))))))
                                             (cv_mlint_num_to_str (cv_snd (cv_snd (cv_snd cv0)))))) (cv$Num 0))))))
                        (cv_if (cv_lt (cv$Num 20) (cv_fst (cv_snd cv0)))
                           (cv_if (cv_lt (cv$Num 22) (cv_fst (cv_snd cv0)))
                              (cv_if (cv_lt (cv$Num 23) (cv_fst (cv_snd cv0)))
                                 (cv_presLang_item_with_num
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 115)
                                          (cv$Pair (cv$Num 116)
                                             (cv$Pair (cv$Num 97)
                                                (cv$Pair (cv$Num 99)
                                                   (cv$Pair (cv$Num 107)
                                                      (cv$Pair (cv$Num 95)
                                                         (cv$Pair (cv$Num 102)
                                                            (cv$Pair (cv$Num 114)
                                                               (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 101) (cv$Num 0))))))))))))
                                    (cv_snd (cv_snd cv0)))
                                 (cv_presLang_item_with_num
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 115)
                                          (cv$Pair (cv$Num 116)
                                             (cv$Pair (cv$Num 97)
                                                (cv$Pair (cv$Num 99)
                                                   (cv$Pair (cv$Num 107)
                                                      (cv$Pair (cv$Num 95)
                                                         (cv$Pair (cv$Num 97)
                                                            (cv$Pair (cv$Num 108)
                                                               (cv$Pair (cv$Num 108)
                                                                  (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 99) (cv$Num 0)))))))))))))
                                    (cv_snd (cv_snd cv0))))
                              (cv_if (cv_lt (cv$Num 21) (cv_fst (cv_snd cv0)))
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 114)
                                                (cv$Pair (cv$Num 97)
                                                   (cv$Pair (cv$Num 119)
                                                      (cv$Pair (cv$Num 95)
                                                         (cv$Pair (cv$Num 99)
                                                            (cv$Pair (cv$Num 97)
                                                               (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 108) (cv$Num 0))))))))))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 1)
                                                (cv_presLang_attach_name cv_ns
                                                   (cv$Pair (cv$Num 1) (cv_snd (cv_snd cv0))))) (cv$Num 0)))))
                                 (cv_presLang_item_with_nums
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 100)
                                          (cv$Pair (cv$Num 97)
                                             (cv$Pair (cv$Num 116)
                                                (cv$Pair (cv$Num 97)
                                                   (cv$Pair (cv$Num 95)
                                                      (cv$Pair (cv$Num 98)
                                                         (cv$Pair (cv$Num 117)
                                                            (cv$Pair (cv$Num 102)
                                                               (cv$Pair (cv$Num 102)
                                                                  (cv$Pair (cv$Num 101)
                                                                     (cv$Pair (cv$Num 114)
                                                                        (cv$Pair (cv$Num 95)
                                                                           (cv$Pair (cv$Num 119)
                                                                              (cv$Pair (cv$Num 114)
                                                                                 (cv$Pair (cv$Num 105)
                                                                                    (cv$Pair (cv$Num 116)
                                                                                       (cv$Pair (cv$Num 101) (cv$Num 0)))))))))))))))))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                       (cv$Pair (cv_snd (cv_snd (cv_snd cv0))) (cv$Num 0))))))
                           (cv_if (cv_lt (cv$Num 18) (cv_fst (cv_snd cv0)))
                              (cv_if (cv_lt (cv$Num 19) (cv_fst (cv_snd cv0)))
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 115)
                                                (cv$Pair (cv$Num 104)
                                                   (cv$Pair (cv$Num 95)
                                                      (cv$Pair (cv$Num 109)
                                                         (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 109) (cv$Num 0))))))))
                                          (cv$Pair (cv_presLang_asm_memop_to_display (cv_fst (cv_snd (cv_snd cv0))))
                                             (cv$Pair
                                                (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                                                (cv$Pair
                                                   (cv_presLang_asm_addr_to_display
                                                      (cv_snd (cv_snd (cv_snd (cv_snd cv0))))) (cv$Num 0)))))))
                                 (cv_presLang_item_with_nums
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 105)
                                          (cv$Pair (cv$Num 110)
                                             (cv$Pair (cv$Num 115)
                                                (cv$Pair (cv$Num 116)
                                                   (cv$Pair (cv$Num 97)
                                                      (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 108) (cv$Num 0)))))))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                                (cv$Pair
                                                   (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                                   (cv$Pair
                                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                                      (cv$Num 0)))))))))
                              (cv_if (cv_lt (cv$Num 16) (cv_fst (cv_snd cv0)))
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 108)
                                                (cv$Pair (cv$Num 111)
                                                   (cv$Pair (cv$Num 99)
                                                      (cv$Pair (cv$Num 95)
                                                         (cv$Pair (cv$Num 118)
                                                            (cv$Pair (cv$Num 97)
                                                               (cv$Pair (cv$Num 108)
                                                                  (cv$Pair (cv$Num 117)
                                                                     (cv$Pair (cv$Num 101) (cv$Num 0)))))))))))
                                          (cv$Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd cv0))))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 1)
                                                   (cv_presLang_attach_name cv_ns
                                                      (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))))
                                                (cv$Pair
                                                   (cv_presLang_num_to_display (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                                   (cv$Num 0)))))))
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 102)
                                                (cv$Pair (cv$Num 102) (cv$Pair (cv$Num 105) (cv$Num 0)))))
                                          (cv$Pair (cv_presLang_string_imp (cv_fst (cv_snd (cv_snd cv0))))
                                             (cv_MAP_num_to_display
                                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                                         (cv$Pair
                                                            (cv_fst
                                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                                            (cv$Pair
                                                               (cv_snd
                                                                  (cv_snd
                                                                     (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                                               (cv$Num 0)))))))))))))))
                     (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv0)))
                        (cv_if (cv_lt (cv$Num 11) (cv_fst (cv_snd cv0)))
                           (cv_if (cv_lt (cv$Num 13) (cv_fst (cv_snd cv0)))
                              (cv_if (cv_lt (cv$Num 14) (cv_fst (cv_snd cv0)))
                                 (cv_presLang_item_with_num
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 99)
                                          (cv$Pair (cv$Num 111)
                                             (cv$Pair (cv$Num 110)
                                                (cv$Pair (cv$Num 116)
                                                   (cv$Pair (cv$Num 105)
                                                      (cv$Pair (cv$Num 110)
                                                         (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 101) (cv$Num 0))))))))))
                                    (cv_snd (cv_snd cv0)))
                                 (cv_presLang_item_with_num
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 98)
                                          (cv$Pair (cv$Num 114)
                                             (cv$Pair (cv$Num 101)
                                                (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 107) (cv$Num 0)))))))
                                    (cv_snd (cv_snd cv0))))
                              (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_snd cv0)))
                                 (cv_presLang_item_with_num
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 114)
                                          (cv$Pair (cv$Num 101)
                                             (cv$Pair (cv$Num 116)
                                                (cv$Pair (cv$Num 117)
                                                   (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 110) (cv$Num 0))))))))
                                    (cv_snd (cv_snd cv0)))
                                 (cv_presLang_item_with_num
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 114)
                                          (cv$Pair (cv$Num 97)
                                             (cv$Pair (cv$Num 105)
                                                (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 101) (cv$Num 0)))))))
                                    (cv_snd (cv_snd cv0)))))
                           (cv_if (cv_lt (cv$Num 9) (cv_fst (cv_snd cv0)))
                              (cv_if (cv_lt (cv$Num 10) (cv_fst (cv_snd cv0)))
                                 (cv_presLang_item_with_nums
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 115)
                                          (cv$Pair (cv$Num 116)
                                             (cv$Pair (cv$Num 111)
                                                (cv$Pair (cv$Num 114)
                                                   (cv$Pair (cv$Num 101)
                                                      (cv$Pair (cv$Num 95)
                                                         (cv$Pair (cv$Num 99)
                                                            (cv$Pair (cv$Num 111)
                                                               (cv$Pair (cv$Num 110)
                                                                  (cv$Pair (cv$Num 115)
                                                                     (cv$Pair (cv$Num 116)
                                                                        (cv$Pair (cv$Num 115) (cv$Num 0))))))))))))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv$Num 0))))
                                 (cv_presLang_item_with_num
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 97)
                                          (cv$Pair (cv$Num 108)
                                             (cv$Pair (cv$Num 108)
                                                (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 99) (cv$Num 0)))))))
                                    (cv_snd (cv_snd cv0))))
                              (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_snd cv0)))
                                 (cv_presLang_item_with_nums
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 106)
                                          (cv$Pair (cv$Num 117)
                                             (cv$Pair (cv$Num 109)
                                                (cv$Pair (cv$Num 112)
                                                   (cv$Pair (cv$Num 95)
                                                      (cv$Pair (cv$Num 108)
                                                         (cv$Pair (cv$Num 111)
                                                            (cv$Pair (cv$Num 119)
                                                               (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 114) (cv$Num 0))))))))))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                          (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd cv0)))) (cv$Num 0)))))
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 108)
                                                (cv$Pair (cv$Num 111)
                                                   (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 112) (cv$Num 0))))))
                                          (cv$Pair (cv_presLang_stack_prog_to_display cv1 cv_ns (cv_snd (cv_snd cv0)))
                                             (cv$Num 0))))))))
                        (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv0)))
                           (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv0)))
                              (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv0)))
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 102) (cv$Num 0))))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair (cv_presLang_asm_cmp_to_display (cv_fst (cv_snd (cv_snd cv0))))
                                                   (cv$Pair
                                                      (cv_presLang_num_to_display
                                                         (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                                                      (cv$Pair
                                                         (cv_presLang_asm_reg_imm_to_display
                                                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))) (cv$Num 0)))))
                                             (cv$Pair
                                                (cv_presLang_stack_prog_to_display cv1 cv_ns
                                                   (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                                (cv$Pair
                                                   (cv_presLang_stack_prog_to_display cv1 cv_ns
                                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                                   (cv$Num 0)))))))
                                 (let
                                    cv2 =
                                      cv_misc_append
                                        (cv$Pair (cv$Num 1)
                                           (cv$Pair (cv_presLang_stack_seqs (cv_fst (cv_snd (cv_snd cv0))))
                                              (cv_presLang_stack_seqs (cv_snd (cv_snd (cv_snd cv0))))))
                                  in
                                    cv_presLang_separate_lines
                                      (cv$Pair (cv$Num 0)
                                         (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 113) (cv$Num 0)))))
                                      (cv_presLang_stack_prog_to_display_list cv1 cv_ns cv2)))
                              (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv0)))
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 99)
                                                (cv$Pair (cv$Num 97)
                                                   (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 108) (cv$Num 0))))))
                                          (cv$Pair
                                             (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv0))))
                                                (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd (cv_snd cv0)))))
                                                   (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv0))))))
                                                      (cv_if
                                                         (cv_ispair
                                                            (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv0)))))))
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 0)
                                                                     (cv$Pair (cv$Num 114)
                                                                        (cv$Pair (cv$Num 101)
                                                                           (cv$Pair (cv$Num 116)
                                                                              (cv$Pair (cv$Num 117)
                                                                                 (cv$Pair (cv$Num 114)
                                                                                    (cv$Pair (cv$Num 110)
                                                                                       (cv$Pair (cv$Num 105)
                                                                                          (cv$Pair (cv$Num 110)
                                                                                             (cv$Pair (cv$Num 103)
                                                                                                (cv$Num 0)))))))))))
                                                                  (cv$Pair
                                                                     (cv_presLang_num_to_display
                                                                        (cv_fst
                                                                           (cv_snd
                                                                              (cv_snd (cv_fst (cv_snd (cv_snd cv0)))))))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv_presLang_attach_name cv_ns
                                                                              (cv$Pair (cv$Num 1)
                                                                                 (cv_fst
                                                                                    (cv_snd
                                                                                       (cv_snd
                                                                                          (cv_snd
                                                                                             (cv_fst
                                                                                                (cv_snd (cv_snd cv0))))))))))
                                                                        (cv$Pair
                                                                           (cv_presLang_num_to_display
                                                                              (cv_snd
                                                                                 (cv_snd
                                                                                    (cv_snd
                                                                                       (cv_snd
                                                                                          (cv_fst (cv_snd (cv_snd cv0))))))))
                                                                           (cv$Pair
                                                                              (cv_presLang_stack_prog_to_display cv1
                                                                                 cv_ns
                                                                                 (cv_fst
                                                                                    (cv_snd
                                                                                       (cv_fst (cv_snd (cv_snd cv0))))))
                                                                              (cv$Num 0)))))))) (cv$Num 0)) (cv$Num 0))
                                                   (cv$Num 0))
                                                (cv_presLang_empty_item
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Num 116)
                                                         (cv$Pair (cv$Num 97)
                                                            (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 108) (cv$Num 0))))))))
                                             (cv$Pair
                                                (cv_if
                                                   (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv0))))))
                                                   (cv_presLang_item_with_num
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Num 114)
                                                            (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 103) (cv$Num 0)))))
                                                      (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv0))))))
                                                   (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv$Pair (cv$Num 100)
                                                                     (cv$Pair (cv$Num 105)
                                                                        (cv$Pair (cv$Num 114)
                                                                           (cv$Pair (cv$Num 101)
                                                                              (cv$Pair (cv$Num 99)
                                                                                 (cv$Pair (cv$Num 116) (cv$Num 0))))))))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 1)
                                                                     (cv_presLang_attach_name cv_ns
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv_snd
                                                                              (cv_fst (cv_snd (cv_snd (cv_snd cv0))))))))
                                                                  (cv$Num 0))))) (cv$Num 0)))
                                                (cv$Pair
                                                   (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                                      (cv_if
                                                         (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                                         (cv_if
                                                            (cv_ispair
                                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv$Pair (cv$Num 104)
                                                                           (cv$Pair (cv$Num 97)
                                                                              (cv$Pair (cv$Num 110)
                                                                                 (cv$Pair (cv$Num 100)
                                                                                    (cv$Pair (cv$Num 108)
                                                                                       (cv$Pair (cv$Num 101)
                                                                                          (cv$Pair (cv$Num 114)
                                                                                             (cv$Num 0)))))))))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv_presLang_attach_name cv_ns
                                                                              (cv$Pair (cv$Num 1)
                                                                                 (cv_fst
                                                                                    (cv_snd
                                                                                       (cv_snd
                                                                                          (cv_snd
                                                                                             (cv_snd
                                                                                                (cv_snd (cv_snd cv0))))))))))
                                                                        (cv$Pair
                                                                           (cv_presLang_num_to_display
                                                                              (cv_snd
                                                                                 (cv_snd
                                                                                    (cv_snd
                                                                                       (cv_snd
                                                                                          (cv_snd (cv_snd (cv_snd cv0))))))))
                                                                           (cv$Pair
                                                                              (cv_presLang_stack_prog_to_display cv1
                                                                                 cv_ns
                                                                                 (cv_fst
                                                                                    (cv_snd
                                                                                       (cv_snd
                                                                                          (cv_snd (cv_snd (cv_snd cv0)))))))
                                                                              (cv$Num 0))))))) (cv$Num 0)) (cv$Num 0))
                                                      (cv_presLang_empty_item
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair (cv$Num 110)
                                                               (cv$Pair (cv$Num 111)
                                                                  (cv$Pair (cv$Num 95)
                                                                     (cv$Pair (cv$Num 104)
                                                                        (cv$Pair (cv$Num 97)
                                                                           (cv$Pair (cv$Num 110)
                                                                              (cv$Pair (cv$Num 100)
                                                                                 (cv$Pair (cv$Num 108)
                                                                                    (cv$Pair (cv$Num 101)
                                                                                       (cv$Pair (cv$Num 114) (cv$Num 0))))))))))))))
                                                   (cv$Num 0)))))))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 58) (cv$Pair (cv$Num 61) (cv$Num 0)))))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 67)
                                                      (cv$Pair (cv$Num 117)
                                                         (cv$Pair (cv$Num 114)
                                                            (cv$Pair (cv$Num 114)
                                                               (cv$Pair (cv$Num 72)
                                                                  (cv$Pair (cv$Num 101)
                                                                     (cv$Pair (cv$Num 97)
                                                                        (cv$Pair (cv$Num 112) (cv$Num 0)))))))))))
                                             (cv$Pair (cv_presLang_asm_binop_to_display (cv_fst (cv_snd (cv_snd cv0))))
                                                (cv$Pair
                                                   (cv_presLang_num_to_display (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                                   (cv$Num 0)))))))))
                           (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv0)))
                              (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv0)))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv_presLang_store_name_to_display (cv_fst (cv_snd (cv_snd cv0))))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 60) (cv$Pair (cv$Num 45) (cv$Num 0)))))
                                          (cv$Pair (cv_presLang_num_to_display (cv_snd (cv_snd (cv_snd cv0))))
                                             (cv$Num 0)))))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd cv0))))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 60) (cv$Pair (cv$Num 45) (cv$Num 0)))))
                                          (cv$Pair (cv_presLang_store_name_to_display (cv_snd (cv_snd (cv_snd cv0))))
                                             (cv$Num 0)))))) (cv_presLang_asm_inst_to_display (cv_snd (cv_snd cv0)))))))
                  (cv_if (cv_lt (cv$Num 0) (cv_snd cv0))
                     (cv_presLang_empty_item
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 116)
                              (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 99) (cv$Pair (cv$Num 107) (cv$Num 0)))))))
                     (cv_presLang_empty_item
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 115)
                              (cv$Pair (cv$Num 107) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 112) (cv$Num 0)))))))))
             (cv_presLang_empty_item
                (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 46) (cv$Pair (cv$Num 46) (cv$Pair (cv$Num 46) (cv$Num 0)))))))
          (cv$Num 0))) ∧
  ∀cv_v cv_ns cv_k.
    cv_presLang_stack_prog_to_display_list cv_k cv_ns cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 0) cv_k)
         (let
            cv0 = cv_sub cv_k (cv$Num 1)
          in
            cv$Pair (cv_presLang_stack_prog_to_display cv0 cv_ns (cv_fst cv_v))
              (cv_presLang_stack_prog_to_display_list cv0 cv_ns (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0) -/
mutual
def cv_presLang_stack_prog_to_display (cv_v0 : cv) (cv_ns : cv) (cv_v : cv) : cv :=
  let cv0 := cv.Pair cv_v0 cv_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv0))
      (let cv1 := cv_sub (cv_fst cv0) (cv.Num 1);
      cv_if (cv_ispair (cv_snd cv0))
        (cv_if (cv_lt (cv.Num 15) (cv_fst (cv_snd cv0)))
          (cv_if (cv_lt (cv.Num 24) (cv_fst (cv_snd cv0)))
            (cv_if (cv_lt (cv.Num 28) (cv_fst (cv_snd cv0)))
              (cv_if (cv_lt (cv.Num 30) (cv_fst (cv_snd cv0)))
                (cv_if (cv_lt (cv.Num 31) (cv_fst (cv_snd cv0)))
                  (cv_presLang_item_with_num
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 104)
                        (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 116) (cv.Num 0))))))
                    (cv_snd (cv_snd cv0)))
                  (cv.Pair (cv.Num 2)
                    (cv.Pair
                      (cv.Pair (cv.Num 1)
                        (cv_mlstring_concat
                          (cv.Pair (cv_mlint_num_to_str (cv_fst (cv_snd (cv_snd cv0))))
                            (cv.Pair
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 32)
                                  (cv.Pair (cv.Num 58)
                                    (cv.Pair (cv.Num 61)
                                      (cv.Pair (cv.Num 32)
                                        (cv.Pair (cv.Num 98)
                                          (cv.Pair (cv.Num 105)
                                            (cv.Pair (cv.Num 116)
                                              (cv.Pair (cv.Num 109)
                                                (cv.Pair (cv.Num 97)
                                                  (cv.Pair (cv.Num 112) (cv.Pair (cv.Num 91) (cv.Num 0)))))))))))))
                              (cv.Pair (cv_presLang_num_to_hex_mlstring (cv_snd (cv_snd (cv_snd cv0))))
                                (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 93) (cv.Num 0))) (cv.Num 0)))))))
                      (cv.Num 0))))
                (cv_if (cv_lt (cv.Num 29) (cv_fst (cv_snd cv0)))
                  (cv_presLang_item_with_num
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 115)
                        (cv.Pair (cv.Num 116)
                          (cv.Pair (cv.Num 97)
                            (cv.Pair (cv.Num 99)
                              (cv.Pair (cv.Num 107)
                                (cv.Pair (cv.Num 95)
                                  (cv.Pair (cv.Num 115)
                                    (cv.Pair (cv.Num 101)
                                      (cv.Pair (cv.Num 116)
                                        (cv.Pair (cv.Num 95)
                                          (cv.Pair (cv.Num 115)
                                            (cv.Pair (cv.Num 105)
                                              (cv.Pair (cv.Num 122) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))))))))
                    (cv_snd (cv_snd cv0)))
                  (cv_presLang_item_with_num
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 115)
                        (cv.Pair (cv.Num 116)
                          (cv.Pair (cv.Num 97)
                            (cv.Pair (cv.Num 99)
                              (cv.Pair (cv.Num 107)
                                (cv.Pair (cv.Num 95)
                                  (cv.Pair (cv.Num 103)
                                    (cv.Pair (cv.Num 101)
                                      (cv.Pair (cv.Num 116)
                                        (cv.Pair (cv.Num 95)
                                          (cv.Pair (cv.Num 115)
                                            (cv.Pair (cv.Num 105)
                                              (cv.Pair (cv.Num 122) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))))))))
                    (cv_snd (cv_snd cv0)))))
              (cv_if (cv_lt (cv.Num 26) (cv_fst (cv_snd cv0)))
                (cv_if (cv_lt (cv.Num 27) (cv_fst (cv_snd cv0)))
                  (cv.Pair (cv.Num 2)
                    (cv.Pair
                      (cv.Pair (cv.Num 1)
                        (cv_mlstring_concat
                          (cv.Pair (cv_mlint_num_to_str (cv_fst (cv_snd (cv_snd cv0))))
                            (cv.Pair
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 32)
                                  (cv.Pair (cv.Num 58)
                                    (cv.Pair (cv.Num 61)
                                      (cv.Pair (cv.Num 32)
                                        (cv.Pair (cv.Num 115)
                                          (cv.Pair (cv.Num 116)
                                            (cv.Pair (cv.Num 97)
                                              (cv.Pair (cv.Num 99)
                                                (cv.Pair (cv.Num 107)
                                                  (cv.Pair (cv.Num 91)
                                                    (cv.Pair (cv.Num 118)
                                                      (cv.Pair (cv.Num 97)
                                                        (cv.Pair (cv.Num 114)
                                                          (cv.Pair (cv.Num 32) (cv.Num 0))))))))))))))))
                              (cv.Pair (cv_mlint_num_to_str (cv_snd (cv_snd (cv_snd cv0))))
                                (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 93) (cv.Num 0))) (cv.Num 0)))))))
                      (cv.Num 0)))
                  (cv.Pair (cv.Num 2)
                    (cv.Pair
                      (cv.Pair (cv.Num 1)
                        (cv_mlstring_concat
                          (cv.Pair (cv_mlint_num_to_str (cv_fst (cv_snd (cv_snd cv0))))
                            (cv.Pair
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 32)
                                  (cv.Pair (cv.Num 58)
                                    (cv.Pair (cv.Num 61)
                                      (cv.Pair (cv.Num 32)
                                        (cv.Pair (cv.Num 115)
                                          (cv.Pair (cv.Num 116)
                                            (cv.Pair (cv.Num 97)
                                              (cv.Pair (cv.Num 99)
                                                (cv.Pair (cv.Num 107) (cv.Pair (cv.Num 91) (cv.Num 0))))))))))))
                              (cv.Pair (cv_presLang_num_to_hex_mlstring (cv_snd (cv_snd (cv_snd cv0))))
                                (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 93) (cv.Num 0))) (cv.Num 0)))))))
                      (cv.Num 0))))
                (cv_if (cv_lt (cv.Num 25) (cv_fst (cv_snd cv0)))
                  (cv.Pair (cv.Num 2)
                    (cv.Pair
                      (cv.Pair (cv.Num 1)
                        (cv_mlstring_strcat
                          (cv_mlstring_strcat
                            (cv_mlstring_strcat
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 115)
                                  (cv.Pair (cv.Num 116)
                                    (cv.Pair (cv.Num 97)
                                      (cv.Pair (cv.Num 99)
                                        (cv.Pair (cv.Num 107)
                                          (cv.Pair (cv.Num 91)
                                            (cv.Pair (cv.Num 118)
                                              (cv.Pair (cv.Num 97)
                                                (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 32) (cv.Num 0))))))))))))
                              (cv_mlint_num_to_str (cv_fst (cv_snd (cv_snd cv0)))))
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Num 93)
                                (cv.Pair (cv.Num 32)
                                  (cv.Pair (cv.Num 58) (cv.Pair (cv.Num 61) (cv.Pair (cv.Num 32) (cv.Num 0))))))))
                          (cv_mlint_num_to_str (cv_snd (cv_snd (cv_snd cv0))))))
                      (cv.Num 0)))
                  (cv.Pair (cv.Num 2)
                    (cv.Pair
                      (cv.Pair (cv.Num 1)
                        (cv_mlstring_strcat
                          (cv_mlstring_strcat
                            (cv_mlstring_strcat
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 115)
                                  (cv.Pair (cv.Num 116)
                                    (cv.Pair (cv.Num 97)
                                      (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 107) (cv.Pair (cv.Num 91) (cv.Num 0))))))))
                              (cv_presLang_num_to_hex_mlstring (cv_fst (cv_snd (cv_snd cv0)))))
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Num 93)
                                (cv.Pair (cv.Num 32)
                                  (cv.Pair (cv.Num 58) (cv.Pair (cv.Num 61) (cv.Pair (cv.Num 32) (cv.Num 0))))))))
                          (cv_mlint_num_to_str (cv_snd (cv_snd (cv_snd cv0))))))
                      (cv.Num 0))))))
            (cv_if (cv_lt (cv.Num 20) (cv_fst (cv_snd cv0)))
              (cv_if (cv_lt (cv.Num 22) (cv_fst (cv_snd cv0)))
                (cv_if (cv_lt (cv.Num 23) (cv_fst (cv_snd cv0)))
                  (cv_presLang_item_with_num
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 115)
                        (cv.Pair (cv.Num 116)
                          (cv.Pair (cv.Num 97)
                            (cv.Pair (cv.Num 99)
                              (cv.Pair (cv.Num 107)
                                (cv.Pair (cv.Num 95)
                                  (cv.Pair (cv.Num 102)
                                    (cv.Pair (cv.Num 114)
                                      (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))))
                    (cv_snd (cv_snd cv0)))
                  (cv_presLang_item_with_num
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 115)
                        (cv.Pair (cv.Num 116)
                          (cv.Pair (cv.Num 97)
                            (cv.Pair (cv.Num 99)
                              (cv.Pair (cv.Num 107)
                                (cv.Pair (cv.Num 95)
                                  (cv.Pair (cv.Num 97)
                                    (cv.Pair (cv.Num 108)
                                      (cv.Pair (cv.Num 108)
                                        (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 99) (cv.Num 0)))))))))))))
                    (cv_snd (cv_snd cv0))))
                (cv_if (cv_lt (cv.Num 21) (cv_fst (cv_snd cv0)))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 114)
                            (cv.Pair (cv.Num 97)
                              (cv.Pair (cv.Num 119)
                                (cv.Pair (cv.Num 95)
                                  (cv.Pair (cv.Num 99)
                                    (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 108) (cv.Num 0))))))))))
                        (cv.Pair
                          (cv.Pair (cv.Num 1)
                            (cv_presLang_attach_name cv_ns (cv.Pair (cv.Num 1) (cv_snd (cv_snd cv0)))))
                          (cv.Num 0)))))
                  (cv_presLang_item_with_nums
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 100)
                        (cv.Pair (cv.Num 97)
                          (cv.Pair (cv.Num 116)
                            (cv.Pair (cv.Num 97)
                              (cv.Pair (cv.Num 95)
                                (cv.Pair (cv.Num 98)
                                  (cv.Pair (cv.Num 117)
                                    (cv.Pair (cv.Num 102)
                                      (cv.Pair (cv.Num 102)
                                        (cv.Pair (cv.Num 101)
                                          (cv.Pair (cv.Num 114)
                                            (cv.Pair (cv.Num 95)
                                              (cv.Pair (cv.Num 119)
                                                (cv.Pair (cv.Num 114)
                                                  (cv.Pair (cv.Num 105)
                                                    (cv.Pair (cv.Num 116)
                                                      (cv.Pair (cv.Num 101) (cv.Num 0)))))))))))))))))))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv0))) (cv.Pair (cv_snd (cv_snd (cv_snd cv0))) (cv.Num 0))))))
              (cv_if (cv_lt (cv.Num 18) (cv_fst (cv_snd cv0)))
                (cv_if (cv_lt (cv.Num 19) (cv_fst (cv_snd cv0)))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 115)
                            (cv.Pair (cv.Num 104)
                              (cv.Pair (cv.Num 95)
                                (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 109) (cv.Num 0))))))))
                        (cv.Pair (cv_presLang_asm_memop_to_display (cv_fst (cv_snd (cv_snd cv0))))
                          (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                            (cv.Pair (cv_presLang_asm_addr_to_display (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                              (cv.Num 0)))))))
                  (cv_presLang_item_with_nums
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 105)
                        (cv.Pair (cv.Num 110)
                          (cv.Pair (cv.Num 115)
                            (cv.Pair (cv.Num 116)
                              (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 108) (cv.Num 0)))))))))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                              (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                (cv.Num 0)))))))))
                (cv_if (cv_lt (cv.Num 16) (cv_fst (cv_snd cv0)))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 108)
                            (cv.Pair (cv.Num 111)
                              (cv.Pair (cv.Num 99)
                                (cv.Pair (cv.Num 95)
                                  (cv.Pair (cv.Num 118)
                                    (cv.Pair (cv.Num 97)
                                      (cv.Pair (cv.Num 108)
                                        (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 101) (cv.Num 0)))))))))))
                        (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd cv0))))
                          (cv.Pair
                            (cv.Pair (cv.Num 1)
                              (cv_presLang_attach_name cv_ns
                                (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))))
                            (cv.Pair (cv_presLang_num_to_display (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                              (cv.Num 0)))))))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 102) (cv.Pair (cv.Num 102) (cv.Pair (cv.Num 105) (cv.Num 0)))))
                        (cv.Pair (cv_presLang_string_imp (cv_fst (cv_snd (cv_snd cv0))))
                          (cv_MAP_num_to_display
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                    (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                      (cv.Num 0)))))))))))))))
          (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv0)))
            (cv_if (cv_lt (cv.Num 11) (cv_fst (cv_snd cv0)))
              (cv_if (cv_lt (cv.Num 13) (cv_fst (cv_snd cv0)))
                (cv_if (cv_lt (cv.Num 14) (cv_fst (cv_snd cv0)))
                  (cv_presLang_item_with_num
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 99)
                        (cv.Pair (cv.Num 111)
                          (cv.Pair (cv.Num 110)
                            (cv.Pair (cv.Num 116)
                              (cv.Pair (cv.Num 105)
                                (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))
                    (cv_snd (cv_snd cv0)))
                  (cv_presLang_item_with_num
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 98)
                        (cv.Pair (cv.Num 114)
                          (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 107) (cv.Num 0)))))))
                    (cv_snd (cv_snd cv0))))
                (cv_if (cv_lt (cv.Num 12) (cv_fst (cv_snd cv0)))
                  (cv_presLang_item_with_num
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 114)
                        (cv.Pair (cv.Num 101)
                          (cv.Pair (cv.Num 116)
                            (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 110) (cv.Num 0))))))))
                    (cv_snd (cv_snd cv0)))
                  (cv_presLang_item_with_num
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 114)
                        (cv.Pair (cv.Num 97)
                          (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 101) (cv.Num 0)))))))
                    (cv_snd (cv_snd cv0)))))
              (cv_if (cv_lt (cv.Num 9) (cv_fst (cv_snd cv0)))
                (cv_if (cv_lt (cv.Num 10) (cv_fst (cv_snd cv0)))
                  (cv_presLang_item_with_nums
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 115)
                        (cv.Pair (cv.Num 116)
                          (cv.Pair (cv.Num 111)
                            (cv.Pair (cv.Num 114)
                              (cv.Pair (cv.Num 101)
                                (cv.Pair (cv.Num 95)
                                  (cv.Pair (cv.Num 99)
                                    (cv.Pair (cv.Num 111)
                                      (cv.Pair (cv.Num 110)
                                        (cv.Pair (cv.Num 115)
                                          (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 115) (cv.Num 0))))))))))))))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv.Num 0))))
                  (cv_presLang_item_with_num
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 97)
                        (cv.Pair (cv.Num 108)
                          (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 99) (cv.Num 0)))))))
                    (cv_snd (cv_snd cv0))))
                (cv_if (cv_lt (cv.Num 8) (cv_fst (cv_snd cv0)))
                  (cv_presLang_item_with_nums
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 106)
                        (cv.Pair (cv.Num 117)
                          (cv.Pair (cv.Num 109)
                            (cv.Pair (cv.Num 112)
                              (cv.Pair (cv.Num 95)
                                (cv.Pair (cv.Num 108)
                                  (cv.Pair (cv.Num 111)
                                    (cv.Pair (cv.Num 119)
                                      (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 114) (cv.Num 0))))))))))))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                        (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd cv0)))) (cv.Num 0)))))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 108)
                            (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 112) (cv.Num 0))))))
                        (cv.Pair (cv_presLang_stack_prog_to_display cv1 cv_ns (cv_snd (cv_snd cv0))) (cv.Num 0))))))))
            (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv0)))
              (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv0)))
                (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv0)))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 102) (cv.Num 0))))
                        (cv.Pair
                          (cv.Pair (cv.Num 2)
                            (cv.Pair (cv_presLang_asm_cmp_to_display (cv_fst (cv_snd (cv_snd cv0))))
                              (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                                (cv.Pair
                                  (cv_presLang_asm_reg_imm_to_display (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                  (cv.Num 0)))))
                          (cv.Pair
                            (cv_presLang_stack_prog_to_display cv1 cv_ns
                              (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                            (cv.Pair
                              (cv_presLang_stack_prog_to_display cv1 cv_ns
                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                              (cv.Num 0)))))))
                  (let cv2 :=
                    cv_misc_append
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv_presLang_stack_seqs (cv_fst (cv_snd (cv_snd cv0))))
                          (cv_presLang_stack_seqs (cv_snd (cv_snd (cv_snd cv0))))));
                  cv_presLang_separate_lines
                    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 113) (cv.Num 0)))))
                    (cv_presLang_stack_prog_to_display_list cv1 cv_ns cv2)))
                (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv0)))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 99)
                            (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 108) (cv.Num 0))))))
                        (cv.Pair
                          (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv0))))
                            (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd (cv_snd cv0)))))
                              (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv0))))))
                                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv0)))))))
                                  (cv.Pair (cv.Num 0)
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair
                                        (cv.Pair (cv.Num 0)
                                          (cv.Pair (cv.Num 114)
                                            (cv.Pair (cv.Num 101)
                                              (cv.Pair (cv.Num 116)
                                                (cv.Pair (cv.Num 117)
                                                  (cv.Pair (cv.Num 114)
                                                    (cv.Pair (cv.Num 110)
                                                      (cv.Pair (cv.Num 105)
                                                        (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 103) (cv.Num 0)))))))))))
                                        (cv.Pair
                                          (cv_presLang_num_to_display
                                            (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv0)))))))
                                          (cv.Pair
                                            (cv.Pair (cv.Num 1)
                                              (cv_presLang_attach_name cv_ns
                                                (cv.Pair (cv.Num 1)
                                                  (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv0))))))))))
                                            (cv.Pair
                                              (cv_presLang_num_to_display
                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv0))))))))
                                              (cv.Pair
                                                (cv_presLang_stack_prog_to_display cv1 cv_ns
                                                  (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv0))))))
                                                (cv.Num 0))))))))
                                  (cv.Num 0))
                                (cv.Num 0))
                              (cv.Num 0))
                            (cv_presLang_empty_item
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 116)
                                  (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 108) (cv.Num 0))))))))
                          (cv.Pair
                            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv0))))))
                              (cv_presLang_item_with_num
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 103) (cv.Num 0)))))
                                (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv0))))))
                              (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair (cv.Num 0)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 0)
                                        (cv.Pair (cv.Num 100)
                                          (cv.Pair (cv.Num 105)
                                            (cv.Pair (cv.Num 114)
                                              (cv.Pair (cv.Num 101)
                                                (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 116) (cv.Num 0))))))))
                                      (cv.Pair
                                        (cv.Pair (cv.Num 1)
                                          (cv_presLang_attach_name cv_ns
                                            (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv0))))))))
                                        (cv.Num 0)))))
                                (cv.Num 0)))
                            (cv.Pair
                              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair (cv.Num 0)
                                        (cv.Pair
                                          (cv.Pair (cv.Num 0)
                                            (cv.Pair (cv.Num 104)
                                              (cv.Pair (cv.Num 97)
                                                (cv.Pair (cv.Num 110)
                                                  (cv.Pair (cv.Num 100)
                                                    (cv.Pair (cv.Num 108)
                                                      (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 114) (cv.Num 0)))))))))
                                          (cv.Pair
                                            (cv.Pair (cv.Num 1)
                                              (cv_presLang_attach_name cv_ns
                                                (cv.Pair (cv.Num 1)
                                                  (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))
                                            (cv.Pair
                                              (cv_presLang_num_to_display
                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                                              (cv.Pair
                                                (cv_presLang_stack_prog_to_display cv1 cv_ns
                                                  (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                                (cv.Num 0)))))))
                                    (cv.Num 0))
                                  (cv.Num 0))
                                (cv_presLang_empty_item
                                  (cv.Pair (cv.Num 0)
                                    (cv.Pair (cv.Num 110)
                                      (cv.Pair (cv.Num 111)
                                        (cv.Pair (cv.Num 95)
                                          (cv.Pair (cv.Num 104)
                                            (cv.Pair (cv.Num 97)
                                              (cv.Pair (cv.Num 110)
                                                (cv.Pair (cv.Num 100)
                                                  (cv.Pair (cv.Num 108)
                                                    (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 114) (cv.Num 0))))))))))))))
                              (cv.Num 0)))))))
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                      (cv.Pair
                        (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 58) (cv.Pair (cv.Num 61) (cv.Num 0)))))
                        (cv.Pair
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Num 67)
                                (cv.Pair (cv.Num 117)
                                  (cv.Pair (cv.Num 114)
                                    (cv.Pair (cv.Num 114)
                                      (cv.Pair (cv.Num 72)
                                        (cv.Pair (cv.Num 101)
                                          (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 112) (cv.Num 0)))))))))))
                          (cv.Pair (cv_presLang_asm_binop_to_display (cv_fst (cv_snd (cv_snd cv0))))
                            (cv.Pair (cv_presLang_num_to_display (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                              (cv.Num 0)))))))))
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv0)))
                (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv0)))
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv_presLang_store_name_to_display (cv_fst (cv_snd (cv_snd cv0))))
                      (cv.Pair
                        (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 60) (cv.Pair (cv.Num 45) (cv.Num 0)))))
                        (cv.Pair (cv_presLang_num_to_display (cv_snd (cv_snd (cv_snd cv0)))) (cv.Num 0)))))
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd (cv_snd cv0))))
                      (cv.Pair
                        (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 60) (cv.Pair (cv.Num 45) (cv.Num 0)))))
                        (cv.Pair (cv_presLang_store_name_to_display (cv_snd (cv_snd (cv_snd cv0)))) (cv.Num 0))))))
                (cv_presLang_asm_inst_to_display (cv_snd (cv_snd cv0)))))))
        (cv_if (cv_lt (cv.Num 0) (cv_snd cv0))
          (cv_presLang_empty_item
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 107) (cv.Num 0)))))))
          (cv_presLang_empty_item
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 107) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 112) (cv.Num 0)))))))))
      (cv_presLang_empty_item
        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 46) (cv.Pair (cv.Num 46) (cv.Pair (cv.Num 46) (cv.Num 0)))))))
    (cv.Num 0)
def cv_presLang_stack_prog_to_display_list (cv_k : cv) (cv_ns : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 0) cv_k)
      (let cv0 := cv_sub cv_k (cv.Num 1);
      cv.Pair (cv_presLang_stack_prog_to_display cv0 cv_ns (cv_fst cv_v))
        (cv_presLang_stack_prog_to_display_list cv0 cv_ns (cv_snd cv_v)))
      (cv.Num 0))
    (cv.Num 0)
end

/- HOL4: (∀cv_d.
     cv_presLang_source_to_display_dec cv_d =
     cv_if (cv_lt (cv$Num 3) (cv_fst cv_d))
       (cv_if (cv_lt (cv$Num 5) (cv_fst cv_d))
          (cv_if (cv_lt (cv$Num 6) (cv_fst cv_d))
             (cv_if (cv_lt (cv$Num 7) (cv_fst cv_d))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 68)
                               (cv$Pair (cv$Num 111)
                                  (cv$Pair (cv$Num 112) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 110) (cv$Num 0)))))))
                         (cv$Pair (cv$Pair (cv$Num 2) (cv_MAP_String (cv_snd (cv_snd cv_d)))) (cv$Num 0)))))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 68)
                               (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 118) (cv$Num 0))))))
                         (cv$Pair (cv$Pair (cv$Num 1) (cv_snd cv_d)) (cv$Num 0))))))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Num 0)
                   (cv$Pair
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv$Num 68)
                            (cv$Pair (cv$Num 108)
                               (cv$Pair (cv$Num 111)
                                  (cv$Pair (cv$Num 99) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Num 0))))))))
                      (cv$Pair (cv$Pair (cv$Num 2) (cv_presLang_source_to_display_dec_list (cv_fst (cv_snd cv_d))))
                         (cv$Pair (cv$Pair (cv$Num 2) (cv_presLang_source_to_display_dec_list (cv_snd (cv_snd cv_d))))
                            (cv$Num 0)))))))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_d))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Num 0)
                   (cv$Pair
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv$Num 68)
                            (cv$Pair (cv$Num 109) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 100) (cv$Num 0))))))
                      (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_d)))
                         (cv$Pair (cv$Pair (cv$Num 2) (cv_presLang_source_to_display_dec_list (cv_snd (cv_snd cv_d))))
                            (cv$Num 0))))))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Num 0)
                   (cv$Pair
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv$Num 68)
                            (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 120) (cv$Pair (cv$Num 110) (cv$Num 0))))))
                      (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_d))))
                         (cv$Pair (cv$Pair (cv$Num 2) (cv_MAP_ast_t_to_display (cv_snd (cv_snd (cv_snd cv_d)))))
                            (cv$Num 0))))))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_d))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_d))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Num 0)
                   (cv$Pair
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv$Num 68)
                            (cv$Pair (cv$Num 116)
                               (cv$Pair (cv$Num 97)
                                  (cv$Pair (cv$Num 98)
                                     (cv$Pair (cv$Num 98)
                                        (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 118) (cv$Num 0))))))))))
                      (cv$Pair (cv$Pair (cv$Num 2) (cv_MAP_String (cv_fst (cv_snd (cv_snd cv_d)))))
                         (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_snd (cv_snd cv_d)))))
                            (cv$Pair (cv_presLang_ast_t_to_display (cv_snd (cv_snd (cv_snd (cv_snd cv_d))))) (cv$Num 0)))))))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Num 0)
                   (cv$Pair
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv$Num 68)
                            (cv$Pair (cv$Num 116)
                               (cv$Pair (cv$Num 121) (cv$Pair (cv$Num 112) (cv$Pair (cv$Num 101) (cv$Num 0)))))))
                      (cv_MAP_lam_pair_CASE_lam_lam_pair_15 (cv_snd (cv_snd cv_d)))))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_d))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Num 0)
                   (cv$Pair
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv$Num 68)
                            (cv$Pair (cv$Num 108)
                               (cv$Pair (cv$Num 101)
                                  (cv$Pair (cv$Num 116)
                                     (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 99) (cv$Num 0)))))))))
                      (cv_MAP_lam_pair_CASE_lam_lam_pair_14 (cv_snd (cv_snd cv_d))))))
             (cv_if (cv_ispair cv_d)
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 68)
                               (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 116) (cv$Num 0))))))
                         (cv$Pair (cv_presLang_pat_to_display (cv_fst (cv_snd (cv_snd cv_d))))
                            (cv$Pair (cv_presLang_exp_to_display (cv_snd (cv_snd (cv_snd cv_d)))) (cv$Num 0))))))
                (cv$Num 0))))) ∧
  ∀cv_v.
    cv_presLang_source_to_display_dec_list cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair (cv_presLang_source_to_display_dec (cv_fst cv_v)) (cv_presLang_source_to_display_dec_list (cv_snd cv_v)))
      (cv$Num 0) -/
mutual
def cv_presLang_source_to_display_dec (cv_d : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) (cv_fst cv_d))
    (cv_if (cv_lt (cv.Num 5) (cv_fst cv_d))
      (cv_if (cv_lt (cv.Num 6) (cv_fst cv_d))
        (cv_if (cv_lt (cv.Num 7) (cv_fst cv_d))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 68)
                    (cv.Pair (cv.Num 111)
                      (cv.Pair (cv.Num 112) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 110) (cv.Num 0)))))))
                (cv.Pair (cv.Pair (cv.Num 2) (cv_MAP_String (cv_snd (cv_snd cv_d)))) (cv.Num 0)))))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 68) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 118) (cv.Num 0))))))
                (cv.Pair (cv.Pair (cv.Num 1) (cv_snd cv_d)) (cv.Num 0))))))
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 68)
                  (cv.Pair (cv.Num 108)
                    (cv.Pair (cv.Num 111)
                      (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Num 0))))))))
              (cv.Pair (cv.Pair (cv.Num 2) (cv_presLang_source_to_display_dec_list (cv_fst (cv_snd cv_d))))
                (cv.Pair (cv.Pair (cv.Num 2) (cv_presLang_source_to_display_dec_list (cv_snd (cv_snd cv_d))))
                  (cv.Num 0)))))))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_d))
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 68) (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 100) (cv.Num 0))))))
              (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_d)))
                (cv.Pair (cv.Pair (cv.Num 2) (cv_presLang_source_to_display_dec_list (cv_snd (cv_snd cv_d))))
                  (cv.Num 0))))))
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 68) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 120) (cv.Pair (cv.Num 110) (cv.Num 0))))))
              (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_d))))
                (cv.Pair (cv.Pair (cv.Num 2) (cv_MAP_ast_t_to_display (cv_snd (cv_snd (cv_snd cv_d)))))
                  (cv.Num 0))))))))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_d))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_d))
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 68)
                  (cv.Pair (cv.Num 116)
                    (cv.Pair (cv.Num 97)
                      (cv.Pair (cv.Num 98)
                        (cv.Pair (cv.Num 98)
                          (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 118) (cv.Num 0))))))))))
              (cv.Pair (cv.Pair (cv.Num 2) (cv_MAP_String (cv_fst (cv_snd (cv_snd cv_d)))))
                (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_snd (cv_snd cv_d)))))
                  (cv.Pair (cv_presLang_ast_t_to_display (cv_snd (cv_snd (cv_snd (cv_snd cv_d))))) (cv.Num 0)))))))
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 68)
                  (cv.Pair (cv.Num 116)
                    (cv.Pair (cv.Num 121) (cv.Pair (cv.Num 112) (cv.Pair (cv.Num 101) (cv.Num 0)))))))
              (cv_MAP_lam_pair_CASE_lam_lam_pair_15 (cv_snd (cv_snd cv_d)))))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_d))
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 68)
                  (cv.Pair (cv.Num 108)
                    (cv.Pair (cv.Num 101)
                      (cv.Pair (cv.Num 116)
                        (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 99) (cv.Num 0)))))))))
              (cv_MAP_lam_pair_CASE_lam_lam_pair_14 (cv_snd (cv_snd cv_d))))))
        (cv_if (cv_ispair cv_d)
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 68) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 116) (cv.Num 0))))))
                (cv.Pair (cv_presLang_pat_to_display (cv_fst (cv_snd (cv_snd cv_d))))
                  (cv.Pair (cv_presLang_exp_to_display (cv_snd (cv_snd (cv_snd cv_d)))) (cv.Num 0))))))
          (cv.Num 0))))
def cv_presLang_source_to_display_dec_list (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv.Pair (cv_presLang_source_to_display_dec (cv_fst cv_v)) (cv_presLang_source_to_display_dec_list (cv_snd cv_v)))
    (cv.Num 0)
end

/- HOL4: ∀cv_v.
    cv_presLang_opw_to_display cv_v =
    cv_if (cv_lt (cv$Num 1) cv_v)
      (cv_if (cv_lt (cv$Num 2) cv_v)
         (cv_if (cv_lt (cv$Num 3) cv_v)
            (cv_presLang_empty_item
               (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 83) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 98) (cv$Num 0))))))
            (cv_presLang_empty_item
               (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 65) (cv$Pair (cv$Num 100) (cv$Pair (cv$Num 100) (cv$Num 0)))))))
         (cv_presLang_empty_item
            (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 88) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 114) (cv$Num 0)))))))
      (cv_if (cv_lt (cv$Num 0) cv_v)
         (cv_presLang_empty_item
            (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 79) (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 119) (cv$Num 0))))))
         (cv_presLang_empty_item
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 65) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 100) (cv$Pair (cv$Num 119) (cv$Num 0)))))))) -/
def cv_presLang_opw_to_display (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) cv_v)
    (cv_if (cv_lt (cv.Num 2) cv_v)
      (cv_if (cv_lt (cv.Num 3) cv_v)
        (cv_presLang_empty_item
          (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 83) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 98) (cv.Num 0))))))
        (cv_presLang_empty_item
          (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 65) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 100) (cv.Num 0)))))))
      (cv_presLang_empty_item
        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 88) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 114) (cv.Num 0)))))))
    (cv_if (cv_lt (cv.Num 0) cv_v)
      (cv_presLang_empty_item
        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 79) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 119) (cv.Num 0))))))
      (cv_presLang_empty_item
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 65) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 119) (cv.Num 0))))))))

/- HOL4: ∀cv_ocon.
    cv_presLang_opt_con_to_display cv_ocon =
    cv_if (cv_ispair cv_ocon)
      (cv_if (cv_ispair (cv_snd cv_ocon))
         (cv_if (cv_ispair (cv_snd (cv_snd cv_ocon)))
            (cv_presLang_item_with_nums
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 67)
                     (cv$Pair (cv$Num 111)
                        (cv$Pair (cv$Num 110)
                           (cv$Pair (cv$Num 73)
                              (cv$Pair (cv$Num 100)
                                 (cv$Pair (cv$Num 84)
                                    (cv$Pair (cv$Num 121)
                                       (cv$Pair (cv$Num 112) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 100) (cv$Num 0))))))))))))
               (cv$Pair (cv_fst (cv_snd cv_ocon)) (cv$Pair (cv_snd (cv_snd (cv_snd cv_ocon))) (cv$Num 0))))
            (cv_presLang_item_with_num
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 67)
                     (cv$Pair (cv$Num 111)
                        (cv$Pair (cv$Num 110)
                           (cv$Pair (cv$Num 73)
                              (cv$Pair (cv$Num 100)
                                 (cv$Pair (cv$Num 85)
                                    (cv$Pair (cv$Num 110)
                                       (cv$Pair (cv$Num 116)
                                          (cv$Pair (cv$Num 121)
                                             (cv$Pair (cv$Num 112)
                                                (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 100) (cv$Num 0))))))))))))))
               (cv_fst (cv_snd cv_ocon)))) (cv$Num 0))
      (cv_presLang_empty_item
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 67)
               (cv$Pair (cv$Num 111)
                  (cv$Pair (cv$Num 110)
                     (cv$Pair (cv$Num 73)
                        (cv$Pair (cv$Num 100)
                           (cv$Pair (cv$Num 78)
                              (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 101) (cv$Num 0)))))))))))) -/
def cv_presLang_opt_con_to_display (cv_ocon : cv) : cv :=
  cv_if (cv_ispair cv_ocon)
    (cv_if (cv_ispair (cv_snd cv_ocon))
      (cv_if (cv_ispair (cv_snd (cv_snd cv_ocon)))
        (cv_presLang_item_with_nums
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 67)
              (cv.Pair (cv.Num 111)
                (cv.Pair (cv.Num 110)
                  (cv.Pair (cv.Num 73)
                    (cv.Pair (cv.Num 100)
                      (cv.Pair (cv.Num 84)
                        (cv.Pair (cv.Num 121)
                          (cv.Pair (cv.Num 112) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 100) (cv.Num 0))))))))))))
          (cv.Pair (cv_fst (cv_snd cv_ocon)) (cv.Pair (cv_snd (cv_snd (cv_snd cv_ocon))) (cv.Num 0))))
        (cv_presLang_item_with_num
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 67)
              (cv.Pair (cv.Num 111)
                (cv.Pair (cv.Num 110)
                  (cv.Pair (cv.Num 73)
                    (cv.Pair (cv.Num 100)
                      (cv.Pair (cv.Num 85)
                        (cv.Pair (cv.Num 110)
                          (cv.Pair (cv.Num 116)
                            (cv.Pair (cv.Num 121)
                              (cv.Pair (cv.Num 112) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 100) (cv.Num 0))))))))))))))
          (cv_fst (cv_snd cv_ocon))))
      (cv.Num 0))
    (cv_presLang_empty_item
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 67)
          (cv.Pair (cv.Num 111)
            (cv.Pair (cv.Num 110)
              (cv.Pair (cv.Num 73)
                (cv.Pair (cv.Num 100)
                  (cv.Pair (cv.Num 78)
                    (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))))

/- HOL4: ∀cv_n cv_h.
    cv_presLang_num_to_varn_list cv_h cv_n =
    cv_if (cv_lt (cv$Num 0) cv_n)
      (cv$Pair (cv_presLang_num_to_varn (cv_add cv_h cv_n)) (cv_presLang_num_to_varn_list cv_h (cv_sub cv_n (cv$Num 1))))
      (cv$Num 0) -/
def cv_presLang_num_to_varn_list (cv_h : cv) (cv_n : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_n)
    (cv.Pair (cv_presLang_num_to_varn (cv_add cv_h cv_n)) (cv_presLang_num_to_varn_list cv_h (cv_sub cv_n (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_op.
    cv_presLang_fp_uop_to_display cv_op =
    cv_if (cv_lt (cv$Num 0) cv_op)
      (cv_if (cv_lt (cv$Num 1) cv_op)
         (cv_presLang_empty_item
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 70)
                  (cv$Pair (cv$Num 80)
                     (cv$Pair (cv$Num 95)
                        (cv$Pair (cv$Num 83)
                           (cv$Pair (cv$Num 113) (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 116) (cv$Num 0))))))))))
         (cv_presLang_empty_item
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 70)
                  (cv$Pair (cv$Num 80)
                     (cv$Pair (cv$Num 95) (cv$Pair (cv$Num 78) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 103) (cv$Num 0))))))))))
      (cv_presLang_empty_item
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 70)
               (cv$Pair (cv$Num 80)
                  (cv$Pair (cv$Num 95) (cv$Pair (cv$Num 65) (cv$Pair (cv$Num 98) (cv$Pair (cv$Num 115) (cv$Num 0))))))))) -/
def cv_presLang_fp_uop_to_display (cv_op : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_op)
    (cv_if (cv_lt (cv.Num 1) cv_op)
      (cv_presLang_empty_item
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 70)
            (cv.Pair (cv.Num 80)
              (cv.Pair (cv.Num 95)
                (cv.Pair (cv.Num 83)
                  (cv.Pair (cv.Num 113) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 116) (cv.Num 0))))))))))
      (cv_presLang_empty_item
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 70)
            (cv.Pair (cv.Num 80)
              (cv.Pair (cv.Num 95) (cv.Pair (cv.Num 78) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 103) (cv.Num 0))))))))))
    (cv_presLang_empty_item
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 70)
          (cv.Pair (cv.Num 80)
            (cv.Pair (cv.Num 95) (cv.Pair (cv.Num 65) (cv.Pair (cv.Num 98) (cv.Pair (cv.Num 115) (cv.Num 0)))))))))

/- HOL4: ∀cv_op.
    cv_presLang_fp_top_to_display cv_op =
    cv_presLang_empty_item
      (cv$Pair (cv$Num 0)
         (cv$Pair (cv$Num 70)
            (cv$Pair (cv$Num 80)
               (cv$Pair (cv$Num 95) (cv$Pair (cv$Num 70) (cv$Pair (cv$Num 109) (cv$Pair (cv$Num 97) (cv$Num 0)))))))) -/
def cv_presLang_fp_top_to_display (cv_op : cv) : cv :=
  cv_presLang_empty_item
    (cv.Pair (cv.Num 0)
      (cv.Pair (cv.Num 70)
        (cv.Pair (cv.Num 80)
          (cv.Pair (cv.Num 95) (cv.Pair (cv.Num 70) (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 97) (cv.Num 0))))))))

/- HOL4: ∀cv_cmp.
    cv_presLang_fp_cmp_to_display cv_cmp =
    cv_if (cv_lt (cv$Num 1) cv_cmp)
      (cv_if (cv_lt (cv$Num 2) cv_cmp)
         (cv_if (cv_lt (cv$Num 3) cv_cmp)
            (cv_presLang_empty_item
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 70)
                     (cv$Pair (cv$Num 80)
                        (cv$Pair (cv$Num 95)
                           (cv$Pair (cv$Num 69)
                              (cv$Pair (cv$Num 113)
                                 (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Num 0)))))))))))
            (cv_presLang_empty_item
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 70)
                     (cv$Pair (cv$Num 80)
                        (cv$Pair (cv$Num 95)
                           (cv$Pair (cv$Num 71)
                              (cv$Pair (cv$Num 114)
                                 (cv$Pair (cv$Num 101)
                                    (cv$Pair (cv$Num 97)
                                       (cv$Pair (cv$Num 116)
                                          (cv$Pair (cv$Num 101)
                                             (cv$Pair (cv$Num 114)
                                                (cv$Pair (cv$Num 69)
                                                   (cv$Pair (cv$Num 113)
                                                      (cv$Pair (cv$Num 117)
                                                         (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Num 0)))))))))))))))))))
         (cv_presLang_empty_item
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 70)
                  (cv$Pair (cv$Num 80)
                     (cv$Pair (cv$Num 95)
                        (cv$Pair (cv$Num 71)
                           (cv$Pair (cv$Num 114)
                              (cv$Pair (cv$Num 101)
                                 (cv$Pair (cv$Num 97)
                                    (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 114) (cv$Num 0))))))))))))))
      (cv_if (cv_lt (cv$Num 0) cv_cmp)
         (cv_presLang_empty_item
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 70)
                  (cv$Pair (cv$Num 80)
                     (cv$Pair (cv$Num 95)
                        (cv$Pair (cv$Num 76)
                           (cv$Pair (cv$Num 101)
                              (cv$Pair (cv$Num 115)
                                 (cv$Pair (cv$Num 115)
                                    (cv$Pair (cv$Num 69)
                                       (cv$Pair (cv$Num 113)
                                          (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Num 0)))))))))))))))
         (cv_presLang_empty_item
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 70)
                  (cv$Pair (cv$Num 80)
                     (cv$Pair (cv$Num 95)
                        (cv$Pair (cv$Num 76)
                           (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 115) (cv$Num 0))))))))))) -/
def cv_presLang_fp_cmp_to_display (cv_cmp : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) cv_cmp)
    (cv_if (cv_lt (cv.Num 2) cv_cmp)
      (cv_if (cv_lt (cv.Num 3) cv_cmp)
        (cv_presLang_empty_item
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 70)
              (cv.Pair (cv.Num 80)
                (cv.Pair (cv.Num 95)
                  (cv.Pair (cv.Num 69)
                    (cv.Pair (cv.Num 113)
                      (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Num 0)))))))))))
        (cv_presLang_empty_item
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 70)
              (cv.Pair (cv.Num 80)
                (cv.Pair (cv.Num 95)
                  (cv.Pair (cv.Num 71)
                    (cv.Pair (cv.Num 114)
                      (cv.Pair (cv.Num 101)
                        (cv.Pair (cv.Num 97)
                          (cv.Pair (cv.Num 116)
                            (cv.Pair (cv.Num 101)
                              (cv.Pair (cv.Num 114)
                                (cv.Pair (cv.Num 69)
                                  (cv.Pair (cv.Num 113)
                                    (cv.Pair (cv.Num 117)
                                      (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Num 0)))))))))))))))))))
      (cv_presLang_empty_item
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 70)
            (cv.Pair (cv.Num 80)
              (cv.Pair (cv.Num 95)
                (cv.Pair (cv.Num 71)
                  (cv.Pair (cv.Num 114)
                    (cv.Pair (cv.Num 101)
                      (cv.Pair (cv.Num 97)
                        (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 114) (cv.Num 0))))))))))))))
    (cv_if (cv_lt (cv.Num 0) cv_cmp)
      (cv_presLang_empty_item
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 70)
            (cv.Pair (cv.Num 80)
              (cv.Pair (cv.Num 95)
                (cv.Pair (cv.Num 76)
                  (cv.Pair (cv.Num 101)
                    (cv.Pair (cv.Num 115)
                      (cv.Pair (cv.Num 115)
                        (cv.Pair (cv.Num 69)
                          (cv.Pair (cv.Num 113)
                            (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Num 0)))))))))))))))
      (cv_presLang_empty_item
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 70)
            (cv.Pair (cv.Num 80)
              (cv.Pair (cv.Num 95)
                (cv.Pair (cv.Num 76)
                  (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 115) (cv.Num 0)))))))))))

/- HOL4: ∀cv_op.
    cv_presLang_fp_bop_to_display cv_op =
    cv_if (cv_lt (cv$Num 1) cv_op)
      (cv_if (cv_lt (cv$Num 2) cv_op)
         (cv_presLang_empty_item
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 70)
                  (cv$Pair (cv$Num 80)
                     (cv$Pair (cv$Num 95) (cv$Pair (cv$Num 68) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 118) (cv$Num 0)))))))))
         (cv_presLang_empty_item
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 70)
                  (cv$Pair (cv$Num 80)
                     (cv$Pair (cv$Num 95) (cv$Pair (cv$Num 77) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 108) (cv$Num 0))))))))))
      (cv_if (cv_lt (cv$Num 0) cv_op)
         (cv_presLang_empty_item
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 70)
                  (cv$Pair (cv$Num 80)
                     (cv$Pair (cv$Num 95) (cv$Pair (cv$Num 83) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 98) (cv$Num 0)))))))))
         (cv_presLang_empty_item
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 70)
                  (cv$Pair (cv$Num 80)
                     (cv$Pair (cv$Num 95) (cv$Pair (cv$Num 65) (cv$Pair (cv$Num 100) (cv$Pair (cv$Num 100) (cv$Num 0)))))))))) -/
def cv_presLang_fp_bop_to_display (cv_op : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) cv_op)
    (cv_if (cv_lt (cv.Num 2) cv_op)
      (cv_presLang_empty_item
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 70)
            (cv.Pair (cv.Num 80)
              (cv.Pair (cv.Num 95) (cv.Pair (cv.Num 68) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 118) (cv.Num 0)))))))))
      (cv_presLang_empty_item
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 70)
            (cv.Pair (cv.Num 80)
              (cv.Pair (cv.Num 95) (cv.Pair (cv.Num 77) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 108) (cv.Num 0))))))))))
    (cv_if (cv_lt (cv.Num 0) cv_op)
      (cv_presLang_empty_item
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 70)
            (cv.Pair (cv.Num 80)
              (cv.Pair (cv.Num 95) (cv.Pair (cv.Num 83) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 98) (cv.Num 0)))))))))
      (cv_presLang_empty_item
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 70)
            (cv.Pair (cv.Num 80)
              (cv.Pair (cv.Num 95) (cv.Pair (cv.Num 65) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 100) (cv.Num 0))))))))))

/- HOL4: ∀cv_prefix cv_name_hint.
    cv_presLang_add_name_hint cv_prefix cv_name_hint =
    cv_mlstring_concat
      (cv$Pair cv_prefix
         (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 60) (cv$Num 0)))
            (cv$Pair cv_name_hint (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 62) (cv$Num 0))) (cv$Num 0))))) -/
def cv_presLang_add_name_hint (cv_prefix : cv) (cv_name_hint : cv) : cv :=
  cv_mlstring_concat
    (cv.Pair cv_prefix
      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 60) (cv.Num 0)))
        (cv.Pair cv_name_hint (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 62) (cv.Num 0))) (cv.Num 0)))))

end to_data_cv
