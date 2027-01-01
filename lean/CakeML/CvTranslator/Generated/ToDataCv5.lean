import CakeML.CvTranslator.Generated.ToDataCv4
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


/- HOL4: ∀cv_v cv_loc_opt cv_ptr cv_idx.
    cv_bvi_tmc_cb_to_bvi_worker cv_v cv_loc_opt cv_ptr cv_idx =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
      (cv_bvi_tmc_optimise_call (cv_fst (cv_snd cv_v)) cv_loc_opt (cv_snd (cv_snd cv_v)) (cv$Pair (cv$Num 0) cv_ptr)
         (cv$Pair (cv$Num 0) cv_idx))
      (cv_if (cv_ispair cv_v)
         (cv$Pair (cv$Num 2)
            (cv$Pair
               (cv$Pair
                  (cv_bvi_tmc_mut_cons (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v)))
                     (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0))
               (cv$Pair (cv$Num 2)
                  (cv$Pair
                     (cv$Pair
                        (cv_bvi_tmc_update_cons (cv$Pair (cv$Num 0) (cv_add cv_ptr (cv$Num 1)))
                           (cv$Pair (cv$Num 0) (cv_add cv_idx (cv$Num 1))) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0))
                     (cv_bvi_tmc_cb_to_bvi_worker_aux
                        (cv_bvi_tmc_shift_cb (cv$Num 2) (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) cv_loc_opt (cv$Num 1)
                        (cv_LENGTH (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))) (cv$Num 0)) -/
def cv_bvi_tmc_cb_to_bvi_worker (cv_v : cv) (cv_loc_opt : cv) (cv_ptr : cv) (cv_idx : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
    (cv_bvi_tmc_optimise_call (cv_fst (cv_snd cv_v)) cv_loc_opt (cv_snd (cv_snd cv_v)) (cv.Pair (cv.Num 0) cv_ptr)
      (cv.Pair (cv.Num 0) cv_idx))
    (cv_if (cv_ispair cv_v)
      (cv.Pair (cv.Num 2)
        (cv.Pair
          (cv.Pair
            (cv_bvi_tmc_mut_cons (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v)))
              (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
            (cv.Num 0))
          (cv.Pair (cv.Num 2)
            (cv.Pair
              (cv.Pair
                (cv_bvi_tmc_update_cons (cv.Pair (cv.Num 0) (cv_add cv_ptr (cv.Num 1)))
                  (cv.Pair (cv.Num 0) (cv_add cv_idx (cv.Num 1))) (cv.Pair (cv.Num 0) (cv.Num 0)))
                (cv.Num 0))
              (cv_bvi_tmc_cb_to_bvi_worker_aux (cv_bvi_tmc_shift_cb (cv.Num 2) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                cv_loc_opt (cv.Num 1) (cv_LENGTH (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
      (cv.Num 0))

/- HOL4: ∀cv_i_ptr cv_i_idx cv_exp.
    cv_bvi_tmc_fill_hole cv_i_ptr cv_i_idx cv_exp =
    cv$Pair (cv$Num 7)
      (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 25))
         (cv$Pair cv_exp (cv$Pair (cv$Pair (cv$Num 0) cv_i_idx) (cv$Pair (cv$Pair (cv$Num 0) cv_i_ptr) (cv$Num 0))))) -/
def cv_bvi_tmc_fill_hole (cv_i_ptr : cv) (cv_i_idx : cv) (cv_exp : cv) : cv :=
  cv.Pair (cv.Num 7)
    (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 25))
      (cv.Pair cv_exp (cv.Pair (cv.Pair (cv.Num 0) cv_i_idx) (cv.Pair (cv.Pair (cv.Num 0) cv_i_ptr) (cv.Num 0)))))

/- HOL4: ∀cv_n cv_loc cv_v cv_i.
    cv_bvi_tmc_find_call cv_n cv_loc cv_v cv_i =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_bvi_tmc_pure_exp cv_n (cv_fst cv_v))
         (cv_bvi_tmc_find_call cv_n cv_loc (cv_snd cv_v) (cv_add cv_i (cv$Num 1)))
         (cv_if
            (cv_if (cv_ispair (cv_bvi_tmc_bvi_to_cb cv_n cv_loc (cv_fst cv_v))) (cv_EVERY_pure_exp (cv_snd cv_v) cv_n)
               (cv$Num 0)) (cv$Pair (cv$Num 1) cv_i) (cv$Num 0))) (cv$Num 0) -/
def cv_bvi_tmc_find_call (cv_n : cv) (cv_loc : cv) (cv_v : cv) (cv_i : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_bvi_tmc_pure_exp cv_n (cv_fst cv_v))
      (cv_bvi_tmc_find_call cv_n cv_loc (cv_snd cv_v) (cv_add cv_i (cv.Num 1)))
      (cv_if
        (cv_if (cv_ispair (cv_bvi_tmc_bvi_to_cb cv_n cv_loc (cv_fst cv_v))) (cv_EVERY_pure_exp (cv_snd cv_v) cv_n)
          (cv.Num 0))
        (cv.Pair (cv.Num 1) cv_i) (cv.Num 0)))
    (cv.Num 0)

/- HOL4: (∀cv_xs cv_v.
     cv_bvi_tmc_subst cv_xs cv_v =
     cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v)) (cv$Num 0)
             (let
                cv0 = cv_bvi_tmc_substs cv_xs (cv_snd (cv_snd cv_v))
              in
                cv_if (cv_ispair cv0)
                  (cv_if (cv_ispair (cv_snd cv0))
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv0))))
                           (cv_snd (cv_snd cv0)))) (cv$Num 0)) (cv$Num 0))) (cv$Num 0))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv$Num 0)
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Num 0)
             (cv_if (cv_ispair cv_v)
                (let
                   cv0 = cv_oEL (cv_snd cv_v) cv_xs
                 in
                   cv_if (cv_ispair cv0) (cv$Pair (cv$Num 1) (cv$Pair (cv_snd cv0) (cv$Pair (cv_snd cv_v) (cv$Num 0))))
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv$Pair (cv$Num 0) (cv_sub (cv_snd cv_v) (cv_LENGTH cv_xs))) (cv$Num 0)))) (cv$Num 0))))) ∧
  ∀cv_xs cv_v.
    cv_bvi_tmc_substs cv_xs cv_v =
    cv_if (cv_ispair cv_v)
      (let
         cv0 = cv_bvi_tmc_subst cv_xs (cv_fst cv_v)
       in
         cv_if (cv_ispair cv0)
           (cv_if (cv_ispair (cv_snd cv0))
              (let
                 cv1 = cv_bvi_tmc_substs cv_xs (cv_snd cv_v)
               in
                 cv_if (cv_ispair cv1)
                   (cv_if (cv_ispair (cv_snd cv1))
                      (cv$Pair (cv$Num 1)
                         (cv$Pair (cv$Pair (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1)))
                            (cv_APPEND (cv_snd (cv_snd cv0)) (cv_snd (cv_snd cv1))))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
           (cv$Num 0)) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
mutual
def cv_bvi_tmc_subst (cv_xs : cv) (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v)) (cv.Num 0)
        (let cv0 := cv_bvi_tmc_substs cv_xs (cv_snd (cv_snd cv_v));
        cv_if (cv_ispair cv0)
          (cv_if (cv_ispair (cv_snd cv0))
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv0))))
                (cv_snd (cv_snd cv0))))
            (cv.Num 0))
          (cv.Num 0)))
      (cv.Num 0))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Num 0)
        (cv_if (cv_ispair cv_v)
          (let cv0 := cv_oEL (cv_snd cv_v) cv_xs;
          cv_if (cv_ispair cv0) (cv.Pair (cv.Num 1) (cv.Pair (cv_snd cv0) (cv.Pair (cv_snd cv_v) (cv.Num 0))))
            (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv_sub (cv_snd cv_v) (cv_LENGTH cv_xs))) (cv.Num 0))))
          (cv.Num 0))))
def cv_bvi_tmc_substs (cv_xs : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (let cv0 := cv_bvi_tmc_subst cv_xs (cv_fst cv_v);
    cv_if (cv_ispair cv0)
      (cv_if (cv_ispair (cv_snd cv0))
        (let cv1 := cv_bvi_tmc_substs cv_xs (cv_snd cv_v);
        cv_if (cv_ispair cv1)
          (cv_if (cv_ispair (cv_snd cv1))
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Pair (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1)))
                (cv_APPEND (cv_snd (cv_snd cv0)) (cv_snd (cv_snd cv1)))))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 0)))
end

/- HOL4: ∀cv_v cv_m.
    cv_bvi_tmc_inline cv_m cv_v =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v)) (cv$Num 0)
            (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
         (cv$Num 0))
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_EVERY_pure_exp (cv_fst (cv_snd cv_v)) cv_m)
               (let
                  cv0 = cv_bvi_tmc_inline (cv_add cv_m (cv_LENGTH (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v))
                in
                  cv_if (cv_ispair cv0)
                    (let
                       cv1 = cv_bvi_tmc_subst (cv_fst (cv_snd cv_v)) (cv_snd cv0)
                     in
                       cv_if (cv_ispair cv1)
                         (cv_if (cv_ispair (cv_snd cv1))
                            (cv_if (cv_ALL_DISTINCT (cv_snd (cv_snd cv1))) (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv1)))
                               (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv_snd cv_v))) (cv$Num 0)))) -/
def cv_bvi_tmc_inline (cv_m : cv) (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v)) (cv.Num 0)
        (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
      (cv.Num 0))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Num 0)
        (cv_if (cv_EVERY_pure_exp (cv_fst (cv_snd cv_v)) cv_m)
          (let cv0 := cv_bvi_tmc_inline (cv_add cv_m (cv_LENGTH (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v));
          cv_if (cv_ispair cv0)
            (let cv1 := cv_bvi_tmc_subst (cv_fst (cv_snd cv_v)) (cv_snd cv0);
            cv_if (cv_ispair cv1)
              (cv_if (cv_ispair (cv_snd cv1))
                (cv_if (cv_ALL_DISTINCT (cv_snd (cv_snd cv1))) (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv1))) (cv.Num 0))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0)))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Num 0)
        (cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv_snd cv_v))) (cv.Num 0))))

/- HOL4: ∀cv_n cv_loc cv_v.
    cv_bvi_tmc_float_call cv_n cv_loc cv_v =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv$Num 0)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Num 0)
            (let
               cv0 = cv_bvi_tmc_find_call cv_n cv_loc (cv_fst (cv_snd cv_v)) (cv$Num 0)
             in
               cv_if (cv_ispair cv0)
                 (let
                    cv1 = cv_bvi_tmc_inline (cv_add cv_n (cv_LENGTH (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v))
                  in
                    cv_if (cv_ispair cv1)
                      (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv1)))
                         (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv1)))
                            (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv1))) (cv$Num 0)
                               (cv_if
                                  (cv_bvi_tmc_pure_exp (cv_add cv_n (cv_LENGTH (cv_fst (cv_snd cv_v))))
                                     (cv$Pair (cv$Num 7)
                                        (cv$Pair (cv_fst (cv_snd (cv_snd cv1))) (cv_snd (cv_snd (cv_snd cv1))))))
                                  (let
                                     cv2 =
                                       cv_bvi_tmc_subst (cv_fst (cv_snd cv_v))
                                         (cv$Pair (cv$Num 7)
                                            (cv$Pair (cv_fst (cv_snd (cv_snd cv1))) (cv_snd (cv_snd (cv_snd cv1)))))
                                   in
                                     cv_if (cv_ispair cv2)
                                       (cv_if (cv_ispair (cv_snd cv2))
                                          (cv_if
                                             (cv_if (cv_ALL_DISTINCT (cv_snd (cv_snd cv2)))
                                                (cv_list_mem (cv_snd cv0) (cv_snd (cv_snd cv2))) (cv$Num 0))
                                             (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv2))) (cv$Num 0)) (cv$Num 0))
                                       (cv$Num 0)) (cv$Num 0))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
         (cv$Num 0)) -/
def cv_bvi_tmc_float_call (cv_n : cv) (cv_loc : cv) (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv.Num 0)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Num 0)
        (let cv0 := cv_bvi_tmc_find_call cv_n cv_loc (cv_fst (cv_snd cv_v)) (cv.Num 0);
        cv_if (cv_ispair cv0)
          (let cv1 := cv_bvi_tmc_inline (cv_add cv_n (cv_LENGTH (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v));
          cv_if (cv_ispair cv1)
            (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv1)))
              (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv1)))
                (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv1))) (cv.Num 0)
                  (cv_if
                    (cv_bvi_tmc_pure_exp (cv_add cv_n (cv_LENGTH (cv_fst (cv_snd cv_v))))
                      (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd (cv_snd cv1))) (cv_snd (cv_snd (cv_snd cv1))))))
                    (let cv2 :=
                      cv_bvi_tmc_subst (cv_fst (cv_snd cv_v))
                        (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd (cv_snd cv1))) (cv_snd (cv_snd (cv_snd cv1)))));
                    cv_if (cv_ispair cv2)
                      (cv_if (cv_ispair (cv_snd cv2))
                        (cv_if
                          (cv_if (cv_ALL_DISTINCT (cv_snd (cv_snd cv2)))
                            (cv_list_mem (cv_snd cv0) (cv_snd (cv_snd cv2))) (cv.Num 0))
                          (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv2))) (cv.Num 0))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv.Num 0)))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0)))
      (cv.Num 0))

/- HOL4: ∀cv_v cv_n cv_loc_opt cv_loc cv_i_old_ptr cv_i_old_idx.
    cv_bvi_tmc_rewrite_worker cv_loc cv_loc_opt cv_i_old_ptr cv_i_old_idx cv_n cv_v =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
               (cv_bvi_tmc_fill_hole cv_i_old_ptr cv_i_old_idx (cv$Pair (cv$Num 9) (cv_snd cv_v)))
               (cv_bvi_tmc_fill_hole cv_i_old_ptr cv_i_old_idx
                  (cv$Pair (cv$Num 8)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
            (let
               cv0 =
                 cv_bvi_tmc_bvi_to_cb cv_n cv_loc
                   (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
             in
               cv_if (cv_ispair cv0)
                 (cv_if (cv_ispair (cv_snd cv0))
                    (let
                       cv1 = cv_LENGTH (cv_fst (cv_snd cv0))
                     in
                       cv$Pair (cv$Num 2)
                         (cv$Pair (cv_fst (cv_snd cv0))
                            (cv_bvi_tmc_cb_to_bvi_worker (cv_snd (cv_snd cv0)) cv_loc_opt (cv_add cv1 cv_i_old_ptr)
                               (cv_add cv1 cv_i_old_idx)))) (cv$Num 0))
                 (cv_bvi_tmc_fill_hole cv_i_old_ptr cv_i_old_idx
                    (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
            (cv_bvi_tmc_fill_hole cv_i_old_ptr cv_i_old_idx
               (cv$Pair (cv$Num 6) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
            (let
               cv0 =
                 cv_bvi_tmc_bvi_to_cb cv_n cv_loc
                   (cv$Pair (cv$Num 5)
                      (cv$Pair (cv_fst (cv_snd cv_v))
                         (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                            (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
             in
               cv_if (cv_ispair cv0)
                 (cv_if (cv_ispair (cv_snd cv0))
                    (let
                       cv1 = cv_LENGTH (cv_fst (cv_snd cv0))
                     in
                       cv$Pair (cv$Num 2)
                         (cv$Pair (cv_fst (cv_snd cv0))
                            (cv_bvi_tmc_cb_to_bvi_worker (cv_snd (cv_snd cv0)) cv_loc_opt (cv_add cv1 cv_i_old_ptr)
                               (cv_add cv1 cv_i_old_idx)))) (cv$Num 0))
                 (cv_bvi_tmc_fill_hole cv_i_old_ptr cv_i_old_idx
                    (cv$Pair (cv$Num 5)
                       (cv$Pair (cv_fst (cv_snd cv_v))
                          (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
               (cv$Pair (cv$Num 4)
                  (cv_bvi_tmc_rewrite_worker cv_loc cv_loc_opt cv_i_old_ptr cv_i_old_idx cv_n (cv_snd cv_v)))
               (cv$Pair (cv$Num 3) (cv_snd cv_v)))
            (let
               cv0 =
                 cv_bvi_tmc_float_call cv_n cv_loc
                   (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
             in
               cv_if (cv_ispair cv0)
                 (let
                    cv1 = cv_bvi_tmc_bvi_to_cb cv_n cv_loc (cv_snd cv0)
                  in
                    cv_if (cv_ispair cv1)
                      (cv_if (cv_ispair (cv_snd cv1))
                         (let
                            cv2 = cv_LENGTH (cv_fst (cv_snd cv1))
                          in
                            cv$Pair (cv$Num 2)
                              (cv$Pair (cv_fst (cv_snd cv1))
                                 (cv_bvi_tmc_cb_to_bvi_worker (cv_snd (cv_snd cv1)) cv_loc_opt (cv_add cv2 cv_i_old_ptr)
                                    (cv_add cv2 cv_i_old_idx)))) (cv$Num 0))
                      (cv_bvi_tmc_fill_hole cv_i_old_ptr cv_i_old_idx (cv_snd cv0)))
                 (let
                    cv1 = cv_LENGTH (cv_fst (cv_snd cv_v))
                  in
                    cv$Pair (cv$Num 2)
                      (cv$Pair (cv_fst (cv_snd cv_v))
                         (cv_bvi_tmc_rewrite_worker cv_loc cv_loc_opt (cv_add cv_i_old_ptr cv1)
                            (cv_add cv_i_old_idx cv1) (cv_add cv_n cv1) (cv_snd (cv_snd cv_v)))))))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
            (let
               cv0 =
                 cv_bvi_tmc_rewrite_worker cv_loc cv_loc_opt cv_i_old_ptr cv_i_old_idx cv_n
                   (cv_fst (cv_snd (cv_snd cv_v)));
               cv1 =
                 cv_bvi_tmc_rewrite_worker cv_loc cv_loc_opt cv_i_old_ptr cv_i_old_idx cv_n
                   (cv_snd (cv_snd (cv_snd cv_v)))
             in
               cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair cv0 cv1)))
            (cv_if (cv_ispair cv_v) (cv_bvi_tmc_fill_hole cv_i_old_ptr cv_i_old_idx (cv$Pair (cv$Num 0) (cv_snd cv_v)))
               (cv$Num 0)))) -/
def cv_bvi_tmc_rewrite_worker : cv → cv → cv → cv → cv → cv → cv
  | cv_loc, cv_loc_opt, cv_i_old_ptr, cv_i_old_idx, cv_n, cv_v =>
    if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
      cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
          (cv_if (cv_lt (cv.Num 8) (cv_fst cv_v))
            (cv_bvi_tmc_fill_hole cv_i_old_ptr cv_i_old_idx (cv.Pair (cv.Num 9) (cv_snd cv_v)))
            (cv_bvi_tmc_fill_hole cv_i_old_ptr cv_i_old_idx
              (cv.Pair (cv.Num 8)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
          (let cv0 :=
            cv_bvi_tmc_bvi_to_cb cv_n cv_loc (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))));
          cv_if (cv_ispair cv0)
            (cv_if (cv_ispair (cv_snd cv0))
              (let cv1 := cv_LENGTH (cv_fst (cv_snd cv0));
              cv.Pair (cv.Num 2)
                (cv.Pair (cv_fst (cv_snd cv0))
                  (cv_bvi_tmc_cb_to_bvi_worker (cv_snd (cv_snd cv0)) cv_loc_opt (cv_add cv1 cv_i_old_ptr)
                    (cv_add cv1 cv_i_old_idx))))
              (cv.Num 0))
            (cv_bvi_tmc_fill_hole cv_i_old_ptr cv_i_old_idx
              (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))))
        (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
          (cv_bvi_tmc_fill_hole cv_i_old_ptr cv_i_old_idx
            (cv.Pair (cv.Num 6) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
          (let cv0 :=
            cv_bvi_tmc_bvi_to_cb cv_n cv_loc
              (cv.Pair (cv.Num 5)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))));
          cv_if (cv_ispair cv0)
            (cv_if (cv_ispair (cv_snd cv0))
              (let cv1 := cv_LENGTH (cv_fst (cv_snd cv0));
              cv.Pair (cv.Num 2)
                (cv.Pair (cv_fst (cv_snd cv0))
                  (cv_bvi_tmc_cb_to_bvi_worker (cv_snd (cv_snd cv0)) cv_loc_opt (cv_add cv1 cv_i_old_ptr)
                    (cv_add cv1 cv_i_old_idx))))
              (cv.Num 0))
            (cv_bvi_tmc_fill_hole cv_i_old_ptr cv_i_old_idx
              (cv.Pair (cv.Num 5)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
            cv.Pair (cv.Num 4) (cv_bvi_tmc_rewrite_worker cv_loc cv_loc_opt cv_i_old_ptr cv_i_old_idx cv_n (cv_snd cv_v))
          else cv.Pair (cv.Num 3) (cv_snd cv_v)
        else
          let cv0 :=
            cv_bvi_tmc_float_call cv_n cv_loc
              (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))));
          if h : c2b (cv_ispair cv0) then
            let cv1 := cv_bvi_tmc_bvi_to_cb cv_n cv_loc (cv_snd cv0);
            cv_if (cv_ispair cv1)
              (cv_if (cv_ispair (cv_snd cv1))
                (let cv2 := cv_LENGTH (cv_fst (cv_snd cv1));
                cv.Pair (cv.Num 2)
                  (cv.Pair (cv_fst (cv_snd cv1))
                    (cv_bvi_tmc_cb_to_bvi_worker (cv_snd (cv_snd cv1)) cv_loc_opt (cv_add cv2 cv_i_old_ptr)
                      (cv_add cv2 cv_i_old_idx))))
                (cv.Num 0))
              (cv_bvi_tmc_fill_hole cv_i_old_ptr cv_i_old_idx (cv_snd cv0))
          else
            let cv1 := cv_LENGTH (cv_fst (cv_snd cv_v));
            cv.Pair (cv.Num 2)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv_bvi_tmc_rewrite_worker cv_loc cv_loc_opt (cv_add cv_i_old_ptr cv1) (cv_add cv_i_old_idx cv1)
                  (cv_add cv_n cv1) (cv_snd (cv_snd cv_v))))
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          let cv0 :=
            cv_bvi_tmc_rewrite_worker cv_loc cv_loc_opt cv_i_old_ptr cv_i_old_idx cv_n (cv_fst (cv_snd (cv_snd cv_v)));
          let cv1 :=
            cv_bvi_tmc_rewrite_worker cv_loc cv_loc_opt cv_i_old_ptr cv_i_old_idx cv_n (cv_snd (cv_snd (cv_snd cv_v)));
          cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair cv0 cv1))
        else
          cv_if (cv_ispair cv_v) (cv_bvi_tmc_fill_hole cv_i_old_ptr cv_i_old_idx (cv.Pair (cv.Num 0) (cv_snd cv_v)))
            (cv.Num 0)
  termination_by _ _ _ _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_i_top_ptr.
    cv_bvi_tmc_finalise_cons cv_i_top_ptr =
    cv$Pair (cv$Num 7) (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 26)) (cv$Pair (cv$Pair (cv$Num 0) cv_i_top_ptr) (cv$Num 0))) -/
def cv_bvi_tmc_finalise_cons (cv_i_top_ptr : cv) : cv :=
  cv.Pair (cv.Num 7) (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 26)) (cv.Pair (cv.Pair (cv.Num 0) cv_i_top_ptr) (cv.Num 0)))

/- HOL4: ∀cv_tag cv_left cv_child cv_right cv_loc_opt.
    cv_bvi_tmc_cb_to_bvi_wrapper cv_tag cv_left cv_child cv_right cv_loc_opt =
    cv$Pair (cv$Num 2)
      (cv$Pair (cv$Pair (cv_bvi_tmc_mut_cons cv_tag cv_left cv_right) (cv$Num 0))
         (cv$Pair (cv$Num 2)
            (cv$Pair
               (cv$Pair
                  (cv_bvi_tmc_cb_to_bvi_worker_aux (cv_bvi_tmc_shift_cb (cv$Num 1) cv_child) cv_loc_opt (cv$Num 0)
                     (cv_LENGTH cv_right)) (cv$Num 0)) (cv_bvi_tmc_finalise_cons (cv$Num 1))))) -/
def cv_bvi_tmc_cb_to_bvi_wrapper (cv_tag : cv) (cv_left : cv) (cv_child : cv) (cv_right : cv) (cv_loc_opt : cv) : cv :=
  cv.Pair (cv.Num 2)
    (cv.Pair (cv.Pair (cv_bvi_tmc_mut_cons cv_tag cv_left cv_right) (cv.Num 0))
      (cv.Pair (cv.Num 2)
        (cv.Pair
          (cv.Pair
            (cv_bvi_tmc_cb_to_bvi_worker_aux (cv_bvi_tmc_shift_cb (cv.Num 1) cv_child) cv_loc_opt (cv.Num 0)
              (cv_LENGTH cv_right))
            (cv.Num 0))
          (cv_bvi_tmc_finalise_cons (cv.Num 1)))))

/- HOL4: ∀cv_v0 cv_v cv_loc_opt cv_loc.
    cv_bvi_tmc_rewrite_wrapper cv_loc cv_loc_opt cv_v0 cv_v =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v)) (cv$Num 0)
            (let
               cv0 =
                 cv_bvi_tmc_bvi_to_cb cv_v0 cv_loc
                   (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
             in
               cv_if (cv_ispair cv0)
                 (cv_if (cv_ispair (cv_snd cv0))
                    (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv0)))) (cv$Num 0)
                       (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                          (cv$Pair (cv$Num 1)
                             (cv$Pair (cv$Num 2)
                                (cv$Pair (cv_fst (cv_snd cv0))
                                   (cv_bvi_tmc_cb_to_bvi_wrapper (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))) cv_loc_opt))))
                          (cv$Num 0))) (cv$Num 0)) (cv$Num 0))) (cv$Num 0))
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
               (cv_OPTION_MAP_Tick_rewrite_wrappe (cv_bvi_tmc_rewrite_wrapper cv_loc cv_loc_opt cv_v0 (cv_snd cv_v)))
               (cv$Num 0))
            (let
               cv0 =
                 cv_bvi_tmc_float_call cv_v0 cv_loc
                   (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
             in
               cv_if (cv_ispair cv0)
                 (let
                    cv1 = cv_bvi_tmc_bvi_to_cb cv_v0 cv_loc (cv_snd cv0)
                  in
                    cv_if (cv_ispair cv1)
                      (cv_if (cv_ispair (cv_snd cv1))
                         (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv1)))) (cv$Num 0)
                            (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
                               (cv$Pair (cv$Num 1)
                                  (cv$Pair (cv$Num 2)
                                     (cv$Pair (cv_fst (cv_snd cv1))
                                        (cv_bvi_tmc_cb_to_bvi_wrapper (cv_fst (cv_snd (cv_snd (cv_snd cv1))))
                                           (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))
                                           (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1))))))
                                           (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))) cv_loc_opt))))
                               (cv$Num 0))) (cv$Num 0)) (cv$Num 0))
                 (let
                    cv1 =
                      cv_bvi_tmc_rewrite_wrapper cv_loc cv_loc_opt (cv_add cv_v0 (cv_LENGTH (cv_fst (cv_snd cv_v))))
                        (cv_snd (cv_snd cv_v))
                  in
                    cv_if (cv_ispair cv1)
                      (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd cv1)))) (cv$Num 0))))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
            (let
               cv0 = cv_bvi_tmc_rewrite_wrapper cv_loc cv_loc_opt cv_v0 (cv_fst (cv_snd (cv_snd cv_v)));
               cv1 = cv_bvi_tmc_rewrite_wrapper cv_loc cv_loc_opt cv_v0 (cv_snd (cv_snd (cv_snd cv_v)));
               cv2 = cv$Pair cv0 cv1
             in
               cv_if (cv_ispair cv2)
                 (cv_if (cv_ispair (cv_fst cv2))
                    (cv_if (cv_ispair (cv_snd cv2))
                       (cv$Pair (cv$Num 1)
                          (cv$Pair (cv$Num 1)
                             (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_snd (cv_fst cv2)) (cv_snd (cv_snd cv2))))))
                       (cv$Pair (cv$Num 1)
                          (cv$Pair (cv$Num 1)
                             (cv$Pair (cv_fst (cv_snd cv_v))
                                (cv$Pair (cv_snd (cv_fst cv2)) (cv_snd (cv_snd (cv_snd cv_v))))))))
                    (cv_if (cv_ispair (cv_snd cv2))
                       (cv$Pair (cv$Num 1)
                          (cv$Pair (cv$Num 1)
                             (cv$Pair (cv_fst (cv_snd cv_v))
                                (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd cv2)))))) (cv$Num 0)))
                 (cv$Num 0)) (cv$Num 0))) -/
def cv_bvi_tmc_rewrite_wrapper : cv → cv → cv → cv → cv
  | cv_loc, cv_loc_opt, cv_v0, cv_v =>
    if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
      cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v)) (cv.Num 0)
          (let cv0 :=
            cv_bvi_tmc_bvi_to_cb cv_v0 cv_loc
              (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))));
          cv_if (cv_ispair cv0)
            (cv_if (cv_ispair (cv_snd cv0))
              (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv0)))) (cv.Num 0)
                (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv_fst (cv_snd cv0))
                        (cv_bvi_tmc_cb_to_bvi_wrapper (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))) cv_loc_opt))))
                  (cv.Num 0)))
              (cv.Num 0))
            (cv.Num 0)))
        (cv.Num 0)
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
            cv_OPTION_MAP_Tick_rewrite_wrappe (cv_bvi_tmc_rewrite_wrapper cv_loc cv_loc_opt cv_v0 (cv_snd cv_v))
          else cv.Num 0
        else
          let cv0 :=
            cv_bvi_tmc_float_call cv_v0 cv_loc
              (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))));
          if h : c2b (cv_ispair cv0) then
            let cv1 := cv_bvi_tmc_bvi_to_cb cv_v0 cv_loc (cv_snd cv0);
            cv_if (cv_ispair cv1)
              (cv_if (cv_ispair (cv_snd cv1))
                (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv1)))) (cv.Num 0)
                  (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv_fst (cv_snd cv1))
                          (cv_bvi_tmc_cb_to_bvi_wrapper (cv_fst (cv_snd (cv_snd (cv_snd cv1))))
                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))
                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1))))))
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))) cv_loc_opt))))
                    (cv.Num 0)))
                (cv.Num 0))
              (cv.Num 0)
          else
            let cv1 :=
              cv_bvi_tmc_rewrite_wrapper cv_loc cv_loc_opt (cv_add cv_v0 (cv_LENGTH (cv_fst (cv_snd cv_v))))
                (cv_snd (cv_snd cv_v));
            cv_if (cv_ispair cv1) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd cv1))))
              (cv.Num 0)
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          let cv0 := cv_bvi_tmc_rewrite_wrapper cv_loc cv_loc_opt cv_v0 (cv_fst (cv_snd (cv_snd cv_v)));
          let cv1 := cv_bvi_tmc_rewrite_wrapper cv_loc cv_loc_opt cv_v0 (cv_snd (cv_snd (cv_snd cv_v)));
          let cv2 := cv.Pair cv0 cv1;
          cv_if (cv_ispair cv2)
            (cv_if (cv_ispair (cv_fst cv2))
              (cv_if (cv_ispair (cv_snd cv2))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_snd (cv_fst cv2)) (cv_snd (cv_snd cv2))))))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_snd (cv_fst cv2)) (cv_snd (cv_snd (cv_snd cv_v))))))))
              (cv_if (cv_ispair (cv_snd cv2))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd cv2))))))
                (cv.Num 0)))
            (cv.Num 0)
        else cv.Num 0
  termination_by _ _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_loc cv_next cv_arity cv_exp.
    cv_bvi_tmc_compile_exp cv_loc cv_next cv_arity cv_exp =
    (let
       cv0 = cv_bvi_tmc_rewrite_wrapper cv_loc cv_next cv_arity cv_exp
     in
       cv_if (cv_ispair cv0)
         (let
            cv1 = cv_bvi_tmc_rewrite_worker cv_loc cv_next cv_arity (cv_add cv_arity (cv$Num 1)) cv_arity cv_exp
          in
            cv$Pair (cv$Num 1) (cv$Pair (cv_snd cv0) cv1)) (cv$Num 0)) -/
def cv_bvi_tmc_compile_exp (cv_loc : cv) (cv_next : cv) (cv_arity : cv) (cv_exp : cv) : cv :=
  let cv0 := cv_bvi_tmc_rewrite_wrapper cv_loc cv_next cv_arity cv_exp;
  cv_if (cv_ispair cv0)
    (let cv1 := cv_bvi_tmc_rewrite_worker cv_loc cv_next cv_arity (cv_add cv_arity (cv.Num 1)) cv_arity cv_exp;
    cv.Pair (cv.Num 1) (cv.Pair (cv_snd cv0) cv1))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_next.
    cv_bvi_tmc_compile_each cv_next cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_ispair (cv_snd (cv_fst cv_v)))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_v))))
               (let
                  cv0 =
                    cv_bvi_tmc_compile_exp (cv_fst (cv_fst cv_v)) cv_next (cv_fst (cv_snd (cv_fst cv_v)))
                      (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                in
                  cv_if (cv_ispair cv0)
                    (cv_if (cv_ispair (cv_snd cv0))
                       (let
                          cv1 = cv_bvi_tmc_compile_each (cv_add cv_next (cv$Num 4)) (cv_snd cv_v)
                        in
                          cv_if (cv_ispair cv1)
                            (cv$Pair (cv_fst cv1)
                               (cv$Pair
                                  (cv$Pair (cv_fst (cv_fst cv_v))
                                     (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                                        (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                                  (cv$Pair
                                     (cv$Pair cv_next
                                        (cv$Pair (cv_add (cv_fst (cv_snd (cv_fst cv_v))) (cv$Num 2))
                                           (cv$Pair (cv_snd (cv_snd cv0))
                                              (cv_backend_common_add_annotation (cv$Num 2)
                                                 (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))) (cv_snd cv1)))) (cv$Num 0))
                       (cv$Num 0))
                    (let
                       cv1 = cv_bvi_tmc_compile_each cv_next (cv_snd cv_v)
                     in
                       cv_if (cv_ispair cv1)
                         (cv$Pair (cv_fst cv1)
                            (cv$Pair
                               (cv$Pair (cv_fst (cv_fst cv_v))
                                  (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                                     (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                                        (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))) (cv_snd cv1))) (cv$Num 0)))
               (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Pair cv_next (cv$Num 0)) -/
def cv_bvi_tmc_compile_each (cv_next : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv_if (cv_ispair (cv_snd (cv_fst cv_v)))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_v))))
          (let cv0 :=
            cv_bvi_tmc_compile_exp (cv_fst (cv_fst cv_v)) cv_next (cv_fst (cv_snd (cv_fst cv_v)))
              (cv_fst (cv_snd (cv_snd (cv_fst cv_v))));
          cv_if (cv_ispair cv0)
            (cv_if (cv_ispair (cv_snd cv0))
              (let cv1 := cv_bvi_tmc_compile_each (cv_add cv_next (cv.Num 4)) (cv_snd cv_v);
              cv_if (cv_ispair cv1)
                (cv.Pair (cv_fst cv1)
                  (cv.Pair
                    (cv.Pair (cv_fst (cv_fst cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_fst cv_v)))
                        (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                    (cv.Pair
                      (cv.Pair cv_next
                        (cv.Pair (cv_add (cv_fst (cv_snd (cv_fst cv_v))) (cv.Num 2))
                          (cv.Pair (cv_snd (cv_snd cv0))
                            (cv_backend_common_add_annotation (cv.Num 2) (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))))
                      (cv_snd cv1))))
                (cv.Num 0))
              (cv.Num 0))
            (let cv1 := cv_bvi_tmc_compile_each cv_next (cv_snd cv_v);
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
    cv_bvi_tmc_compile_prog cv_do_it cv_next cv_xs =
    cv_if cv_do_it (cv_bvi_tmc_compile_each cv_next cv_xs) (cv$Pair cv_next cv_xs) -/
def cv_bvi_tmc_compile_prog (cv_do_it : cv) (cv_next : cv) (cv_xs : cv) : cv :=
  cv_if cv_do_it (cv_bvi_tmc_compile_each cv_next cv_xs) (cv.Pair cv_next cv_xs)

/- HOL4: (∀cv_v cv_n.
     cv_bvl_inline_is_rec_sing cv_n cv_v =
     cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v)) (cv_bvl_inline_is_rec_list cv_n (cv_snd (cv_snd cv_v))) (cv$Num 0))
             (cv_if (cv_eq (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair (cv$Num 1) cv_n)) (cv$Num 1)
                (cv_bvl_inline_is_rec_list cv_n (cv_snd (cv_snd (cv_snd cv_v))))))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv_bvl_inline_is_rec_sing cv_n (cv_snd cv_v))
             (cv_if (cv_bvl_inline_is_rec_sing cv_n (cv_fst (cv_snd cv_v))) (cv$Num 1)
                (cv_bvl_inline_is_rec_sing cv_n (cv_snd (cv_snd cv_v))))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv_bvl_inline_is_rec_sing cv_n (cv_snd cv_v))
             (cv_if (cv_bvl_inline_is_rec_list cv_n (cv_fst (cv_snd cv_v))) (cv$Num 1)
                (cv_bvl_inline_is_rec_sing cv_n (cv_snd (cv_snd cv_v)))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv_if (cv_bvl_inline_is_rec_sing cv_n (cv_fst (cv_snd cv_v))) (cv$Num 1)
                (cv_if (cv_bvl_inline_is_rec_sing cv_n (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 1)
                   (cv_bvl_inline_is_rec_sing cv_n (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)))) ∧
  ∀cv_v cv_n.
    cv_bvl_inline_is_rec_list cv_n cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_bvl_inline_is_rec_sing cv_n (cv_fst cv_v)) (cv$Num 1) (cv_bvl_inline_is_rec_list cv_n (cv_snd cv_v)))
      (cv$Num 0) -/
mutual
def cv_bvl_inline_is_rec_sing (cv_n : cv) (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v)) (cv_bvl_inline_is_rec_list cv_n (cv_snd (cv_snd cv_v))) (cv.Num 0))
        (cv_if (cv_eq (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv.Num 1) cv_n)) (cv.Num 1)
          (cv_bvl_inline_is_rec_list cv_n (cv_snd (cv_snd (cv_snd cv_v))))))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv_bvl_inline_is_rec_sing cv_n (cv_snd cv_v))
        (cv_if (cv_bvl_inline_is_rec_sing cv_n (cv_fst (cv_snd cv_v))) (cv.Num 1)
          (cv_bvl_inline_is_rec_sing cv_n (cv_snd (cv_snd cv_v))))))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv_bvl_inline_is_rec_sing cv_n (cv_snd cv_v))
        (cv_if (cv_bvl_inline_is_rec_list cv_n (cv_fst (cv_snd cv_v))) (cv.Num 1)
          (cv_bvl_inline_is_rec_sing cv_n (cv_snd (cv_snd cv_v)))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv_if (cv_bvl_inline_is_rec_sing cv_n (cv_fst (cv_snd cv_v))) (cv.Num 1)
          (cv_if (cv_bvl_inline_is_rec_sing cv_n (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 1)
            (cv_bvl_inline_is_rec_sing cv_n (cv_snd (cv_snd (cv_snd cv_v))))))
        (cv.Num 0)))
def cv_bvl_inline_is_rec_list (cv_n : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_bvl_inline_is_rec_sing cv_n (cv_fst cv_v)) (cv.Num 1) (cv_bvl_inline_is_rec_list cv_n (cv_snd cv_v)))
    (cv.Num 0)
end

/- HOL4: (∀cv_v cv_n.
     cv_bvl_inline_is_small_sing cv_n cv_v =
     cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                (let
                   cv0 = cv_sub cv_n (cv$Num 1)
                 in
                   cv_if (cv_lt (cv$Num 0) cv0) (cv_bvl_inline_is_small_list cv0 (cv_snd (cv_snd cv_v))) (cv$Num 0))
                cv_n)
             (let
                cv0 = cv_sub cv_n (cv$Num 1)
              in
                cv_if (cv_lt (cv$Num 0) cv0) (cv_bvl_inline_is_small_list cv0 (cv_snd (cv_snd (cv_snd cv_v))))
                  (cv$Num 0)))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv_bvl_inline_is_small_sing cv_n (cv_snd cv_v))
             (let
                cv0 = cv_sub cv_n (cv$Num 1)
              in
                cv_if (cv_lt (cv$Num 0) cv0)
                  (let
                     cv1 = cv_bvl_inline_is_small_sing cv0 (cv_fst (cv_snd cv_v))
                   in
                     cv_if (cv_lt (cv$Num 0) cv1) (cv_bvl_inline_is_small_sing cv1 (cv_snd (cv_snd cv_v))) (cv$Num 0))
                  (cv$Num 0))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (let
                cv0 = cv_sub cv_n (cv$Num 1)
              in
                cv_if (cv_lt (cv$Num 0) cv0) (cv_bvl_inline_is_small_sing cv0 (cv_snd cv_v)) (cv$Num 0))
             (let
                cv0 = cv_sub cv_n (cv$Num 1)
              in
                cv_if (cv_lt (cv$Num 0) cv0)
                  (let
                     cv1 = cv_bvl_inline_is_small_list cv0 (cv_fst (cv_snd cv_v))
                   in
                     cv_if (cv_lt (cv$Num 0) cv1) (cv_bvl_inline_is_small_sing cv1 (cv_snd (cv_snd cv_v))) (cv$Num 0))
                  (cv$Num 0)))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (let
                cv0 = cv_sub cv_n (cv$Num 1)
              in
                cv_if (cv_lt (cv$Num 0) cv0)
                  (let
                     cv1 = cv_bvl_inline_is_small_sing cv0 (cv_fst (cv_snd cv_v))
                   in
                     cv_if (cv_lt (cv$Num 0) cv1)
                       (let
                          cv2 = cv_bvl_inline_is_small_sing cv1 (cv_fst (cv_snd (cv_snd cv_v)))
                        in
                          cv_if (cv_lt (cv$Num 0) cv2) (cv_bvl_inline_is_small_sing cv2 (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv_if (cv_ispair cv_v) cv_n (cv$Num 0))))) ∧
  ∀cv_v cv_n.
    cv_bvl_inline_is_small_list cv_n cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 0) cv_n)
         (let
            cv0 = cv_bvl_inline_is_small_sing cv_n (cv_fst cv_v)
          in
            cv_if (cv_lt (cv$Num 0) cv0) (cv_bvl_inline_is_small_list cv0 (cv_snd cv_v)) cv0) cv_n) cv_n -/
mutual
def cv_bvl_inline_is_small_sing : cv → cv → cv
  | cv_n, cv_v =>
    if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
            let cv0 := cv_sub cv_n (cv.Num 1);
            if h : c2b (cv_lt (cv.Num 0) cv0) then cv_bvl_inline_is_small_list cv0 (cv_snd (cv_snd cv_v)) else cv.Num 0
          else cv_n
        else
          let cv0 := cv_sub cv_n (cv.Num 1);
          if h : c2b (cv_lt (cv.Num 0) cv0) then cv_bvl_inline_is_small_list cv0 (cv_snd (cv_snd (cv_snd cv_v)))
          else cv.Num 0
      else
        if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then cv_bvl_inline_is_small_sing cv_n (cv_snd cv_v)
        else
          let cv0 := cv_sub cv_n (cv.Num 1);
          if h : c2b (cv_lt (cv.Num 0) cv0) then
            let cv1 := cv_bvl_inline_is_small_sing cv0 (cv_fst (cv_snd cv_v));
            if h : c2b (cv_lt (cv.Num 0) cv1) then cv_bvl_inline_is_small_sing cv1 (cv_snd (cv_snd cv_v)) else cv.Num 0
          else cv.Num 0
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          let cv0 := cv_sub cv_n (cv.Num 1);
          if h : c2b (cv_lt (cv.Num 0) cv0) then cv_bvl_inline_is_small_sing cv0 (cv_snd cv_v) else cv.Num 0
        else
          let cv0 := cv_sub cv_n (cv.Num 1);
          if h : c2b (cv_lt (cv.Num 0) cv0) then
            let cv1 := cv_bvl_inline_is_small_list cv0 (cv_fst (cv_snd cv_v));
            if h : c2b (cv_lt (cv.Num 0) cv1) then cv_bvl_inline_is_small_sing cv1 (cv_snd (cv_snd cv_v)) else cv.Num 0
          else cv.Num 0
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          let cv0 := cv_sub cv_n (cv.Num 1);
          if h : c2b (cv_lt (cv.Num 0) cv0) then
            let cv1 := cv_bvl_inline_is_small_sing cv0 (cv_fst (cv_snd cv_v));
            if h : c2b (cv_lt (cv.Num 0) cv1) then
              let cv2 := cv_bvl_inline_is_small_sing cv1 (cv_fst (cv_snd (cv_snd cv_v)));
              if h : c2b (cv_lt (cv.Num 0) cv2) then cv_bvl_inline_is_small_sing cv2 (cv_snd (cv_snd (cv_snd cv_v)))
              else cv.Num 0
            else cv.Num 0
          else cv.Num 0
        else cv_if (cv_ispair cv_v) cv_n (cv.Num 0)
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_bvl_inline_is_small_list : cv → cv → cv
  | cv_n, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_lt (cv.Num 0) cv_n) then
        let cv0 := cv_bvl_inline_is_small_sing cv_n (cv_fst cv_v);
        if h : c2b (cv_lt (cv.Num 0) cv0) then cv_bvl_inline_is_small_list cv0 (cv_snd cv_v) else cv0
      else cv_n
    else cv_n
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_limit cv_e.
    cv_bvl_inline_is_small cv_limit cv_e =
    cv_sub (cv$Num 1) (cv_eq (cv_bvl_inline_is_small_sing cv_limit cv_e) (cv$Num 0)) -/
def cv_bvl_inline_is_small (cv_limit : cv) (cv_e : cv) : cv :=
  cv_sub (cv.Num 1) (cv_eq (cv_bvl_inline_is_small_sing cv_limit cv_e) (cv.Num 0))

/- HOL4: ∀cv_name cv_limit cv_e.
    cv_bvl_inline_must_inline cv_name cv_limit cv_e =
    cv_if (cv_bvl_inline_is_small cv_limit cv_e) (cv_sub (cv$Num 1) (cv_bvl_inline_is_rec_sing cv_name cv_e)) (cv$Num 0) -/
def cv_bvl_inline_must_inline (cv_name : cv) (cv_limit : cv) (cv_e : cv) : cv :=
  cv_if (cv_bvl_inline_is_small cv_limit cv_e) (cv_sub (cv.Num 1) (cv_bvl_inline_is_rec_sing cv_name cv_e)) (cv.Num 0)

/- HOL4: (∀cv_v cv_cs.
     cv_bvl_inline_tick_inline_sing cv_cs cv_v =
     cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                (cv$Pair (cv$Num 8)
                   (cv$Pair (cv_fst (cv_snd cv_v)) (cv_bvl_inline_tick_inline_list cv_cs (cv_snd (cv_snd cv_v)))))
                (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
             (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                (let
                   cv0 = cv_lookup (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))) cv_cs
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv_bvl_inline_tick_inline_list cv_cs (cv_snd (cv_snd (cv_snd cv_v))))
                              (cv_bvl_mk_tick (cv_add (cv_fst (cv_snd cv_v)) (cv$Num 1)) (cv_snd (cv_snd cv0)))))
                        (cv$Num 0))
                     (cv$Pair (cv$Num 6)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv_bvl_inline_tick_inline_list cv_cs (cv_snd (cv_snd (cv_snd cv_v))))))))
                (cv$Pair (cv$Num 6)
                   (cv$Pair (cv_fst (cv_snd cv_v))
                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                         (cv_bvl_inline_tick_inline_list cv_cs (cv_snd (cv_snd (cv_snd cv_v)))))))))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
             (cv$Pair (cv$Num 5) (cv_bvl_inline_tick_inline_sing cv_cs (cv_snd cv_v)))
             (cv$Pair (cv$Num 4)
                (cv$Pair (cv_bvl_inline_tick_inline_sing cv_cs (cv_fst (cv_snd cv_v)))
                   (cv_bvl_inline_tick_inline_sing cv_cs (cv_snd (cv_snd cv_v)))))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv$Pair (cv$Num 3) (cv_bvl_inline_tick_inline_sing cv_cs (cv_snd cv_v)))
             (cv$Pair (cv$Num 2)
                (cv$Pair (cv_bvl_inline_tick_inline_list cv_cs (cv_fst (cv_snd cv_v)))
                   (cv_bvl_inline_tick_inline_sing cv_cs (cv_snd (cv_snd cv_v))))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv$Pair (cv$Num 1)
                (cv$Pair (cv_bvl_inline_tick_inline_sing cv_cs (cv_fst (cv_snd cv_v)))
                   (cv$Pair (cv_bvl_inline_tick_inline_sing cv_cs (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv_bvl_inline_tick_inline_sing cv_cs (cv_snd (cv_snd (cv_snd cv_v)))))))
             (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv_snd cv_v)) (cv$Num 0))))) ∧
  ∀cv_v cv_cs.
    cv_bvl_inline_tick_inline_list cv_cs cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair (cv_bvl_inline_tick_inline_sing cv_cs (cv_fst cv_v)) (cv_bvl_inline_tick_inline_list cv_cs (cv_snd cv_v)))
      (cv$Num 0) -/
mutual
def cv_bvl_inline_tick_inline_sing : cv → cv → cv
  | cv_cs, cv_v =>
    if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
            cv.Pair (cv.Num 8)
              (cv.Pair (cv_fst (cv_snd cv_v)) (cv_bvl_inline_tick_inline_list cv_cs (cv_snd (cv_snd cv_v))))
          else cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))
        else
          if h : c2b (cv_ispair (cv_fst (cv_snd (cv_snd cv_v)))) then
            let cv0 := cv_lookup (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))) cv_cs;
            if h : c2b (cv_ispair cv0) then
              if h : c2b (cv_ispair (cv_snd cv0)) then
                cv.Pair (cv.Num 2)
                  (cv.Pair (cv_bvl_inline_tick_inline_list cv_cs (cv_snd (cv_snd (cv_snd cv_v))))
                    (cv_bvl_mk_tick (cv_add (cv_fst (cv_snd cv_v)) (cv.Num 1)) (cv_snd (cv_snd cv0))))
              else cv.Num 0
            else
              cv.Pair (cv.Num 6)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv_bvl_inline_tick_inline_list cv_cs (cv_snd (cv_snd (cv_snd cv_v))))))
          else
            cv.Pair (cv.Num 6)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv_bvl_inline_tick_inline_list cv_cs (cv_snd (cv_snd (cv_snd cv_v))))))
      else
        if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
          cv.Pair (cv.Num 5) (cv_bvl_inline_tick_inline_sing cv_cs (cv_snd cv_v))
        else
          cv.Pair (cv.Num 4)
            (cv.Pair (cv_bvl_inline_tick_inline_sing cv_cs (cv_fst (cv_snd cv_v)))
              (cv_bvl_inline_tick_inline_sing cv_cs (cv_snd (cv_snd cv_v))))
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          cv.Pair (cv.Num 3) (cv_bvl_inline_tick_inline_sing cv_cs (cv_snd cv_v))
        else
          cv.Pair (cv.Num 2)
            (cv.Pair (cv_bvl_inline_tick_inline_list cv_cs (cv_fst (cv_snd cv_v)))
              (cv_bvl_inline_tick_inline_sing cv_cs (cv_snd (cv_snd cv_v))))
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          cv.Pair (cv.Num 1)
            (cv.Pair (cv_bvl_inline_tick_inline_sing cv_cs (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv_bvl_inline_tick_inline_sing cv_cs (cv_fst (cv_snd (cv_snd cv_v))))
                (cv_bvl_inline_tick_inline_sing cv_cs (cv_snd (cv_snd (cv_snd cv_v))))))
        else cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 0) (cv_snd cv_v)) (cv.Num 0)
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_bvl_inline_tick_inline_list : cv → cv → cv
  | cv_cs, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      cv.Pair (cv_bvl_inline_tick_inline_sing cv_cs (cv_fst cv_v)) (cv_bvl_inline_tick_inline_list cv_cs (cv_snd cv_v))
    else cv.Num 0
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_limit cv_cs cv_v cv_aux.
    cv_bvl_inline_tick_inline_all cv_limit cv_cs cv_v cv_aux =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_ispair (cv_snd (cv_fst cv_v)))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_v))))
               (let
                  cv0 = cv_bvl_inline_tick_inline_sing cv_cs (cv_fst (cv_snd (cv_snd (cv_fst cv_v))));
                  cv1 =
                    cv_if (cv_bvl_inline_must_inline (cv_fst (cv_fst cv_v)) cv_limit cv0)
                      (cv_insert (cv_fst (cv_fst cv_v)) (cv$Pair (cv_fst (cv_snd (cv_fst cv_v))) cv0) cv_cs) cv_cs
                in
                  cv_bvl_inline_tick_inline_all cv_limit cv1 (cv_snd cv_v)
                    (cv$Pair
                       (cv$Pair (cv_fst (cv_fst cv_v))
                          (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                             (cv$Pair cv0 (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))) cv_aux)) (cv$Num 0)) (cv$Num 0))
         (cv$Num 0)) (cv$Pair cv_cs (cv_REVERSE cv_aux)) -/
def cv_bvl_inline_tick_inline_all (cv_limit : cv) (cv_cs : cv) (cv_v : cv) (cv_aux : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv_if (cv_ispair (cv_snd (cv_fst cv_v)))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_v))))
          (let cv0 := cv_bvl_inline_tick_inline_sing cv_cs (cv_fst (cv_snd (cv_snd (cv_fst cv_v))));
          let cv1 :=
            cv_if (cv_bvl_inline_must_inline (cv_fst (cv_fst cv_v)) cv_limit cv0)
              (cv_insert (cv_fst (cv_fst cv_v)) (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) cv0) cv_cs) cv_cs;
          cv_bvl_inline_tick_inline_all cv_limit cv1 (cv_snd cv_v)
            (cv.Pair
              (cv.Pair (cv_fst (cv_fst cv_v))
                (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv.Pair cv0 (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
              cv_aux))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Pair cv_cs (cv_REVERSE cv_aux))

/- HOL4: ∀cv_limit cv_cs cv_prog.
    cv_bvl_inline_tick_compile_prog cv_limit cv_cs cv_prog =
    cv_bvl_inline_tick_inline_all cv_limit cv_cs cv_prog (cv$Num 0) -/
def cv_bvl_inline_tick_compile_prog (cv_limit : cv) (cv_cs : cv) (cv_prog : cv) : cv :=
  cv_bvl_inline_tick_inline_all cv_limit cv_cs cv_prog (cv.Num 0)

/- HOL4: ∀cv_limit cv_split_seq cv_cut_size cv_cs cv_prog.
    cv_bvl_inline_compile_inc cv_limit cv_split_seq cv_cut_size cv_cs cv_prog =
    (let
       cv0 = cv_bvl_inline_tick_compile_prog cv_limit cv_cs cv_prog
     in
       cv_if (cv_ispair cv0) (cv$Pair (cv_fst cv0) (cv_MAP_optimise (cv_snd cv0) cv_cut_size cv_split_seq)) (cv$Num 0)) -/
def cv_bvl_inline_compile_inc (cv_limit : cv) (cv_split_seq : cv) (cv_cut_size : cv) (cv_cs : cv) (cv_prog : cv) : cv :=
  let cv0 := cv_bvl_inline_tick_compile_prog cv_limit cv_cs cv_prog;
  cv_if (cv_ispair cv0) (cv.Pair (cv_fst cv0) (cv_MAP_optimise (cv_snd cv0) cv_cut_size cv_split_seq)) (cv.Num 0)

/- HOL4: ∀cv_limit cv_split_seq cv_cut_size cv_prog.
    cv_bvl_inline_compile_prog cv_limit cv_split_seq cv_cut_size cv_prog =
    cv_bvl_inline_compile_inc cv_limit cv_split_seq cv_cut_size (cv$Num 0) cv_prog -/
def cv_bvl_inline_compile_prog (cv_limit : cv) (cv_split_seq : cv) (cv_cut_size : cv) (cv_prog : cv) : cv :=
  cv_bvl_inline_compile_inc cv_limit cv_split_seq cv_cut_size (cv.Num 0) cv_prog

/- HOL4: ∀cv_v cv_ys.
    cv_bvi_let_extract cv_v cv_ys =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv$Num 0)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_ispair cv_v) (cv_add (cv_add (cv_snd cv_v) (cv_LENGTH cv_ys)) (cv$Num 1)) (cv$Num 0)))) -/
def cv_bvi_let_extract (cv_v : cv) (cv_ys : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv.Num 0)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Num 0)
        (cv_if (cv_ispair cv_v) (cv_add (cv_add (cv_snd cv_v) (cv_LENGTH cv_ys)) (cv.Num 1)) (cv.Num 0))))

/- HOL4: ∀cv_v.
    cv_bvi_let_extract_list cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair (cv_bvi_let_extract (cv_fst cv_v) (cv_snd cv_v)) (cv_bvi_let_extract_list (cv_snd cv_v))) (cv$Num 0) -/
def cv_bvi_let_extract_list (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv.Pair (cv_bvi_let_extract (cv_fst cv_v) (cv_snd cv_v)) (cv_bvi_let_extract_list (cv_snd cv_v))) (cv.Num 0)

theorem _root_.HOL.cv_LAST_le (v : cv) : sizeOf (cv_LAST v) ≤ sizeOf v := by
  induction v with
  | Num n => rw [cv_LAST]; simp [cv_if, CvLess.c2b_ispair, cvp]
  | Pair a b _ ih => rw [cv_LAST]; simp only [cv_if, cv_snd, cv_fst, CvLess.size_pair]; (repeat' split) <;> (try simp only [CvLess.size_num]) <;> omega
theorem _root_.HOL.cv_FRONT_le (v : cv) : sizeOf (cv_FRONT v) ≤ sizeOf v := by
  induction v with
  | Num n => rw [cv_FRONT]; simp [cv_if, CvLess.c2b_ispair, cvp]
  | Pair a b _ ih => rw [cv_FRONT]; simp only [cv_if, cv_snd, cv_fst, CvLess.size_pair]; (repeat' split) <;> (try simp only [CvLess.size_num, CvLess.size_pair]) <;> omega

/- HOL4: (∀cv_v cv_env cv_d.
     cv_bvi_let_compile_sing cv_env cv_d cv_v =
     cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                (cv$Pair (cv$Num 9) (cv_bvi_let_compile_list cv_env cv_d (cv_snd cv_v)))
                (cv$Pair (cv$Num 8)
                   (cv$Pair (cv_fst (cv_snd cv_v))
                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv$Pair
                               (cv_bvi_let_compile_list cv_env cv_d (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                               (cv_bvi_let_compile_sing
                                  (cv_APPEND (cv_REPLICATE (cv_fst (cv_snd cv_v)) (cv$Num 0)) cv_env) cv_d
                                  (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
             (cv$Pair (cv$Num 7)
                (cv$Pair (cv_fst (cv_snd cv_v)) (cv_bvi_let_compile_list cv_env cv_d (cv_snd (cv_snd cv_v))))))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (let
                cv0 = cv_oEL (cv_snd (cv_snd cv_v)) cv_env
              in
                cv_if (cv_ispair cv0)
                  (cv$Pair (cv$Num 6) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_add (cv_snd (cv_snd cv_v)) (cv_snd cv0))))
                  (cv$Pair (cv$Num 6) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_add (cv_snd (cv_snd cv_v)) cv_d))))
             (cv$Pair (cv$Num 5)
                (cv$Pair (cv_fst (cv_snd cv_v))
                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv$Pair (cv_bvi_let_compile_list cv_env cv_d (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                         (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv$Pair (cv$Num 1)
                               (cv_bvi_let_compile_sing (cv$Pair (cv$Num 0) cv_env) cv_d
                                  (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) (cv$Num 0))))))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
                (cv$Pair (cv$Num 4) (cv_bvi_let_compile_sing cv_env cv_d (cv_snd cv_v)))
                (cv$Pair (cv$Num 3) (cv_bvi_let_compile_sing cv_env cv_d (cv_snd cv_v))))
             (let
                cv0 = cv_LENGTH (cv_fst (cv_snd cv_v))
              in
                cv_if (cv_lt (cv$Num 0) cv0)
                  (let
                     cv1 = cv_sub cv0 (cv$Num 1)
                   in
                     cv_if (cv_eq (cv_snd (cv_snd cv_v)) (cv$Pair (cv$Num 0) cv1))
                       (let
                          cv2 = cv_bvi_let_compile_list cv_env cv_d (cv_FRONT (cv_fst (cv_snd cv_v)))
                        in
                          cv$Pair (cv$Num 2)
                            (cv$Pair cv2
                               (cv_bvi_let_compile_sing (cv_MAP__ cv_env cv1) (cv_add cv_d cv1)
                                  (cv_LAST (cv_fst (cv_snd cv_v))))))
                       (let
                          cv2 = cv_bvi_let_compile_list cv_env cv_d (cv_fst (cv_snd cv_v))
                        in
                          cv$Pair (cv$Num 2)
                            (cv$Pair (cv_MAP_delete_var_1 cv2)
                               (cv_bvi_let_compile_sing (cv_APPEND (cv_bvi_let_extract_list cv2) cv_env) cv_d
                                  (cv_snd (cv_snd cv_v))))))
                  (cv_bvi_let_compile_sing cv_env cv_d (cv_snd (cv_snd cv_v)))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv$Pair (cv$Num 1)
                (cv$Pair (cv_bvi_let_compile_sing cv_env cv_d (cv_fst (cv_snd cv_v)))
                   (cv$Pair (cv_bvi_let_compile_sing cv_env cv_d (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv_bvi_let_compile_sing cv_env cv_d (cv_snd (cv_snd (cv_snd cv_v)))))))
             (cv_if (cv_ispair cv_v)
                (let
                   cv0 = cv_oEL (cv_snd cv_v) cv_env
                 in
                   cv_if (cv_ispair cv0) (cv$Pair (cv$Num 0) (cv_add (cv_snd cv_v) (cv_snd cv0)))
                     (cv$Pair (cv$Num 0) (cv_add (cv_snd cv_v) cv_d))) (cv$Num 0))))) ∧
  ∀cv_v cv_env cv_d.
    cv_bvi_let_compile_list cv_env cv_d cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair (cv_bvi_let_compile_sing cv_env cv_d (cv_fst cv_v)) (cv_bvi_let_compile_list cv_env cv_d (cv_snd cv_v)))
      (cv$Num 0) -/
mutual
def cv_bvi_let_compile_sing : cv → cv → cv → cv
  | cv_env, cv_d, cv_v =>
    if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
            cv.Pair (cv.Num 9) (cv_bvi_let_compile_list cv_env cv_d (cv_snd cv_v))
          else
            cv.Pair (cv.Num 8)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_bvi_let_compile_list cv_env cv_d (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                      (cv_bvi_let_compile_sing (cv_APPEND (cv_REPLICATE (cv_fst (cv_snd cv_v)) (cv.Num 0)) cv_env) cv_d
                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
        else
          cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_bvi_let_compile_list cv_env cv_d (cv_snd (cv_snd cv_v))))
      else
        if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
          let cv0 := cv_oEL (cv_snd (cv_snd cv_v)) cv_env;
          cv_if (cv_ispair cv0)
            (cv.Pair (cv.Num 6) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_add (cv_snd (cv_snd cv_v)) (cv_snd cv0))))
            (cv.Pair (cv.Num 6) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_add (cv_snd (cv_snd cv_v)) cv_d)))
        else
          cv.Pair (cv.Num 5)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                (cv.Pair (cv_bvi_let_compile_list cv_env cv_d (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                  (if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
                    cv.Pair (cv.Num 1)
                      (cv_bvi_let_compile_sing (cv.Pair (cv.Num 0) cv_env) cv_d
                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                  else cv.Num 0))))
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
            cv.Pair (cv.Num 4) (cv_bvi_let_compile_sing cv_env cv_d (cv_snd cv_v))
          else cv.Pair (cv.Num 3) (cv_bvi_let_compile_sing cv_env cv_d (cv_snd cv_v))
        else
          let cv0 := cv_LENGTH (cv_fst (cv_snd cv_v));
          if h : c2b (cv_lt (cv.Num 0) cv0) then
            let cv1 := cv_sub cv0 (cv.Num 1);
            if h : c2b (cv_eq (cv_snd (cv_snd cv_v)) (cv.Pair (cv.Num 0) cv1)) then
              let cv2 := cv_bvi_let_compile_list cv_env cv_d (cv_FRONT (cv_fst (cv_snd cv_v)));
              cv.Pair (cv.Num 2)
                (cv.Pair cv2
                  (cv_bvi_let_compile_sing (cv_MAP__ cv_env cv1) (cv_add cv_d cv1) (cv_LAST (cv_fst (cv_snd cv_v)))))
            else
              let cv2 := cv_bvi_let_compile_list cv_env cv_d (cv_fst (cv_snd cv_v));
              cv.Pair (cv.Num 2)
                (cv.Pair (cv_MAP_delete_var_1 cv2)
                  (cv_bvi_let_compile_sing (cv_APPEND (cv_bvi_let_extract_list cv2) cv_env) cv_d (cv_snd (cv_snd cv_v))))
          else cv_bvi_let_compile_sing cv_env cv_d (cv_snd (cv_snd cv_v))
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          cv.Pair (cv.Num 1)
            (cv.Pair (cv_bvi_let_compile_sing cv_env cv_d (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv_bvi_let_compile_sing cv_env cv_d (cv_fst (cv_snd (cv_snd cv_v))))
                (cv_bvi_let_compile_sing cv_env cv_d (cv_snd (cv_snd (cv_snd cv_v))))))
        else
          cv_if (cv_ispair cv_v)
            (let cv0 := cv_oEL (cv_snd cv_v) cv_env;
            cv_if (cv_ispair cv0) (cv.Pair (cv.Num 0) (cv_add (cv_snd cv_v) (cv_snd cv0)))
              (cv.Pair (cv.Num 0) (cv_add (cv_snd cv_v) cv_d)))
            (cv.Num 0)
  termination_by _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_bvi_let_compile_list : cv → cv → cv → cv
  | cv_env, cv_d, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      cv.Pair (cv_bvi_let_compile_sing cv_env cv_d (cv_fst cv_v)) (cv_bvi_let_compile_list cv_env cv_d (cv_snd cv_v))
    else cv.Num 0
  termination_by _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_x. cv_bvi_let_compile_exp cv_x = cv_bvi_let_compile_sing (cv$Num 0) (cv$Num 0) cv_x -/
def cv_bvi_let_compile_exp (cv_x : cv) : cv := cv_bvi_let_compile_sing (cv.Num 0) (cv.Num 0) cv_x

/- HOL4: ∀cv_v.
    cv_bvl_to_bvi_compile_aux cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv$Pair (cv$Num 0)
            (cv$Pair
               (cv$Pair (cv_add (cv_add (cv$Num 80) (cv_mul (cv$Num 4) (cv_fst cv_v))) (cv$Num 1))
                  (cv$Pair (cv_fst (cv_snd cv_v)) (cv_bvi_let_compile_exp (cv_snd (cv_snd cv_v))))) (cv$Num 0)))
         (cv$Num 0)) (cv$Num 0) -/
def cv_bvl_to_bvi_compile_aux (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv.Pair (cv.Num 0)
        (cv.Pair
          (cv.Pair (cv_add (cv_add (cv.Num 80) (cv_mul (cv.Num 4) (cv_fst cv_v))) (cv.Num 1))
            (cv.Pair (cv_fst (cv_snd cv_v)) (cv_bvi_let_compile_exp (cv_snd (cv_snd cv_v)))))
          (cv.Num 0)))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_i.
    cv_bvl_to_bvi_compile_int cv_i =
    cv$Pair (cv$Num 7)
      (cv$Pair
         (cv_if
            (cv_if (cv_if (cv_int_lt cv_i (cv_int_neg (cv$Num 268435457))) (cv$Num 0) (cv$Num 1))
               (cv_if (cv_int_lt (cv$Num 268435457) cv_i) (cv$Num 0) (cv$Num 1)) (cv$Num 0))
            (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) cv_i))
            (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 17) (cv$Pair (cv$Pair (cv$Num 1) cv_i) (cv$Num 0))))) (cv$Num 0)) -/
def cv_bvl_to_bvi_compile_int (cv_i : cv) : cv :=
  cv.Pair (cv.Num 7)
    (cv.Pair
      (cv_if
        (cv_if (cv_if (cv_int_lt cv_i (cv_int_neg (cv.Num 268435457))) (cv.Num 0) (cv.Num 1))
          (cv_if (cv_int_lt (cv.Num 268435457) cv_i) (cv.Num 0) (cv.Num 1)) (cv.Num 0))
        (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) cv_i))
        (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 17) (cv.Pair (cv.Pair (cv.Num 1) cv_i) (cv.Num 0)))))
      (cv.Num 0))

/- HOL4: ∀cv_op cv_c1.
    cv_bvl_to_bvi_compile_op cv_op cv_c1 =
    cv_if (cv_ispair cv_op)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_op))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_op))
            (cv_if (cv_lt (cv$Num 6) (cv_fst cv_op)) (cv$Pair (cv$Num 7) (cv$Pair cv_op cv_c1))
               (cv_if (cv_ispair (cv_snd cv_op))
                  (cv_if (cv_lt (cv$Num 13) (cv_fst (cv_snd cv_op)))
                     (cv_if (cv_lt (cv$Num 19) (cv_fst (cv_snd cv_op)))
                        (cv_if (cv_lt (cv$Num 23) (cv_fst (cv_snd cv_op)))
                           (cv$Pair (cv$Num 2)
                              (cv$Pair cv_c1
                                 (cv$Pair (cv$Num 7)
                                    (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))))
                           (cv$Pair (cv$Num 7) (cv$Pair cv_op cv_c1))) (cv$Pair (cv$Num 7) (cv$Pair cv_op cv_c1)))
                     (cv$Pair (cv$Num 7) (cv$Pair cv_op cv_c1)))
                  (cv_if (cv_lt (cv$Num 11) (cv_snd cv_op))
                     (cv_if (cv_lt (cv$Num 18) (cv_snd cv_op))
                        (cv_if (cv_lt (cv$Num 22) (cv_snd cv_op))
                           (cv_if (cv_lt (cv$Num 25) (cv_snd cv_op))
                              (cv_if (cv_lt (cv$Num 26) (cv_snd cv_op)) (cv$Pair (cv$Num 7) (cv$Pair cv_op cv_c1))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair cv_c1
                                       (cv$Pair (cv$Num 7)
                                          (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0))))))
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair cv_c1
                                    (cv$Pair (cv$Num 7)
                                       (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0))))))
                           (cv$Pair (cv$Num 7) (cv$Pair cv_op cv_c1)))
                        (cv_if (cv_lt (cv$Num 15) (cv_snd cv_op))
                           (cv_if (cv_lt (cv$Num 16) (cv_snd cv_op)) (cv$Pair (cv$Num 7) (cv$Pair cv_op cv_c1))
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair
                                    (cv_if (cv_NULL cv_c1)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 7)
                                             (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))
                                          (cv$Num 0)) cv_c1)
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 72))
                                             (cv$Pair
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 7)
                                                      (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                         (cv$Num 0)))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 7)
                                                         (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 4))
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0))))
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0)))) (cv$Num 0))))))))
                           (cv_if (cv_lt (cv$Num 12) (cv_snd cv_op))
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair
                                    (cv_if (cv_NULL cv_c1)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 7)
                                             (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))
                                          (cv$Num 0)) cv_c1)
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 71))
                                             (cv$Pair
                                                (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 7)
                                                         (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                            (cv$Num 0)))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 7)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 5) (cv$Num 1)))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 7)
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 2)
                                                                           (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 5)
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 70))
                                                                              (cv$Pair
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 0) (cv$Num 0))
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 7)
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 2)
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv$Num 0)))
                                                                                             (cv$Num 0)))
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 0) (cv$Num 0))
                                                                                          (cv$Num 0)))) (cv$Num 0)))))
                                                                     (cv$Num 0))))) (cv$Num 0)))) (cv$Num 0)))))))
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair
                                    (cv_if (cv_NULL cv_c1)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 7)
                                             (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))
                                          (cv$Num 0)) cv_c1)
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 74))
                                             (cv$Pair
                                                (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 7)
                                                         (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                            (cv$Num 0)))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 7)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 5) (cv$Num 1)))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 7)
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 2)
                                                                           (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 5)
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 73))
                                                                              (cv$Pair
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 0) (cv$Num 0))
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 7)
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 2)
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv$Num 0)))
                                                                                             (cv$Num 0))) (cv$Num 0)))
                                                                                 (cv$Num 0))))) (cv$Num 0)))))
                                                         (cv$Num 0)))) (cv$Num 0))))))))))
                     (cv$Pair (cv$Num 7) (cv$Pair cv_op cv_c1)))))
            (cv_if (cv_lt (cv$Num 4) (cv_fst cv_op))
               (cv_if (cv_ispair (cv_snd cv_op))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_op)))
                     (cv$Pair (cv$Num 7)
                        (cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 1) (cv_add (cv_snd (cv_snd cv_op)) (cv$Num 1))))
                           cv_c1))
                     (cv_if (cv_NULL cv_c1)
                        (cv$Pair (cv$Num 7)
                           (cv$Pair
                              (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 0) (cv_add (cv_snd (cv_snd cv_op)) (cv$Num 1))))
                              (cv$Num 0)))
                        (cv$Pair (cv$Num 2)
                           (cv$Pair cv_c1
                              (cv$Pair (cv$Num 7)
                                 (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 2))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 7)
                                          (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 11) (cv$Num 0)))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 7) (cv$Pair (cv$Pair (cv$Num 5) (cv$Num 3)) (cv$Num 0)))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 7)
                                                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 2)))
                                                         (cv$Num 0)))
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0))))))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 7) (cv$Pair (cv$Pair (cv$Num 5) (cv$Num 3)) (cv$Num 0)))
                                          (cv$Num 0)))))))))
                  (cv_if (cv_lt (cv$Num 2) (cv_snd cv_op)) (cv$Pair (cv$Num 7) (cv$Pair cv_op cv_c1))
                     (cv$Pair (cv$Num 5)
                        (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 68)) (cv$Pair cv_c1 (cv$Num 0)))))))
               (cv_if (cv_ispair (cv_snd cv_op))
                  (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_op)))
                     (cv_if (cv_lt (cv$Num 10) (cv_fst (cv_snd cv_op)))
                        (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_snd cv_op)))
                           (cv_if (cv_lt (cv$Num 16) (cv_fst (cv_snd cv_op)))
                              (cv$Pair (cv$Num 7)
                                 (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 17) (cv_snd (cv_snd cv_op)))) cv_c1))
                              (cv$Pair (cv$Num 7)
                                 (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 16) (cv_snd (cv_snd cv_op)))) cv_c1)))
                           (cv$Pair (cv$Num 7) (cv$Pair cv_op cv_c1)))
                        (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_op)))
                           (cv_if (cv_lt (cv$Num 9) (cv_fst (cv_snd cv_op)))
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair
                                    (cv_if (cv_NULL cv_c1)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 7)
                                             (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))
                                          (cv$Num 0)) cv_c1)
                                    (cv$Pair (cv$Num 7)
                                       (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 10) (cv_snd (cv_snd cv_op))))
                                          (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 5)
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 70))
                                                         (cv$Pair
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 7)
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 2)
                                                                           (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))
                                                                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0))))
                                                            (cv$Num 0))))) (cv$Num 0)))))))
                              (cv$Pair (cv$Num 7) (cv$Pair cv_op cv_c1))) (cv$Pair (cv$Num 7) (cv$Pair cv_op cv_c1))))
                     (cv$Pair (cv$Num 7) (cv$Pair cv_op cv_c1))) (cv$Pair (cv$Num 7) (cv$Pair cv_op cv_c1)))))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_op))
            (cv_if (cv_lt (cv$Num 2) (cv_fst cv_op)) (cv$Pair (cv$Num 7) (cv$Pair cv_op cv_c1))
               (cv_if (cv_ispair (cv_snd cv_op))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_op))) (cv$Pair (cv$Num 7) (cv$Pair cv_op cv_c1))
                     (cv_if (cv_ispair cv_c1)
                        (cv$Pair (cv$Num 2)
                           (cv$Pair
                              (cv$Pair
                                 (cv$Pair (cv$Num 7)
                                    (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) cv_c1)) (cv$Num 0))
                              (cv_bvl_to_bvi_compile_int (cv_snd (cv_snd cv_op)))))
                        (cv_bvl_to_bvi_compile_int (cv_snd (cv_snd cv_op))))) (cv$Pair (cv$Num 7) (cv$Pair cv_op cv_c1))))
            (cv_if (cv_lt (cv$Num 0) (cv_fst cv_op)) (cv$Pair (cv$Num 7) (cv$Pair cv_op cv_c1))
               (cv$Pair (cv$Num 7)
                  (cv$Pair (cv$Pair (cv$Num 0) (cv_add (cv$Num 80) (cv_mul (cv$Num 4) (cv_snd cv_op)))) cv_c1)))))
      (cv$Pair (cv$Num 2)
         (cv$Pair
            (cv_if (cv_sub (cv$Num 1) (cv_eq (cv_LENGTH cv_c1) (cv$Num 2)))
               (cv$Pair
                  (cv$Pair (cv$Num 2)
                     (cv$Pair cv_c1
                        (cv$Pair (cv$Num 7) (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))))
                  (cv$Pair
                     (cv$Pair (cv$Num 7) (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))
                     (cv$Num 0))) cv_c1)
            (cv$Pair (cv$Num 7)
               (cv$Pair (cv$Num 7)
                  (cv$Pair
                     (cv$Pair (cv$Num 5)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 70))
                              (cv$Pair
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 7)
                                          (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0)))) (cv$Num 0)))))
                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0)))))))) -/
def cv_bvl_to_bvi_compile_op (cv_op : cv) (cv_c1 : cv) : cv :=
  cv_if (cv_ispair cv_op)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_op))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_op))
        (cv_if (cv_lt (cv.Num 6) (cv_fst cv_op)) (cv.Pair (cv.Num 7) (cv.Pair cv_op cv_c1))
          (cv_if (cv_ispair (cv_snd cv_op))
            (cv_if (cv_lt (cv.Num 13) (cv_fst (cv_snd cv_op)))
              (cv_if (cv_lt (cv.Num 19) (cv_fst (cv_snd cv_op)))
                (cv_if (cv_lt (cv.Num 23) (cv_fst (cv_snd cv_op)))
                  (cv.Pair (cv.Num 2)
                    (cv.Pair cv_c1
                      (cv.Pair (cv.Num 7) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0)))))
                  (cv.Pair (cv.Num 7) (cv.Pair cv_op cv_c1)))
                (cv.Pair (cv.Num 7) (cv.Pair cv_op cv_c1)))
              (cv.Pair (cv.Num 7) (cv.Pair cv_op cv_c1)))
            (cv_if (cv_lt (cv.Num 11) (cv_snd cv_op))
              (cv_if (cv_lt (cv.Num 18) (cv_snd cv_op))
                (cv_if (cv_lt (cv.Num 22) (cv_snd cv_op))
                  (cv_if (cv_lt (cv.Num 25) (cv_snd cv_op))
                    (cv_if (cv_lt (cv.Num 26) (cv_snd cv_op)) (cv.Pair (cv.Num 7) (cv.Pair cv_op cv_c1))
                      (cv.Pair (cv.Num 2)
                        (cv.Pair cv_c1
                          (cv.Pair (cv.Num 7)
                            (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0))))))
                    (cv.Pair (cv.Num 2)
                      (cv.Pair cv_c1
                        (cv.Pair (cv.Num 7)
                          (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0))))))
                  (cv.Pair (cv.Num 7) (cv.Pair cv_op cv_c1)))
                (cv_if (cv_lt (cv.Num 15) (cv_snd cv_op))
                  (cv_if (cv_lt (cv.Num 16) (cv_snd cv_op)) (cv.Pair (cv.Num 7) (cv.Pair cv_op cv_c1))
                    (cv.Pair (cv.Num 2)
                      (cv.Pair
                        (cv_if (cv_NULL cv_c1)
                          (cv.Pair
                            (cv.Pair (cv.Num 7)
                              (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0)))
                            (cv.Num 0))
                          cv_c1)
                        (cv.Pair (cv.Num 5)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 72))
                              (cv.Pair
                                (cv.Pair
                                  (cv.Pair (cv.Num 7)
                                    (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0)))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 7)
                                      (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 4))
                                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 0))))
                                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 0))))
                                (cv.Num 0))))))))
                  (cv_if (cv_lt (cv.Num 12) (cv_snd cv_op))
                    (cv.Pair (cv.Num 2)
                      (cv.Pair
                        (cv_if (cv_NULL cv_c1)
                          (cv.Pair
                            (cv.Pair (cv.Num 7)
                              (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0)))
                            (cv.Num 0))
                          cv_c1)
                        (cv.Pair (cv.Num 5)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 71))
                              (cv.Pair
                                (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 7)
                                      (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0)))
                                    (cv.Pair
                                      (cv.Pair (cv.Num 7)
                                        (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 5) (cv.Num 1)))
                                          (cv.Pair
                                            (cv.Pair (cv.Num 7)
                                              (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0)))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 5)
                                                (cv.Pair (cv.Num 0)
                                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 70))
                                                    (cv.Pair
                                                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0))
                                                        (cv.Pair
                                                          (cv.Pair (cv.Num 7)
                                                            (cv.Pair
                                                              (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0)))
                                                              (cv.Num 0)))
                                                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 0))))
                                                      (cv.Num 0)))))
                                              (cv.Num 0)))))
                                      (cv.Num 0))))
                                (cv.Num 0)))))))
                    (cv.Pair (cv.Num 2)
                      (cv.Pair
                        (cv_if (cv_NULL cv_c1)
                          (cv.Pair
                            (cv.Pair (cv.Num 7)
                              (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0)))
                            (cv.Num 0))
                          cv_c1)
                        (cv.Pair (cv.Num 5)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 74))
                              (cv.Pair
                                (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 7)
                                      (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0)))
                                    (cv.Pair
                                      (cv.Pair (cv.Num 7)
                                        (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 5) (cv.Num 1)))
                                          (cv.Pair
                                            (cv.Pair (cv.Num 7)
                                              (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0)))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 5)
                                                (cv.Pair (cv.Num 0)
                                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 73))
                                                    (cv.Pair
                                                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0))
                                                        (cv.Pair
                                                          (cv.Pair (cv.Num 7)
                                                            (cv.Pair
                                                              (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0)))
                                                              (cv.Num 0)))
                                                          (cv.Num 0)))
                                                      (cv.Num 0)))))
                                              (cv.Num 0)))))
                                      (cv.Num 0))))
                                (cv.Num 0))))))))))
              (cv.Pair (cv.Num 7) (cv.Pair cv_op cv_c1)))))
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_op))
          (cv_if (cv_ispair (cv_snd cv_op))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_op)))
              (cv.Pair (cv.Num 7)
                (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 1) (cv_add (cv_snd (cv_snd cv_op)) (cv.Num 1)))) cv_c1))
              (cv_if (cv_NULL cv_c1)
                (cv.Pair (cv.Num 7)
                  (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 0) (cv_add (cv_snd (cv_snd cv_op)) (cv.Num 1))))
                    (cv.Num 0)))
                (cv.Pair (cv.Num 2)
                  (cv.Pair cv_c1
                    (cv.Pair (cv.Num 7)
                      (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 2))
                        (cv.Pair
                          (cv.Pair (cv.Num 7)
                            (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 11) (cv.Num 0)))
                              (cv.Pair (cv.Pair (cv.Num 7) (cv.Pair (cv.Pair (cv.Num 5) (cv.Num 3)) (cv.Num 0)))
                                (cv.Pair
                                  (cv.Pair (cv.Num 7)
                                    (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 2))) (cv.Num 0)))
                                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 0))))))
                          (cv.Pair (cv.Pair (cv.Num 7) (cv.Pair (cv.Pair (cv.Num 5) (cv.Num 3)) (cv.Num 0)))
                            (cv.Num 0)))))))))
            (cv_if (cv_lt (cv.Num 2) (cv_snd cv_op)) (cv.Pair (cv.Num 7) (cv.Pair cv_op cv_c1))
              (cv.Pair (cv.Num 5)
                (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 68)) (cv.Pair cv_c1 (cv.Num 0)))))))
          (cv_if (cv_ispair (cv_snd cv_op))
            (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_op)))
              (cv_if (cv_lt (cv.Num 10) (cv_fst (cv_snd cv_op)))
                (cv_if (cv_lt (cv.Num 12) (cv_fst (cv_snd cv_op)))
                  (cv_if (cv_lt (cv.Num 16) (cv_fst (cv_snd cv_op)))
                    (cv.Pair (cv.Num 7)
                      (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 17) (cv_snd (cv_snd cv_op)))) cv_c1))
                    (cv.Pair (cv.Num 7)
                      (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 16) (cv_snd (cv_snd cv_op)))) cv_c1)))
                  (cv.Pair (cv.Num 7) (cv.Pair cv_op cv_c1)))
                (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_op)))
                  (cv_if (cv_lt (cv.Num 9) (cv_fst (cv_snd cv_op)))
                    (cv.Pair (cv.Num 2)
                      (cv.Pair
                        (cv_if (cv_NULL cv_c1)
                          (cv.Pair
                            (cv.Pair (cv.Num 7)
                              (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0)))
                            (cv.Num 0))
                          cv_c1)
                        (cv.Pair (cv.Num 7)
                          (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 10) (cv_snd (cv_snd cv_op))))
                            (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0))
                              (cv.Pair
                                (cv.Pair (cv.Num 5)
                                  (cv.Pair (cv.Num 0)
                                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 70))
                                      (cv.Pair
                                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0))
                                          (cv.Pair
                                            (cv.Pair (cv.Num 7)
                                              (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0)))
                                            (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 0))))
                                        (cv.Num 0)))))
                                (cv.Num 0)))))))
                    (cv.Pair (cv.Num 7) (cv.Pair cv_op cv_c1)))
                  (cv.Pair (cv.Num 7) (cv.Pair cv_op cv_c1))))
              (cv.Pair (cv.Num 7) (cv.Pair cv_op cv_c1)))
            (cv.Pair (cv.Num 7) (cv.Pair cv_op cv_c1)))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_op))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_op)) (cv.Pair (cv.Num 7) (cv.Pair cv_op cv_c1))
          (cv_if (cv_ispair (cv_snd cv_op))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_op))) (cv.Pair (cv.Num 7) (cv.Pair cv_op cv_c1))
              (cv_if (cv_ispair cv_c1)
                (cv.Pair (cv.Num 2)
                  (cv.Pair
                    (cv.Pair (cv.Pair (cv.Num 7) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) cv_c1))
                      (cv.Num 0))
                    (cv_bvl_to_bvi_compile_int (cv_snd (cv_snd cv_op)))))
                (cv_bvl_to_bvi_compile_int (cv_snd (cv_snd cv_op)))))
            (cv.Pair (cv.Num 7) (cv.Pair cv_op cv_c1))))
        (cv_if (cv_lt (cv.Num 0) (cv_fst cv_op)) (cv.Pair (cv.Num 7) (cv.Pair cv_op cv_c1))
          (cv.Pair (cv.Num 7)
            (cv.Pair (cv.Pair (cv.Num 0) (cv_add (cv.Num 80) (cv_mul (cv.Num 4) (cv_snd cv_op)))) cv_c1)))))
    (cv.Pair (cv.Num 2)
      (cv.Pair
        (cv_if (cv_sub (cv.Num 1) (cv_eq (cv_LENGTH cv_c1) (cv.Num 2)))
          (cv.Pair
            (cv.Pair (cv.Num 2)
              (cv.Pair cv_c1
                (cv.Pair (cv.Num 7) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0)))))
            (cv.Pair (cv.Pair (cv.Num 7) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0)))
              (cv.Num 0)))
          cv_c1)
        (cv.Pair (cv.Num 7)
          (cv.Pair (cv.Num 7)
            (cv.Pair
              (cv.Pair (cv.Num 5)
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 70))
                    (cv.Pair
                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0))
                        (cv.Pair
                          (cv.Pair (cv.Num 7) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0)))
                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 0))))
                      (cv.Num 0)))))
              (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0))))))))

theorem cv_bvl_to_bvi_destLet_le (v : cv) : sizeOf (cv_fst (cv_bvl_to_bvi_destLet v)) ≤ sizeOf v + 2 ∧ sizeOf (cv_snd (cv_bvl_to_bvi_destLet v)) ≤ sizeOf v + 2 := by cv_le [cv_bvl_to_bvi_destLet]

/- HOL4: (∀cv_v cv_n.
     cv_bvl_to_bvi_compile_exps_sing cv_n cv_v =
     cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                (let
                   cv0 = cv_bvl_to_bvi_compile_exps_list cv_n (cv_snd (cv_snd cv_v))
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (cv$Pair (cv_bvl_to_bvi_compile_op (cv_fst (cv_snd cv_v)) (cv_fst cv0))
                           (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))) (cv$Num 0)) (cv$Num 0))
                (cv$Pair
                   (cv$Pair (cv$Num 6)
                      (cv$Pair (cv_add (cv$Num 80) (cv_mul (cv$Num 4) (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v))))
                   (cv$Pair (cv$Num 2) cv_n)))
             (let
                cv0 = cv_bvl_to_bvi_compile_exps_list cv_n (cv_snd (cv_snd (cv_snd cv_v)))
              in
                cv_if (cv_ispair cv0)
                  (cv_if (cv_ispair (cv_snd cv0))
                     (cv$Pair
                        (cv$Pair (cv$Num 5)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair
                                 (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                                    (cv$Pair (cv$Num 1)
                                       (cv_add (cv$Num 80) (cv_mul (cv$Num 4) (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))))
                                    (cv$Num 0)) (cv$Pair (cv_fst cv0) (cv$Num 0)))))
                        (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))) (cv$Num 0)) (cv$Num 0)))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
             (let
                cv0 = cv_bvl_to_bvi_compile_exps_sing cv_n (cv_snd cv_v)
              in
                cv_if (cv_ispair cv0)
                  (cv_if (cv_ispair (cv_snd cv0))
                     (cv$Pair (cv$Pair (cv$Num 4) (cv_fst cv0)) (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
                     (cv$Num 0)) (cv$Num 0))
             (let
                cv0 = cv_bvl_to_bvi_destLet (cv_fst (cv_snd cv_v))
              in
                cv_if (cv_ispair cv0)
                  (let
                     cv1 = cv_bvl_to_bvi_compile_exps_list cv_n (cv_fst cv0)
                   in
                     cv_if (cv_ispair cv1)
                       (cv_if (cv_ispair (cv_snd cv1))
                          (let
                             cv2 = cv_bvl_to_bvi_compile_exps_sing (cv_snd (cv_snd cv1)) (cv_snd cv0)
                           in
                             cv_if (cv_ispair cv2)
                               (cv_if (cv_ispair (cv_snd cv2))
                                  (let
                                     cv3 = cv_bvl_to_bvi_compile_exps_sing (cv_snd (cv_snd cv2)) (cv_snd (cv_snd cv_v))
                                   in
                                     cv_if (cv_ispair cv3)
                                       (cv_if (cv_ispair (cv_snd cv3))
                                          (let
                                             cv4 =
                                               cv_bvl_to_bvi_compile_aux
                                                 (cv$Pair (cv_snd (cv_snd cv3))
                                                    (cv$Pair (cv_LENGTH (cv_fst cv0)) (cv_fst cv2)));
                                             cv5 = cv_add (cv_snd (cv_snd cv3)) (cv$Num 1)
                                           in
                                             cv$Pair
                                               (cv$Pair (cv$Num 5)
                                                  (cv$Pair (cv$Num 0)
                                                     (cv$Pair
                                                        (cv$Pair (cv$Num 1)
                                                           (cv_add
                                                              (cv_add (cv$Num 80)
                                                                 (cv_mul (cv$Num 4) (cv_snd (cv_snd cv3)))) (cv$Num 1)))
                                                        (cv$Pair (cv_fst cv1) (cv$Pair (cv$Num 1) (cv_fst cv3))))))
                                               (cv$Pair
                                                  (cv_misc_SmartAppend
                                                     (cv_misc_SmartAppend
                                                        (cv_misc_SmartAppend (cv_fst (cv_snd cv1)) (cv_fst (cv_snd cv2)))
                                                        (cv_fst (cv_snd cv3))) cv4) cv5)) (cv$Num 0)) (cv$Num 0))
                                  (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (let
                cv0 = cv_bvl_to_bvi_compile_exps_sing cv_n (cv_snd cv_v)
              in
                cv_if (cv_ispair cv0)
                  (cv_if (cv_ispair (cv_snd cv0))
                     (cv$Pair (cv$Pair (cv$Num 3) (cv_fst cv0)) (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
                     (cv$Num 0)) (cv$Num 0))
             (cv_if (cv_NULL (cv_fst (cv_snd cv_v)))
                (let
                   cv0 = cv_bvl_to_bvi_destLet (cv_snd (cv_snd cv_v))
                 in
                   cv_if (cv_ispair cv0)
                     (let
                        cv1 = cv_bvl_to_bvi_compile_exps_list cv_n (cv_fst cv0)
                      in
                        cv_if (cv_ispair cv1)
                          (cv_if (cv_ispair (cv_snd cv1))
                             (let
                                cv2 = cv_bvl_to_bvi_compile_exps_sing (cv_snd (cv_snd cv1)) (cv_snd cv0)
                              in
                                cv_if (cv_ispair cv2)
                                  (cv_if (cv_ispair (cv_snd cv2))
                                     (let
                                        cv3 = cv_add (cv_snd (cv_snd cv2)) (cv$Num 1)
                                      in
                                        cv$Pair
                                          (cv$Pair (cv$Num 5)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 1)
                                                      (cv_add
                                                         (cv_add (cv$Num 80) (cv_mul (cv$Num 4) (cv_snd (cv_snd cv2))))
                                                         (cv$Num 1))) (cv$Pair (cv_fst cv1) (cv$Num 0)))))
                                          (cv$Pair
                                             (cv_misc_SmartAppend
                                                (cv_misc_SmartAppend (cv_fst (cv_snd cv1)) (cv_fst (cv_snd cv2)))
                                                (cv_bvl_to_bvi_compile_aux
                                                   (cv$Pair (cv_snd (cv_snd cv2))
                                                      (cv$Pair (cv_LENGTH (cv_fst cv0)) (cv_fst cv2))))) cv3))
                                     (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                (let
                   cv0 = cv_bvl_to_bvi_compile_exps_list cv_n (cv_fst (cv_snd cv_v))
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (let
                           cv1 = cv_bvl_to_bvi_compile_exps_sing (cv_snd (cv_snd cv0)) (cv_snd (cv_snd cv_v))
                         in
                           cv_if (cv_ispair cv1)
                             (cv_if (cv_ispair (cv_snd cv1))
                                (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv_fst cv0) (cv_fst cv1)))
                                   (cv$Pair (cv_misc_SmartAppend (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1)))
                                      (cv_snd (cv_snd cv1)))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (let
                cv0 = cv_bvl_to_bvi_compile_exps_sing cv_n (cv_fst (cv_snd cv_v))
              in
                cv_if (cv_ispair cv0)
                  (cv_if (cv_ispair (cv_snd cv0))
                     (let
                        cv1 = cv_bvl_to_bvi_compile_exps_sing (cv_snd (cv_snd cv0)) (cv_fst (cv_snd (cv_snd cv_v)))
                      in
                        cv_if (cv_ispair cv1)
                          (cv_if (cv_ispair (cv_snd cv1))
                             (let
                                cv2 =
                                  cv_bvl_to_bvi_compile_exps_sing (cv_snd (cv_snd cv1)) (cv_snd (cv_snd (cv_snd cv_v)))
                              in
                                cv_if (cv_ispair cv2)
                                  (cv_if (cv_ispair (cv_snd cv2))
                                     (cv$Pair
                                        (cv$Pair (cv$Num 1) (cv$Pair (cv_fst cv0) (cv$Pair (cv_fst cv1) (cv_fst cv2))))
                                        (cv$Pair
                                           (cv_misc_SmartAppend
                                              (cv_misc_SmartAppend (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1)))
                                              (cv_fst (cv_snd cv2))) (cv_snd (cv_snd cv2)))) (cv$Num 0)) (cv$Num 0))
                             (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
             (cv_if (cv_ispair cv_v) (cv$Pair (cv$Pair (cv$Num 0) (cv_snd cv_v)) (cv$Pair (cv$Num 2) cv_n)) (cv$Num 0))))) ∧
  ∀cv_v cv_n.
    cv_bvl_to_bvi_compile_exps_list cv_n cv_v =
    cv_if (cv_ispair cv_v)
      (let
         cv0 = cv_bvl_to_bvi_compile_exps_sing cv_n (cv_fst cv_v)
       in
         cv_if (cv_ispair cv0)
           (cv_if (cv_ispair (cv_snd cv0))
              (let
                 cv1 = cv_bvl_to_bvi_compile_exps_list (cv_snd (cv_snd cv0)) (cv_snd cv_v)
               in
                 cv_if (cv_ispair cv1)
                   (cv_if (cv_ispair (cv_snd cv1))
                      (cv$Pair (cv$Pair (cv_fst cv0) (cv_fst cv1))
                         (cv$Pair (cv_misc_SmartAppend (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1)))
                            (cv_snd (cv_snd cv1)))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
      (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) cv_n)) -/
mutual
def cv_bvl_to_bvi_compile_exps_sing : cv → cv → cv
  | cv_n, cv_v =>
    if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
            let cv0 := cv_bvl_to_bvi_compile_exps_list cv_n (cv_snd (cv_snd cv_v));
            cv_if (cv_ispair cv0)
              (cv_if (cv_ispair (cv_snd cv0))
                (cv.Pair (cv_bvl_to_bvi_compile_op (cv_fst (cv_snd cv_v)) (cv_fst cv0))
                  (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
                (cv.Num 0))
              (cv.Num 0)
          else
            cv.Pair
              (cv.Pair (cv.Num 6)
                (cv.Pair (cv_add (cv.Num 80) (cv_mul (cv.Num 4) (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v))))
              (cv.Pair (cv.Num 2) cv_n)
        else
          let cv0 := cv_bvl_to_bvi_compile_exps_list cv_n (cv_snd (cv_snd (cv_snd cv_v)));
          cv_if (cv_ispair cv0)
            (cv_if (cv_ispair (cv_snd cv0))
              (cv.Pair
                (cv.Pair (cv.Num 5)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair
                      (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv.Num 1)
                          (cv_add (cv.Num 80) (cv_mul (cv.Num 4) (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))))
                        (cv.Num 0))
                      (cv.Pair (cv_fst cv0) (cv.Num 0)))))
                (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
              (cv.Num 0))
            (cv.Num 0)
      else
        if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
          let cv0 := cv_bvl_to_bvi_compile_exps_sing cv_n (cv_snd cv_v);
          cv_if (cv_ispair cv0)
            (cv_if (cv_ispair (cv_snd cv0))
              (cv.Pair (cv.Pair (cv.Num 4) (cv_fst cv0)) (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
              (cv.Num 0))
            (cv.Num 0)
        else
          let cv0 := cv_bvl_to_bvi_destLet (cv_fst (cv_snd cv_v));
          if h : c2b (cv_ispair cv0) then
            let cv1 := cv_bvl_to_bvi_compile_exps_list cv_n (cv_fst cv0);
            if h : c2b (cv_ispair cv1) then
              if h : c2b (cv_ispair (cv_snd cv1)) then
                let cv2 := cv_bvl_to_bvi_compile_exps_sing (cv_snd (cv_snd cv1)) (cv_snd cv0);
                if h : c2b (cv_ispair cv2) then
                  if h : c2b (cv_ispair (cv_snd cv2)) then
                    let cv3 := cv_bvl_to_bvi_compile_exps_sing (cv_snd (cv_snd cv2)) (cv_snd (cv_snd cv_v));
                    cv_if (cv_ispair cv3)
                      (cv_if (cv_ispair (cv_snd cv3))
                        (let cv4 :=
                          cv_bvl_to_bvi_compile_aux
                            (cv.Pair (cv_snd (cv_snd cv3)) (cv.Pair (cv_LENGTH (cv_fst cv0)) (cv_fst cv2)));
                        let cv5 := cv_add (cv_snd (cv_snd cv3)) (cv.Num 1);
                        cv.Pair
                          (cv.Pair (cv.Num 5)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair
                                (cv.Pair (cv.Num 1)
                                  (cv_add (cv_add (cv.Num 80) (cv_mul (cv.Num 4) (cv_snd (cv_snd cv3)))) (cv.Num 1)))
                                (cv.Pair (cv_fst cv1) (cv.Pair (cv.Num 1) (cv_fst cv3))))))
                          (cv.Pair
                            (cv_misc_SmartAppend
                              (cv_misc_SmartAppend (cv_misc_SmartAppend (cv_fst (cv_snd cv1)) (cv_fst (cv_snd cv2)))
                                (cv_fst (cv_snd cv3)))
                              cv4)
                            cv5))
                        (cv.Num 0))
                      (cv.Num 0)
                  else cv.Num 0
                else cv.Num 0
              else cv.Num 0
            else cv.Num 0
          else cv.Num 0
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          let cv0 := cv_bvl_to_bvi_compile_exps_sing cv_n (cv_snd cv_v);
          cv_if (cv_ispair cv0)
            (cv_if (cv_ispair (cv_snd cv0))
              (cv.Pair (cv.Pair (cv.Num 3) (cv_fst cv0)) (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
              (cv.Num 0))
            (cv.Num 0)
        else
          if h : c2b (cv_NULL (cv_fst (cv_snd cv_v))) then
            let cv0 := cv_bvl_to_bvi_destLet (cv_snd (cv_snd cv_v));
            if h : c2b (cv_ispair cv0) then
              let cv1 := cv_bvl_to_bvi_compile_exps_list cv_n (cv_fst cv0);
              if h : c2b (cv_ispair cv1) then
                if h : c2b (cv_ispair (cv_snd cv1)) then
                  let cv2 := cv_bvl_to_bvi_compile_exps_sing (cv_snd (cv_snd cv1)) (cv_snd cv0);
                  cv_if (cv_ispair cv2)
                    (cv_if (cv_ispair (cv_snd cv2))
                      (let cv3 := cv_add (cv_snd (cv_snd cv2)) (cv.Num 1);
                      cv.Pair
                        (cv.Pair (cv.Num 5)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair
                              (cv.Pair (cv.Num 1)
                                (cv_add (cv_add (cv.Num 80) (cv_mul (cv.Num 4) (cv_snd (cv_snd cv2)))) (cv.Num 1)))
                              (cv.Pair (cv_fst cv1) (cv.Num 0)))))
                        (cv.Pair
                          (cv_misc_SmartAppend (cv_misc_SmartAppend (cv_fst (cv_snd cv1)) (cv_fst (cv_snd cv2)))
                            (cv_bvl_to_bvi_compile_aux
                              (cv.Pair (cv_snd (cv_snd cv2)) (cv.Pair (cv_LENGTH (cv_fst cv0)) (cv_fst cv2)))))
                          cv3))
                      (cv.Num 0))
                    (cv.Num 0)
                else cv.Num 0
              else cv.Num 0
            else cv.Num 0
          else
            let cv0 := cv_bvl_to_bvi_compile_exps_list cv_n (cv_fst (cv_snd cv_v));
            if h : c2b (cv_ispair cv0) then
              if h : c2b (cv_ispair (cv_snd cv0)) then
                let cv1 := cv_bvl_to_bvi_compile_exps_sing (cv_snd (cv_snd cv0)) (cv_snd (cv_snd cv_v));
                cv_if (cv_ispair cv1)
                  (cv_if (cv_ispair (cv_snd cv1))
                    (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv_fst cv0) (cv_fst cv1)))
                      (cv.Pair (cv_misc_SmartAppend (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1))) (cv_snd (cv_snd cv1))))
                    (cv.Num 0))
                  (cv.Num 0)
              else cv.Num 0
            else cv.Num 0
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          let cv0 := cv_bvl_to_bvi_compile_exps_sing cv_n (cv_fst (cv_snd cv_v));
          if h : c2b (cv_ispair cv0) then
            if h : c2b (cv_ispair (cv_snd cv0)) then
              let cv1 := cv_bvl_to_bvi_compile_exps_sing (cv_snd (cv_snd cv0)) (cv_fst (cv_snd (cv_snd cv_v)));
              if h : c2b (cv_ispair cv1) then
                if h : c2b (cv_ispair (cv_snd cv1)) then
                  let cv2 := cv_bvl_to_bvi_compile_exps_sing (cv_snd (cv_snd cv1)) (cv_snd (cv_snd (cv_snd cv_v)));
                  cv_if (cv_ispair cv2)
                    (cv_if (cv_ispair (cv_snd cv2))
                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv_fst cv0) (cv.Pair (cv_fst cv1) (cv_fst cv2))))
                        (cv.Pair
                          (cv_misc_SmartAppend (cv_misc_SmartAppend (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1)))
                            (cv_fst (cv_snd cv2)))
                          (cv_snd (cv_snd cv2))))
                      (cv.Num 0))
                    (cv.Num 0)
                else cv.Num 0
              else cv.Num 0
            else cv.Num 0
          else cv.Num 0
        else cv_if (cv_ispair cv_v) (cv.Pair (cv.Pair (cv.Num 0) (cv_snd cv_v)) (cv.Pair (cv.Num 2) cv_n)) (cv.Num 0)
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_bvl_to_bvi_compile_exps_list : cv → cv → cv
  | cv_n, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      let cv0 := cv_bvl_to_bvi_compile_exps_sing cv_n (cv_fst cv_v);
      if h : c2b (cv_ispair cv0) then
        if h : c2b (cv_ispair (cv_snd cv0)) then
          let cv1 := cv_bvl_to_bvi_compile_exps_list (cv_snd (cv_snd cv0)) (cv_snd cv_v);
          cv_if (cv_ispair cv1)
            (cv_if (cv_ispair (cv_snd cv1))
              (cv.Pair (cv.Pair (cv_fst cv0) (cv_fst cv1))
                (cv.Pair (cv_misc_SmartAppend (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1))) (cv_snd (cv_snd cv1))))
              (cv.Num 0))
            (cv.Num 0)
        else cv.Num 0
      else cv.Num 0
    else cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) cv_n)
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_n cv_v.
    cv_bvl_to_bvi_compile_single cv_n cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
            (let
               cv0 = cv_bvl_to_bvi_compile_exps_sing cv_n (cv_fst (cv_snd (cv_snd cv_v)))
             in
               cv_if (cv_ispair cv0)
                 (cv_if (cv_ispair (cv_snd cv0))
                    (cv$Pair
                       (cv_misc_SmartAppend
                          (cv$Pair (cv$Num 0)
                             (cv$Pair
                                (cv$Pair (cv_add (cv$Num 80) (cv_mul (cv$Num 4) (cv_fst cv_v)))
                                   (cv$Pair (cv_fst (cv_snd cv_v))
                                      (cv$Pair (cv_bvi_let_compile_exp (cv_fst cv0)) (cv_snd (cv_snd (cv_snd cv_v))))))
                                (cv$Num 0)))
                          (cv$Pair (cv$Num 0)
                             (cv_backend_common_add_metadata (cv_snd (cv_snd (cv_snd cv_v)))
                                (cv_misc_append (cv_fst (cv_snd cv0)))))) (cv_snd (cv_snd cv0))) (cv$Num 0)) (cv$Num 0))
            (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_bvl_to_bvi_compile_single (cv_n : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
        (let cv0 := cv_bvl_to_bvi_compile_exps_sing cv_n (cv_fst (cv_snd (cv_snd cv_v)));
        cv_if (cv_ispair cv0)
          (cv_if (cv_ispair (cv_snd cv0))
            (cv.Pair
              (cv_misc_SmartAppend
                (cv.Pair (cv.Num 0)
                  (cv.Pair
                    (cv.Pair (cv_add (cv.Num 80) (cv_mul (cv.Num 4) (cv_fst cv_v)))
                      (cv.Pair (cv_fst (cv_snd cv_v))
                        (cv.Pair (cv_bvi_let_compile_exp (cv_fst cv0)) (cv_snd (cv_snd (cv_snd cv_v))))))
                    (cv.Num 0)))
                (cv.Pair (cv.Num 0)
                  (cv_backend_common_add_metadata (cv_snd (cv_snd (cv_snd cv_v)))
                    (cv_misc_append (cv_fst (cv_snd cv0))))))
              (cv_snd (cv_snd cv0)))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_n.
    cv_bvl_to_bvi_compile_list cv_n cv_v =
    cv_if (cv_ispair cv_v)
      (let
         cv0 = cv_bvl_to_bvi_compile_single cv_n (cv_fst cv_v)
       in
         cv_if (cv_ispair cv0)
           (let
              cv1 = cv_bvl_to_bvi_compile_list (cv_snd cv0) (cv_snd cv_v)
            in
              cv_if (cv_ispair cv1) (cv$Pair (cv_misc_SmartAppend (cv_fst cv0) (cv_fst cv1)) (cv_snd cv1)) (cv$Num 0))
           (cv$Num 0)) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) cv_n) -/
def cv_bvl_to_bvi_compile_list (cv_n : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (let cv0 := cv_bvl_to_bvi_compile_single cv_n (cv_fst cv_v);
    cv_if (cv_ispair cv0)
      (let cv1 := cv_bvl_to_bvi_compile_list (cv_snd cv0) (cv_snd cv_v);
      cv_if (cv_ispair cv1) (cv.Pair (cv_misc_SmartAppend (cv_fst cv0) (cv_fst cv1)) (cv_snd cv1)) (cv.Num 0))
      (cv.Num 0))
    (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) cv_n)

/- HOL4: ∀cv_start cv_n cv_prog.
    cv_bvl_to_bvi_compile_prog cv_start cv_n cv_prog =
    (let
       cv0 = cv_bvl_to_bvi_global_count_list (cv_MAP_lam_pair_CASE_lam_lam_pair_6 cv_prog);
       cv1 = cv_bvl_to_bvi_compile_list cv_n cv_prog
     in
       cv_if (cv_ispair cv1)
         (cv$Pair (cv$Num 69)
            (cv$Pair
               (cv_APPEND (cv_bvl_to_bvi_stubs (cv_add (cv$Num 80) (cv_mul (cv$Num 4) cv_start)) cv0)
                  (cv_misc_append (cv_fst cv1))) (cv_snd cv1))) (cv$Num 0)) -/
def cv_bvl_to_bvi_compile_prog (cv_start : cv) (cv_n : cv) (cv_prog : cv) : cv :=
  let cv0 := cv_bvl_to_bvi_global_count_list (cv_MAP_lam_pair_CASE_lam_lam_pair_6 cv_prog);
  let cv1 := cv_bvl_to_bvi_compile_list cv_n cv_prog;
  cv_if (cv_ispair cv1)
    (cv.Pair (cv.Num 69)
      (cv.Pair
        (cv_APPEND (cv_bvl_to_bvi_stubs (cv_add (cv.Num 80) (cv_mul (cv.Num 4) cv_start)) cv0)
          (cv_misc_append (cv_fst cv1)))
        (cv_snd cv1)))
    (cv.Num 0)

/- HOL4: ∀cv_start cv_c cv_prog.
    cv_bvl_to_bvi_compile cv_start cv_c cv_prog =
    (let
       cv0 =
         cv_bvl_inline_compile_prog (cv_bvl_to_bvi_recordtype.config.seldef.inline_size_limit cv_c)
           (cv_bvl_to_bvi_recordtype.config.seldef.split_main_at_seq cv_c)
           (cv_bvl_to_bvi_recordtype.config.seldef.exp_cut cv_c) cv_prog
     in
       cv_if (cv_ispair cv0)
         (let
            cv1 = cv_bvl_to_bvi_compile_prog cv_start (cv$Num 0) (cv_snd cv0)
          in
            cv_if (cv_ispair cv1)
              (cv_if (cv_ispair (cv_snd cv1))
                 (let
                    cv2 =
                      cv_bvi_tailrec_compile_prog (cv_bvl_to_bvi_recordtype.config.seldef.do_tailrec cv_c) (cv$Num 82)
                        (cv_fst (cv_snd cv1))
                  in
                    cv_if (cv_ispair cv2)
                      (let
                         cv3 =
                           cv_bvi_tmc_compile_prog (cv_bvl_to_bvi_recordtype.config.seldef.do_tmc cv_c) (cv$Num 83)
                             (cv_snd cv2)
                       in
                         cv_if (cv_ispair cv3)
                           (let
                              cv4 = cv_bvi_inline_compile_prog (cv_snd cv3)
                            in
                              cv_if (cv_ispair cv4)
                                (cv$Pair (cv_fst cv1)
                                   (cv$Pair (cv_snd cv4)
                                      (cv$Pair (cv_fst cv0)
                                         (cv$Pair (cv_fst cv4)
                                            (cv$Pair (cv_snd (cv_snd cv1)) (cv$Pair (cv_fst cv2) (cv_fst cv3)))))))
                                (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) -/
def cv_bvl_to_bvi_compile (cv_start : cv) (cv_c : cv) (cv_prog : cv) : cv :=
  let cv0 :=
    cv_bvl_inline_compile_prog (cv_bvl_to_bvi_recordtype.config.seldef.inline_size_limit cv_c)
      (cv_bvl_to_bvi_recordtype.config.seldef.split_main_at_seq cv_c)
      (cv_bvl_to_bvi_recordtype.config.seldef.exp_cut cv_c) cv_prog;
  cv_if (cv_ispair cv0)
    (let cv1 := cv_bvl_to_bvi_compile_prog cv_start (cv.Num 0) (cv_snd cv0);
    cv_if (cv_ispair cv1)
      (cv_if (cv_ispair (cv_snd cv1))
        (let cv2 :=
          cv_bvi_tailrec_compile_prog (cv_bvl_to_bvi_recordtype.config.seldef.do_tailrec cv_c) (cv.Num 82)
            (cv_fst (cv_snd cv1));
        cv_if (cv_ispair cv2)
          (let cv3 :=
            cv_bvi_tmc_compile_prog (cv_bvl_to_bvi_recordtype.config.seldef.do_tmc cv_c) (cv.Num 83) (cv_snd cv2);
          cv_if (cv_ispair cv3)
            (let cv4 := cv_bvi_inline_compile_prog (cv_snd cv3);
            cv_if (cv_ispair cv4)
              (cv.Pair (cv_fst cv1)
                (cv.Pair (cv_snd cv4)
                  (cv.Pair (cv_fst cv0)
                    (cv.Pair (cv_fst cv4) (cv.Pair (cv_snd (cv_snd cv1)) (cv.Pair (cv_fst cv2) (cv_fst cv3)))))))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_prog. cv_bvi_to_data_compile_prog cv_prog = cv_MAP_compile_part cv_prog -/
def cv_bvi_to_data_compile_prog (cv_prog : cv) : cv := cv_MAP_compile_part cv_prog

/- HOL4: (∀v0 v1 v2 v3.
     from_bvi_tmc_bvi_tmc_call_block (CallBlock v0 v1 v2 v3) =
     cv$Pair (cv$Num 0)
       (cv$Pair (cv$Num v0)
          (cv$Pair (from_list cv$Num v1) (cv$Pair (from_bvi_tmc_bvi_tmc_call_block v2) (from_list cv$Num v3))))) ∧
  ∀v0 v1. from_bvi_tmc_bvi_tmc_call_block (RCall v0 v1) = cv$Pair (cv$Num 1) (cv$Pair (cv$Num v0) (from_list cv$Num v1)) -/
def from_bvi_tmc_bvi_tmc_call_block : call_block → cv
  | CallBlock v0 v1 v2 v3 =>
    cv.Pair (cv.Num 0)
      (cv.Pair (cv.Num v0)
        (cv.Pair (from_list cv.Num v1) (cv.Pair (from_bvi_tmc_bvi_tmc_call_block v2) (from_list cv.Num v3))))
  | RCall v0 v1 => cv.Pair (cv.Num 1) (cv.Pair (cv.Num v0) (from_list cv.Num v1))

/- HOL4: ∀cv_v. cv_backend_recordtype.config.seldef.source_conf cv_v = cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv$Num 0) -/
def cv_backend_recordtype.config.seldef.source_conf (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv.Num 0)

/- HOL4: ∀cv_c cv_p.
    cv_backend_to_flat cv_c cv_p =
    (let
       cv0 = cv_source_eval_init_compile_decs cv_p;
       cv1 = cv_source_to_source_compile cv0;
       cv2 = cv_source_to_flat_compile (cv_backend_recordtype.config.seldef.source_conf cv_c) cv1
     in
       cv_if (cv_ispair cv2)
         (let
            cv3 =
              cv_if (cv_ispair cv_c)
                (cv$Pair (cv_fst cv2)
                   (cv$Pair (cv_fst (cv_snd cv_c))
                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_c)))
                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_c))))
                            (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))
                               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))
                                  (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))))
                                     (cv$Pair
                                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))
                                        (cv$Pair
                                           (cv_fst
                                              (cv_snd
                                                 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))))))
                                           (cv$Pair
                                              (cv_fst
                                                 (cv_snd
                                                    (cv_snd
                                                       (cv_snd
                                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))))
                                              (cv_snd
                                                 (cv_snd
                                                    (cv_snd
                                                       (cv_snd
                                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))))))))))))))
                (cv$Num 0)
          in
            cv$Pair cv3 (cv_snd cv2)) (cv$Num 0)) -/
def cv_backend_to_flat (cv_c : cv) (cv_p : cv) : cv :=
  let cv0 := cv_source_eval_init_compile_decs cv_p;
  let cv1 := cv_source_to_source_compile cv0;
  let cv2 := cv_source_to_flat_compile (cv_backend_recordtype.config.seldef.source_conf cv_c) cv1;
  cv_if (cv_ispair cv2)
    (let cv3 :=
      cv_if (cv_ispair cv_c)
        (cv.Pair (cv_fst cv2)
          (cv.Pair (cv_fst (cv_snd cv_c))
            (cv.Pair (cv_fst (cv_snd (cv_snd cv_c)))
              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_c))))
                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))))))
                          (cv.Pair
                            (cv_fst
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))))
                            (cv_snd
                              (cv_snd
                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))))))))))))))
        (cv.Num 0);
    cv.Pair cv3 (cv_snd cv2))
    (cv.Num 0)

/- HOL4: from_asm_asm_arch_width Arch32 = cv$Num 0 ∧ from_asm_asm_arch_width Arch64 = cv$Num 1 -/
def from_asm_asm_arch_width : arch_width → cv
  | Arch32 => cv.Num 0
  | Arch64 => cv.Num 1

/- HOL4: from_data_to_word_data_to_word_gc_kind None = cv$Num 0 ∧ from_data_to_word_data_to_word_gc_kind Simple = cv$Num 1 ∧
  ∀v0. from_data_to_word_data_to_word_gc_kind (Generational v0) = cv$Pair (cv$Num 2) (from_list cv$Num v0) -/
def from_data_to_word_data_to_word_gc_kind : gc_kind → cv
  | data_to_word.None => cv.Num 0
  | Simple => cv.Num 1
  | Generational v0 => cv.Pair (cv.Num 2) (from_list cv.Num v0)

/- HOL4: ∀v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13.
    from_data_to_word_data_to_word_config (config v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13) =
    cv$Pair (cv$Num v0)
      (cv$Pair (cv$Num v1)
         (cv$Pair (cv$Num v2)
            (cv$Pair (cv$Num v3)
               (cv$Pair (from_asm_asm_arch_width v4)
                  (cv$Pair (b2c v5)
                     (cv$Pair (b2c v6)
                        (cv$Pair (b2c v7)
                           (cv$Pair (b2c v8)
                              (cv$Pair (b2c v9)
                                 (cv$Pair (b2c v10)
                                    (cv$Pair (b2c v11) (cv$Pair (b2c v12) (from_data_to_word_data_to_word_gc_kind v13))))))))))))) -/
def from_data_to_word_data_to_word_config : data_to_word.config → cv
  | {
  tag_bits := v0, len_bits := v1, pad_bits := v2, len_size := v3, arch_width := v4, has_div := v5, has_longdiv := v6,
  has_imul := v7, has_idiv := v8, has_fp_ops := v9, has_fp_tern := v10, be := v11, call_empty_ffi := v12,
  gc_kind := v13 } =>
    cv.Pair (cv.Num v0)
      (cv.Pair (cv.Num v1)
        (cv.Pair (cv.Num v2)
          (cv.Pair (cv.Num v3)
            (cv.Pair (from_asm_asm_arch_width v4)
              (cv.Pair (b2c v5)
                (cv.Pair (b2c v6)
                  (cv.Pair (b2c v7)
                    (cv.Pair (b2c v8)
                      (cv.Pair (b2c v9)
                        (cv.Pair (b2c v10)
                          (cv.Pair (b2c v11) (cv.Pair (b2c v12) (from_data_to_word_data_to_word_gc_kind v13)))))))))))))

/- HOL4: from_ffi_ffi_shmem_op MappedRead = cv$Num 0 ∧ from_ffi_ffi_shmem_op MappedWrite = cv$Num 1 -/
def from_ffi_ffi_shmem_op : shmem_op → cv
  | MappedRead => cv.Num 0
  | MappedWrite => cv.Num 1

/- HOL4: (∀v0. from_ffi_ffi_ffiname (ExtCall v0) = cv$Pair (cv$Num 0) (from_mlstring_mlstring_mlstring v0)) ∧
  ∀v0. from_ffi_ffi_ffiname (SharedMem v0) = cv$Pair (cv$Num 1) (from_ffi_ffi_shmem_op v0) -/
def from_ffi_ffi_ffiname : ffiname → cv
  | ExtCall v0 => cv.Pair (cv.Num 0) (from_mlstring_mlstring_mlstring v0)
  | SharedMem v0 => cv.Pair (cv.Num 1) (from_ffi_ffi_shmem_op v0)

/- HOL4: ∀v0 v1 v2 v3 v4 v5.
    from_lab_to_target_lab_to_target_shmem_info_num (shmem_info_num v0 v1 v2 v3 v4 v5) =
    cv$Pair (cv$Num v0)
      (cv$Pair (from_word v1) (cv$Pair (cv$Num v2) (cv$Pair (from_int v3) (cv$Pair (cv$Num v4) (cv$Num v5))))) -/
def from_lab_to_target_lab_to_target_shmem_info_num : shmem_info_num → cv
  | { entry_pc := v0, nbytes := v1, addr_reg := v2, addr_off := v3, reg := v4, exit_pc := v5 } =>
    cv.Pair (cv.Num v0)
      (cv.Pair (from_word v1) (cv.Pair (cv.Num v2) (cv.Pair (from_int v3) (cv.Pair (cv.Num v4) (cv.Num v5)))))

/- HOL4: ∀v0 v1 v2 v3 v4 v5 v6.
    from_lab_to_target_lab_to_target_config (config v0 v1 v2 v3 v4 v5 v6) =
    cv$Pair (from_sptree_sptree_spt (from_sptree_sptree_spt cv$Num) v0)
      (cv$Pair (from_list (from_pair from_mlstring_mlstring_mlstring (from_pair cv$Num cv$Num)) v1)
         (cv$Pair (cv$Num v2)
            (cv$Pair (cv$Num v3)
               (cv$Pair (from_option (from_list from_ffi_ffi_ffiname) v4)
                  (cv$Pair (from_list from_lab_to_target_lab_to_target_shmem_info_num v5) (cv$Num v6)))))) -/
def from_lab_to_target_lab_to_target_config : lab_to_target.config → cv
  | { labels := v0, sec_pos_len := v1, pos := v2, init_clock := v3, ffi_names := v4, shmem_extra := v5, hash_size := v6 } =>
    cv.Pair (from_sptree_sptree_spt (from_sptree_sptree_spt cv.Num) v0)
      (cv.Pair (from_list (from_pair from_mlstring_mlstring_mlstring (from_pair cv.Num cv.Num)) v1)
        (cv.Pair (cv.Num v2)
          (cv.Pair (cv.Num v3)
            (cv.Pair (from_option (from_list from_ffi_ffi_ffiname) v4)
              (cv.Pair (from_list from_lab_to_target_lab_to_target_shmem_info_num v5) (cv.Num v6))))))

/- HOL4: ∀v0. from_presLang_presLang_tap_config (tap_config v0) = cv$Pair (cv$Num 0) (b2c v0) -/
def from_presLang_presLang_tap_config : tap_config → cv
  | { explore_flag := v0 } => cv.Pair (cv.Num 0) (b2c v0)

/- HOL4: ∀v0 v1 v2.
    from_stack_to_lab_stack_to_lab_config (config v0 v1 v2) =
    cv$Pair (from_sptree_sptree_spt cv$Num v0) (cv$Pair (b2c v1) (b2c v2)) -/
def from_stack_to_lab_stack_to_lab_config : stack_to_lab.config → cv
  | { reg_names := v0, jump := v1, perf_calls := v2 } =>
    cv.Pair (from_sptree_sptree_spt cv.Num v0) (cv.Pair (b2c v1) (b2c v2))

/- HOL4: ∀v0 v1.
    from_word_to_stack_word_to_stack_config (config v0 v1) = cv$Pair (cv$Num v0) (from_sptree_sptree_spt cv$Num v1) -/
def from_word_to_stack_word_to_stack_config : word_to_stack.config → cv
  | { bitmaps_length := v0, stack_frame_size := v1 } =>
    cv.Pair (cv.Num v0) (from_sptree_sptree_spt cv.Num v1)

/- HOL4: ∀v0 v1.
    from_word_to_word_word_to_word_config (config v0 v1) =
    cv$Pair (cv$Num v0) (from_list (from_option (from_sptree_sptree_spt cv$Num)) v1) -/
def from_word_to_word_word_to_word_config : word_to_word.config → cv
  | { reg_alg := v0, col_oracle := v1 } =>
    cv.Pair (cv.Num v0) (from_list (from_option (from_sptree_sptree_spt cv.Num)) v1)

/- HOL4: ∀v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10.
    from_backend_backend_config (config v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10) =
    cv$Pair (from_source_to_flat_source_to_flat_config v0)
      (cv$Pair (from_clos_to_bvl_clos_to_bvl_config v1)
         (cv$Pair (from_bvl_to_bvi_bvl_to_bvi_config v2)
            (cv$Pair (from_data_to_word_data_to_word_config v3)
               (cv$Pair (from_word_to_word_word_to_word_config v4)
                  (cv$Pair (from_word_to_stack_word_to_stack_config v5)
                     (cv$Pair (from_stack_to_lab_stack_to_lab_config v6)
                        (cv$Pair (from_lab_to_target_lab_to_target_config v7)
                           (cv$Pair (from_list (from_pair from_mlstring_mlstring_mlstring (from_pair cv$Num cv$Num)) v8)
                              (cv$Pair (from_presLang_presLang_tap_config v9)
                                 (from_list from_mlstring_mlstring_mlstring v10)))))))))) -/
def from_backend_backend_config : backend.config → cv
  | {
  source_conf := v0, clos_conf := v1, bvl_conf := v2, data_conf := v3, word_to_word_conf := v4, word_conf := v5,
  stack_conf := v6, lab_conf := v7, symbols := v8, tap_conf := v9, exported := v10 } =>
    cv.Pair (from_source_to_flat_source_to_flat_config v0)
      (cv.Pair (from_clos_to_bvl_clos_to_bvl_config v1)
        (cv.Pair (from_bvl_to_bvi_bvl_to_bvi_config v2)
          (cv.Pair (from_data_to_word_data_to_word_config v3)
            (cv.Pair (from_word_to_word_word_to_word_config v4)
              (cv.Pair (from_word_to_stack_word_to_stack_config v5)
                (cv.Pair (from_stack_to_lab_stack_to_lab_config v6)
                  (cv.Pair (from_lab_to_target_lab_to_target_config v7)
                    (cv.Pair (from_list (from_pair from_mlstring_mlstring_mlstring (from_pair cv.Num cv.Num)) v8)
                      (cv.Pair (from_presLang_presLang_tap_config v9)
                        (from_list from_mlstring_mlstring_mlstring v10))))))))))

/- HOL4: ∀cv_v.
    cv_backend_recordtype.config.seldef.bvl_conf cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0) -/
def cv_backend_recordtype.config.seldef.bvl_conf (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0)

/- HOL4: ∀cv_v. cv_backend_recordtype.config.seldef.clos_conf cv_v = cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (cv$Num 0) -/
def cv_backend_recordtype.config.seldef.clos_conf (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (cv.Num 0)

/- HOL4: ∀cv_c cv_p.
    cv_backend_to_clos cv_c cv_p =
    (let
       cv0 = cv_backend_to_flat cv_c cv_p
     in
       cv_if (cv_ispair cv0) (let cv1 = cv_flat_to_clos_compile_prog (cv_snd cv0) in cv$Pair (cv_fst cv0) cv1)
         (cv$Num 0)) -/
def cv_backend_to_clos (cv_c : cv) (cv_p : cv) : cv :=
  let cv0 := cv_backend_to_flat cv_c cv_p;
  cv_if (cv_ispair cv0)
    (let cv1 := cv_flat_to_clos_compile_prog (cv_snd cv0);
    cv.Pair (cv_fst cv0) cv1)
    (cv.Num 0)

/- HOL4: ∀cv_c cv_p.
    cv_backend_to_bvl cv_c cv_p =
    (let
       cv0 = cv_backend_to_clos cv_c cv_p
     in
       cv_if (cv_ispair cv0)
         (let
            cv1 = cv_clos_to_bvl_compile (cv_backend_recordtype.config.seldef.clos_conf (cv_fst cv0)) (cv_snd cv0)
          in
            cv_if (cv_ispair cv1)
              (let
                 cv2 =
                   cv_if (cv_ispair (cv_fst cv0))
                     (cv$Pair (cv_fst (cv_fst cv0))
                        (cv$Pair (cv_fst cv1)
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                       (cv$Pair
                                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                          (cv$Pair
                                             (cv_fst
                                                (cv_snd
                                                   (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                             (cv$Pair
                                                (cv_fst
                                                   (cv_snd
                                                      (cv_snd
                                                         (cv_snd
                                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))))
                                                (cv$Pair
                                                   (cv_fst
                                                      (cv_snd
                                                         (cv_snd
                                                            (cv_snd
                                                               (cv_snd
                                                                  (cv_snd
                                                                     (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))
                                                   (cv_snd
                                                      (cv_snd
                                                         (cv_snd
                                                            (cv_snd
                                                               (cv_snd
                                                                  (cv_snd
                                                                     (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))))))))))
                     (cv$Num 0)
               in
                 cv$Pair cv2 (cv_snd cv1)) (cv$Num 0)) (cv$Num 0)) -/
def cv_backend_to_bvl (cv_c : cv) (cv_p : cv) : cv :=
  let cv0 := cv_backend_to_clos cv_c cv_p;
  cv_if (cv_ispair cv0)
    (let cv1 := cv_clos_to_bvl_compile (cv_backend_recordtype.config.seldef.clos_conf (cv_fst cv0)) (cv_snd cv0);
    cv_if (cv_ispair cv1)
      (let cv2 :=
        cv_if (cv_ispair (cv_fst cv0))
          (cv.Pair (cv_fst (cv_fst cv0))
            (cv.Pair (cv_fst cv1)
              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                          (cv.Pair
                            (cv_fst
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))))
                            (cv.Pair
                              (cv_fst
                                (cv_snd
                                  (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))
                              (cv_snd
                                (cv_snd
                                  (cv_snd
                                    (cv_snd
                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))))))))))
          (cv.Num 0);
      cv.Pair cv2 (cv_snd cv1))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_c cv_p.
    cv_backend_to_bvi cv_c cv_p =
    (let
       cv0 = cv_backend_to_bvl cv_c cv_p
     in
       cv_if (cv_ispair cv0)
         (let
            cv1 =
              cv_bvl_to_bvi_compile
                (cv_clos_to_bvl_recordtype.config.seldef.start
                   (cv_backend_recordtype.config.seldef.clos_conf (cv_fst cv0)))
                (cv_backend_recordtype.config.seldef.bvl_conf (cv_fst cv0)) (cv_snd cv0)
          in
            cv_if (cv_ispair cv1)
              (cv_if (cv_ispair (cv_snd cv1))
                 (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv1))))
                       (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))
                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1))))))
                             (let
                                cv2 =
                                  cv_if (cv_ispair (cv_fst cv0))
                                    (cv$Pair (cv_fst (cv_fst cv0))
                                       (cv$Pair
                                          (cv_if (cv_ispair (cv_fst (cv_snd (cv_fst cv0))))
                                             (cv$Pair (cv_fst (cv_fst (cv_snd (cv_fst cv0))))
                                                (cv$Pair (cv_fst cv1)
                                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_fst cv0))))))
                                                      (cv$Pair
                                                         (cv_fst
                                                            (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_fst cv0)))))))
                                                         (cv$Pair
                                                            (cv_fst
                                                               (cv_snd
                                                                  (cv_snd
                                                                     (cv_snd (cv_snd (cv_fst (cv_snd (cv_fst cv0))))))))
                                                            (cv$Pair
                                                               (cv_fst
                                                                  (cv_snd
                                                                     (cv_snd
                                                                        (cv_snd
                                                                           (cv_snd
                                                                              (cv_snd (cv_fst (cv_snd (cv_fst cv0)))))))))
                                                               (cv_snd
                                                                  (cv_snd
                                                                     (cv_snd
                                                                        (cv_snd
                                                                           (cv_snd
                                                                              (cv_snd (cv_fst (cv_snd (cv_fst cv0)))))))))))))))
                                             (cv$Num 0))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))
                                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                                   (cv$Pair
                                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                                      (cv$Pair
                                                         (cv_fst
                                                            (cv_snd
                                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                                         (cv$Pair
                                                            (cv_fst
                                                               (cv_snd
                                                                  (cv_snd
                                                                     (cv_snd
                                                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                                            (cv$Pair
                                                               (cv_fst
                                                                  (cv_snd
                                                                     (cv_snd
                                                                        (cv_snd
                                                                           (cv_snd
                                                                              (cv_snd
                                                                                 (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))))
                                                               (cv$Pair
                                                                  (cv_fst
                                                                     (cv_snd
                                                                        (cv_snd
                                                                           (cv_snd
                                                                              (cv_snd
                                                                                 (cv_snd
                                                                                    (cv_snd
                                                                                       (cv_snd
                                                                                          (cv_snd (cv_snd (cv_fst cv0)))))))))))
                                                                  (cv_snd
                                                                     (cv_snd
                                                                        (cv_snd
                                                                           (cv_snd
                                                                              (cv_snd
                                                                                 (cv_snd
                                                                                    (cv_snd
                                                                                       (cv_snd
                                                                                          (cv_snd (cv_snd (cv_fst cv0)))))))))))))))))))))
                                    (cv$Num 0);
                                cv3 =
                                  cv_if (cv_ispair cv2)
                                    (cv$Pair (cv_fst cv2)
                                       (cv$Pair (cv_fst (cv_snd cv2))
                                          (cv$Pair
                                             (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv2))))
                                                (cv$Pair (cv_fst (cv_fst (cv_snd (cv_snd cv2))))
                                                   (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv2)))))
                                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv2))))))
                                                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))
                                                            (cv$Pair
                                                               (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1))))))
                                                               (cv$Pair
                                                                  (cv_snd
                                                                     (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1))))))
                                                                  (cv$Pair
                                                                     (cv_fst
                                                                        (cv_snd
                                                                           (cv_snd
                                                                              (cv_snd
                                                                                 (cv_snd
                                                                                    (cv_snd
                                                                                       (cv_snd
                                                                                          (cv_fst (cv_snd (cv_snd cv2))))))))))
                                                                     (cv$Pair
                                                                        (cv_fst
                                                                           (cv_snd
                                                                              (cv_snd
                                                                                 (cv_snd
                                                                                    (cv_snd
                                                                                       (cv_snd
                                                                                          (cv_snd
                                                                                             (cv_snd
                                                                                                (cv_fst
                                                                                                   (cv_snd (cv_snd cv2)))))))))))
                                                                        (cv$Pair (cv_fst (cv_snd (cv_snd cv1)))
                                                                           (cv_fst (cv_snd (cv_snd (cv_snd cv1)))))))))))))
                                                (cv$Num 0))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv2))))
                                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv2)))))
                                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv2))))))
                                                      (cv$Pair
                                                         (cv_fst
                                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv2)))))))
                                                         (cv$Pair
                                                            (cv_fst
                                                               (cv_snd
                                                                  (cv_snd
                                                                     (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv2))))))))
                                                            (cv$Pair
                                                               (cv_fst
                                                                  (cv_snd
                                                                     (cv_snd
                                                                        (cv_snd
                                                                           (cv_snd
                                                                              (cv_snd (cv_snd (cv_snd (cv_snd cv2)))))))))
                                                               (cv$Pair
                                                                  (cv_fst
                                                                     (cv_snd
                                                                        (cv_snd
                                                                           (cv_snd
                                                                              (cv_snd
                                                                                 (cv_snd
                                                                                    (cv_snd
                                                                                       (cv_snd (cv_snd (cv_snd cv2))))))))))
                                                                  (cv_snd
                                                                     (cv_snd
                                                                        (cv_snd
                                                                           (cv_snd
                                                                              (cv_snd
                                                                                 (cv_snd
                                                                                    (cv_snd
                                                                                       (cv_snd (cv_snd (cv_snd cv2))))))))))))))))))))
                                    (cv$Num 0)
                              in
                                cv$Pair cv3 (cv_fst (cv_snd cv1))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                 (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) -/
def cv_backend_to_bvi (cv_c : cv) (cv_p : cv) : cv :=
  let cv0 := cv_backend_to_bvl cv_c cv_p;
  cv_if (cv_ispair cv0)
    (let cv1 :=
      cv_bvl_to_bvi_compile
        (cv_clos_to_bvl_recordtype.config.seldef.start (cv_backend_recordtype.config.seldef.clos_conf (cv_fst cv0)))
        (cv_backend_recordtype.config.seldef.bvl_conf (cv_fst cv0)) (cv_snd cv0);
    cv_if (cv_ispair cv1)
      (cv_if (cv_ispair (cv_snd cv1))
        (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv1))))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1))))))
                (let cv2 :=
                  cv_if (cv_ispair (cv_fst cv0))
                    (cv.Pair (cv_fst (cv_fst cv0))
                      (cv.Pair
                        (cv_if (cv_ispair (cv_fst (cv_snd (cv_fst cv0))))
                          (cv.Pair (cv_fst (cv_fst (cv_snd (cv_fst cv0))))
                            (cv.Pair (cv_fst cv1)
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_fst cv0))))))
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_fst cv0)))))))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_fst cv0))))))))
                                    (cv.Pair
                                      (cv_fst
                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_fst cv0)))))))))
                                      (cv_snd
                                        (cv_snd
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_fst cv0)))))))))))))))
                          (cv.Num 0))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                  (cv.Pair
                                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                    (cv.Pair
                                      (cv_fst
                                        (cv_snd
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))))
                                      (cv.Pair
                                        (cv_fst
                                          (cv_snd
                                            (cv_snd
                                              (cv_snd
                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))
                                        (cv_snd
                                          (cv_snd
                                            (cv_snd
                                              (cv_snd
                                                (cv_snd
                                                  (cv_snd
                                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))))))))))
                    (cv.Num 0);
                let cv3 :=
                  cv_if (cv_ispair cv2)
                    (cv.Pair (cv_fst cv2)
                      (cv.Pair (cv_fst (cv_snd cv2))
                        (cv.Pair
                          (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv2))))
                            (cv.Pair (cv_fst (cv_fst (cv_snd (cv_snd cv2))))
                              (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv2)))))
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv2))))))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))
                                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1))))))
                                      (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1))))))
                                        (cv.Pair
                                          (cv_fst
                                            (cv_snd
                                              (cv_snd
                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv2))))))))))
                                          (cv.Pair
                                            (cv_fst
                                              (cv_snd
                                                (cv_snd
                                                  (cv_snd
                                                    (cv_snd
                                                      (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv2)))))))))))
                                            (cv.Pair (cv_fst (cv_snd (cv_snd cv1)))
                                              (cv_fst (cv_snd (cv_snd (cv_snd cv1)))))))))))))
                            (cv.Num 0))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv2))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv2)))))
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv2))))))
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv2)))))))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv2))))))))
                                    (cv.Pair
                                      (cv_fst
                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv2)))))))))
                                      (cv.Pair
                                        (cv_fst
                                          (cv_snd
                                            (cv_snd
                                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv2))))))))))
                                        (cv_snd
                                          (cv_snd
                                            (cv_snd
                                              (cv_snd
                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv2))))))))))))))))))))
                    (cv.Num 0);
                cv.Pair cv3 (cv_fst (cv_snd cv1)))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_c cv_p.
    cv_backend_to_data cv_c cv_p =
    (let
       cv0 = cv_backend_to_bvi cv_c cv_p
     in
       cv_if (cv_ispair cv0) (let cv1 = cv_bvi_to_data_compile_prog (cv_snd cv0) in cv$Pair (cv_fst cv0) cv1) (cv$Num 0)) -/
def cv_backend_to_data (cv_c : cv) (cv_p : cv) : cv :=
  let cv0 := cv_backend_to_bvi cv_c cv_p;
  cv_if (cv_ispair cv0)
    (let cv1 := cv_bvi_to_data_compile_prog (cv_snd cv0);
    cv.Pair (cv_fst cv0) cv1)
    (cv.Num 0)

/- HOL4: ∀cv_c cv_p.
    cv_backend_passes_to_flat_all cv_c cv_p =
    (let
       cv0 = cv$Num 0;
       cv1 =
         cv_APPEND cv0
           (cv$Pair
              (cv$Pair
                 (cv$Pair (cv$Num 0)
                    (cv$Pair (cv$Num 111)
                       (cv$Pair (cv$Num 114)
                          (cv$Pair (cv$Num 105)
                             (cv$Pair (cv$Num 103)
                                (cv$Pair (cv$Num 105)
                                   (cv$Pair (cv$Num 110)
                                      (cv$Pair (cv$Num 97)
                                         (cv$Pair (cv$Num 108)
                                            (cv$Pair (cv$Num 32)
                                               (cv$Pair (cv$Num 115)
                                                  (cv$Pair (cv$Num 111)
                                                     (cv$Pair (cv$Num 117)
                                                        (cv$Pair (cv$Num 114)
                                                           (cv$Pair (cv$Num 99)
                                                              (cv$Pair (cv$Num 101)
                                                                 (cv$Pair (cv$Num 32)
                                                                    (cv$Pair (cv$Num 99)
                                                                       (cv$Pair (cv$Num 111)
                                                                          (cv$Pair (cv$Num 100)
                                                                             (cv$Pair (cv$Num 101) (cv$Num 0))))))))))))))))))))))
                 (cv$Pair (cv$Num 0) cv_p)) (cv$Num 0));
       cv2 = cv_source_eval_init_compile_decs cv_p;
       cv3 =
         cv_APPEND cv1
           (cv$Pair
              (cv$Pair
                 (cv$Pair (cv$Num 0)
                    (cv$Pair (cv$Num 97)
                       (cv$Pair (cv$Num 102)
                          (cv$Pair (cv$Num 116)
                             (cv$Pair (cv$Num 101)
                                (cv$Pair (cv$Num 114)
                                   (cv$Pair (cv$Num 32)
                                      (cv$Pair (cv$Num 115)
                                         (cv$Pair (cv$Num 111)
                                            (cv$Pair (cv$Num 117)
                                               (cv$Pair (cv$Num 114)
                                                  (cv$Pair (cv$Num 99)
                                                     (cv$Pair (cv$Num 101)
                                                        (cv$Pair (cv$Num 95)
                                                           (cv$Pair (cv$Num 101)
                                                              (cv$Pair (cv$Num 118)
                                                                 (cv$Pair (cv$Num 97)
                                                                    (cv$Pair (cv$Num 108)
                                                                       (cv$Pair (cv$Num 95)
                                                                          (cv$Pair (cv$Num 105)
                                                                             (cv$Pair (cv$Num 110)
                                                                                (cv$Pair (cv$Num 105)
                                                                                   (cv$Pair (cv$Num 116) (cv$Num 0))))))))))))))))))))))))
                 (cv$Pair (cv$Num 0) cv2)) (cv$Num 0));
       cv4 = cv_source_dce_compile_decs cv2;
       cv5 =
         cv_APPEND cv3
           (cv$Pair
              (cv$Pair
                 (cv$Pair (cv$Num 0)
                    (cv$Pair (cv$Num 97)
                       (cv$Pair (cv$Num 102)
                          (cv$Pair (cv$Num 116)
                             (cv$Pair (cv$Num 101)
                                (cv$Pair (cv$Num 114)
                                   (cv$Pair (cv$Num 32)
                                      (cv$Pair (cv$Num 115)
                                         (cv$Pair (cv$Num 111)
                                            (cv$Pair (cv$Num 117)
                                               (cv$Pair (cv$Num 114)
                                                  (cv$Pair (cv$Num 99)
                                                     (cv$Pair (cv$Num 101)
                                                        (cv$Pair (cv$Num 95)
                                                           (cv$Pair (cv$Num 100)
                                                              (cv$Pair (cv$Num 99) (cv$Pair (cv$Num 101) (cv$Num 0))))))))))))))))))
                 (cv$Pair (cv$Num 0) cv4)) (cv$Num 0));
       cv6 = cv_source_let_compile_decs cv4;
       cv7 =
         cv_APPEND cv5
           (cv$Pair
              (cv$Pair
                 (cv$Pair (cv$Num 0)
                    (cv$Pair (cv$Num 97)
                       (cv$Pair (cv$Num 102)
                          (cv$Pair (cv$Num 116)
                             (cv$Pair (cv$Num 101)
                                (cv$Pair (cv$Num 114)
                                   (cv$Pair (cv$Num 32)
                                      (cv$Pair (cv$Num 115)
                                         (cv$Pair (cv$Num 111)
                                            (cv$Pair (cv$Num 117)
                                               (cv$Pair (cv$Num 114)
                                                  (cv$Pair (cv$Num 99)
                                                     (cv$Pair (cv$Num 101)
                                                        (cv$Pair (cv$Num 95)
                                                           (cv$Pair (cv$Num 108)
                                                              (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 116) (cv$Num 0))))))))))))))))))
                 (cv$Pair (cv$Num 0) cv6)) (cv$Num 0));
       cv8 = cv_source_lift_consts_compile_decs cv6;
       cv9 =
         cv_APPEND cv7
           (cv$Pair
              (cv$Pair
                 (cv$Pair (cv$Num 0)
                    (cv$Pair (cv$Num 97)
                       (cv$Pair (cv$Num 102)
                          (cv$Pair (cv$Num 116)
                             (cv$Pair (cv$Num 101)
                                (cv$Pair (cv$Num 114)
                                   (cv$Pair (cv$Num 32)
                                      (cv$Pair (cv$Num 115)
                                         (cv$Pair (cv$Num 111)
                                            (cv$Pair (cv$Num 117)
                                               (cv$Pair (cv$Num 114)
                                                  (cv$Pair (cv$Num 99)
                                                     (cv$Pair (cv$Num 101)
                                                        (cv$Pair (cv$Num 95)
                                                           (cv$Pair (cv$Num 108)
                                                              (cv$Pair (cv$Num 105)
                                                                 (cv$Pair (cv$Num 102)
                                                                    (cv$Pair (cv$Num 116)
                                                                       (cv$Pair (cv$Num 95)
                                                                          (cv$Pair (cv$Num 99)
                                                                             (cv$Pair (cv$Num 111)
                                                                                (cv$Pair (cv$Num 110)
                                                                                   (cv$Pair (cv$Num 115)
                                                                                      (cv$Pair (cv$Num 116)
                                                                                         (cv$Pair (cv$Num 115)
                                                                                            (cv$Num 0))))))))))))))))))))))))))
                 (cv$Pair (cv$Num 0) cv8)) (cv$Num 0));
       cv10 = cv_source_to_flat_compile_prog (cv_backend_recordtype.config.seldef.source_conf cv_c) cv8
     in
       cv_if (cv_ispair cv10)
         (let
            cv11 =
              cv_APPEND cv9
                (cv$Pair
                   (cv$Pair
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv$Num 97)
                            (cv$Pair (cv$Num 102)
                               (cv$Pair (cv$Num 116)
                                  (cv$Pair (cv$Num 101)
                                     (cv$Pair (cv$Num 114)
                                        (cv$Pair (cv$Num 32)
                                           (cv$Pair (cv$Num 115)
                                              (cv$Pair (cv$Num 111)
                                                 (cv$Pair (cv$Num 117)
                                                    (cv$Pair (cv$Num 114)
                                                       (cv$Pair (cv$Num 99)
                                                          (cv$Pair (cv$Num 101)
                                                             (cv$Pair (cv$Num 95)
                                                                (cv$Pair (cv$Num 116)
                                                                   (cv$Pair (cv$Num 111)
                                                                      (cv$Pair (cv$Num 95)
                                                                         (cv$Pair (cv$Num 102)
                                                                            (cv$Pair (cv$Num 108)
                                                                               (cv$Pair (cv$Num 97)
                                                                                  (cv$Pair (cv$Num 116) (cv$Num 0))))))))))))))))))))))
                      (cv$Pair (cv$Num 1) (cv_snd cv10))) (cv$Num 0));
            cv12 = cv_flat_ticks_remove_ticks_decs (cv_snd cv10);
            cv13 =
              cv_APPEND cv11
                (cv$Pair
                   (cv$Pair
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv$Num 97)
                            (cv$Pair (cv$Num 102)
                               (cv$Pair (cv$Num 116)
                                  (cv$Pair (cv$Num 101)
                                     (cv$Pair (cv$Num 114)
                                        (cv$Pair (cv$Num 32)
                                           (cv$Pair (cv$Num 102)
                                              (cv$Pair (cv$Num 108)
                                                 (cv$Pair (cv$Num 97)
                                                    (cv$Pair (cv$Num 116)
                                                       (cv$Pair (cv$Num 95)
                                                          (cv$Pair (cv$Num 116)
                                                             (cv$Pair (cv$Num 105)
                                                                (cv$Pair (cv$Num 99)
                                                                   (cv$Pair (cv$Num 107)
                                                                      (cv$Pair (cv$Num 115) (cv$Num 0))))))))))))))))))
                      (cv$Pair (cv$Num 1) cv12)) (cv$Num 0));
            cv14 =
              cv_MAP_compile_dec_remove_ticks_d cv12
                (cv_source_to_flat_recordtype.config.seldef.pattern_cfg (cv_fst cv10));
            cv15 =
              cv_APPEND cv13
                (cv$Pair
                   (cv$Pair
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv$Num 97)
                            (cv$Pair (cv$Num 102)
                               (cv$Pair (cv$Num 116)
                                  (cv$Pair (cv$Num 101)
                                     (cv$Pair (cv$Num 114)
                                        (cv$Pair (cv$Num 32)
                                           (cv$Pair (cv$Num 102)
                                              (cv$Pair (cv$Num 108)
                                                 (cv$Pair (cv$Num 97)
                                                    (cv$Pair (cv$Num 116)
                                                       (cv$Pair (cv$Num 95)
                                                          (cv$Pair (cv$Num 112)
                                                             (cv$Pair (cv$Num 97)
                                                                (cv$Pair (cv$Num 116)
                                                                   (cv$Pair (cv$Num 116)
                                                                      (cv$Pair (cv$Num 101)
                                                                         (cv$Pair (cv$Num 114)
                                                                            (cv$Pair (cv$Num 110) (cv$Num 0))))))))))))))))))))
                      (cv$Pair (cv$Num 1) cv14)) (cv$Num 0));
            cv16 =
              cv_if (cv_ispair cv_c)
                (cv$Pair (cv_fst cv10)
                   (cv$Pair (cv_fst (cv_snd cv_c))
                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_c)))
                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_c))))
                            (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))
                               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))
                                  (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))))
                                     (cv$Pair
                                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))
                                        (cv$Pair
                                           (cv_fst
                                              (cv_snd
                                                 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))))))
                                           (cv$Pair
                                              (cv_fst
                                                 (cv_snd
                                                    (cv_snd
                                                       (cv_snd
                                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))))
                                              (cv_snd
                                                 (cv_snd
                                                    (cv_snd
                                                       (cv_snd
                                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))))))))))))))
                (cv$Num 0)
          in
            cv$Pair cv15 (cv$Pair cv16 cv14)) (cv$Num 0)) -/
def cv_backend_passes_to_flat_all (cv_c : cv) (cv_p : cv) : cv :=
  let cv0 := cv.Num 0;
  let cv1 :=
    cv_APPEND cv0
      (cv.Pair
        (cv.Pair
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 111)
              (cv.Pair (cv.Num 114)
                (cv.Pair (cv.Num 105)
                  (cv.Pair (cv.Num 103)
                    (cv.Pair (cv.Num 105)
                      (cv.Pair (cv.Num 110)
                        (cv.Pair (cv.Num 97)
                          (cv.Pair (cv.Num 108)
                            (cv.Pair (cv.Num 32)
                              (cv.Pair (cv.Num 115)
                                (cv.Pair (cv.Num 111)
                                  (cv.Pair (cv.Num 117)
                                    (cv.Pair (cv.Num 114)
                                      (cv.Pair (cv.Num 99)
                                        (cv.Pair (cv.Num 101)
                                          (cv.Pair (cv.Num 32)
                                            (cv.Pair (cv.Num 99)
                                              (cv.Pair (cv.Num 111)
                                                (cv.Pair (cv.Num 100)
                                                  (cv.Pair (cv.Num 101) (cv.Num 0))))))))))))))))))))))
          (cv.Pair (cv.Num 0) cv_p))
        (cv.Num 0));
  let cv2 := cv_source_eval_init_compile_decs cv_p;
  let cv3 :=
    cv_APPEND cv1
      (cv.Pair
        (cv.Pair
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 97)
              (cv.Pair (cv.Num 102)
                (cv.Pair (cv.Num 116)
                  (cv.Pair (cv.Num 101)
                    (cv.Pair (cv.Num 114)
                      (cv.Pair (cv.Num 32)
                        (cv.Pair (cv.Num 115)
                          (cv.Pair (cv.Num 111)
                            (cv.Pair (cv.Num 117)
                              (cv.Pair (cv.Num 114)
                                (cv.Pair (cv.Num 99)
                                  (cv.Pair (cv.Num 101)
                                    (cv.Pair (cv.Num 95)
                                      (cv.Pair (cv.Num 101)
                                        (cv.Pair (cv.Num 118)
                                          (cv.Pair (cv.Num 97)
                                            (cv.Pair (cv.Num 108)
                                              (cv.Pair (cv.Num 95)
                                                (cv.Pair (cv.Num 105)
                                                  (cv.Pair (cv.Num 110)
                                                    (cv.Pair (cv.Num 105)
                                                      (cv.Pair (cv.Num 116) (cv.Num 0))))))))))))))))))))))))
          (cv.Pair (cv.Num 0) cv2))
        (cv.Num 0));
  let cv4 := cv_source_dce_compile_decs cv2;
  let cv5 :=
    cv_APPEND cv3
      (cv.Pair
        (cv.Pair
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 97)
              (cv.Pair (cv.Num 102)
                (cv.Pair (cv.Num 116)
                  (cv.Pair (cv.Num 101)
                    (cv.Pair (cv.Num 114)
                      (cv.Pair (cv.Num 32)
                        (cv.Pair (cv.Num 115)
                          (cv.Pair (cv.Num 111)
                            (cv.Pair (cv.Num 117)
                              (cv.Pair (cv.Num 114)
                                (cv.Pair (cv.Num 99)
                                  (cv.Pair (cv.Num 101)
                                    (cv.Pair (cv.Num 95)
                                      (cv.Pair (cv.Num 100)
                                        (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))))))))))
          (cv.Pair (cv.Num 0) cv4))
        (cv.Num 0));
  let cv6 := cv_source_let_compile_decs cv4;
  let cv7 :=
    cv_APPEND cv5
      (cv.Pair
        (cv.Pair
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 97)
              (cv.Pair (cv.Num 102)
                (cv.Pair (cv.Num 116)
                  (cv.Pair (cv.Num 101)
                    (cv.Pair (cv.Num 114)
                      (cv.Pair (cv.Num 32)
                        (cv.Pair (cv.Num 115)
                          (cv.Pair (cv.Num 111)
                            (cv.Pair (cv.Num 117)
                              (cv.Pair (cv.Num 114)
                                (cv.Pair (cv.Num 99)
                                  (cv.Pair (cv.Num 101)
                                    (cv.Pair (cv.Num 95)
                                      (cv.Pair (cv.Num 108)
                                        (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 116) (cv.Num 0))))))))))))))))))
          (cv.Pair (cv.Num 0) cv6))
        (cv.Num 0));
  let cv8 := cv_source_lift_consts_compile_decs cv6;
  let cv9 :=
    cv_APPEND cv7
      (cv.Pair
        (cv.Pair
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 97)
              (cv.Pair (cv.Num 102)
                (cv.Pair (cv.Num 116)
                  (cv.Pair (cv.Num 101)
                    (cv.Pair (cv.Num 114)
                      (cv.Pair (cv.Num 32)
                        (cv.Pair (cv.Num 115)
                          (cv.Pair (cv.Num 111)
                            (cv.Pair (cv.Num 117)
                              (cv.Pair (cv.Num 114)
                                (cv.Pair (cv.Num 99)
                                  (cv.Pair (cv.Num 101)
                                    (cv.Pair (cv.Num 95)
                                      (cv.Pair (cv.Num 108)
                                        (cv.Pair (cv.Num 105)
                                          (cv.Pair (cv.Num 102)
                                            (cv.Pair (cv.Num 116)
                                              (cv.Pair (cv.Num 95)
                                                (cv.Pair (cv.Num 99)
                                                  (cv.Pair (cv.Num 111)
                                                    (cv.Pair (cv.Num 110)
                                                      (cv.Pair (cv.Num 115)
                                                        (cv.Pair (cv.Num 116)
                                                          (cv.Pair (cv.Num 115) (cv.Num 0))))))))))))))))))))))))))
          (cv.Pair (cv.Num 0) cv8))
        (cv.Num 0));
  let cv10 := cv_source_to_flat_compile_prog (cv_backend_recordtype.config.seldef.source_conf cv_c) cv8;
  cv_if (cv_ispair cv10)
    (let cv11 :=
      cv_APPEND cv9
        (cv.Pair
          (cv.Pair
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 97)
                (cv.Pair (cv.Num 102)
                  (cv.Pair (cv.Num 116)
                    (cv.Pair (cv.Num 101)
                      (cv.Pair (cv.Num 114)
                        (cv.Pair (cv.Num 32)
                          (cv.Pair (cv.Num 115)
                            (cv.Pair (cv.Num 111)
                              (cv.Pair (cv.Num 117)
                                (cv.Pair (cv.Num 114)
                                  (cv.Pair (cv.Num 99)
                                    (cv.Pair (cv.Num 101)
                                      (cv.Pair (cv.Num 95)
                                        (cv.Pair (cv.Num 116)
                                          (cv.Pair (cv.Num 111)
                                            (cv.Pair (cv.Num 95)
                                              (cv.Pair (cv.Num 102)
                                                (cv.Pair (cv.Num 108)
                                                  (cv.Pair (cv.Num 97)
                                                    (cv.Pair (cv.Num 116) (cv.Num 0))))))))))))))))))))))
            (cv.Pair (cv.Num 1) (cv_snd cv10)))
          (cv.Num 0));
    let cv12 := cv_flat_ticks_remove_ticks_decs (cv_snd cv10);
    let cv13 :=
      cv_APPEND cv11
        (cv.Pair
          (cv.Pair
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 97)
                (cv.Pair (cv.Num 102)
                  (cv.Pair (cv.Num 116)
                    (cv.Pair (cv.Num 101)
                      (cv.Pair (cv.Num 114)
                        (cv.Pair (cv.Num 32)
                          (cv.Pair (cv.Num 102)
                            (cv.Pair (cv.Num 108)
                              (cv.Pair (cv.Num 97)
                                (cv.Pair (cv.Num 116)
                                  (cv.Pair (cv.Num 95)
                                    (cv.Pair (cv.Num 116)
                                      (cv.Pair (cv.Num 105)
                                        (cv.Pair (cv.Num 99)
                                          (cv.Pair (cv.Num 107) (cv.Pair (cv.Num 115) (cv.Num 0))))))))))))))))))
            (cv.Pair (cv.Num 1) cv12))
          (cv.Num 0));
    let cv14 :=
      cv_MAP_compile_dec_remove_ticks_d cv12 (cv_source_to_flat_recordtype.config.seldef.pattern_cfg (cv_fst cv10));
    let cv15 :=
      cv_APPEND cv13
        (cv.Pair
          (cv.Pair
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 97)
                (cv.Pair (cv.Num 102)
                  (cv.Pair (cv.Num 116)
                    (cv.Pair (cv.Num 101)
                      (cv.Pair (cv.Num 114)
                        (cv.Pair (cv.Num 32)
                          (cv.Pair (cv.Num 102)
                            (cv.Pair (cv.Num 108)
                              (cv.Pair (cv.Num 97)
                                (cv.Pair (cv.Num 116)
                                  (cv.Pair (cv.Num 95)
                                    (cv.Pair (cv.Num 112)
                                      (cv.Pair (cv.Num 97)
                                        (cv.Pair (cv.Num 116)
                                          (cv.Pair (cv.Num 116)
                                            (cv.Pair (cv.Num 101)
                                              (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 110) (cv.Num 0))))))))))))))))))))
            (cv.Pair (cv.Num 1) cv14))
          (cv.Num 0));
    let cv16 :=
      cv_if (cv_ispair cv_c)
        (cv.Pair (cv_fst cv10)
          (cv.Pair (cv_fst (cv_snd cv_c))
            (cv.Pair (cv_fst (cv_snd (cv_snd cv_c)))
              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_c))))
                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))))))
                          (cv.Pair
                            (cv_fst
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))))
                            (cv_snd
                              (cv_snd
                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))))))))))))))
        (cv.Num 0);
    cv.Pair cv15 (cv.Pair cv16 cv14))
    (cv.Num 0)

/- HOL4: (∀v0. from_asm_asm_asm (Inst v0) = cv$Pair (cv$Num 0) (from_asm_asm_inst v0)) ∧
  (∀v0. from_asm_asm_asm (Jump v0) = cv$Pair (cv$Num 1) (from_int v0)) ∧
  (∀v0 v1 v2 v3.
     from_asm_asm_asm (JumpCmp v0 v1 v2 v3) =
     cv$Pair (cv$Num 2)
       (cv$Pair (from_asm_asm_cmp v0) (cv$Pair (cv$Num v1) (cv$Pair (from_asm_asm_reg_imm v2) (from_int v3))))) ∧
  (∀v0. from_asm_asm_asm (Call v0) = cv$Pair (cv$Num 3) (from_int v0)) ∧
  (∀v0. from_asm_asm_asm (JumpReg v0) = cv$Pair (cv$Num 4) (cv$Num v0)) ∧
  ∀v0 v1. from_asm_asm_asm (Loc v0 v1) = cv$Pair (cv$Num 5) (cv$Pair (cv$Num v0) (from_int v1)) -/
def from_asm_asm_asm : asm → cv
  | asm.Inst v0 => cv.Pair (cv.Num 0) (from_asm_asm_inst v0)
  | asm.Jump v0 => cv.Pair (cv.Num 1) (from_int v0)
  | asm.JumpCmp v0 v1 v2 v3 =>
    cv.Pair (cv.Num 2)
      (cv.Pair (from_asm_asm_cmp v0) (cv.Pair (cv.Num v1) (cv.Pair (from_asm_asm_reg_imm v2) (from_int v3))))
  | asm.Call v0 => cv.Pair (cv.Num 3) (from_int v0)
  | JumpReg v0 => cv.Pair (cv.Num 4) (cv.Num v0)
  | Loc v0 v1 => cv.Pair (cv.Num 5) (cv.Pair (cv.Num v0) (from_int v1))

/- HOL4: (∀v0. from_labLang_labLang_asm_or_shmem (Asmi v0) = cv$Pair (cv$Num 0) (from_asm_asm_asm v0)) ∧
  ∀v0 v1 v2.
    from_labLang_labLang_asm_or_shmem (ShareMem v0 v1 v2) =
    cv$Pair (cv$Num 1) (cv$Pair (from_asm_asm_memop v0) (cv$Pair (cv$Num v1) (from_asm_asm_addr v2))) -/
def from_labLang_labLang_asm_or_shmem : asm_or_shmem → cv
  | Asmi v0 => cv.Pair (cv.Num 0) (from_asm_asm_asm v0)
  | ShareMem v0 v1 v2 =>
    cv.Pair (cv.Num 1) (cv.Pair (from_asm_asm_memop v0) (cv.Pair (cv.Num v1) (from_asm_asm_addr v2)))

/- HOL4: ∀v0 v1. from_labLang_labLang_lab (Lab v0 v1) = cv$Pair (cv$Num v0) (cv$Num v1) -/
def from_labLang_labLang_lab : lab → cv
  | labLang.Lab v0 v1 => cv.Pair (cv.Num v0) (cv.Num v1)

/- HOL4: (∀v0. from_labLang_labLang_asm_with_lab (Jump v0) = cv$Pair (cv$Num 0) (from_labLang_labLang_lab v0)) ∧
  (∀v0 v1 v2 v3.
     from_labLang_labLang_asm_with_lab (JumpCmp v0 v1 v2 v3) =
     cv$Pair (cv$Num 1)
       (cv$Pair (from_asm_asm_cmp v0)
          (cv$Pair (cv$Num v1) (cv$Pair (from_asm_asm_reg_imm v2) (from_labLang_labLang_lab v3))))) ∧
  (∀v0. from_labLang_labLang_asm_with_lab (Call v0) = cv$Pair (cv$Num 2) (from_labLang_labLang_lab v0)) ∧
  (∀v0 v1.
     from_labLang_labLang_asm_with_lab (LocValue v0 v1) =
     cv$Pair (cv$Num 3) (cv$Pair (cv$Num v0) (from_labLang_labLang_lab v1))) ∧
  (∀v0. from_labLang_labLang_asm_with_lab (CallFFI v0) = cv$Pair (cv$Num 4) (from_mlstring_mlstring_mlstring v0)) ∧
  from_labLang_labLang_asm_with_lab Install = cv$Num 5 ∧ from_labLang_labLang_asm_with_lab Halt = cv$Num 6 -/
def from_labLang_labLang_asm_with_lab : asm_with_lab → cv
  | labLang.Jump v0 => cv.Pair (cv.Num 0) (from_labLang_labLang_lab v0)
  | labLang.JumpCmp v0 v1 v2 v3 =>
    cv.Pair (cv.Num 1)
      (cv.Pair (from_asm_asm_cmp v0)
        (cv.Pair (cv.Num v1) (cv.Pair (from_asm_asm_reg_imm v2) (from_labLang_labLang_lab v3))))
  | labLang.Call v0 => cv.Pair (cv.Num 2) (from_labLang_labLang_lab v0)
  | labLang.LocValue v0 v1 => cv.Pair (cv.Num 3) (cv.Pair (cv.Num v0) (from_labLang_labLang_lab v1))
  | CallFFI v0 => cv.Pair (cv.Num 4) (from_mlstring_mlstring_mlstring v0)
  | labLang.Install => cv.Num 5
  | labLang.Halt => cv.Num 6

/- HOL4: (∀v0 v1 v2.
     from_labLang_labLang_line (Label v0 v1 v2) =
     cv$Pair (cv$Num 0) (cv$Pair (cv$Num v0) (cv$Pair (cv$Num v1) (cv$Num v2)))) ∧
  (∀v0 v1 v2.
     from_labLang_labLang_line (Asm v0 v1 v2) =
     cv$Pair (cv$Num 1) (cv$Pair (from_labLang_labLang_asm_or_shmem v0) (cv$Pair (from_list from_word v1) (cv$Num v2)))) ∧
  ∀v0 v1 v2 v3.
    from_labLang_labLang_line (LabAsm v0 v1 v2 v3) =
    cv$Pair (cv$Num 2)
      (cv$Pair (from_labLang_labLang_asm_with_lab v0)
         (cv$Pair (from_int v1) (cv$Pair (from_list from_word v2) (cv$Num v3)))) -/
def from_labLang_labLang_line : line → cv
  | labLang.Label v0 v1 v2 => cv.Pair (cv.Num 0) (cv.Pair (cv.Num v0) (cv.Pair (cv.Num v1) (cv.Num v2)))
  | Asm v0 v1 v2 =>
    cv.Pair (cv.Num 1) (cv.Pair (from_labLang_labLang_asm_or_shmem v0) (cv.Pair (from_list from_word v1) (cv.Num v2)))
  | LabAsm v0 v1 v2 v3 =>
    cv.Pair (cv.Num 2)
      (cv.Pair (from_labLang_labLang_asm_with_lab v0)
        (cv.Pair (from_int v1) (cv.Pair (from_list from_word v2) (cv.Num v3))))

/- HOL4: ∀v0 v1 v2.
    from_labLang_labLang_sec (Section v0 v1 v2) =
    cv$Pair (cv$Num v0)
      (cv$Pair (from_list from_labLang_labLang_line v1) (from_backend_common_backend_common_metadata v2)) -/
def from_labLang_labLang_sec : sec → cv
  | Section v0 v1 v2 =>
    cv.Pair (cv.Num v0)
      (cv.Pair (from_list from_labLang_labLang_line v1) (from_backend_common_backend_common_metadata v2))

/- HOL4: (∀v0. from_backend_passes_backend_passes_any_prog (Source v0) = cv$Pair (cv$Num 0) (from_list from_ast_ast_dec v0)) ∧
  (∀v0.
     from_backend_passes_backend_passes_any_prog (Flat v0) =
     cv$Pair (cv$Num 1) (from_list from_flatLang_flatLang_exp v0)) ∧
  (∀v0 v1.
     from_backend_passes_backend_passes_any_prog (Clos v0 v1) =
     cv$Pair (cv$Num 2)
       (cv$Pair (from_list from_closLang_closLang_exp v0)
          (from_list
             (from_pair cv$Num
                (from_pair cv$Num (from_pair from_closLang_closLang_exp from_backend_common_backend_common_metadata)))
             v1))) ∧
  (∀v0.
     from_backend_passes_backend_passes_any_prog (Bvl v0) =
     cv$Pair (cv$Num 3)
       (from_list
          (from_pair cv$Num (from_pair cv$Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata)))
          v0)) ∧
  (∀v0.
     from_backend_passes_backend_passes_any_prog (Bvi v0) =
     cv$Pair (cv$Num 4)
       (from_list
          (from_pair cv$Num (from_pair cv$Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata)))
          v0)) ∧
  (∀v0.
     from_backend_passes_backend_passes_any_prog (Data v0) =
     cv$Pair (cv$Num 5)
       (from_list
          (from_pair cv$Num
             (from_pair cv$Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata))) v0)) ∧
  (∀v0.
     from_backend_passes_backend_passes_any_prog (Word v0) =
     cv$Pair (cv$Num 6)
       (from_list
          (from_pair cv$Num
             (from_pair cv$Num (from_pair from_wordLang_wordLang_prog from_backend_common_backend_common_metadata))) v0)) ∧
  (∀v0.
     from_backend_passes_backend_passes_any_prog (Stack v0) =
     cv$Pair (cv$Num 7)
       (from_list
          (from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata)) v0)) ∧
  ∀v0. from_backend_passes_backend_passes_any_prog (Lab v0) = cv$Pair (cv$Num 8) (from_list from_labLang_labLang_sec v0) -/
def from_backend_passes_backend_passes_any_prog : any_prog → cv
  | Source v0 => cv.Pair (cv.Num 0) (from_list from_ast_ast_dec v0)
  | Flat v0 => cv.Pair (cv.Num 1) (from_list from_flatLang_flatLang_exp v0)
  | backend_passes.Clos v0 v1 =>
    cv.Pair (cv.Num 2)
      (cv.Pair (from_list from_closLang_closLang_exp v0)
        (from_list
          (from_pair cv.Num
            (from_pair cv.Num (from_pair from_closLang_closLang_exp from_backend_common_backend_common_metadata)))
          v1))
  | Bvl v0 =>
    cv.Pair (cv.Num 3)
      (from_list
        (from_pair cv.Num (from_pair cv.Num (from_pair from_bvl_bvl_exp from_backend_common_backend_common_metadata))) v0)
  | Bvi v0 =>
    cv.Pair (cv.Num 4)
      (from_list
        (from_pair cv.Num (from_pair cv.Num (from_pair from_bvi_bvi_exp from_backend_common_backend_common_metadata))) v0)
  | Data v0 =>
    cv.Pair (cv.Num 5)
      (from_list
        (from_pair cv.Num
          (from_pair cv.Num (from_pair from_dataLang_dataLang_prog from_backend_common_backend_common_metadata)))
        v0)
  | Word v0 =>
    cv.Pair (cv.Num 6)
      (from_list
        (from_pair cv.Num
          (from_pair cv.Num (from_pair from_wordLang_wordLang_prog from_backend_common_backend_common_metadata)))
        v0)
  | Stack v0 =>
    cv.Pair (cv.Num 7)
      (from_list (from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
        v0)
  | backend_passes.Lab v0 => cv.Pair (cv.Num 8) (from_list from_labLang_labLang_sec v0)

/- HOL4: ∀cv_c cv_p.
    cv_backend_passes_to_clos_all cv_c cv_p =
    (let
       cv0 = cv_backend_passes_to_flat_all cv_c cv_p
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_snd cv0))
            (let
               cv1 = cv_flat_to_clos_compile_prog (cv_snd (cv_snd cv0));
               cv2 =
                 cv_APPEND (cv_fst cv0)
                   (cv$Pair
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 97)
                               (cv$Pair (cv$Num 102)
                                  (cv$Pair (cv$Num 116)
                                     (cv$Pair (cv$Num 101)
                                        (cv$Pair (cv$Num 114)
                                           (cv$Pair (cv$Num 32)
                                              (cv$Pair (cv$Num 102)
                                                 (cv$Pair (cv$Num 108)
                                                    (cv$Pair (cv$Num 97)
                                                       (cv$Pair (cv$Num 116)
                                                          (cv$Pair (cv$Num 95)
                                                             (cv$Pair (cv$Num 116)
                                                                (cv$Pair (cv$Num 111)
                                                                   (cv$Pair (cv$Num 95)
                                                                      (cv$Pair (cv$Num 99)
                                                                         (cv$Pair (cv$Num 108)
                                                                            (cv$Pair (cv$Num 111)
                                                                               (cv$Pair (cv$Num 115) (cv$Num 0))))))))))))))))))))
                         (cv$Pair (cv$Num 2) (cv$Pair cv1 (cv$Num 0)))) (cv$Num 0))
             in
               cv$Pair cv2 (cv$Pair (cv_fst (cv_snd cv0)) cv1)) (cv$Num 0)) (cv$Num 0)) -/
def cv_backend_passes_to_clos_all (cv_c : cv) (cv_p : cv) : cv :=
  let cv0 := cv_backend_passes_to_flat_all cv_c cv_p;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_snd cv0))
      (let cv1 := cv_flat_to_clos_compile_prog (cv_snd (cv_snd cv0));
      let cv2 :=
        cv_APPEND (cv_fst cv0)
          (cv.Pair
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 97)
                  (cv.Pair (cv.Num 102)
                    (cv.Pair (cv.Num 116)
                      (cv.Pair (cv.Num 101)
                        (cv.Pair (cv.Num 114)
                          (cv.Pair (cv.Num 32)
                            (cv.Pair (cv.Num 102)
                              (cv.Pair (cv.Num 108)
                                (cv.Pair (cv.Num 97)
                                  (cv.Pair (cv.Num 116)
                                    (cv.Pair (cv.Num 95)
                                      (cv.Pair (cv.Num 116)
                                        (cv.Pair (cv.Num 111)
                                          (cv.Pair (cv.Num 95)
                                            (cv.Pair (cv.Num 99)
                                              (cv.Pair (cv.Num 108)
                                                (cv.Pair (cv.Num 111)
                                                  (cv.Pair (cv.Num 115) (cv.Num 0))))))))))))))))))))
              (cv.Pair (cv.Num 2) (cv.Pair cv1 (cv.Num 0))))
            (cv.Num 0));
      cv.Pair cv2 (cv.Pair (cv_fst (cv_snd cv0)) cv1))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_c cv_p.
    cv_backend_passes_to_bvl_all cv_c cv_p =
    (let
       cv0 = cv_backend_passes_to_clos_all cv_c cv_p
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_snd cv0))
            (let
               cv1 = cv_backend_recordtype.config.seldef.clos_conf (cv_fst (cv_snd cv0));
               cv2 =
                 cv_clos_mti_compile (cv_clos_to_bvl_recordtype.config.seldef.do_mti cv1)
                   (cv_clos_to_bvl_recordtype.config.seldef.max_app cv1) (cv_snd (cv_snd cv0));
               cv3 =
                 cv_APPEND (cv_fst cv0)
                   (cv$Pair
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 97)
                               (cv$Pair (cv$Num 102)
                                  (cv$Pair (cv$Num 116)
                                     (cv$Pair (cv$Num 101)
                                        (cv$Pair (cv$Num 114)
                                           (cv$Pair (cv$Num 32)
                                              (cv$Pair (cv$Num 99)
                                                 (cv$Pair (cv$Num 108)
                                                    (cv$Pair (cv$Num 111)
                                                       (cv$Pair (cv$Num 115)
                                                          (cv$Pair (cv$Num 95)
                                                             (cv$Pair (cv$Num 109)
                                                                (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 105) (cv$Num 0))))))))))))))))
                         (cv$Pair (cv$Num 2) (cv$Pair cv2 (cv$Num 0)))) (cv$Num 0));
               cv4 = cv_add (cv_clos_to_bvl_recordtype.config.seldef.next_loc cv1) (cv_max (cv$Num 1) (cv_LENGTH cv2));
               cv5 = cv_if (cv_lt (cv$Num 0) (cv_mod cv4 (cv$Num 2))) (cv_add cv4 (cv$Num 1)) cv4;
               cv6 = cv_clos_number_renumber_code_locs_list cv5 cv2
             in
               cv_if (cv_ispair cv6)
                 (let
                    cv7 =
                      cv_APPEND cv3
                        (cv$Pair
                           (cv$Pair
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 97)
                                    (cv$Pair (cv$Num 102)
                                       (cv$Pair (cv$Num 116)
                                          (cv$Pair (cv$Num 101)
                                             (cv$Pair (cv$Num 114)
                                                (cv$Pair (cv$Num 32)
                                                   (cv$Pair (cv$Num 99)
                                                      (cv$Pair (cv$Num 108)
                                                         (cv$Pair (cv$Num 111)
                                                            (cv$Pair (cv$Num 115)
                                                               (cv$Pair (cv$Num 95)
                                                                  (cv$Pair (cv$Num 110)
                                                                     (cv$Pair (cv$Num 117)
                                                                        (cv$Pair (cv$Num 109)
                                                                           (cv$Pair (cv$Num 98)
                                                                              (cv$Pair (cv$Num 101)
                                                                                 (cv$Pair (cv$Num 114) (cv$Num 0)))))))))))))))))))
                              (cv$Pair (cv$Num 2) (cv$Pair (cv_snd cv6) (cv$Num 0)))) (cv$Num 0));
                    cv8 = cv_clos_known_compile (cv_clos_to_bvl_recordtype.config.seldef.known_conf cv1) (cv_snd cv6)
                  in
                    cv_if (cv_ispair cv8)
                      (let
                         cv9 =
                           cv_APPEND cv7
                             (cv$Pair
                                (cv$Pair
                                   (cv$Pair (cv$Num 0)
                                      (cv$Pair (cv$Num 97)
                                         (cv$Pair (cv$Num 102)
                                            (cv$Pair (cv$Num 116)
                                               (cv$Pair (cv$Num 101)
                                                  (cv$Pair (cv$Num 114)
                                                     (cv$Pair (cv$Num 32)
                                                        (cv$Pair (cv$Num 99)
                                                           (cv$Pair (cv$Num 108)
                                                              (cv$Pair (cv$Num 111)
                                                                 (cv$Pair (cv$Num 115)
                                                                    (cv$Pair (cv$Num 95)
                                                                       (cv$Pair (cv$Num 107)
                                                                          (cv$Pair (cv$Num 110)
                                                                             (cv$Pair (cv$Num 111)
                                                                                (cv$Pair (cv$Num 119)
                                                                                   (cv$Pair (cv$Num 110) (cv$Num 0))))))))))))))))))
                                   (cv$Pair (cv$Num 2) (cv$Pair (cv_snd cv8) (cv$Num 0)))) (cv$Num 0));
                         cv10 = cv_clos_call_compile (cv_clos_to_bvl_recordtype.config.seldef.do_call cv1) (cv_snd cv8)
                       in
                         cv_if (cv_ispair cv10)
                           (cv_if (cv_ispair (cv_snd cv10))
                              (let
                                 cv11 =
                                   cv_APPEND cv9
                                     (cv$Pair
                                        (cv$Pair
                                           (cv$Pair (cv$Num 0)
                                              (cv$Pair (cv$Num 97)
                                                 (cv$Pair (cv$Num 102)
                                                    (cv$Pair (cv$Num 116)
                                                       (cv$Pair (cv$Num 101)
                                                          (cv$Pair (cv$Num 114)
                                                             (cv$Pair (cv$Num 32)
                                                                (cv$Pair (cv$Num 99)
                                                                   (cv$Pair (cv$Num 108)
                                                                      (cv$Pair (cv$Num 111)
                                                                         (cv$Pair (cv$Num 115)
                                                                            (cv$Pair (cv$Num 95)
                                                                               (cv$Pair (cv$Num 99)
                                                                                  (cv$Pair (cv$Num 97)
                                                                                     (cv$Pair (cv$Num 108)
                                                                                        (cv$Pair (cv$Num 108) (cv$Num 0)))))))))))))))))
                                           (cv$Pair (cv$Num 2)
                                              (cv$Pair (cv_fst cv10)
                                                 (cv_backend_common_add_metadata
                                                    (cv_backend_common_empty_metadata (cv$Num 0)) (cv_snd (cv_snd cv10))))))
                                        (cv$Num 0));
                                 cv12 =
                                   cv_APPEND
                                     (cv_clos_to_bvl_chain_exps (cv_clos_to_bvl_recordtype.config.seldef.next_loc cv1)
                                        (cv_fst cv10))
                                     (cv_backend_common_add_metadata (cv_backend_common_empty_metadata (cv$Num 0))
                                        (cv_snd (cv_snd cv10)));
                                 cv13 = cv_clos_annotate_compile cv12;
                                 cv14 =
                                   cv_APPEND cv11
                                     (cv$Pair
                                        (cv$Pair
                                           (cv$Pair (cv$Num 0)
                                              (cv$Pair (cv$Num 97)
                                                 (cv$Pair (cv$Num 102)
                                                    (cv$Pair (cv$Num 116)
                                                       (cv$Pair (cv$Num 101)
                                                          (cv$Pair (cv$Num 114)
                                                             (cv$Pair (cv$Num 32)
                                                                (cv$Pair (cv$Num 99)
                                                                   (cv$Pair (cv$Num 108)
                                                                      (cv$Pair (cv$Num 111)
                                                                         (cv$Pair (cv$Num 115)
                                                                            (cv$Pair (cv$Num 95)
                                                                               (cv$Pair (cv$Num 97)
                                                                                  (cv$Pair (cv$Num 110)
                                                                                     (cv$Pair (cv$Num 110)
                                                                                        (cv$Pair (cv$Num 111)
                                                                                           (cv$Pair (cv$Num 116)
                                                                                              (cv$Pair (cv$Num 97)
                                                                                                 (cv$Pair (cv$Num 116)
                                                                                                    (cv$Pair
                                                                                                       (cv$Num 101)
                                                                                                       (cv$Num 0)))))))))))))))))))))
                                           (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) cv13))) (cv$Num 0));
                                 cv15 =
                                   cv_if (cv_ispair cv1)
                                     (cv$Pair (cv_fst cv6)
                                        (cv$Pair
                                           (cv_clos_to_bvl_recordtype.config.seldef.next_loc
                                              (cv$Pair (cv_fst cv1)
                                                 (cv$Pair (cv_fst (cv_snd cv1))
                                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv1)))
                                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv1))))
                                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))
                                                             (cv$Pair
                                                                (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1))))))
                                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))))))))
                                           (cv$Pair (cv_fst (cv_snd (cv_snd cv1)))
                                              (cv$Pair (cv_fst cv8)
                                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))
                                                    (cv$Pair (cv$Pair (cv_fst (cv_snd cv10)) (cv_snd (cv_snd cv10)))
                                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1))))))))))))
                                     (cv$Num 0);
                                 cv16 =
                                   cv_MAP_lam_pair_CASE_lam_lam_pair_3
                                     (cv_toAList
                                        (cv_clos_to_bvl_init_code (cv_clos_to_bvl_recordtype.config.seldef.max_app cv15)))
                                     (cv$Pair
                                        (cv$Pair (cv$Num 0)
                                           (cv$Pair (cv$Num 98)
                                              (cv$Pair (cv$Num 118)
                                                 (cv$Pair (cv$Num 108)
                                                    (cv$Pair (cv$Num 95)
                                                       (cv$Pair (cv$Num 115)
                                                          (cv$Pair (cv$Num 116)
                                                             (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 98) (cv$Num 0))))))))))
                                        (cv$Pair (cv$Num 1) (cv$Num 0)));
                                 cv17 =
                                   cv$Pair
                                     (cv$Pair
                                        (cv_sub
                                           (cv_clos_to_bvl_num_stubs
                                              (cv_clos_to_bvl_recordtype.config.seldef.max_app cv15)) (cv$Num 2))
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
                                                                         (cv$Pair (cv$Num 99)
                                                                            (cv$Pair (cv$Num 101) (cv$Num 0)))))))))))
                                                 (cv$Pair (cv$Num 1) (cv$Num 0))))))
                                     (cv$Pair
                                        (cv$Pair
                                           (cv_sub
                                              (cv_clos_to_bvl_num_stubs
                                                 (cv_clos_to_bvl_recordtype.config.seldef.max_app cv15)) (cv$Num 1))
                                           (cv$Pair (cv$Num 0)
                                              (cv$Pair
                                                 (cv_clos_to_bvl_init_globals
                                                    (cv_clos_to_bvl_recordtype.config.seldef.max_app cv15)
                                                    (cv_add
                                                       (cv_clos_to_bvl_num_stubs
                                                          (cv_clos_to_bvl_recordtype.config.seldef.max_app cv15))
                                                       (cv_clos_to_bvl_recordtype.config.seldef.start cv15)))
                                                 (cv$Pair
                                                    (cv$Pair (cv$Num 0)
                                                       (cv$Pair (cv$Num 98)
                                                          (cv$Pair (cv$Num 118)
                                                             (cv$Pair (cv$Num 108)
                                                                (cv$Pair (cv$Num 95)
                                                                   (cv$Pair (cv$Num 105)
                                                                      (cv$Pair (cv$Num 110)
                                                                         (cv$Pair (cv$Num 105)
                                                                            (cv$Pair (cv$Num 116) (cv$Num 0))))))))))
                                                    (cv$Pair (cv$Num 1) (cv$Num 0)))))) (cv$Num 0));
                                 cv18 =
                                   cv_clos_to_bvl_compile_prog (cv_clos_to_bvl_recordtype.config.seldef.max_app cv15)
                                     cv13;
                                 cv19 = cv_APPEND (cv_APPEND cv16 cv17) cv18;
                                 cv20 =
                                   cv_APPEND cv14
                                     (cv$Pair
                                        (cv$Pair
                                           (cv$Pair (cv$Num 0)
                                              (cv$Pair (cv$Num 97)
                                                 (cv$Pair (cv$Num 102)
                                                    (cv$Pair (cv$Num 116)
                                                       (cv$Pair (cv$Num 101)
                                                          (cv$Pair (cv$Num 114)
                                                             (cv$Pair (cv$Num 32)
                                                                (cv$Pair (cv$Num 99)
                                                                   (cv$Pair (cv$Num 108)
                                                                      (cv$Pair (cv$Num 111)
                                                                         (cv$Pair (cv$Num 115)
                                                                            (cv$Pair (cv$Num 95)
                                                                               (cv$Pair (cv$Num 116)
                                                                                  (cv$Pair (cv$Num 111)
                                                                                     (cv$Pair (cv$Num 95)
                                                                                        (cv$Pair (cv$Num 98)
                                                                                           (cv$Pair (cv$Num 118)
                                                                                              (cv$Pair (cv$Num 108)
                                                                                                 (cv$Num 0)))))))))))))))))))
                                           (cv$Pair (cv$Num 3) cv19)) (cv$Num 0));
                                 cv21 =
                                   cv_if (cv_ispair cv15)
                                     (cv$Pair (cv_fst cv15)
                                        (cv$Pair
                                           (cv_sub
                                              (cv_clos_to_bvl_num_stubs
                                                 (cv_clos_to_bvl_recordtype.config.seldef.max_app
                                                    (cv$Pair (cv_fst cv15)
                                                       (cv$Pair (cv_fst (cv_snd cv15))
                                                          (cv$Pair (cv_fst (cv_snd (cv_snd cv15)))
                                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv15))))
                                                                (cv$Pair
                                                                   (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv15)))))
                                                                   (cv$Pair
                                                                      (cv_fst
                                                                         (cv_snd
                                                                            (cv_snd (cv_snd (cv_snd (cv_snd cv15))))))
                                                                      (cv_snd
                                                                         (cv_snd
                                                                            (cv_snd (cv_snd (cv_snd (cv_snd cv15))))))))))))))
                                              (cv$Num 1))
                                           (cv$Pair (cv_fst (cv_snd (cv_snd cv15)))
                                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv15))))
                                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv15)))))
                                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv15))))))
                                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv15))))))))))))
                                     (cv$Num 0);
                                 cv22 = cv_clos_to_bvl_code_sort cv19;
                                 cv23 =
                                   cv_if (cv_ispair (cv_fst (cv_snd cv0)))
                                     (cv$Pair (cv_fst (cv_fst (cv_snd cv0)))
                                        (cv$Pair cv21
                                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))
                                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))
                                                 (cv$Pair
                                                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))
                                                    (cv$Pair
                                                       (cv_fst
                                                          (cv_snd
                                                             (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))))
                                                       (cv$Pair
                                                          (cv_fst
                                                             (cv_snd
                                                                (cv_snd
                                                                   (cv_snd
                                                                      (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))))
                                                          (cv$Pair
                                                             (cv_fst
                                                                (cv_snd
                                                                   (cv_snd
                                                                      (cv_snd
                                                                         (cv_snd
                                                                            (cv_snd
                                                                               (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))))))
                                                             (cv$Pair
                                                                (cv_fst
                                                                   (cv_snd
                                                                      (cv_snd
                                                                         (cv_snd
                                                                            (cv_snd
                                                                               (cv_snd
                                                                                  (cv_snd
                                                                                     (cv_snd
                                                                                        (cv_snd (cv_fst (cv_snd cv0)))))))))))
                                                                (cv$Pair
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
                                                                                                 (cv_fst (cv_snd cv0))))))))))))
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
                                                                                                 (cv_fst (cv_snd cv0))))))))))))))))))))))
                                     (cv$Num 0)
                               in
                                 cv$Pair cv20 (cv$Pair cv23 cv22)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
            (cv$Num 0)) (cv$Num 0)) -/
def cv_backend_passes_to_bvl_all (cv_c : cv) (cv_p : cv) : cv :=
  let cv0 := cv_backend_passes_to_clos_all cv_c cv_p;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_snd cv0))
      (let cv1 := cv_backend_recordtype.config.seldef.clos_conf (cv_fst (cv_snd cv0));
      let cv2 :=
        cv_clos_mti_compile (cv_clos_to_bvl_recordtype.config.seldef.do_mti cv1)
          (cv_clos_to_bvl_recordtype.config.seldef.max_app cv1) (cv_snd (cv_snd cv0));
      let cv3 :=
        cv_APPEND (cv_fst cv0)
          (cv.Pair
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 97)
                  (cv.Pair (cv.Num 102)
                    (cv.Pair (cv.Num 116)
                      (cv.Pair (cv.Num 101)
                        (cv.Pair (cv.Num 114)
                          (cv.Pair (cv.Num 32)
                            (cv.Pair (cv.Num 99)
                              (cv.Pair (cv.Num 108)
                                (cv.Pair (cv.Num 111)
                                  (cv.Pair (cv.Num 115)
                                    (cv.Pair (cv.Num 95)
                                      (cv.Pair (cv.Num 109)
                                        (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 105) (cv.Num 0))))))))))))))))
              (cv.Pair (cv.Num 2) (cv.Pair cv2 (cv.Num 0))))
            (cv.Num 0));
      let cv4 := cv_add (cv_clos_to_bvl_recordtype.config.seldef.next_loc cv1) (cv_max (cv.Num 1) (cv_LENGTH cv2));
      let cv5 := cv_if (cv_lt (cv.Num 0) (cv_mod cv4 (cv.Num 2))) (cv_add cv4 (cv.Num 1)) cv4;
      let cv6 := cv_clos_number_renumber_code_locs_list cv5 cv2;
      cv_if (cv_ispair cv6)
        (let cv7 :=
          cv_APPEND cv3
            (cv.Pair
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 97)
                    (cv.Pair (cv.Num 102)
                      (cv.Pair (cv.Num 116)
                        (cv.Pair (cv.Num 101)
                          (cv.Pair (cv.Num 114)
                            (cv.Pair (cv.Num 32)
                              (cv.Pair (cv.Num 99)
                                (cv.Pair (cv.Num 108)
                                  (cv.Pair (cv.Num 111)
                                    (cv.Pair (cv.Num 115)
                                      (cv.Pair (cv.Num 95)
                                        (cv.Pair (cv.Num 110)
                                          (cv.Pair (cv.Num 117)
                                            (cv.Pair (cv.Num 109)
                                              (cv.Pair (cv.Num 98)
                                                (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 114) (cv.Num 0)))))))))))))))))))
                (cv.Pair (cv.Num 2) (cv.Pair (cv_snd cv6) (cv.Num 0))))
              (cv.Num 0));
        let cv8 := cv_clos_known_compile (cv_clos_to_bvl_recordtype.config.seldef.known_conf cv1) (cv_snd cv6);
        cv_if (cv_ispair cv8)
          (let cv9 :=
            cv_APPEND cv7
              (cv.Pair
                (cv.Pair
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 97)
                      (cv.Pair (cv.Num 102)
                        (cv.Pair (cv.Num 116)
                          (cv.Pair (cv.Num 101)
                            (cv.Pair (cv.Num 114)
                              (cv.Pair (cv.Num 32)
                                (cv.Pair (cv.Num 99)
                                  (cv.Pair (cv.Num 108)
                                    (cv.Pair (cv.Num 111)
                                      (cv.Pair (cv.Num 115)
                                        (cv.Pair (cv.Num 95)
                                          (cv.Pair (cv.Num 107)
                                            (cv.Pair (cv.Num 110)
                                              (cv.Pair (cv.Num 111)
                                                (cv.Pair (cv.Num 119) (cv.Pair (cv.Num 110) (cv.Num 0))))))))))))))))))
                  (cv.Pair (cv.Num 2) (cv.Pair (cv_snd cv8) (cv.Num 0))))
                (cv.Num 0));
          let cv10 := cv_clos_call_compile (cv_clos_to_bvl_recordtype.config.seldef.do_call cv1) (cv_snd cv8);
          cv_if (cv_ispair cv10)
            (cv_if (cv_ispair (cv_snd cv10))
              (let cv11 :=
                cv_APPEND cv9
                  (cv.Pair
                    (cv.Pair
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 97)
                          (cv.Pair (cv.Num 102)
                            (cv.Pair (cv.Num 116)
                              (cv.Pair (cv.Num 101)
                                (cv.Pair (cv.Num 114)
                                  (cv.Pair (cv.Num 32)
                                    (cv.Pair (cv.Num 99)
                                      (cv.Pair (cv.Num 108)
                                        (cv.Pair (cv.Num 111)
                                          (cv.Pair (cv.Num 115)
                                            (cv.Pair (cv.Num 95)
                                              (cv.Pair (cv.Num 99)
                                                (cv.Pair (cv.Num 97)
                                                  (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 108) (cv.Num 0)))))))))))))))))
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv_fst cv10)
                          (cv_backend_common_add_metadata (cv_backend_common_empty_metadata (cv.Num 0))
                            (cv_snd (cv_snd cv10))))))
                    (cv.Num 0));
              let cv12 :=
                cv_APPEND
                  (cv_clos_to_bvl_chain_exps (cv_clos_to_bvl_recordtype.config.seldef.next_loc cv1) (cv_fst cv10))
                  (cv_backend_common_add_metadata (cv_backend_common_empty_metadata (cv.Num 0)) (cv_snd (cv_snd cv10)));
              let cv13 := cv_clos_annotate_compile cv12;
              let cv14 :=
                cv_APPEND cv11
                  (cv.Pair
                    (cv.Pair
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 97)
                          (cv.Pair (cv.Num 102)
                            (cv.Pair (cv.Num 116)
                              (cv.Pair (cv.Num 101)
                                (cv.Pair (cv.Num 114)
                                  (cv.Pair (cv.Num 32)
                                    (cv.Pair (cv.Num 99)
                                      (cv.Pair (cv.Num 108)
                                        (cv.Pair (cv.Num 111)
                                          (cv.Pair (cv.Num 115)
                                            (cv.Pair (cv.Num 95)
                                              (cv.Pair (cv.Num 97)
                                                (cv.Pair (cv.Num 110)
                                                  (cv.Pair (cv.Num 110)
                                                    (cv.Pair (cv.Num 111)
                                                      (cv.Pair (cv.Num 116)
                                                        (cv.Pair (cv.Num 97)
                                                          (cv.Pair (cv.Num 116)
                                                            (cv.Pair (cv.Num 101) (cv.Num 0)))))))))))))))))))))
                      (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) cv13)))
                    (cv.Num 0));
              let cv15 :=
                cv_if (cv_ispair cv1)
                  (cv.Pair (cv_fst cv6)
                    (cv.Pair
                      (cv_clos_to_bvl_recordtype.config.seldef.next_loc
                        (cv.Pair (cv_fst cv1)
                          (cv.Pair (cv_fst (cv_snd cv1))
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv1)))
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv1))))
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1))))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))))))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv1)))
                        (cv.Pair (cv_fst cv8)
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))
                            (cv.Pair (cv.Pair (cv_fst (cv_snd cv10)) (cv_snd (cv_snd cv10)))
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1))))))))))))
                  (cv.Num 0);
              let cv16 :=
                cv_MAP_lam_pair_CASE_lam_lam_pair_3
                  (cv_toAList (cv_clos_to_bvl_init_code (cv_clos_to_bvl_recordtype.config.seldef.max_app cv15)))
                  (cv.Pair
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 98)
                        (cv.Pair (cv.Num 118)
                          (cv.Pair (cv.Num 108)
                            (cv.Pair (cv.Num 95)
                              (cv.Pair (cv.Num 115)
                                (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 98) (cv.Num 0))))))))))
                    (cv.Pair (cv.Num 1) (cv.Num 0)));
              let cv17 :=
                cv.Pair
                  (cv.Pair
                    (cv_sub (cv_clos_to_bvl_num_stubs (cv_clos_to_bvl_recordtype.config.seldef.max_app cv15))
                      (cv.Num 2))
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
                                        (cv.Pair (cv.Num 114)
                                          (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 101) (cv.Num 0)))))))))))
                          (cv.Pair (cv.Num 1) (cv.Num 0))))))
                  (cv.Pair
                    (cv.Pair
                      (cv_sub (cv_clos_to_bvl_num_stubs (cv_clos_to_bvl_recordtype.config.seldef.max_app cv15))
                        (cv.Num 1))
                      (cv.Pair (cv.Num 0)
                        (cv.Pair
                          (cv_clos_to_bvl_init_globals (cv_clos_to_bvl_recordtype.config.seldef.max_app cv15)
                            (cv_add (cv_clos_to_bvl_num_stubs (cv_clos_to_bvl_recordtype.config.seldef.max_app cv15))
                              (cv_clos_to_bvl_recordtype.config.seldef.start cv15)))
                          (cv.Pair
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Num 98)
                                (cv.Pair (cv.Num 118)
                                  (cv.Pair (cv.Num 108)
                                    (cv.Pair (cv.Num 95)
                                      (cv.Pair (cv.Num 105)
                                        (cv.Pair (cv.Num 110)
                                          (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 116) (cv.Num 0))))))))))
                            (cv.Pair (cv.Num 1) (cv.Num 0))))))
                    (cv.Num 0));
              let cv18 := cv_clos_to_bvl_compile_prog (cv_clos_to_bvl_recordtype.config.seldef.max_app cv15) cv13;
              let cv19 := cv_APPEND (cv_APPEND cv16 cv17) cv18;
              let cv20 :=
                cv_APPEND cv14
                  (cv.Pair
                    (cv.Pair
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 97)
                          (cv.Pair (cv.Num 102)
                            (cv.Pair (cv.Num 116)
                              (cv.Pair (cv.Num 101)
                                (cv.Pair (cv.Num 114)
                                  (cv.Pair (cv.Num 32)
                                    (cv.Pair (cv.Num 99)
                                      (cv.Pair (cv.Num 108)
                                        (cv.Pair (cv.Num 111)
                                          (cv.Pair (cv.Num 115)
                                            (cv.Pair (cv.Num 95)
                                              (cv.Pair (cv.Num 116)
                                                (cv.Pair (cv.Num 111)
                                                  (cv.Pair (cv.Num 95)
                                                    (cv.Pair (cv.Num 98)
                                                      (cv.Pair (cv.Num 118)
                                                        (cv.Pair (cv.Num 108) (cv.Num 0)))))))))))))))))))
                      (cv.Pair (cv.Num 3) cv19))
                    (cv.Num 0));
              let cv21 :=
                cv_if (cv_ispair cv15)
                  (cv.Pair (cv_fst cv15)
                    (cv.Pair
                      (cv_sub
                        (cv_clos_to_bvl_num_stubs
                          (cv_clos_to_bvl_recordtype.config.seldef.max_app
                            (cv.Pair (cv_fst cv15)
                              (cv.Pair (cv_fst (cv_snd cv15))
                                (cv.Pair (cv_fst (cv_snd (cv_snd cv15)))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv15))))
                                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv15)))))
                                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv15))))))
                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv15))))))))))))))
                        (cv.Num 1))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv15)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv15))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv15)))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv15))))))
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv15))))))))))))
                  (cv.Num 0);
              let cv22 := cv_clos_to_bvl_code_sort cv19;
              let cv23 :=
                cv_if (cv_ispair (cv_fst (cv_snd cv0)))
                  (cv.Pair (cv_fst (cv_fst (cv_snd cv0)))
                    (cv.Pair cv21
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))))
                              (cv.Pair
                                (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))))
                                (cv.Pair
                                  (cv_fst
                                    (cv_snd
                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))))))
                                  (cv.Pair
                                    (cv_fst
                                      (cv_snd
                                        (cv_snd
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))))))
                                    (cv.Pair
                                      (cv_fst
                                        (cv_snd
                                          (cv_snd
                                            (cv_snd
                                              (cv_snd
                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))))))))
                                      (cv_snd
                                        (cv_snd
                                          (cv_snd
                                            (cv_snd
                                              (cv_snd
                                                (cv_snd
                                                  (cv_snd
                                                    (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))))))))))))))))))
                  (cv.Num 0);
              cv.Pair cv20 (cv.Pair cv23 cv22))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_c cv_p.
    cv_backend_passes_to_bvi_all cv_c cv_p =
    (let
       cv0 = cv_backend_passes_to_bvl_all cv_c cv_p
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_snd cv0))
            (let
               cv1 =
                 cv_clos_to_bvl_recordtype.config.seldef.start
                   (cv_backend_recordtype.config.seldef.clos_conf (cv_fst (cv_snd cv0)));
               cv2 = cv_backend_recordtype.config.seldef.bvl_conf (cv_fst (cv_snd cv0));
               cv3 = cv_bvl_to_bvi_recordtype.config.seldef.inline_size_limit cv2;
               cv4 = cv_bvl_to_bvi_recordtype.config.seldef.split_main_at_seq cv2;
               cv5 = cv_bvl_to_bvi_recordtype.config.seldef.exp_cut cv2;
               cv6 = cv_bvl_inline_tick_compile_prog cv3 (cv$Num 0) (cv_snd (cv_snd cv0))
             in
               cv_if (cv_ispair cv6)
                 (let
                    cv7 = cv_MAP_lam_pair_CASE_lam_lam_pair_7 (cv_snd cv6);
                    cv8 =
                      cv_APPEND (cv_fst cv0)
                        (cv$Pair
                           (cv$Pair
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 97)
                                    (cv$Pair (cv$Num 102)
                                       (cv$Pair (cv$Num 116)
                                          (cv$Pair (cv$Num 101)
                                             (cv$Pair (cv$Num 114)
                                                (cv$Pair (cv$Num 32)
                                                   (cv$Pair (cv$Num 98)
                                                      (cv$Pair (cv$Num 118)
                                                         (cv$Pair (cv$Num 108)
                                                            (cv$Pair (cv$Num 95)
                                                               (cv$Pair (cv$Num 105)
                                                                  (cv$Pair (cv$Num 110)
                                                                     (cv$Pair (cv$Num 108)
                                                                        (cv$Pair (cv$Num 105)
                                                                           (cv$Pair (cv$Num 110)
                                                                              (cv$Pair (cv$Num 101)
                                                                                 (cv$Pair (cv$Num 32)
                                                                                    (cv$Pair (cv$Num 97)
                                                                                       (cv$Pair (cv$Num 110)
                                                                                          (cv$Pair (cv$Num 100)
                                                                                             (cv$Pair (cv$Num 32)
                                                                                                (cv$Pair (cv$Num 114)
                                                                                                   (cv$Pair (cv$Num 101)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 109)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 111)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  118)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     101)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        95)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           116)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              105)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 99)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    107)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       115)
                                                                                                                                    (cv$Num
                                                                                                                                       0)))))))))))))))))))))))))))))))))))
                              (cv$Pair (cv$Num 3) cv7)) (cv$Num 0));
                    cv9 = cv_MAP_lam_pair_CASE_lam_lam_pair_8 cv7;
                    cv10 =
                      cv_APPEND cv8
                        (cv$Pair
                           (cv$Pair
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 97)
                                    (cv$Pair (cv$Num 102)
                                       (cv$Pair (cv$Num 116)
                                          (cv$Pair (cv$Num 101)
                                             (cv$Pair (cv$Num 114)
                                                (cv$Pair (cv$Num 32)
                                                   (cv$Pair (cv$Num 108)
                                                      (cv$Pair (cv$Num 101)
                                                         (cv$Pair (cv$Num 116)
                                                            (cv$Pair (cv$Num 95)
                                                               (cv$Pair (cv$Num 111)
                                                                  (cv$Pair (cv$Num 112)
                                                                     (cv$Pair (cv$Num 95)
                                                                        (cv$Pair (cv$Num 115)
                                                                           (cv$Pair (cv$Num 105)
                                                                              (cv$Pair (cv$Num 110)
                                                                                 (cv$Pair (cv$Num 103) (cv$Num 0)))))))))))))))))))
                              (cv$Pair (cv$Num 3) cv9)) (cv$Num 0));
                    cv11 = cv_MAP_lam_pair_CASE_lam_lam_pair_9 cv9 cv5 cv4;
                    cv12 =
                      cv_APPEND cv10
                        (cv$Pair
                           (cv$Pair
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 97)
                                    (cv$Pair (cv$Num 102)
                                       (cv$Pair (cv$Num 116)
                                          (cv$Pair (cv$Num 101)
                                             (cv$Pair (cv$Num 114)
                                                (cv$Pair (cv$Num 32)
                                                   (cv$Pair (cv$Num 98)
                                                      (cv$Pair (cv$Num 118)
                                                         (cv$Pair (cv$Num 108)
                                                            (cv$Pair (cv$Num 95)
                                                               (cv$Pair (cv$Num 104)
                                                                  (cv$Pair (cv$Num 97)
                                                                     (cv$Pair (cv$Num 110)
                                                                        (cv$Pair (cv$Num 100)
                                                                           (cv$Pair (cv$Num 108)
                                                                              (cv$Pair (cv$Num 101) (cv$Num 0))))))))))))))))))
                              (cv$Pair (cv$Num 3) cv11)) (cv$Num 0));
                    cv13 = cv_bvl_to_bvi_compile_prog cv1 (cv$Num 0) cv11
                  in
                    cv_if (cv_ispair cv13)
                      (cv_if (cv_ispair (cv_snd cv13))
                         (let
                            cv14 =
                              cv_bvi_tailrec_compile_prog (cv_bvl_to_bvi_recordtype.config.seldef.do_tailrec cv2)
                                (cv$Num 82) (cv_fst (cv_snd cv13))
                          in
                            cv_if (cv_ispair cv14)
                              (let
                                 cv15 =
                                   cv_bvi_tmc_compile_prog (cv_bvl_to_bvi_recordtype.config.seldef.do_tmc cv2)
                                     (cv$Num 83) (cv_snd cv14)
                               in
                                 cv_if (cv_ispair cv15)
                                   (let
                                      cv16 = cv_bvi_inline_compile_prog (cv_snd cv15)
                                    in
                                      cv_if (cv_ispair cv16)
                                        (let
                                           cv17 =
                                             cv$Pair (cv_fst cv13)
                                               (cv$Pair (cv_snd cv16)
                                                  (cv$Pair (cv_fst cv6)
                                                     (cv$Pair (cv_fst cv16)
                                                        (cv$Pair (cv_snd (cv_snd cv13))
                                                           (cv$Pair (cv_fst cv14) (cv_fst cv15))))))
                                         in
                                           cv_if (cv_ispair cv17)
                                             (cv_if (cv_ispair (cv_snd cv17))
                                                (cv_if (cv_ispair (cv_snd (cv_snd cv17)))
                                                   (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv17))))
                                                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv17)))))
                                                         (cv_if
                                                            (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv17))))))
                                                            (let
                                                               cv18 =
                                                                 cv_APPEND cv12
                                                                   (cv$Pair
                                                                      (cv$Pair
                                                                         (cv$Pair (cv$Num 0)
                                                                            (cv$Pair (cv$Num 97)
                                                                               (cv$Pair (cv$Num 102)
                                                                                  (cv$Pair (cv$Num 116)
                                                                                     (cv$Pair (cv$Num 101)
                                                                                        (cv$Pair (cv$Num 114)
                                                                                           (cv$Pair (cv$Num 32)
                                                                                              (cv$Pair (cv$Num 98)
                                                                                                 (cv$Pair (cv$Num 118)
                                                                                                    (cv$Pair
                                                                                                       (cv$Num 108)
                                                                                                       (cv$Pair
                                                                                                          (cv$Num 95)
                                                                                                          (cv$Pair
                                                                                                             (cv$Num 116)
                                                                                                             (cv$Pair
                                                                                                                (cv$Num
                                                                                                                   111)
                                                                                                                (cv$Pair
                                                                                                                   (cv$Num
                                                                                                                      95)
                                                                                                                   (cv$Pair
                                                                                                                      (cv$Num
                                                                                                                         98)
                                                                                                                      (cv$Pair
                                                                                                                         (cv$Num
                                                                                                                            118)
                                                                                                                         (cv$Pair
                                                                                                                            (cv$Num
                                                                                                                               105)
                                                                                                                            (cv$Num
                                                                                                                               0))))))))))))))))))
                                                                         (cv$Pair (cv$Num 4) (cv_fst (cv_snd cv13))))
                                                                      (cv$Num 0));
                                                               cv19 =
                                                                 cv_APPEND cv18
                                                                   (cv$Pair
                                                                      (cv$Pair
                                                                         (cv$Pair (cv$Num 0)
                                                                            (cv$Pair (cv$Num 97)
                                                                               (cv$Pair (cv$Num 102)
                                                                                  (cv$Pair (cv$Num 116)
                                                                                     (cv$Pair (cv$Num 101)
                                                                                        (cv$Pair (cv$Num 114)
                                                                                           (cv$Pair (cv$Num 32)
                                                                                              (cv$Pair (cv$Num 98)
                                                                                                 (cv$Pair (cv$Num 118)
                                                                                                    (cv$Pair
                                                                                                       (cv$Num 105)
                                                                                                       (cv$Pair
                                                                                                          (cv$Num 95)
                                                                                                          (cv$Pair
                                                                                                             (cv$Num 116)
                                                                                                             (cv$Pair
                                                                                                                (cv$Num
                                                                                                                   97)
                                                                                                                (cv$Pair
                                                                                                                   (cv$Num
                                                                                                                      105)
                                                                                                                   (cv$Pair
                                                                                                                      (cv$Num
                                                                                                                         108)
                                                                                                                      (cv$Pair
                                                                                                                         (cv$Num
                                                                                                                            114)
                                                                                                                         (cv$Pair
                                                                                                                            (cv$Num
                                                                                                                               101)
                                                                                                                            (cv$Pair
                                                                                                                               (cv$Num
                                                                                                                                  99)
                                                                                                                               (cv$Num
                                                                                                                                  0)))))))))))))))))))
                                                                         (cv$Pair (cv$Num 4) (cv_snd cv14))) (cv$Num 0));
                                                               cv20 =
                                                                 cv_APPEND cv19
                                                                   (cv$Pair
                                                                      (cv$Pair
                                                                         (cv$Pair (cv$Num 0)
                                                                            (cv$Pair (cv$Num 97)
                                                                               (cv$Pair (cv$Num 102)
                                                                                  (cv$Pair (cv$Num 116)
                                                                                     (cv$Pair (cv$Num 101)
                                                                                        (cv$Pair (cv$Num 114)
                                                                                           (cv$Pair (cv$Num 32)
                                                                                              (cv$Pair (cv$Num 98)
                                                                                                 (cv$Pair (cv$Num 118)
                                                                                                    (cv$Pair
                                                                                                       (cv$Num 105)
                                                                                                       (cv$Pair
                                                                                                          (cv$Num 95)
                                                                                                          (cv$Pair
                                                                                                             (cv$Num 116)
                                                                                                             (cv$Pair
                                                                                                                (cv$Num
                                                                                                                   109)
                                                                                                                (cv$Pair
                                                                                                                   (cv$Num
                                                                                                                      99)
                                                                                                                   (cv$Num
                                                                                                                      0)))))))))))))))
                                                                         (cv$Pair (cv$Num 4) (cv_snd cv15))) (cv$Num 0));
                                                               cv21 =
                                                                 cv_APPEND cv20
                                                                   (cv$Pair
                                                                      (cv$Pair
                                                                         (cv$Pair (cv$Num 0)
                                                                            (cv$Pair (cv$Num 97)
                                                                               (cv$Pair (cv$Num 102)
                                                                                  (cv$Pair (cv$Num 116)
                                                                                     (cv$Pair (cv$Num 101)
                                                                                        (cv$Pair (cv$Num 114)
                                                                                           (cv$Pair (cv$Num 32)
                                                                                              (cv$Pair (cv$Num 98)
                                                                                                 (cv$Pair (cv$Num 118)
                                                                                                    (cv$Pair
                                                                                                       (cv$Num 105)
                                                                                                       (cv$Pair
                                                                                                          (cv$Num 95)
                                                                                                          (cv$Pair
                                                                                                             (cv$Num 105)
                                                                                                             (cv$Pair
                                                                                                                (cv$Num
                                                                                                                   110)
                                                                                                                (cv$Pair
                                                                                                                   (cv$Num
                                                                                                                      108)
                                                                                                                   (cv$Pair
                                                                                                                      (cv$Num
                                                                                                                         105)
                                                                                                                      (cv$Pair
                                                                                                                         (cv$Num
                                                                                                                            110)
                                                                                                                         (cv$Pair
                                                                                                                            (cv$Num
                                                                                                                               101)
                                                                                                                            (cv$Num
                                                                                                                               0))))))))))))))))))
                                                                         (cv$Pair (cv$Num 4) (cv_snd cv16))) (cv$Num 0));
                                                               cv22 =
                                                                 cv_if (cv_ispair (cv_fst (cv_snd cv0)))
                                                                   (cv$Pair (cv_fst (cv_fst (cv_snd cv0)))
                                                                      (cv$Pair
                                                                         (cv_if
                                                                            (cv_ispair
                                                                               (cv_fst (cv_snd (cv_fst (cv_snd cv0)))))
                                                                            (cv$Pair
                                                                               (cv_fst
                                                                                  (cv_fst (cv_snd (cv_fst (cv_snd cv0)))))
                                                                               (cv$Pair (cv_fst cv17)
                                                                                  (cv$Pair
                                                                                     (cv_fst
                                                                                        (cv_snd
                                                                                           (cv_snd
                                                                                              (cv_fst
                                                                                                 (cv_snd
                                                                                                    (cv_fst (cv_snd cv0)))))))
                                                                                     (cv$Pair
                                                                                        (cv_fst
                                                                                           (cv_snd
                                                                                              (cv_snd
                                                                                                 (cv_snd
                                                                                                    (cv_fst
                                                                                                       (cv_snd
                                                                                                          (cv_fst
                                                                                                             (cv_snd cv0))))))))
                                                                                        (cv$Pair
                                                                                           (cv_fst
                                                                                              (cv_snd
                                                                                                 (cv_snd
                                                                                                    (cv_snd
                                                                                                       (cv_snd
                                                                                                          (cv_fst
                                                                                                             (cv_snd
                                                                                                                (cv_fst
                                                                                                                   (cv_snd
                                                                                                                      cv0)))))))))
                                                                                           (cv$Pair
                                                                                              (cv_fst
                                                                                                 (cv_snd
                                                                                                    (cv_snd
                                                                                                       (cv_snd
                                                                                                          (cv_snd
                                                                                                             (cv_snd
                                                                                                                (cv_fst
                                                                                                                   (cv_snd
                                                                                                                      (cv_fst
                                                                                                                         (cv_snd
                                                                                                                            cv0))))))))))
                                                                                              (cv_snd
                                                                                                 (cv_snd
                                                                                                    (cv_snd
                                                                                                       (cv_snd
                                                                                                          (cv_snd
                                                                                                             (cv_snd
                                                                                                                (cv_fst
                                                                                                                   (cv_snd
                                                                                                                      (cv_fst
                                                                                                                         (cv_snd
                                                                                                                            cv0))))))))))))))))
                                                                            (cv$Num 0))
                                                                         (cv$Pair
                                                                            (cv_fst
                                                                               (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))
                                                                            (cv$Pair
                                                                               (cv_fst
                                                                                  (cv_snd
                                                                                     (cv_snd
                                                                                        (cv_snd (cv_fst (cv_snd cv0))))))
                                                                               (cv$Pair
                                                                                  (cv_fst
                                                                                     (cv_snd
                                                                                        (cv_snd
                                                                                           (cv_snd
                                                                                              (cv_snd
                                                                                                 (cv_fst (cv_snd cv0)))))))
                                                                                  (cv$Pair
                                                                                     (cv_fst
                                                                                        (cv_snd
                                                                                           (cv_snd
                                                                                              (cv_snd
                                                                                                 (cv_snd
                                                                                                    (cv_snd
                                                                                                       (cv_fst
                                                                                                          (cv_snd cv0))))))))
                                                                                     (cv$Pair
                                                                                        (cv_fst
                                                                                           (cv_snd
                                                                                              (cv_snd
                                                                                                 (cv_snd
                                                                                                    (cv_snd
                                                                                                       (cv_snd
                                                                                                          (cv_snd
                                                                                                             (cv_fst
                                                                                                                (cv_snd
                                                                                                                   cv0)))))))))
                                                                                        (cv$Pair
                                                                                           (cv_fst
                                                                                              (cv_snd
                                                                                                 (cv_snd
                                                                                                    (cv_snd
                                                                                                       (cv_snd
                                                                                                          (cv_snd
                                                                                                             (cv_snd
                                                                                                                (cv_snd
                                                                                                                   (cv_fst
                                                                                                                      (cv_snd
                                                                                                                         cv0))))))))))
                                                                                           (cv$Pair
                                                                                              (cv_fst
                                                                                                 (cv_snd
                                                                                                    (cv_snd
                                                                                                       (cv_snd
                                                                                                          (cv_snd
                                                                                                             (cv_snd
                                                                                                                (cv_snd
                                                                                                                   (cv_snd
                                                                                                                      (cv_snd
                                                                                                                         (cv_fst
                                                                                                                            (cv_snd
                                                                                                                               cv0)))))))))))
                                                                                              (cv$Pair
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
                                                                                                                               (cv_fst
                                                                                                                                  (cv_snd
                                                                                                                                     cv0))))))))))))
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
                                                                                                                               (cv_fst
                                                                                                                                  (cv_snd
                                                                                                                                     cv0))))))))))))))))))))))
                                                                   (cv$Num 0);
                                                               cv23 =
                                                                 cv_if (cv_ispair cv22)
                                                                   (cv$Pair (cv_fst cv22)
                                                                      (cv$Pair (cv_fst (cv_snd cv22))
                                                                         (cv$Pair
                                                                            (cv_if
                                                                               (cv_ispair
                                                                                  (cv_fst (cv_snd (cv_snd cv22))))
                                                                               (cv$Pair
                                                                                  (cv_fst
                                                                                     (cv_fst (cv_snd (cv_snd cv22))))
                                                                                  (cv$Pair
                                                                                     (cv_fst
                                                                                        (cv_snd
                                                                                           (cv_fst
                                                                                              (cv_snd (cv_snd cv22)))))
                                                                                     (cv$Pair
                                                                                        (cv_fst
                                                                                           (cv_snd
                                                                                              (cv_snd
                                                                                                 (cv_fst
                                                                                                    (cv_snd
                                                                                                       (cv_snd cv22))))))
                                                                                        (cv$Pair
                                                                                           (cv_fst
                                                                                              (cv_snd
                                                                                                 (cv_snd
                                                                                                    (cv_snd
                                                                                                       (cv_snd cv17)))))
                                                                                           (cv$Pair
                                                                                              (cv_fst
                                                                                                 (cv_snd
                                                                                                    (cv_snd
                                                                                                       (cv_snd
                                                                                                          (cv_snd
                                                                                                             (cv_snd
                                                                                                                cv17))))))
                                                                                              (cv$Pair
                                                                                                 (cv_snd
                                                                                                    (cv_snd
                                                                                                       (cv_snd
                                                                                                          (cv_snd
                                                                                                             (cv_snd
                                                                                                                (cv_snd
                                                                                                                   cv17))))))
                                                                                                 (cv$Pair
                                                                                                    (cv_fst
                                                                                                       (cv_snd
                                                                                                          (cv_snd
                                                                                                             (cv_snd
                                                                                                                (cv_snd
                                                                                                                   (cv_snd
                                                                                                                      (cv_snd
                                                                                                                         (cv_fst
                                                                                                                            (cv_snd
                                                                                                                               (cv_snd
                                                                                                                                  cv22))))))))))
                                                                                                    (cv$Pair
                                                                                                       (cv_fst
                                                                                                          (cv_snd
                                                                                                             (cv_snd
                                                                                                                (cv_snd
                                                                                                                   (cv_snd
                                                                                                                      (cv_snd
                                                                                                                         (cv_snd
                                                                                                                            (cv_snd
                                                                                                                               (cv_fst
                                                                                                                                  (cv_snd
                                                                                                                                     (cv_snd
                                                                                                                                        cv22)))))))))))
                                                                                                       (cv$Pair
                                                                                                          (cv_fst
                                                                                                             (cv_snd
                                                                                                                (cv_snd
                                                                                                                   cv17)))
                                                                                                          (cv_fst
                                                                                                             (cv_snd
                                                                                                                (cv_snd
                                                                                                                   (cv_snd
                                                                                                                      cv17)))))))))))))
                                                                               (cv$Num 0))
                                                                            (cv$Pair
                                                                               (cv_fst (cv_snd (cv_snd (cv_snd cv22))))
                                                                               (cv$Pair
                                                                                  (cv_fst
                                                                                     (cv_snd
                                                                                        (cv_snd (cv_snd (cv_snd cv22)))))
                                                                                  (cv$Pair
                                                                                     (cv_fst
                                                                                        (cv_snd
                                                                                           (cv_snd
                                                                                              (cv_snd
                                                                                                 (cv_snd (cv_snd cv22))))))
                                                                                     (cv$Pair
                                                                                        (cv_fst
                                                                                           (cv_snd
                                                                                              (cv_snd
                                                                                                 (cv_snd
                                                                                                    (cv_snd
                                                                                                       (cv_snd
                                                                                                          (cv_snd cv22)))))))
                                                                                        (cv$Pair
                                                                                           (cv_fst
                                                                                              (cv_snd
                                                                                                 (cv_snd
                                                                                                    (cv_snd
                                                                                                       (cv_snd
                                                                                                          (cv_snd
                                                                                                             (cv_snd
                                                                                                                (cv_snd
                                                                                                                   cv22))))))))
                                                                                           (cv$Pair
                                                                                              (cv_fst
                                                                                                 (cv_snd
                                                                                                    (cv_snd
                                                                                                       (cv_snd
                                                                                                          (cv_snd
                                                                                                             (cv_snd
                                                                                                                (cv_snd
                                                                                                                   (cv_snd
                                                                                                                      (cv_snd
                                                                                                                         cv22)))))))))
                                                                                              (cv$Pair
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
                                                                                                                               cv22))))))))))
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
                                                                                                                               cv22))))))))))))))))))))
                                                                   (cv$Num 0)
                                                             in
                                                               cv$Pair cv21 (cv$Pair cv23 (cv_fst (cv_snd cv17))))
                                                            (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                                             (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                 (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) -/
def cv_backend_passes_to_bvi_all (cv_c : cv) (cv_p : cv) : cv :=
  let cv0 := cv_backend_passes_to_bvl_all cv_c cv_p;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_snd cv0))
      (let cv1 :=
        cv_clos_to_bvl_recordtype.config.seldef.start
          (cv_backend_recordtype.config.seldef.clos_conf (cv_fst (cv_snd cv0)));
      let cv2 := cv_backend_recordtype.config.seldef.bvl_conf (cv_fst (cv_snd cv0));
      let cv3 := cv_bvl_to_bvi_recordtype.config.seldef.inline_size_limit cv2;
      let cv4 := cv_bvl_to_bvi_recordtype.config.seldef.split_main_at_seq cv2;
      let cv5 := cv_bvl_to_bvi_recordtype.config.seldef.exp_cut cv2;
      let cv6 := cv_bvl_inline_tick_compile_prog cv3 (cv.Num 0) (cv_snd (cv_snd cv0));
      cv_if (cv_ispair cv6)
        (let cv7 := cv_MAP_lam_pair_CASE_lam_lam_pair_7 (cv_snd cv6);
        let cv8 :=
          cv_APPEND (cv_fst cv0)
            (cv.Pair
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 97)
                    (cv.Pair (cv.Num 102)
                      (cv.Pair (cv.Num 116)
                        (cv.Pair (cv.Num 101)
                          (cv.Pair (cv.Num 114)
                            (cv.Pair (cv.Num 32)
                              (cv.Pair (cv.Num 98)
                                (cv.Pair (cv.Num 118)
                                  (cv.Pair (cv.Num 108)
                                    (cv.Pair (cv.Num 95)
                                      (cv.Pair (cv.Num 105)
                                        (cv.Pair (cv.Num 110)
                                          (cv.Pair (cv.Num 108)
                                            (cv.Pair (cv.Num 105)
                                              (cv.Pair (cv.Num 110)
                                                (cv.Pair (cv.Num 101)
                                                  (cv.Pair (cv.Num 32)
                                                    (cv.Pair (cv.Num 97)
                                                      (cv.Pair (cv.Num 110)
                                                        (cv.Pair (cv.Num 100)
                                                          (cv.Pair (cv.Num 32)
                                                            (cv.Pair (cv.Num 114)
                                                              (cv.Pair (cv.Num 101)
                                                                (cv.Pair (cv.Num 109)
                                                                  (cv.Pair (cv.Num 111)
                                                                    (cv.Pair (cv.Num 118)
                                                                      (cv.Pair (cv.Num 101)
                                                                        (cv.Pair (cv.Num 95)
                                                                          (cv.Pair (cv.Num 116)
                                                                            (cv.Pair (cv.Num 105)
                                                                              (cv.Pair (cv.Num 99)
                                                                                (cv.Pair (cv.Num 107)
                                                                                  (cv.Pair (cv.Num 115)
                                                                                    (cv.Num
                                                                                      0)))))))))))))))))))))))))))))))))))
                (cv.Pair (cv.Num 3) cv7))
              (cv.Num 0));
        let cv9 := cv_MAP_lam_pair_CASE_lam_lam_pair_8 cv7;
        let cv10 :=
          cv_APPEND cv8
            (cv.Pair
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 97)
                    (cv.Pair (cv.Num 102)
                      (cv.Pair (cv.Num 116)
                        (cv.Pair (cv.Num 101)
                          (cv.Pair (cv.Num 114)
                            (cv.Pair (cv.Num 32)
                              (cv.Pair (cv.Num 108)
                                (cv.Pair (cv.Num 101)
                                  (cv.Pair (cv.Num 116)
                                    (cv.Pair (cv.Num 95)
                                      (cv.Pair (cv.Num 111)
                                        (cv.Pair (cv.Num 112)
                                          (cv.Pair (cv.Num 95)
                                            (cv.Pair (cv.Num 115)
                                              (cv.Pair (cv.Num 105)
                                                (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 103) (cv.Num 0)))))))))))))))))))
                (cv.Pair (cv.Num 3) cv9))
              (cv.Num 0));
        let cv11 := cv_MAP_lam_pair_CASE_lam_lam_pair_9 cv9 cv5 cv4;
        let cv12 :=
          cv_APPEND cv10
            (cv.Pair
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 97)
                    (cv.Pair (cv.Num 102)
                      (cv.Pair (cv.Num 116)
                        (cv.Pair (cv.Num 101)
                          (cv.Pair (cv.Num 114)
                            (cv.Pair (cv.Num 32)
                              (cv.Pair (cv.Num 98)
                                (cv.Pair (cv.Num 118)
                                  (cv.Pair (cv.Num 108)
                                    (cv.Pair (cv.Num 95)
                                      (cv.Pair (cv.Num 104)
                                        (cv.Pair (cv.Num 97)
                                          (cv.Pair (cv.Num 110)
                                            (cv.Pair (cv.Num 100)
                                              (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))))))))))
                (cv.Pair (cv.Num 3) cv11))
              (cv.Num 0));
        let cv13 := cv_bvl_to_bvi_compile_prog cv1 (cv.Num 0) cv11;
        cv_if (cv_ispair cv13)
          (cv_if (cv_ispair (cv_snd cv13))
            (let cv14 :=
              cv_bvi_tailrec_compile_prog (cv_bvl_to_bvi_recordtype.config.seldef.do_tailrec cv2) (cv.Num 82)
                (cv_fst (cv_snd cv13));
            cv_if (cv_ispair cv14)
              (let cv15 :=
                cv_bvi_tmc_compile_prog (cv_bvl_to_bvi_recordtype.config.seldef.do_tmc cv2) (cv.Num 83) (cv_snd cv14);
              cv_if (cv_ispair cv15)
                (let cv16 := cv_bvi_inline_compile_prog (cv_snd cv15);
                cv_if (cv_ispair cv16)
                  (let cv17 :=
                    cv.Pair (cv_fst cv13)
                      (cv.Pair (cv_snd cv16)
                        (cv.Pair (cv_fst cv6)
                          (cv.Pair (cv_fst cv16)
                            (cv.Pair (cv_snd (cv_snd cv13)) (cv.Pair (cv_fst cv14) (cv_fst cv15))))));
                  cv_if (cv_ispair cv17)
                    (cv_if (cv_ispair (cv_snd cv17))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv17)))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv17))))
                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv17)))))
                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv17))))))
                              (let cv18 :=
                                cv_APPEND cv12
                                  (cv.Pair
                                    (cv.Pair
                                      (cv.Pair (cv.Num 0)
                                        (cv.Pair (cv.Num 97)
                                          (cv.Pair (cv.Num 102)
                                            (cv.Pair (cv.Num 116)
                                              (cv.Pair (cv.Num 101)
                                                (cv.Pair (cv.Num 114)
                                                  (cv.Pair (cv.Num 32)
                                                    (cv.Pair (cv.Num 98)
                                                      (cv.Pair (cv.Num 118)
                                                        (cv.Pair (cv.Num 108)
                                                          (cv.Pair (cv.Num 95)
                                                            (cv.Pair (cv.Num 116)
                                                              (cv.Pair (cv.Num 111)
                                                                (cv.Pair (cv.Num 95)
                                                                  (cv.Pair (cv.Num 98)
                                                                    (cv.Pair (cv.Num 118)
                                                                      (cv.Pair (cv.Num 105) (cv.Num 0))))))))))))))))))
                                      (cv.Pair (cv.Num 4) (cv_fst (cv_snd cv13))))
                                    (cv.Num 0));
                              let cv19 :=
                                cv_APPEND cv18
                                  (cv.Pair
                                    (cv.Pair
                                      (cv.Pair (cv.Num 0)
                                        (cv.Pair (cv.Num 97)
                                          (cv.Pair (cv.Num 102)
                                            (cv.Pair (cv.Num 116)
                                              (cv.Pair (cv.Num 101)
                                                (cv.Pair (cv.Num 114)
                                                  (cv.Pair (cv.Num 32)
                                                    (cv.Pair (cv.Num 98)
                                                      (cv.Pair (cv.Num 118)
                                                        (cv.Pair (cv.Num 105)
                                                          (cv.Pair (cv.Num 95)
                                                            (cv.Pair (cv.Num 116)
                                                              (cv.Pair (cv.Num 97)
                                                                (cv.Pair (cv.Num 105)
                                                                  (cv.Pair (cv.Num 108)
                                                                    (cv.Pair (cv.Num 114)
                                                                      (cv.Pair (cv.Num 101)
                                                                        (cv.Pair (cv.Num 99)
                                                                          (cv.Num 0)))))))))))))))))))
                                      (cv.Pair (cv.Num 4) (cv_snd cv14)))
                                    (cv.Num 0));
                              let cv20 :=
                                cv_APPEND cv19
                                  (cv.Pair
                                    (cv.Pair
                                      (cv.Pair (cv.Num 0)
                                        (cv.Pair (cv.Num 97)
                                          (cv.Pair (cv.Num 102)
                                            (cv.Pair (cv.Num 116)
                                              (cv.Pair (cv.Num 101)
                                                (cv.Pair (cv.Num 114)
                                                  (cv.Pair (cv.Num 32)
                                                    (cv.Pair (cv.Num 98)
                                                      (cv.Pair (cv.Num 118)
                                                        (cv.Pair (cv.Num 105)
                                                          (cv.Pair (cv.Num 95)
                                                            (cv.Pair (cv.Num 116)
                                                              (cv.Pair (cv.Num 109)
                                                                (cv.Pair (cv.Num 99) (cv.Num 0)))))))))))))))
                                      (cv.Pair (cv.Num 4) (cv_snd cv15)))
                                    (cv.Num 0));
                              let cv21 :=
                                cv_APPEND cv20
                                  (cv.Pair
                                    (cv.Pair
                                      (cv.Pair (cv.Num 0)
                                        (cv.Pair (cv.Num 97)
                                          (cv.Pair (cv.Num 102)
                                            (cv.Pair (cv.Num 116)
                                              (cv.Pair (cv.Num 101)
                                                (cv.Pair (cv.Num 114)
                                                  (cv.Pair (cv.Num 32)
                                                    (cv.Pair (cv.Num 98)
                                                      (cv.Pair (cv.Num 118)
                                                        (cv.Pair (cv.Num 105)
                                                          (cv.Pair (cv.Num 95)
                                                            (cv.Pair (cv.Num 105)
                                                              (cv.Pair (cv.Num 110)
                                                                (cv.Pair (cv.Num 108)
                                                                  (cv.Pair (cv.Num 105)
                                                                    (cv.Pair (cv.Num 110)
                                                                      (cv.Pair (cv.Num 101) (cv.Num 0))))))))))))))))))
                                      (cv.Pair (cv.Num 4) (cv_snd cv16)))
                                    (cv.Num 0));
                              let cv22 :=
                                cv_if (cv_ispair (cv_fst (cv_snd cv0)))
                                  (cv.Pair (cv_fst (cv_fst (cv_snd cv0)))
                                    (cv.Pair
                                      (cv_if (cv_ispair (cv_fst (cv_snd (cv_fst (cv_snd cv0)))))
                                        (cv.Pair (cv_fst (cv_fst (cv_snd (cv_fst (cv_snd cv0)))))
                                          (cv.Pair (cv_fst cv17)
                                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_fst (cv_snd cv0)))))))
                                              (cv.Pair
                                                (cv_fst
                                                  (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_fst (cv_snd cv0))))))))
                                                (cv.Pair
                                                  (cv_fst
                                                    (cv_snd
                                                      (cv_snd
                                                        (cv_snd (cv_snd (cv_fst (cv_snd (cv_fst (cv_snd cv0)))))))))
                                                  (cv.Pair
                                                    (cv_fst
                                                      (cv_snd
                                                        (cv_snd
                                                          (cv_snd
                                                            (cv_snd
                                                              (cv_snd (cv_fst (cv_snd (cv_fst (cv_snd cv0))))))))))
                                                    (cv_snd
                                                      (cv_snd
                                                        (cv_snd
                                                          (cv_snd
                                                            (cv_snd
                                                              (cv_snd
                                                                (cv_fst (cv_snd (cv_fst (cv_snd cv0))))))))))))))))
                                        (cv.Num 0))
                                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))
                                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))
                                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))
                                            (cv.Pair
                                              (cv_fst
                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))))
                                              (cv.Pair
                                                (cv_fst
                                                  (cv_snd
                                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))))
                                                (cv.Pair
                                                  (cv_fst
                                                    (cv_snd
                                                      (cv_snd
                                                        (cv_snd
                                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))))))
                                                  (cv.Pair
                                                    (cv_fst
                                                      (cv_snd
                                                        (cv_snd
                                                          (cv_snd
                                                            (cv_snd
                                                              (cv_snd
                                                                (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))))))))
                                                    (cv.Pair
                                                      (cv_fst
                                                        (cv_snd
                                                          (cv_snd
                                                            (cv_snd
                                                              (cv_snd
                                                                (cv_snd
                                                                  (cv_snd
                                                                    (cv_snd
                                                                      (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))))))))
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
                                                                          (cv_fst (cv_snd cv0))))))))))))))))))))))
                                  (cv.Num 0);
                              let cv23 :=
                                cv_if (cv_ispair cv22)
                                  (cv.Pair (cv_fst cv22)
                                    (cv.Pair (cv_fst (cv_snd cv22))
                                      (cv.Pair
                                        (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv22))))
                                          (cv.Pair (cv_fst (cv_fst (cv_snd (cv_snd cv22))))
                                            (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv22)))))
                                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv22))))))
                                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv17)))))
                                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv17))))))
                                                    (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv17))))))
                                                      (cv.Pair
                                                        (cv_fst
                                                          (cv_snd
                                                            (cv_snd
                                                              (cv_snd
                                                                (cv_snd
                                                                  (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv22))))))))))
                                                        (cv.Pair
                                                          (cv_fst
                                                            (cv_snd
                                                              (cv_snd
                                                                (cv_snd
                                                                  (cv_snd
                                                                    (cv_snd
                                                                      (cv_snd
                                                                        (cv_snd (cv_fst (cv_snd (cv_snd cv22)))))))))))
                                                          (cv.Pair (cv_fst (cv_snd (cv_snd cv17)))
                                                            (cv_fst (cv_snd (cv_snd (cv_snd cv17)))))))))))))
                                          (cv.Num 0))
                                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv22))))
                                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv22)))))
                                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv22))))))
                                              (cv.Pair
                                                (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv22)))))))
                                                (cv.Pair
                                                  (cv_fst
                                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv22))))))))
                                                  (cv.Pair
                                                    (cv_fst
                                                      (cv_snd
                                                        (cv_snd
                                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv22)))))))))
                                                    (cv.Pair
                                                      (cv_fst
                                                        (cv_snd
                                                          (cv_snd
                                                            (cv_snd
                                                              (cv_snd
                                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv22))))))))))
                                                      (cv_snd
                                                        (cv_snd
                                                          (cv_snd
                                                            (cv_snd
                                                              (cv_snd
                                                                (cv_snd
                                                                  (cv_snd
                                                                    (cv_snd (cv_snd (cv_snd cv22))))))))))))))))))))
                                  (cv.Num 0);
                              cv.Pair cv21 (cv.Pair cv23 (cv_fst (cv_snd cv17))))
                              (cv.Num 0))
                            (cv.Num 0))
                          (cv.Num 0))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_c cv_p.
    cv_backend_passes_to_data_all cv_c cv_p =
    (let
       cv0 = cv_backend_passes_to_bvi_all cv_c cv_p
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_snd cv0))
            (let
               cv1 = cv_MAP_lam_pair_CASE_lam_lam_pair_10 (cv_snd (cv_snd cv0));
               cv2 =
                 cv_APPEND (cv_fst cv0)
                   (cv$Pair
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 97)
                               (cv$Pair (cv$Num 102)
                                  (cv$Pair (cv$Num 116)
                                     (cv$Pair (cv$Num 101)
                                        (cv$Pair (cv$Num 114)
                                           (cv$Pair (cv$Num 32)
                                              (cv$Pair (cv$Num 98)
                                                 (cv$Pair (cv$Num 118)
                                                    (cv$Pair (cv$Num 105)
                                                       (cv$Pair (cv$Num 95)
                                                          (cv$Pair (cv$Num 116)
                                                             (cv$Pair (cv$Num 111)
                                                                (cv$Pair (cv$Num 95)
                                                                   (cv$Pair (cv$Num 100)
                                                                      (cv$Pair (cv$Num 97)
                                                                         (cv$Pair (cv$Num 116)
                                                                            (cv$Pair (cv$Num 97) (cv$Num 0)))))))))))))))))))
                         (cv$Pair (cv$Num 5) cv1)) (cv$Num 0));
               cv3 = cv_MAP_lam_pair_CASE_lam_lam_pair_11 cv1;
               cv4 =
                 cv_APPEND cv2
                   (cv$Pair
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 97)
                               (cv$Pair (cv$Num 102)
                                  (cv$Pair (cv$Num 116)
                                     (cv$Pair (cv$Num 101)
                                        (cv$Pair (cv$Num 114)
                                           (cv$Pair (cv$Num 32)
                                              (cv$Pair (cv$Num 100)
                                                 (cv$Pair (cv$Num 97)
                                                    (cv$Pair (cv$Num 116)
                                                       (cv$Pair (cv$Num 97)
                                                          (cv$Pair (cv$Num 95)
                                                             (cv$Pair (cv$Num 108)
                                                                (cv$Pair (cv$Num 105)
                                                                   (cv$Pair (cv$Num 118)
                                                                      (cv$Pair (cv$Num 101) (cv$Num 0)))))))))))))))))
                         (cv$Pair (cv$Num 5) cv3)) (cv$Num 0));
               cv5 = cv_MAP_lam_pair_CASE_lam_lam_pair_12 cv3;
               cv6 =
                 cv_APPEND cv4
                   (cv$Pair
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 97)
                               (cv$Pair (cv$Num 102)
                                  (cv$Pair (cv$Num 116)
                                     (cv$Pair (cv$Num 101)
                                        (cv$Pair (cv$Num 114)
                                           (cv$Pair (cv$Num 32)
                                              (cv$Pair (cv$Num 100)
                                                 (cv$Pair (cv$Num 97)
                                                    (cv$Pair (cv$Num 116)
                                                       (cv$Pair (cv$Num 97)
                                                          (cv$Pair (cv$Num 95)
                                                             (cv$Pair (cv$Num 115)
                                                                (cv$Pair (cv$Num 105)
                                                                   (cv$Pair (cv$Num 109)
                                                                      (cv$Pair (cv$Num 112) (cv$Num 0)))))))))))))))))
                         (cv$Pair (cv$Num 5) cv5)) (cv$Num 0));
               cv7 = cv_MAP_lam_pair_CASE_lam_lam_pair_13 cv5;
               cv8 =
                 cv_APPEND cv6
                   (cv$Pair
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 97)
                               (cv$Pair (cv$Num 102)
                                  (cv$Pair (cv$Num 116)
                                     (cv$Pair (cv$Num 101)
                                        (cv$Pair (cv$Num 114)
                                           (cv$Pair (cv$Num 32)
                                              (cv$Pair (cv$Num 100)
                                                 (cv$Pair (cv$Num 97)
                                                    (cv$Pair (cv$Num 116)
                                                       (cv$Pair (cv$Num 97)
                                                          (cv$Pair (cv$Num 95)
                                                             (cv$Pair (cv$Num 115)
                                                                (cv$Pair (cv$Num 112)
                                                                   (cv$Pair (cv$Num 97)
                                                                      (cv$Pair (cv$Num 99)
                                                                         (cv$Pair (cv$Num 101) (cv$Num 0))))))))))))))))))
                         (cv$Pair (cv$Num 5) cv7)) (cv$Num 0))
             in
               cv$Pair cv8 (cv$Pair (cv_fst (cv_snd cv0)) cv7)) (cv$Num 0)) (cv$Num 0)) -/
def cv_backend_passes_to_data_all (cv_c : cv) (cv_p : cv) : cv :=
  let cv0 := cv_backend_passes_to_bvi_all cv_c cv_p;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_snd cv0))
      (let cv1 := cv_MAP_lam_pair_CASE_lam_lam_pair_10 (cv_snd (cv_snd cv0));
      let cv2 :=
        cv_APPEND (cv_fst cv0)
          (cv.Pair
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 97)
                  (cv.Pair (cv.Num 102)
                    (cv.Pair (cv.Num 116)
                      (cv.Pair (cv.Num 101)
                        (cv.Pair (cv.Num 114)
                          (cv.Pair (cv.Num 32)
                            (cv.Pair (cv.Num 98)
                              (cv.Pair (cv.Num 118)
                                (cv.Pair (cv.Num 105)
                                  (cv.Pair (cv.Num 95)
                                    (cv.Pair (cv.Num 116)
                                      (cv.Pair (cv.Num 111)
                                        (cv.Pair (cv.Num 95)
                                          (cv.Pair (cv.Num 100)
                                            (cv.Pair (cv.Num 97)
                                              (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 97) (cv.Num 0)))))))))))))))))))
              (cv.Pair (cv.Num 5) cv1))
            (cv.Num 0));
      let cv3 := cv_MAP_lam_pair_CASE_lam_lam_pair_11 cv1;
      let cv4 :=
        cv_APPEND cv2
          (cv.Pair
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 97)
                  (cv.Pair (cv.Num 102)
                    (cv.Pair (cv.Num 116)
                      (cv.Pair (cv.Num 101)
                        (cv.Pair (cv.Num 114)
                          (cv.Pair (cv.Num 32)
                            (cv.Pair (cv.Num 100)
                              (cv.Pair (cv.Num 97)
                                (cv.Pair (cv.Num 116)
                                  (cv.Pair (cv.Num 97)
                                    (cv.Pair (cv.Num 95)
                                      (cv.Pair (cv.Num 108)
                                        (cv.Pair (cv.Num 105)
                                          (cv.Pair (cv.Num 118) (cv.Pair (cv.Num 101) (cv.Num 0)))))))))))))))))
              (cv.Pair (cv.Num 5) cv3))
            (cv.Num 0));
      let cv5 := cv_MAP_lam_pair_CASE_lam_lam_pair_12 cv3;
      let cv6 :=
        cv_APPEND cv4
          (cv.Pair
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 97)
                  (cv.Pair (cv.Num 102)
                    (cv.Pair (cv.Num 116)
                      (cv.Pair (cv.Num 101)
                        (cv.Pair (cv.Num 114)
                          (cv.Pair (cv.Num 32)
                            (cv.Pair (cv.Num 100)
                              (cv.Pair (cv.Num 97)
                                (cv.Pair (cv.Num 116)
                                  (cv.Pair (cv.Num 97)
                                    (cv.Pair (cv.Num 95)
                                      (cv.Pair (cv.Num 115)
                                        (cv.Pair (cv.Num 105)
                                          (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 112) (cv.Num 0)))))))))))))))))
              (cv.Pair (cv.Num 5) cv5))
            (cv.Num 0));
      let cv7 := cv_MAP_lam_pair_CASE_lam_lam_pair_13 cv5;
      let cv8 :=
        cv_APPEND cv6
          (cv.Pair
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 97)
                  (cv.Pair (cv.Num 102)
                    (cv.Pair (cv.Num 116)
                      (cv.Pair (cv.Num 101)
                        (cv.Pair (cv.Num 114)
                          (cv.Pair (cv.Num 32)
                            (cv.Pair (cv.Num 100)
                              (cv.Pair (cv.Num 97)
                                (cv.Pair (cv.Num 116)
                                  (cv.Pair (cv.Num 97)
                                    (cv.Pair (cv.Num 95)
                                      (cv.Pair (cv.Num 115)
                                        (cv.Pair (cv.Num 112)
                                          (cv.Pair (cv.Num 97)
                                            (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))))))))))
              (cv.Pair (cv.Num 5) cv7))
            (cv.Num 0));
      cv.Pair cv8 (cv.Pair (cv_fst (cv_snd cv0)) cv7))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀y_t x_xs.
    arg2_lam_lam_Op_MemOp_Update_C y_t x_xs =
    arg2 x_xs (λv1 v2. Op y_t (MemOp Update) [v1; Op None (IntOp (Const 0)) []; v2]) -/
def arg2_lam_lam_Op_MemOp_Update_C (y_t : tra) (x_xs : List closLang.exp) : closLang.exp :=
  arg2 x_xs fun v1 v2 =>
    closLang.Op y_t (MemOp Update) [v1, closLang.Op backend_common.None (IntOp (closLang.Const (int_of_num 0))) [], v2]

/- HOL4: ∀y_t x_xs. arg2_lam_lam_App_NONE_CONS_NIL y_t x_xs = arg2 x_xs (λv1 v2. App y_t NONE v2 [v1]) -/
def arg2_lam_lam_App_NONE_CONS_NIL (y_t : tra) (x_xs : List closLang.exp) : closLang.exp :=
  arg2 x_xs fun v1 v2 => closLang.App y_t none v2 [v1]

/- HOL4: ∀x_xs. arg1_lam x_xs = arg1 x_xs (λv4. v4) -/
def arg1_lam (x_xs : List closLang.exp) : closLang.exp := arg1 x_xs fun v4 => v4

/- HOL4: ∀y_v0 y_t x_xs.
    arg1_lam_Op_MemOp_El_CONS_Op_N y_v0 y_t x_xs =
    arg1 x_xs (λv1. Op y_t (MemOp El) [Op None (IntOp (Const (&y_v0))) []; v1]) -/
def arg1_lam_Op_MemOp_El_CONS_Op_N (y_v0 : Nat) (y_t : tra) (x_xs : List closLang.exp) : closLang.exp :=
  arg1 x_xs fun v1 =>
    closLang.Op y_t (MemOp closLang.El)
      [closLang.Op backend_common.None (IntOp (closLang.Const (int_of_num y_v0))) [], v1]

end to_data_cv
