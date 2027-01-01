import CakeML.Replay.ReplayedKernel
import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.BasisCv
import CakeML.Basis.Pure.BasisCvSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.DataLang
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.LabLang
import CakeML.Compiler.Backend.RegAlloc.RegAlloc
import CakeML.Compiler.Backend.StackAlloc
import CakeML.Compiler.Backend.StackLang
import CakeML.Compiler.Backend.StackNames
import CakeML.Compiler.Backend.StackRawcall
import CakeML.Compiler.Backend.StackRemove
import CakeML.Compiler.Backend.StackToLab
import CakeML.Compiler.Backend.WordAlloc
import CakeML.Compiler.Backend.WordBignum
import CakeML.Compiler.Backend.WordInst
import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Backend.WordRemove
import CakeML.Compiler.Backend.WordSimp
import CakeML.Compiler.Backend.WordToStack
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.CvTranslator.BackendCv
import CakeML.CvTranslator.BackendWordCv
import CakeML.CvTranslator.BitsBitwise
import CakeML.CvTranslator.CvNested
import CakeML.CvTranslator.Generated.BackendCv1
import CakeML.CvTranslator.Generated.BackendCv2
import CakeML.CvTranslator.Generated.BackendCv3
import CakeML.CvTranslator.Generated.BackendCv4
import CakeML.CvTranslator.Generated.BackendWordCv1
import CakeML.CvTranslator.Generated.BackendWordCv2
import CakeML.CvTranslator.Generated.BackendWordCv3
import CakeML.CvTranslator.Generated.BackendWordCv4
import CakeML.CvTranslator.Generated.BackendWordCv5
import CakeML.CvTranslator.Generated.BackendWordCv6
import CakeML.CvTranslator.Generated.BackendWordCv7
import CakeML.CvTranslator.Generated.CvLess
import CakeML.CvTranslator.Generated.CvPrim
import CakeML.CvTranslator.Generated.Decoders
import CakeML.CvTranslator.Generated.ToDataCv1
import CakeML.CvTranslator.Generated.ToDataCv2
import CakeML.CvTranslator.Generated.ToDataCv3
import CakeML.CvTranslator.Generated.ToDataCv4
import CakeML.CvTranslator.Generated.ToDataCv5
import CakeML.CvTranslator.ToDataCv
import CakeML.Misc.Misc
import CakeML.Prelude.AsmSize
import CakeML.Prelude.BackendMetadataSizes
import CakeML.Prelude.BagExtra
import CakeML.Prelude.BagImage
import CakeML.Prelude.BagOrder
import CakeML.Prelude.BasisOperations
import CakeML.Prelude.Byte
import CakeML.Prelude.CandleLists
import CakeML.Prelude.CardinalSets
import CakeML.Prelude.CollectionOverloads
import CakeML.Prelude.Core
import CakeML.Prelude.Cv
import CakeML.Prelude.CvInference
import CakeML.Prelude.DatatypeSets
import CakeML.Prelude.FiniteMap
import CakeML.Prelude.Gcd
import CakeML.Prelude.Ieee
import CakeML.Prelude.IeeeConversions
import CakeML.Prelude.IndexedListRelations
import CakeML.Prelude.InitialAlgebra
import CakeML.Prelude.Int
import CakeML.Prelude.IntBitwise
import CakeML.Prelude.LazyAppend
import CakeML.Prelude.List
import CakeML.Prelude.Llist
import CakeML.Prelude.LlistExtra
import CakeML.Prelude.LogicalOverloads
import CakeML.Prelude.M16Library
import CakeML.Prelude.M18Library
import CakeML.Prelude.Multiword
import CakeML.Prelude.Numerals
import CakeML.Prelude.PatternMatches
import CakeML.Prelude.PredSet
import CakeML.Prelude.PredSetExtra
import CakeML.Prelude.PrefixLub
import CakeML.Prelude.RatBasis
import CakeML.Prelude.Real
import CakeML.Prelude.Recursion
import CakeML.Prelude.RichList
import CakeML.Prelude.RichListSublist
import CakeML.Prelude.SemanticsSizes
import CakeML.Prelude.Specification
import CakeML.Prelude.Sptree
import CakeML.Prelude.String
import CakeML.Prelude.Toto
import CakeML.Prelude.Transfer
import CakeML.Prelude.Translator
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.WordDivision
import CakeML.Prelude.WordHexString
import CakeML.Prelude.WordLangSizes
import CakeML.Prelude.WordShifts
import CakeML.Prelude.Words
import CakeML.Semantics.Ast
import CakeML.Semantics.FpSem
import CakeML.Replay.OldNames
import CakeML.CvTranslator.Generated.BackendX64EvalCv
import CakeML.Replay.BackendWordCvProofs4
import CakeML.Replay.LoadProofs
/-! Theorems that HOL4 generates with cv_trans. The statements come from HOL4; the proofs are HOL4's own, translated and checked by Lean's kernel (CakeML/Replay). -/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Classical
namespace backend_word_cv
open HOL
open asm (AddCarry AddOverflow Addr Arith Binop FP FPEqual FPLess FPLessEqual FPMovToReg IMul Imm Load Load32 Load8 Mem Reg Shift SubOverflow addr arch_width arith binop cmp fp inst memop reg_imm)
open ast (opb shift test thunk_mode)
open backend_common (metadata opw smallnum_op)
open backend_cv (apply_colour' apply_colour_exp' apply_colour_exp'_list apply_colour_imm' apply_colour_inst' const_fp_exp_list every_stack_var' flatten_exp_list from_reg_alloc_reg_alloc_clash_tree get_reads_exp_list map_compile_part map_pair max_var_exp_list pull_exp_list ssa_cc_trans_exp_list)
open basis_cv (from_misc_misc_app_list from_mlstring_mlstring_mlstring)
open closLang (const_part op)
open data_to_word (AddNumSize Add_code AllocVar AnyArith_code AnyHeader AppendLenLoop_code AppendMainLoop_code Append_code AssignCmp BignumHalt ByteCopyAdd_code ByteCopyAlign_code ByteCopyLoop_code ByteCopyNewInit_code ByteCopyNew_code ByteCopyShiftWords_code ByteCopySub_code ByteCopyWords_code ByteCopy_code Compare1_code Compare_code Div_code Equal1_code Equal_code FromList1_code FromList_code GiveUp InstallData_code Install_code LoadBignum LoadWord64 LongDiv1_code LongDiv_code MakeBytes Make_ptr_bits_code Maxout_bits_code MemCopy_code MemEqList Mod_code Mul_code RefArray_code RefByte_code Replicate_code ScanByte_bulk ScanByte_code ScanByte_step ScanByte_tail_code ScanByte_word_body ScanEq_code ScanNeq_code SetBool ShiftVar ShiftW8 SilentFFI SmallDivMod SmallLsr Smallnum SmallnumCompare SmallnumDiv SmallnumDivCall SmallnumDivLoop SmallnumDivMod SmallnumDivMod_code SmallnumMul SmallnumUnsignedDiv StoreAnyConsts StoreEach StringCmpLoop_code Sub_code WordCopyAdd_code WordCopyLoop_code WordCopySub_code WordCopy_code WordOp64_on_32 WordShift64_on_32 WordShiftVar64 WordShiftVar64_on_32 WriteLastByte_aux WriteLastBytes WriteWord32_on_32 WriteWord64 WriteWord64_on_32 XorLoop_code all_ones assign assign_Add assign_AllocThunk assign_BoolNot assign_BoolTest assign_BoundsCheckArray assign_BoundsCheckBit assign_BoundsCheckBlock assign_BoundsCheckByte assign_Build assign_ConfigGC assign_Cons assign_ConsExtend assign_Const assign_CopyByte assign_CopyWord assign_DerefBit assign_DerefByte assign_Div assign_El assign_ElemAt assign_Equal assign_EqualConst assign_FFI assign_FP_bop assign_FP_cmp assign_FP_top assign_FP_uop assign_FinaliseCons assign_FromList assign_Global assign_Install assign_IsSmallnum assign_LenEq assign_Length assign_LengthBlock assign_LengthByte assign_Less assign_LessEq assign_ListAppend assign_Mod assign_Mult assign_MutCons assign_PolyCompare assign_PtrEq assign_Ref assign_RefArray assign_RefByte assign_ScanByte assign_SetGlobal assign_SetGlobalsPtr assign_Smallnum assign_StringCmp assign_Sub assign_TagEq assign_TagLenEq assign_Update assign_UpdateBit assign_UpdateByte assign_UpdateThunk assign_WordFromInt assign_WordFromWord assign_WordOpW64 assign_WordOpW8 assign_WordShiftVarW64 assign_WordShiftVarW8 assign_WordShiftW64 assign_WordShiftW8 assign_WordTest assign_WordToInt assign_XorByte compile_part const_parts_to_words encode_header force_thunk get_lowerbits lookup_mem make_byte_header make_header make_ptr maxout_bits part_to_words parts_to_words ptr_bits real_addr real_bit_offset real_byte_offset real_offset tag_mask word64_tag write_bytes)
open fpSem (fp_bop fp_cmp_t fp_top fp_uop)
open int_bitwise (bits_of_int bits_of_num int_and int_not int_of_bits int_or int_xor num_of_bits)
open labLang (line sec)
open misc (app_list)
open mlstring (mlstring)
open reg_alloc (clash_tree)
open source_cv (from_ast_ast_opb from_ast_ast_shift from_ast_ast_test from_ast_ast_thunk_mode)
open sptree (delete filter_v lookup map mapi mapi0)
open stackLang (Inst gc_stub_location store_name)
open stack_alloc (SetNewTrigger clear_top_inst memcpy_code next_lab stub_names stubs word_gc_code word_gc_move_bitmap_code word_gc_move_bitmaps_code word_gc_move_code word_gc_move_list_code word_gc_move_loop_code word_gc_move_roots_bitmaps_code word_gc_partial_or_full word_gen_gc_move_bitmap_code word_gen_gc_move_bitmaps_code word_gen_gc_move_code word_gen_gc_move_data_code word_gen_gc_move_list_code word_gen_gc_move_loop_code word_gen_gc_move_refs_code word_gen_gc_move_roots_bitmaps_code word_gen_gc_partial_move_bitmap_code word_gen_gc_partial_move_bitmaps_code word_gen_gc_partial_move_code word_gen_gc_partial_move_data_code word_gen_gc_partial_move_list_code word_gen_gc_partial_move_ref_list_code word_gen_gc_partial_move_roots_bitmaps_code)
open stack_names (inst_find_name ri_find_name)
open stack_rawcall (collect_info comp_seq comp_top dest_case seq_stack_alloc)
open stack_remove (copy_each copy_loop downshift halt_inst init_code init_memory init_stubs max_stack_alloc single_stack_alloc single_stack_free stack_alloc stack_err_lab stack_load stack_store store_list_code store_offset upshift word_offset)
open stack_to_lab (compile_jump flatten is_Seq prog_to_section)
open to_data_cv (from_asm_asm_arch_width from_asm_asm_binop from_asm_asm_cmp from_asm_asm_inst from_asm_asm_reg_imm from_backend_common_backend_common_metadata from_backend_common_backend_common_opw from_backend_common_backend_common_smallnum_op from_closLang_closLang_const_part from_closLang_closLang_op from_dataLang_dataLang_prog from_data_to_word_data_to_word_config from_fpSem_fpSem_fp_bop from_fpSem_fpSem_fp_cmp from_fpSem_fpSem_fp_top from_fpSem_fpSem_fp_uop from_labLang_labLang_line from_labLang_labLang_sec from_stackLang_stackLang_prog from_stackLang_stackLang_store_name from_stack_to_lab_stack_to_lab_config from_wordLang_wordLang_exp from_wordLang_wordLang_prog)
open wordLang (cutsets_max exp max_var max_var_exp max_var_inst raise_stub_location)
open word_alloc (add1_lhs_const add1_lhs_mem add1_lhs_reg add1_rhs_mem add1_rhs_reg add_call apply_nummap_key apply_nummaps_key fake_move fake_moves fix_inconsistencies force_rename full_ssa_cc_trans get_clash_tree get_coalescecost get_delta_inst get_heu get_heu_inst get_heuristics get_live get_live_inst get_prefs get_reads_exp get_spillcost limit_var list_next_var_rename_move loop_setup merge_moves mk_prio option_lookup oracle_colour_ok priority remove_dead remove_dead_inst remove_dead_prog setup_ssa ssa_cc_trans ssa_cc_trans_exp ssa_cc_trans_inst ssa_reconcile total_colour)
open word_bignum (generated_bignum_stubs)
open word_inst (convert_sub flatten_exp is_const op_consts optimize_consts pull_exp reduce_const rm_const)
open word_remove (remove_must_terminate)
open word_simp (Seq_assoc SmartSeq all_names cmp_symmetric compile_exp const_fp const_fp_exp const_fp_if_args const_fp_inst_cs const_fp_loop dest_Raise_num drop_consts get_var_imm_cs int_cmp int_op int_sh int_signed int_unsigned is_gc_const is_simple rewrite_duplicate_if_max_reassoc simp_duplicate_if strip_const try_if_hoist1 try_if_hoist2)
open word_to_stack (PopHandler PushHandler SeqStackFree StackArgs StackHandlerArgs bits_to_word call_dest chunk_to_bitmap chunk_to_bits const_words_to_bitmap copy_ret copy_ret_aux format_var num_stack_ret perf_call_prefix perf_call_suffix raise_stub stack_move store_consts_stub wInst wLive wMove wMoveAux wMoveSingle wReg1 wReg2 wRegWrite1 wRegWrite2 wStackLoad wStackStore word_list write_bitmap)

/- HOL4: T ⇒
  from_stackLang_stackLang_prog
    (wRegWrite2 (λv4. wRegWrite1 (λv5. Inst (FP (FPMovToReg v5 v4 y_v2))) y_v0 y_kf) x_r x_v) =
  cv_wRegWrite2_lam_wRegWrite1_lam_ (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r)
    (from_pair cv$Num (from_pair cv$Num cv$Num) y_kf) (cv$Num y_v0) (cv$Num y_v2) -/
theorem wRegWrite2_lam_wRegWrite1_lam__ho (y_v2 : Nat) (y_v0 : Nat) (y_kf : Nat × Nat × Nat) (x_r : Nat) (x_v : Nat × Nat × Nat) :
    True →
      from_stackLang_stackLang_prog
          (wRegWrite2 (fun v4 => wRegWrite1 (fun v5 => Inst (FP (FPMovToReg v5 v4 y_v2))) y_v0 y_kf) x_r x_v) =
        cv_wRegWrite2_lam_wRegWrite1_lam_ (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r)
          (from_pair cv.Num (from_pair cv.Num cv.Num) y_kf) (cv.Num y_v0) (cv.Num y_v2) := by replayed

/- HOL4: T ⇒
  from_stackLang_stackLang_prog (wRegWrite1 (λv8. Inst (Mem Load v8 (Addr y_v1'' y_v1'))) x_r x_v) =
  cv_wRegWrite1_lam_Inst_Mem_Load_A (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (from_int y_v1')
    (cv$Num y_v1'') -/
theorem wRegWrite1_lam_Inst_Mem_Load_A_ho (y_v1'' : Nat) (y_v1' : Int) (x_r : Nat) (x_v : Nat × Nat × Nat) :
    True →
      from_stackLang_stackLang_prog (wRegWrite1 (fun v8 => Inst (Mem Load v8 (Addr y_v1'' y_v1'))) x_r x_v) =
        cv_wRegWrite1_lam_Inst_Mem_Load_A (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (from_int y_v1')
          (cv.Num y_v1'') := by replayed

/- HOL4: T ⇒
  from_stackLang_stackLang_prog (wRegWrite1 (λv8. Inst (Mem Load8 v8 (Addr y_v1'' y_v1'))) x_r x_v) =
  cv_wRegWrite1_lam_Inst_Mem_Load8_ (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (from_int y_v1')
    (cv$Num y_v1'') -/
theorem wRegWrite1_lam_Inst_Mem_Load8__ho (y_v1'' : Nat) (y_v1' : Int) (x_r : Nat) (x_v : Nat × Nat × Nat) :
    True →
      from_stackLang_stackLang_prog (wRegWrite1 (fun v8 => Inst (Mem Load8 v8 (Addr y_v1'' y_v1'))) x_r x_v) =
        cv_wRegWrite1_lam_Inst_Mem_Load8_ (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (from_int y_v1')
          (cv.Num y_v1'') := by replayed

/- HOL4: T ⇒
  from_stackLang_stackLang_prog (wRegWrite1 (λv8. Inst (Mem Load32 v8 (Addr y_v1'' y_v1'))) x_r x_v) =
  cv_wRegWrite1_lam_Inst_Mem_Load32 (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (from_int y_v1')
    (cv$Num y_v1'') -/
theorem wRegWrite1_lam_Inst_Mem_Load32_ho (y_v1'' : Nat) (y_v1' : Int) (x_r : Nat) (x_v : Nat × Nat × Nat) :
    True →
      from_stackLang_stackLang_prog (wRegWrite1 (fun v8 => Inst (Mem Load32 v8 (Addr y_v1'' y_v1'))) x_r x_v) =
        cv_wRegWrite1_lam_Inst_Mem_Load32 (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (from_int y_v1')
          (cv.Num y_v1'') := by replayed

/- HOL4: T ⇒
  from_stackLang_stackLang_prog (wRegWrite1 (λv4. Inst (FP (FPMovToReg v4 0 y_v2))) x_r x_v) =
  cv_wRegWrite1_lam_Inst_FP_FPMovTo (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (cv$Num y_v2) -/
theorem wRegWrite1_lam_Inst_FP_FPMovTo_ho (y_v2 : Nat) (x_r : Nat) (x_v : Nat × Nat × Nat) :
    True →
      from_stackLang_stackLang_prog (wRegWrite1 (fun v4 => Inst (FP (FPMovToReg v4 0 y_v2))) x_r x_v) =
        cv_wRegWrite1_lam_Inst_FP_FPMovTo (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (cv.Num y_v2) := by replayed

/- HOL4: T ⇒
  from_stackLang_stackLang_prog (wRegWrite1 (λv5. Inst (FP (FPMovToReg v5 y_v y_y_v2))) x_r x_v) =
  cv_wRegWrite1_lam_Inst_FP_FPMovTo_2 (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (cv$Num y_y_v2)
    (cv$Num y_v) -/
theorem wRegWrite1_lam_Inst_FP_FPMovTo_2_ho (y_v : Nat) (y_y_v2 : Nat) (x_r : Nat) (x_v : Nat × Nat × Nat) :
    True →
      from_stackLang_stackLang_prog (wRegWrite1 (fun v5 => Inst (FP (FPMovToReg v5 y_v y_y_v2))) x_r x_v) =
        cv_wRegWrite1_lam_Inst_FP_FPMovTo_2 (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (cv.Num y_y_v2)
          (cv.Num y_v) := by replayed

/- HOL4: T ⇒
  from_stackLang_stackLang_prog (wRegWrite1 (λv4. Inst (FP (FPLessEqual v4 y_v1 y_v2))) x_r x_v) =
  cv_wRegWrite1_lam_Inst_FP_FPLessE (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (cv$Num y_v2)
    (cv$Num y_v1) -/
theorem wRegWrite1_lam_Inst_FP_FPLessE_ho (y_v1 : Nat) (y_v2 : Nat) (x_r : Nat) (x_v : Nat × Nat × Nat) :
    True →
      from_stackLang_stackLang_prog (wRegWrite1 (fun v4 => Inst (FP (FPLessEqual v4 y_v1 y_v2))) x_r x_v) =
        cv_wRegWrite1_lam_Inst_FP_FPLessE (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (cv.Num y_v2)
          (cv.Num y_v1) := by replayed

/- HOL4: T ⇒
  from_stackLang_stackLang_prog (wRegWrite1 (λv4. Inst (FP (FPLess v4 y_v1 y_v2))) x_r x_v) =
  cv_wRegWrite1_lam_Inst_FP_FPLess (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (cv$Num y_v2)
    (cv$Num y_v1) -/
theorem wRegWrite1_lam_Inst_FP_FPLess_ho (y_v1 : Nat) (y_v2 : Nat) (x_r : Nat) (x_v : Nat × Nat × Nat) :
    True →
      from_stackLang_stackLang_prog (wRegWrite1 (fun v4 => Inst (FP (FPLess v4 y_v1 y_v2))) x_r x_v) =
        cv_wRegWrite1_lam_Inst_FP_FPLess (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (cv.Num y_v2)
          (cv.Num y_v1) := by replayed

/- HOL4: T ⇒
  from_stackLang_stackLang_prog (wRegWrite1 (λv4. Inst (FP (FPEqual v4 y_v1 y_v2))) x_r x_v) =
  cv_wRegWrite1_lam_Inst_FP_FPEqual (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (cv$Num y_v2)
    (cv$Num y_v1) -/
theorem wRegWrite1_lam_Inst_FP_FPEqual_ho (y_v1 : Nat) (y_v2 : Nat) (x_r : Nat) (x_v : Nat × Nat × Nat) :
    True →
      from_stackLang_stackLang_prog (wRegWrite1 (fun v4 => Inst (FP (FPEqual v4 y_v1 y_v2))) x_r x_v) =
        cv_wRegWrite1_lam_Inst_FP_FPEqual (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (cv.Num y_v2)
          (cv.Num y_v1) := by replayed

/- HOL4: T ⇒
  from_stackLang_stackLang_prog (wRegWrite1 (λv2. const_inst v2 y_v1) x_r x_v) =
  cv_wRegWrite1_lam_Inst_Const (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (from_int y_v1) -/
theorem wRegWrite1_lam_Inst_Const_ho (y_v1 : Int) (x_r : Nat) (x_v : Nat × Nat × Nat) :
    True →
      from_stackLang_stackLang_prog (wRegWrite1 (fun v2 => Inst (asm.Const v2 y_v1)) x_r x_v) =
        cv_wRegWrite1_lam_Inst_Const (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (from_int y_v1) := by replayed

/- HOL4: T ⇒
  from_stackLang_stackLang_prog (wRegWrite1 (λv11. Inst (Arith (SubOverflow v11 y_v1 y_v1' y_v3))) x_r x_v) =
  cv_wRegWrite1_lam_Inst_Arith_SubO (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (cv$Num y_v3)
    (cv$Num y_v1') (cv$Num y_v1) -/
theorem wRegWrite1_lam_Inst_Arith_SubO_ho (y_v1 : Nat) (y_v1' : Nat) (y_v3 : Nat) (x_r : Nat) (x_v : Nat × Nat × Nat) :
    True →
      from_stackLang_stackLang_prog (wRegWrite1 (fun v11 => Inst (Arith (SubOverflow v11 y_v1 y_v1' y_v3))) x_r x_v) =
        cv_wRegWrite1_lam_Inst_Arith_SubO (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (cv.Num y_v3)
          (cv.Num y_v1') (cv.Num y_v1) := by replayed

/- HOL4: T ⇒
  from_stackLang_stackLang_prog (wRegWrite1 (λv12. Inst (Arith (Shift y_v0 v12 y_v1' (Reg y_v1'')))) x_r x_v) =
  cv_wRegWrite1_lam_Inst_Arith_Shif (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (cv$Num y_v1'')
    (cv$Num y_v1') (from_ast_ast_shift y_v0) -/
theorem wRegWrite1_lam_Inst_Arith_Shif_ho (y_v0 : shift) (y_v1' : Nat) (y_v1'' : Nat) (x_r : Nat) (x_v : Nat × Nat × Nat) :
    True →
      from_stackLang_stackLang_prog (wRegWrite1 (fun v12 => Inst (Arith (Shift y_v0 v12 y_v1' (Reg y_v1'')))) x_r x_v) =
        cv_wRegWrite1_lam_Inst_Arith_Shif (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (cv.Num y_v1'')
          (cv.Num y_v1') (from_ast_ast_shift y_v0) := by replayed

/- HOL4: T ⇒
  from_stackLang_stackLang_prog (wRegWrite1 (λv9. Inst (Arith (Shift y_v0 v9 y_v1' (Imm y_v0')))) x_r x_v) =
  cv_wRegWrite1_lam_Inst_Arith_Shif_2 (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (from_int y_v0')
    (cv$Num y_v1') (from_ast_ast_shift y_v0) -/
theorem wRegWrite1_lam_Inst_Arith_Shif_2_ho (y_v0 : shift) (y_v1' : Nat) (y_v0' : Int) (x_r : Nat) (x_v : Nat × Nat × Nat) :
    True →
      from_stackLang_stackLang_prog (wRegWrite1 (fun v9 => Inst (Arith (Shift y_v0 v9 y_v1' (Imm y_v0')))) x_r x_v) =
        cv_wRegWrite1_lam_Inst_Arith_Shif_2 (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (from_int y_v0')
          (cv.Num y_v1') (from_ast_ast_shift y_v0) := by replayed

/- HOL4: T ⇒
  from_stackLang_stackLang_prog (wRegWrite1 (λv11. Inst (Arith (IMul v11 y_v1 y_v1' y_v3))) x_r x_v) =
  cv_wRegWrite1_lam_Inst_Arith_IMul (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (cv$Num y_v3)
    (cv$Num y_v1') (cv$Num y_v1) -/
theorem wRegWrite1_lam_Inst_Arith_IMul_ho (y_v1 : Nat) (y_v1' : Nat) (y_v3 : Nat) (x_r : Nat) (x_v : Nat × Nat × Nat) :
    True →
      from_stackLang_stackLang_prog (wRegWrite1 (fun v11 => Inst (Arith (IMul v11 y_v1 y_v1' y_v3))) x_r x_v) =
        cv_wRegWrite1_lam_Inst_Arith_IMul (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (cv.Num y_v3)
          (cv.Num y_v1') (cv.Num y_v1) := by replayed

/- HOL4: T ⇒
  from_stackLang_stackLang_prog (wRegWrite1 (λv10. Inst (Arith (Div v10 y_v1 y_v1'))) x_r x_v) =
  cv_wRegWrite1_lam_Inst_Arith_Div (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (cv$Num y_v1')
    (cv$Num y_v1) -/
theorem wRegWrite1_lam_Inst_Arith_Div_ho (y_v1 : Nat) (y_v1' : Nat) (x_r : Nat) (x_v : Nat × Nat × Nat) :
    True →
      from_stackLang_stackLang_prog (wRegWrite1 (fun v10 => Inst (Arith (asm.Div v10 y_v1 y_v1'))) x_r x_v) =
        cv_wRegWrite1_lam_Inst_Arith_Div (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (cv.Num y_v1')
          (cv.Num y_v1) := by replayed

/- HOL4: T ⇒
  from_stackLang_stackLang_prog (wRegWrite1 (λv12. Inst (Arith (Binop y_v0 v12 y_v1' (Reg y_v1'')))) x_r x_v) =
  cv_wRegWrite1_lam_Inst_Arith_Bino (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (cv$Num y_v1'')
    (cv$Num y_v1') (from_asm_asm_binop y_v0) -/
theorem wRegWrite1_lam_Inst_Arith_Bino_ho (y_v0 : binop) (y_v1' : Nat) (y_v1'' : Nat) (x_r : Nat) (x_v : Nat × Nat × Nat) :
    True →
      from_stackLang_stackLang_prog (wRegWrite1 (fun v12 => Inst (Arith (Binop y_v0 v12 y_v1' (Reg y_v1'')))) x_r x_v) =
        cv_wRegWrite1_lam_Inst_Arith_Bino (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (cv.Num y_v1'')
          (cv.Num y_v1') (from_asm_asm_binop y_v0) := by replayed

/- HOL4: T ⇒
  from_stackLang_stackLang_prog (wRegWrite1 (λv9. Inst (Arith (Binop y_v0 v9 y_v1' (Imm y_v0')))) x_r x_v) =
  cv_wRegWrite1_lam_Inst_Arith_Bino_2 (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (from_int y_v0')
    (cv$Num y_v1') (from_asm_asm_binop y_v0) -/
theorem wRegWrite1_lam_Inst_Arith_Bino_2_ho (y_v0 : binop) (y_v1' : Nat) (y_v0' : Int) (x_r : Nat) (x_v : Nat × Nat × Nat) :
    True →
      from_stackLang_stackLang_prog (wRegWrite1 (fun v9 => Inst (Arith (Binop y_v0 v9 y_v1' (Imm y_v0')))) x_r x_v) =
        cv_wRegWrite1_lam_Inst_Arith_Bino_2 (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (from_int y_v0')
          (cv.Num y_v1') (from_asm_asm_binop y_v0) := by replayed

/- HOL4: T ⇒
  from_stackLang_stackLang_prog (wRegWrite1 (λv11. Inst (Arith (AddOverflow v11 y_v1 y_v1' y_v3))) x_r x_v) =
  cv_wRegWrite1_lam_Inst_Arith_AddO (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (cv$Num y_v3)
    (cv$Num y_v1') (cv$Num y_v1) -/
theorem wRegWrite1_lam_Inst_Arith_AddO_ho (y_v1 : Nat) (y_v1' : Nat) (y_v3 : Nat) (x_r : Nat) (x_v : Nat × Nat × Nat) :
    True →
      from_stackLang_stackLang_prog (wRegWrite1 (fun v11 => Inst (Arith (AddOverflow v11 y_v1 y_v1' y_v3))) x_r x_v) =
        cv_wRegWrite1_lam_Inst_Arith_AddO (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (cv.Num y_v3)
          (cv.Num y_v1') (cv.Num y_v1) := by replayed

/- HOL4: T ⇒
  from_stackLang_stackLang_prog (wRegWrite1 (λv11. Inst (Arith (AddCarry v11 y_v1 y_v1' y_v3))) x_r x_v) =
  cv_wRegWrite1_lam_Inst_Arith_AddC (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (cv$Num y_v3)
    (cv$Num y_v1') (cv$Num y_v1) -/
theorem wRegWrite1_lam_Inst_Arith_AddC_ho (y_v1 : Nat) (y_v1' : Nat) (y_v3 : Nat) (x_r : Nat) (x_v : Nat × Nat × Nat) :
    True →
      from_stackLang_stackLang_prog (wRegWrite1 (fun v11 => Inst (Arith (AddCarry v11 y_v1 y_v1' y_v3))) x_r x_v) =
        cv_wRegWrite1_lam_Inst_Arith_AddC (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (cv.Num y_v3)
          (cv.Num y_v1') (cv.Num y_v1) := by replayed

/- HOL4: T ⇒
  from_pair (from_list from_wordLang_wordLang_exp) (from_list from_wordLang_wordLang_exp) (PARTITION is_const x_l) =
  cv_PARTITION_is_const (from_list from_wordLang_wordLang_exp x_l) -/
theorem PARTITION_is_const_ho (x_l : List exp) :
    True →
      from_pair (from_list from_wordLang_wordLang_exp) (from_list from_wordLang_wordLang_exp) (PARTITION is_const x_l) =
        cv_PARTITION_is_const (from_list from_wordLang_wordLang_exp x_l) := by replayed

/- HOL4: T ⇒
  from_pair (from_list from_wordLang_wordLang_exp) (from_list from_wordLang_wordLang_exp) (PART is_const x_v x_l1 x_l2) =
  cv_PART_is_const_NIL_NIL (from_list from_wordLang_wordLang_exp x_l2) (from_list from_wordLang_wordLang_exp x_l1)
    (from_list from_wordLang_wordLang_exp x_v) -/
theorem PART_is_const_NIL_NIL_ho (x_v : List exp) (x_l1 : List exp) (x_l2 : List exp) :
    True →
      from_pair (from_list from_wordLang_wordLang_exp) (from_list from_wordLang_wordLang_exp)
          (PART is_const x_v x_l1 x_l2) =
        cv_PART_is_const_NIL_NIL (from_list from_wordLang_wordLang_exp x_l2) (from_list from_wordLang_wordLang_exp x_l1)
          (from_list from_wordLang_wordLang_exp x_v) := by replayed

/- HOL4: T ⇒
  from_sptree_sptree_spt cv$Num (mapi (λv4 v5. get_spillcost v5 (lookup v4 y_v1 = NONE)) x_pt) =
  cv_mapi_lam_lam_get_spillcost___l
    (from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num)))) x_pt)
    (from_sptree_sptree_spt from_unit y_v1) -/
theorem mapi_lam_lam_get_spillcost___l_ho (y_v1 : spt Unit) (x_pt : spt (Nat × Nat × Nat × Nat × Nat)) :
    True →
      from_sptree_sptree_spt cv.Num (mapi (fun v4 v5 => get_spillcost v5 (lookup v4 y_v1 = none)) x_pt) =
        cv_mapi_lam_lam_get_spillcost___l
          (from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num)))) x_pt)
          (from_sptree_sptree_spt from_unit y_v1) := by replayed

/- HOL4: T ⇒
  from_sptree_sptree_spt cv$Num (mapi0 (λv0 v1. get_spillcost v1 (lookup v0 y_y_v1 = NONE)) x_i x_v) =
  cv_mapi0_lam_lam_get_spillcost___
    (from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num)))) x_v)
    (cv$Num x_i) (from_sptree_sptree_spt from_unit y_y_v1) -/
theorem mapi0_lam_lam_get_spillcost____ho (y_y_v1 : spt Unit) (x_i : Nat) (x_v : spt (Nat × Nat × Nat × Nat × Nat)) :
    True →
      from_sptree_sptree_spt cv.Num (mapi0 (fun v0 v1 => get_spillcost v1 (lookup v0 y_y_v1 = none)) x_i x_v) =
        cv_mapi0_lam_lam_get_spillcost___
          (from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num)))) x_v)
          (cv.Num x_i) (from_sptree_sptree_spt from_unit y_y_v1) := by replayed

/- HOL4: T ⇒ from_list from_int (MAP w2i x_v) = cv_MAP_w2i (from_list from_word x_v) -/
theorem MAP_w2i_ho (x_v : List (word (Fin 32))) :
    True → from_list from_int (MAP w2i x_v) = cv_MAP_w2i (from_list from_word x_v) := by replayed

/- HOL4: T ⇒ from_list from_int (MAP w2i x_v) = cv_MAP_w2i_1 (from_list from_word x_v) -/
theorem MAP_w2i_1_ho (x_v : List (word (Fin 64))) :
    True → from_list from_int (MAP w2i x_v) = cv_MAP_w2i_1 (from_list from_word x_v) := by replayed

/- HOL4: T ⇒ from_list from_int (MAP rm_const x_v) = cv_MAP_rm_const (from_list from_wordLang_wordLang_exp x_v) -/
theorem MAP_rm_const_ho (x_v : List exp) :
    True → from_list from_int (MAP rm_const x_v) = cv_MAP_rm_const (from_list from_wordLang_wordLang_exp x_v) := by replayed

/- HOL4: T ⇒
  from_list from_labLang_labLang_sec (MAP prog_to_section x_v) =
  cv_MAP_prog_to_section
    (from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
       x_v) -/
theorem MAP_prog_to_section_ho (x_v : List (Nat × stackLang.prog × metadata)) :
    True →
      from_list from_labLang_labLang_sec (MAP prog_to_section x_v) =
        cv_MAP_prog_to_section
          (from_list
            (from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata)) x_v) := by replayed

/- HOL4: T ⇒
  from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
    (MAP (prog_comp y_f) x_v) =
  cv_MAP_prog_comp
    (from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
       x_v) (from_sptree_sptree_spt cv$Num y_f) -/
theorem MAP_prog_comp_ho (y_f : spt Nat) (x_v : List (Nat × stackLang.prog × metadata)) :
    True →
      from_list (from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
          (MAP (stack_names.prog_comp y_f) x_v) =
        cv_MAP_prog_comp
          (from_list
            (from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata)) x_v)
          (from_sptree_sptree_spt cv.Num y_f) := by replayed

/- HOL4: T ⇒
  from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
    (MAP prog_comp x_v) =
  cv_MAP_prog_comp_2
    (from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
       x_v) -/
theorem MAP_prog_comp_2_ho (x_v : List (Nat × stackLang.prog × metadata)) :
    True →
      from_list (from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
          (MAP stack_alloc.prog_comp x_v) =
        cv_MAP_prog_comp_2
          (from_list
            (from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata)) x_v) := by replayed

/- HOL4: T ⇒
  from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
    (MAP (prog_comp y_aw y_jump y_off y_k) x_v) =
  cv_MAP_prog_comp_1
    (from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
       x_v) (cv$Num y_k) (from_pair from_int from_int y_off) (b2c y_jump) (from_asm_asm_arch_width y_aw) -/
theorem MAP_prog_comp_1_ho (y_aw : arch_width) (y_jump : Prop) (y_off : Int × Int) (y_k : Nat) (x_v : List (Nat × stackLang.prog × metadata)) :
    True →
      from_list (from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
          (MAP (stack_remove.prog_comp y_aw y_jump y_off y_k) x_v) =
        cv_MAP_prog_comp_1
          (from_list
            (from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata)) x_v)
          (cv.Num y_k) (from_pair from_int from_int y_off) (b2c y_jump) (from_asm_asm_arch_width y_aw) := by replayed

/- HOL4: T ⇒
  from_list (from_pair (from_sum cv$Num cv$Num) (from_sum cv$Num cv$Num))
    (map_pair (format_var y_v0) (format_var y_v0) x_v) =
  cv_map_pair_format_var_format_var (from_list (from_pair (from_option cv$Num) (from_option cv$Num)) x_v) (cv$Num y_v0) -/
theorem map_pair_format_var_format_var_ho (y_v0 : Nat) (x_v : List (Option Nat × Option Nat)) :
    True →
      from_list (from_pair (from_sum cv.Num cv.Num) (from_sum cv.Num cv.Num))
          (map_pair (format_var y_v0) (format_var y_v0) x_v) =
        cv_map_pair_format_var_format_var (from_list (from_pair (from_option cv.Num) (from_option cv.Num)) x_v)
          (cv.Num y_v0) := by replayed

/- HOL4: T ⇒
  from_list (from_pair cv$Num cv$Num) (map_pair DIV2 DIV2 x_v) =
  cv_map_pair_DIV2_DIV2 (from_list (from_pair cv$Num cv$Num) x_v) -/
theorem map_pair_DIV2_DIV2_ho (x_v : List (Nat × Nat)) :
    True →
      from_list (from_pair cv.Num cv.Num) (map_pair DIV2 DIV2 x_v) =
        cv_map_pair_DIV2_DIV2 (from_list (from_pair cv.Num cv.Num) x_v) := by replayed

/- HOL4: T ⇒
  from_list cv$Num (MAP (option_lookup y_ssa) x_v) =
  cv_MAP_option_lookup (from_list cv$Num x_v) (from_sptree_sptree_spt cv$Num y_ssa) -/
theorem MAP_option_lookup_ho (y_ssa : spt Nat) (x_v : List Nat) :
    True →
      from_list cv.Num (MAP (option_lookup y_ssa) x_v) =
        cv_MAP_option_lookup (from_list cv.Num x_v) (from_sptree_sptree_spt cv.Num y_ssa) := by replayed

/- HOL4: T ⇒
  from_list cv$Num (MAP (total_colour y_colour ∘ SND) x_v) =
  cv_MAP_o_total_colour_SND (from_list (from_pair cv$Num cv$Num) x_v) (from_sptree_sptree_spt cv$Num y_colour) -/
theorem MAP_o_total_colour_SND_ho (y_colour : spt Nat) (x_v : List (Nat × Nat)) :
    True →
      from_list cv.Num (MAP (total_colour y_colour ∘ Prod.snd) x_v) =
        cv_MAP_o_total_colour_SND (from_list (from_pair cv.Num cv.Num) x_v) (from_sptree_sptree_spt cv.Num y_colour) := by replayed

/- HOL4: T ⇒ from_list from_word (MAP (n2w ∘ ORD) x_v) = cv_MAP_o_n2w_ORD_explode (from_list from_char x_v) -/
theorem MAP_o_n2w_ORD_explode_ho (x_v : List char) :
    True →
      from_list (from_word : word (Fin 8) → cv) (MAP (n2w ∘ ORD) x_v) = cv_MAP_o_n2w_ORD_explode (from_list from_char x_v) := by replayed

/- HOL4: T ⇒
  from_list (from_pair b2c from_int) (MAP (lookup_mem y_m) x_v) =
  cv_MAP_lookup_mem (from_list cv$Num x_v) (from_sptree_sptree_spt (from_pair b2c from_int) y_m) -/
theorem MAP_lookup_mem_ho (y_m : spt (Prop × Int)) (x_v : List Nat) :
    True →
      from_list (from_pair b2c from_int) (MAP (lookup_mem y_m) x_v) =
        cv_MAP_lookup_mem (from_list cv.Num x_v) (from_sptree_sptree_spt (from_pair b2c from_int) y_m) := by replayed

/- HOL4: T ⇒
  from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog f_a))
    (MAP (λv1. case v1 of (v2,v4,v5) => (v2,comp_top y_v v4,v5)) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair'' (from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog f_a)) x_v)
    (from_sptree_sptree_spt cv$Num y_v) -/
theorem MAP_lam_pair_CASE_lam_lam_pair_ho {α : Type} [Nonempty α] (f_a : α → cv) (y_v : spt Nat) (x_v : List (Nat × stackLang.prog × α)) :
    True →
      from_list (from_pair cv.Num (from_pair from_stackLang_stackLang_prog f_a))
          (MAP
            (fun v1 =>
              match v1 with
              | (v2, v3) =>
                match v3 with
                | (v4, v5) => (v2, comp_top y_v v4, v5))
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam_pair''
          (from_list (from_pair cv.Num (from_pair from_stackLang_stackLang_prog f_a)) x_v)
          (from_sptree_sptree_spt cv.Num y_v) := by replayed

/- HOL4: T ⇒
  from_list cv$Num (MAP (λv0. case v0 of (v1,v2) => Num (v2 % &(2 ** y_bits))) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_Num_ (from_list (from_pair b2c from_int) x_v) (cv$Num y_bits) -/
theorem MAP_lam_pair_CASE_lam_lam_Num__ho (y_bits : Nat) (x_v : List (Prop × Int)) :
    True →
      from_list cv.Num
          (MAP
            (fun v0 =>
              match v0 with
              | (_, v2) => Num (int_mod v2 (int_of_num (2 ^ y_bits))))
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam_Num_ (from_list (from_pair b2c from_int) x_v) (cv.Num y_bits) := by replayed

/- HOL4: T ⇒
  from_list (from_pair cv$Num from_unit) (MAP (λv0. case v0 of (v1,v2) => (option_lookup y_y_v0 v1,v2)) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam___op (from_list (from_pair cv$Num from_unit) x_v) (from_sptree_sptree_spt cv$Num y_y_v0) -/
theorem MAP_lam_pair_CASE_lam_lam___op_ho (y_y_v0 : spt Nat) (x_v : List (Nat × Unit)) :
    True →
      from_list (from_pair cv.Num from_unit)
          (MAP
            (fun v0 =>
              match v0 with
              | (v1, v2) => (option_lookup y_y_v0 v1, v2))
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam___op (from_list (from_pair cv.Num from_unit) x_v)
          (from_sptree_sptree_spt cv.Num y_y_v0) := by replayed

/- HOL4: T ⇒
  from_list (from_pair cv$Num (from_pair cv$Num cv$Num)) (MAP (λv2. case v2 of (v3,v4) => (y_v0,v3,v4)) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam____' (from_list (from_pair cv$Num cv$Num) x_v) (cv$Num y_v0) -/
theorem MAP_lam_pair_CASE_lam_lam_____ho (y_v0 : Nat) (x_v : List (Nat × Nat)) :
    True →
      from_list (from_pair cv.Num (from_pair cv.Num cv.Num))
          (MAP
            (fun v2 =>
              match v2 with
              | (v3, v4) => (y_v0, v3, v4))
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam____' (from_list (from_pair cv.Num cv.Num) x_v) (cv.Num y_v0) := by replayed

/- HOL4: T ⇒
  from_list cv$Num (MAP (λv0. case v0 of (v1,v2) => y_f − 1 − (v1 DIV 2 − y_k)) x_v) =
  cv_MAP_lam_pair_CASE_lam_lam_____' (from_list (from_pair cv$Num from_unit) x_v) (cv$Num y_k) (cv$Num y_f) -/
theorem MAP_lam_pair_CASE_lam_lam______ho (y_f : Nat) (y_k : Nat) (x_v : List (Nat × Unit)) :
    True →
      from_list cv.Num
          (MAP
            (fun v0 =>
              match v0 with
              | (v1, _) => y_f - 1 - (v1 / 2 - y_k))
            x_v) =
        cv_MAP_lam_pair_CASE_lam_lam_____' (from_list (from_pair cv.Num from_unit) x_v) (cv.Num y_k) (cv.Num y_f) := by replayed

/- HOL4: T ⇒ from_sptree_sptree_spt from_unit (map (λv0. ()) x_v) = cv_map_lam_one (from_sptree_sptree_spt f_a x_v) -/
theorem map_lam_one_ho {α : Type} [Nonempty α] (x_v : spt α) (f_a : α → cv) :
    True →
      from_sptree_sptree_spt from_unit (map (fun v0 => ()) x_v) = cv_map_lam_one (from_sptree_sptree_spt f_a x_v) := by replayed

/- HOL4: T ⇒
  from_list (from_list (from_pair cv$Num cv$Num))
    (MAP (λv1. (let v2 = lookup v1 y_cur_ssa in case v2 of NONE => [] | SOME v3 => [(option_lookup y_tgt_ssa v1,v3)]))
       x_v) =
  cv_MAP_lam_LET_lam_option_CASE_NI (from_list cv$Num x_v) (from_sptree_sptree_spt cv$Num y_cur_ssa)
    (from_sptree_sptree_spt cv$Num y_tgt_ssa) -/
theorem MAP_lam_LET_lam_option_CASE_NI_ho (y_tgt_ssa : spt Nat) (y_cur_ssa : spt Nat) (x_v : List Nat) :
    True →
      from_list (from_list (from_pair cv.Num cv.Num))
          (MAP
            (fun v1 =>
              let v2 := lookup v1 y_cur_ssa;
              match v2 with
              | none => []
              | some v3 => [(option_lookup y_tgt_ssa v1, v3)])
            x_v) =
        cv_MAP_lam_LET_lam_option_CASE_NI (from_list cv.Num x_v) (from_sptree_sptree_spt cv.Num y_cur_ssa)
          (from_sptree_sptree_spt cv.Num y_tgt_ssa) := by replayed_kernel

/- HOL4: T ⇒ from_list from_wordLang_wordLang_prog (MAP (λv8. fake_move v8) x_v) = cv_MAP_lam_fake_move (from_list cv$Num x_v) -/
theorem MAP_lam_fake_move_ho (x_v : List Nat) :
    True →
      from_list from_wordLang_wordLang_prog (MAP (fun v8 => fake_move v8) x_v) =
        cv_MAP_lam_fake_move (from_list cv.Num x_v) := by replayed

/- HOL4: T ⇒ from_list (from_pair b2c from_int) (MAP (λv6. (F,v6)) x_v) = cv_MAP_lam___F (from_list from_int x_v) -/
theorem MAP_lam___F_ho (x_v : List Int) :
    True → from_list (from_pair b2c from_int) (MAP (fun v6 => (False, v6)) x_v) = cv_MAP_lam___F (from_list from_int x_v) := by replayed

/- HOL4: T ⇒
  from_list (from_pair cv$Num (from_pair cv$Num cv$Num)) (MAP (get_coalescecost y_v') x_v) =
  cv_MAP_get_coalescecost (from_list (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num))) x_v)
    (from_sptree_sptree_spt cv$Num y_v') -/
theorem MAP_get_coalescecost_ho (y_v' : spt Nat) (x_v : List (Nat × Nat × Nat × Nat)) :
    True →
      from_list (from_pair cv.Num (from_pair cv.Num cv.Num)) (MAP (get_coalescecost y_v') x_v) =
        cv_MAP_get_coalescecost (from_list (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num))) x_v)
          (from_sptree_sptree_spt cv.Num y_v') := by replayed

/- HOL4: T ⇒ from_list from_wordLang_wordLang_exp (MAP Const x_v) = cv_MAP_Const (from_list from_int x_v) -/
theorem MAP_Const_ho (x_v : List Int) :
    True → from_list from_wordLang_wordLang_exp (MAP wordLang.Const x_v) = cv_MAP_Const (from_list from_int x_v) := by replayed

/- HOL4: T ⇒ from_list b2c (MAP $¬ x_v) = cv_MAP___bits_of_num_Num_int_not (from_list b2c x_v) -/
theorem MAP___bits_of_num_Num_int_not_ho (x_v : List Prop) :
    True → from_list b2c (MAP (fun x => ¬x) x_v) = cv_MAP___bits_of_num_Num_int_not (from_list b2c x_v) := by replayed

/- HOL4: T ⇒
  from_list b2c (genlist x_i (λv1. MEM v1 y_v) x_v) =
  cv_genlist_0_lam_IN_LIST_TO_SET (cv$Num x_v) (from_list cv$Num y_v) (cv$Num x_i) -/
theorem genlist_0_lam_IN_LIST_TO_SET_ho (x_i : Nat) (y_v : List Nat) (x_v : Nat) :
    True →
      from_list b2c (genlist x_i (fun v1 => IN v1 (LIST_TO_SET y_v)) x_v) =
        cv_genlist_0_lam_IN_LIST_TO_SET (cv.Num x_v) (from_list cv.Num y_v) (cv.Num x_i) := by replayed

/- HOL4: T ⇒
  from_list cv$Num (genlist x_i (λv22. 2 * (v22 + 1)) x_v) = cv_genlist_0_lam___2___1_LENGTH (cv$Num x_v) (cv$Num x_i) -/
theorem genlist_0_lam___2___1_LENGTH_ho (x_i : Nat) (x_v : Nat) :
    True →
      from_list cv.Num (genlist x_i (fun v22 => 2 * (v22 + 1)) x_v) =
        cv_genlist_0_lam___2___1_LENGTH (cv.Num x_v) (cv.Num x_i) := by replayed

/- HOL4: T ⇒
  from_wordLang_wordLang_prog (FOLDR Seq x_e x_v) =
  cv_FOLDR_Seq_Skip_MAP_lam_fake_mo (from_list from_wordLang_wordLang_prog x_v) (from_wordLang_wordLang_prog x_e) -/
theorem FOLDR_Seq_Skip_MAP_lam_fake_mo_ho (x_e : wordLang.prog) (x_v : List wordLang.prog) :
    True →
      from_wordLang_wordLang_prog (FOLDR wordLang.Seq x_e x_v) =
        cv_FOLDR_Seq_Skip_MAP_lam_fake_mo (from_list from_wordLang_wordLang_prog x_v) (from_wordLang_wordLang_prog x_e) := by replayed

/- HOL4: T ⇒ from_int (FOLDR int_xor x_e x_v) = cv_FOLDR_int_xor_int_of_num_0 (from_list from_int x_v) (from_int x_e) -/
theorem FOLDR_int_xor_int_of_num_0_ho (x_e : Int) (x_v : List Int) :
    True → from_int (FOLDR int_xor x_e x_v) = cv_FOLDR_int_xor_int_of_num_0 (from_list from_int x_v) (from_int x_e) := by replayed

/- HOL4: T ⇒ from_int (FOLDR int_or x_e x_v) = cv_FOLDR_int_or_int_of_num_0 (from_list from_int x_v) (from_int x_e) -/
theorem FOLDR_int_or_int_of_num_0_ho (x_e : Int) (x_v : List Int) :
    True → from_int (FOLDR int_or x_e x_v) = cv_FOLDR_int_or_int_of_num_0 (from_list from_int x_v) (from_int x_e) := by replayed

/- HOL4: T ⇒ from_int (FOLDR int_and x_e x_v) = cv_FOLDR_int_and_int_neg_int_of_n (from_list from_int x_v) (from_int x_e) -/
theorem FOLDR_int_and_int_neg_int_of_n_ho (x_e : Int) (x_v : List Int) :
    True → from_int (FOLDR int_and x_e x_v) = cv_FOLDR_int_and_int_neg_int_of_n (from_list from_int x_v) (from_int x_e) := by replayed

/- HOL4: T ⇒ from_int (FOLDR $+ x_e x_v) = cv_FOLDR_int_add_int_of_num_0 (from_list from_int x_v) (from_int x_e) -/
theorem FOLDR_int_add_int_of_num_0_ho (x_e : Int) (x_v : List Int) :
    True → from_int (FOLDR HAdd.hAdd x_e x_v) = cv_FOLDR_int_add_int_of_num_0 (from_list from_int x_v) (from_int x_e) := by replayed

/- HOL4: T ⇒
  from_sptree_sptree_spt from_unit (FOLDR delete x_e x_v) =
  cv_FOLDR_delete_MAP_FST (from_list cv$Num x_v) (from_sptree_sptree_spt from_unit x_e) -/
theorem FOLDR_delete_MAP_FST_ho (x_e : spt Unit) (x_v : List Nat) :
    True →
      from_sptree_sptree_spt from_unit (FOLDR delete x_e x_v) =
        cv_FOLDR_delete_MAP_FST (from_list cv.Num x_v) (from_sptree_sptree_spt from_unit x_e) := by replayed

/- HOL4: T ⇒
  from_sptree_sptree_spt from_int (FOLDR delete x_e x_v) =
  cv_FOLDR_delete_filter_v_is_gc_co (from_list cv$Num x_v) (from_sptree_sptree_spt from_int x_e) -/
theorem FOLDR_delete_filter_v_is_gc_co_ho (x_e : spt Int) (x_v : List Nat) :
    True →
      from_sptree_sptree_spt from_int (FOLDR delete x_e x_v) =
        cv_FOLDR_delete_filter_v_is_gc_co (from_list cv.Num x_v) (from_sptree_sptree_spt from_int x_e) := by replayed

/- HOL4: T ⇒
  from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num))))
    (FOLDR add1_rhs_reg x_e x_v) =
  cv_FOLDR_add1_rhs_reg_MAP_SND (from_list cv$Num x_v)
    (from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num)))) x_e) -/
theorem FOLDR_add1_rhs_reg_MAP_SND_ho (x_e : spt (Nat × Nat × Nat × Nat × Nat)) (x_v : List Nat) :
    True →
      from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num))))
          (FOLDR add1_rhs_reg x_e x_v) =
        cv_FOLDR_add1_rhs_reg_MAP_SND (from_list cv.Num x_v)
          (from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num)))) x_e) := by replayed

/- HOL4: T ⇒
  from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num))))
    (FOLDR add1_lhs_reg x_e x_v) =
  cv_FOLDR_add1_lhs_reg_FOLDR_add1_ (from_list cv$Num x_v)
    (from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num)))) x_e) -/
theorem FOLDR_add1_lhs_reg_FOLDR_add1__ho (x_e : spt (Nat × Nat × Nat × Nat × Nat)) (x_v : List Nat) :
    True →
      from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num))))
          (FOLDR add1_lhs_reg x_e x_v) =
        cv_FOLDR_add1_lhs_reg_FOLDR_add1_ (from_list cv.Num x_v)
          (from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num)))) x_e) := by replayed

/- HOL4: T ⇒
  from_sptree_sptree_spt from_int (filter_v is_gc_const x_v) =
  cv_filter_v_is_gc_const (from_sptree_sptree_spt from_int x_v) -/
theorem filter_v_is_gc_const_ho (x_v : spt Int) :
    True →
      from_sptree_sptree_spt from_int (filter_v is_gc_const x_v) =
        cv_filter_v_is_gc_const (from_sptree_sptree_spt from_int x_v) := by replayed

/- HOL4: T ⇒
  from_list (from_pair cv$Num cv$Num) (FILTER (λv2. case v2 of (v3,v4) => lookup v3 y_live = SOME ()) x_v) =
  cv_FILTER_lam_pair_CASE_lam_lam__' (from_list (from_pair cv$Num cv$Num) x_v) (from_sptree_sptree_spt from_unit y_live) -/
theorem FILTER_lam_pair_CASE_lam_lam___ho (y_live : spt Unit) (x_v : List (Nat × Nat)) :
    True →
      from_list (from_pair cv.Num cv.Num)
          (FILTER
            (fun v2 =>
              match v2 with
              | (v3, _) => lookup v3 y_live = some ())
            x_v) =
        cv_FILTER_lam_pair_CASE_lam_lam__' (from_list (from_pair cv.Num cv.Num) x_v)
          (from_sptree_sptree_spt from_unit y_live) := by replayed

/- HOL4: T ⇒
  from_list (from_pair cv$Num cv$Num) (FILTER (λv1. case v1 of (v2,v3) => v2 ≠ v3) x_v) =
  cv_FILTER_lam_pair_CASE_lam_lam___2' (from_list (from_pair cv$Num cv$Num) x_v) -/
theorem FILTER_lam_pair_CASE_lam_lam___2_ho (x_v : List (Nat × Nat)) :
    True →
      from_list (from_pair cv.Num cv.Num)
          (FILTER
            (fun v1 =>
              match v1 with
              | (v2, v3) => ¬v2 = v3)
            x_v) =
        cv_FILTER_lam_pair_CASE_lam_lam___2' (from_list (from_pair cv.Num cv.Num) x_v) := by replayed

/- HOL4: T ⇒
  from_list (from_pair cv$Num cv$Num) (FILTER (λv10. case v10 of (v11,v12) => ¬MEM v11 y_v) x_v) =
  cv_FILTER_lam_pair_CASE_lam_lam___1' (from_list (from_pair cv$Num cv$Num) x_v) (from_list cv$Num y_v) -/
theorem FILTER_lam_pair_CASE_lam_lam___1_ho (y_v : List Nat) (x_v : List (Nat × Nat)) :
    True →
      from_list (from_pair cv.Num cv.Num)
          (FILTER
            (fun v10 =>
              match v10 with
              | (v11, _) => ¬IN v11 (LIST_TO_SET y_v))
            x_v) =
        cv_FILTER_lam_pair_CASE_lam_lam___1' (from_list (from_pair cv.Num cv.Num) x_v) (from_list cv.Num y_v) := by replayed

/- HOL4: T ⇒
  from_list from_stackLang_stackLang_store_name (FILTER (λv17. MEM v17 y_v1'') x_v) =
  cv_FILTER_lam_IN_LIST_TO_SET (from_list from_stackLang_stackLang_store_name x_v)
    (from_list from_stackLang_stackLang_store_name y_v1'') -/
theorem FILTER_lam_IN_LIST_TO_SET_ho (y_v1'' : List store_name) (x_v : List store_name) :
    True →
      from_list from_stackLang_stackLang_store_name (FILTER (fun v17 => IN v17 (LIST_TO_SET y_v1'')) x_v) =
        cv_FILTER_lam_IN_LIST_TO_SET (from_list from_stackLang_stackLang_store_name x_v)
          (from_list from_stackLang_stackLang_store_name y_v1'') := by replayed

/- HOL4: T ⇒
  from_list cv$Num (FILTER (λv1. lookup v1 y_ssa = NONE) x_v) =
  cv_FILTER_lam___lookup_NONE (from_list cv$Num x_v) (from_sptree_sptree_spt cv$Num y_ssa) -/
theorem FILTER_lam___lookup_NONE_ho (y_ssa : spt Nat) (x_v : List Nat) :
    True →
      from_list cv.Num (FILTER (fun v1 => lookup v1 y_ssa = none) x_v) =
        cv_FILTER_lam___lookup_NONE (from_list cv.Num x_v) (from_sptree_sptree_spt cv.Num y_ssa) := by replayed

/- HOL4: T ⇒
  from_list from_stackLang_stackLang_store_name (FILTER (λv2. y_v1 ≠ v2) x_v) =
  cv_FILTER_lam____ (from_list from_stackLang_stackLang_store_name x_v) (from_stackLang_stackLang_store_name y_v1) -/
theorem FILTER_lam_____ho (y_v1 : store_name) (x_v : List store_name) :
    True →
      from_list from_stackLang_stackLang_store_name (FILTER (fun v2 => ¬y_v1 = v2) x_v) =
        cv_FILTER_lam____ (from_list from_stackLang_stackLang_store_name x_v) (from_stackLang_stackLang_store_name y_v1) := by replayed

/- HOL4: T ⇒
  b2c (EVERY (λv2. case v2 of (v3,v4) => total_colour y_v0 v3 ≠ total_colour y_v0 v4) x_v) =
  cv_EVERY_lam_pair_CASE_lam_lam___ (from_list (from_pair cv$Num cv$Num) x_v) (from_sptree_sptree_spt cv$Num y_v0) -/
theorem EVERY_lam_pair_CASE_lam_lam____ho (y_v0 : spt Nat) (x_v : List (Nat × Nat)) :
    True →
      b2c
          (EVERY
            (fun v2 =>
              match v2 with
              | (v3, v4) => ¬total_colour y_v0 v3 = total_colour y_v0 v4)
            x_v) =
        cv_EVERY_lam_pair_CASE_lam_lam___ (from_list (from_pair cv.Num cv.Num) x_v) (from_sptree_sptree_spt cv.Num y_v0) := by replayed

/- HOL4: from_stackLang_stackLang_prog (wRegWrite2_lam_wRegWrite1_lam_ x_v x_r y_kf y_v0 y_v2) =
  cv_wRegWrite2_lam_wRegWrite1_lam_ (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r)
    (from_pair cv$Num (from_pair cv$Num cv$Num) y_kf) (cv$Num y_v0) (cv$Num y_v2) -/
theorem cv_wRegWrite2_lam_wRegWrite1_lam__thm (x_v : Nat × Nat × Nat) (x_r : Nat) (y_kf : Nat × Nat × Nat) (y_v0 : Nat) (y_v2 : Nat) :
    from_stackLang_stackLang_prog (wRegWrite2_lam_wRegWrite1_lam_ x_v x_r y_kf y_v0 y_v2) =
      cv_wRegWrite2_lam_wRegWrite1_lam_ (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r)
        (from_pair cv.Num (from_pair cv.Num cv.Num) y_kf) (cv.Num y_v0) (cv.Num y_v2) := by replayed

/- HOL4: from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_Mem_Load_A x_v x_r y_v2 y_v1) =
  cv_wRegWrite1_lam_Inst_Mem_Load_A (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (from_int y_v2)
    (cv$Num y_v1) -/
theorem cv_wRegWrite1_lam_Inst_Mem_Load_A_thm (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v2 : Int) (y_v1 : Nat) :
    from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_Mem_Load_A x_v x_r y_v2 y_v1) =
      cv_wRegWrite1_lam_Inst_Mem_Load_A (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (from_int y_v2)
        (cv.Num y_v1) := by replayed

/- HOL4: from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_Mem_Load8_ x_v x_r y_v2 y_v1) =
  cv_wRegWrite1_lam_Inst_Mem_Load8_ (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (from_int y_v2)
    (cv$Num y_v1) -/
theorem cv_wRegWrite1_lam_Inst_Mem_Load8__thm (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v2 : Int) (y_v1 : Nat) :
    from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_Mem_Load8_ x_v x_r y_v2 y_v1) =
      cv_wRegWrite1_lam_Inst_Mem_Load8_ (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (from_int y_v2)
        (cv.Num y_v1) := by replayed

/- HOL4: from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_Mem_Load32 x_v x_r y_v2 y_v1) =
  cv_wRegWrite1_lam_Inst_Mem_Load32 (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (from_int y_v2)
    (cv$Num y_v1) -/
theorem cv_wRegWrite1_lam_Inst_Mem_Load32_thm (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v2 : Int) (y_v1 : Nat) :
    from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_Mem_Load32 x_v x_r y_v2 y_v1) =
      cv_wRegWrite1_lam_Inst_Mem_Load32 (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (from_int y_v2)
        (cv.Num y_v1) := by replayed

/- HOL4: from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_FP_FPMovTo x_v x_r y_v2) =
  cv_wRegWrite1_lam_Inst_FP_FPMovTo (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (cv$Num y_v2) -/
theorem cv_wRegWrite1_lam_Inst_FP_FPMovTo_thm (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v2 : Nat) :
    from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_FP_FPMovTo x_v x_r y_v2) =
      cv_wRegWrite1_lam_Inst_FP_FPMovTo (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (cv.Num y_v2) := by replayed

/- HOL4: from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_FP_FPMovTo_2 x_v x_r y_y_v2 y_v) =
  cv_wRegWrite1_lam_Inst_FP_FPMovTo_2 (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (cv$Num y_y_v2)
    (cv$Num y_v) -/
theorem cv_wRegWrite1_lam_Inst_FP_FPMovTo_2_thm (x_v : Nat × Nat × Nat) (x_r : Nat) (y_y_v2 : Nat) (y_v : Nat) :
    from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_FP_FPMovTo_2 x_v x_r y_y_v2 y_v) =
      cv_wRegWrite1_lam_Inst_FP_FPMovTo_2 (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (cv.Num y_y_v2)
        (cv.Num y_v) := by replayed

/- HOL4: from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_FP_FPLessE x_v x_r y_v2 y_v1) =
  cv_wRegWrite1_lam_Inst_FP_FPLessE (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (cv$Num y_v2)
    (cv$Num y_v1) -/
theorem cv_wRegWrite1_lam_Inst_FP_FPLessE_thm (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v2 : Nat) (y_v1 : Nat) :
    from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_FP_FPLessE x_v x_r y_v2 y_v1) =
      cv_wRegWrite1_lam_Inst_FP_FPLessE (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (cv.Num y_v2)
        (cv.Num y_v1) := by replayed

/- HOL4: from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_FP_FPLess x_v x_r y_v2 y_v1) =
  cv_wRegWrite1_lam_Inst_FP_FPLess (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (cv$Num y_v2)
    (cv$Num y_v1) -/
theorem cv_wRegWrite1_lam_Inst_FP_FPLess_thm (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v2 : Nat) (y_v1 : Nat) :
    from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_FP_FPLess x_v x_r y_v2 y_v1) =
      cv_wRegWrite1_lam_Inst_FP_FPLess (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (cv.Num y_v2)
        (cv.Num y_v1) := by replayed

/- HOL4: from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_FP_FPEqual x_v x_r y_v2 y_v1) =
  cv_wRegWrite1_lam_Inst_FP_FPEqual (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (cv$Num y_v2)
    (cv$Num y_v1) -/
theorem cv_wRegWrite1_lam_Inst_FP_FPEqual_thm (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v2 : Nat) (y_v1 : Nat) :
    from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_FP_FPEqual x_v x_r y_v2 y_v1) =
      cv_wRegWrite1_lam_Inst_FP_FPEqual (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (cv.Num y_v2)
        (cv.Num y_v1) := by replayed

/- HOL4: from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_Const x_v x_r y_v1) =
  cv_wRegWrite1_lam_Inst_Const (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (from_int y_v1) -/
theorem cv_wRegWrite1_lam_Inst_Const_thm (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v1 : Int) :
    from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_Const x_v x_r y_v1) =
      cv_wRegWrite1_lam_Inst_Const (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (from_int y_v1) := by replayed

/- HOL4: from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_Arith_SubO x_v x_r y_v3 y_v2 y_v1) =
  cv_wRegWrite1_lam_Inst_Arith_SubO (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (cv$Num y_v3)
    (cv$Num y_v2) (cv$Num y_v1) -/
theorem cv_wRegWrite1_lam_Inst_Arith_SubO_thm (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v3 : Nat) (y_v2 : Nat) (y_v1 : Nat) :
    from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_Arith_SubO x_v x_r y_v3 y_v2 y_v1) =
      cv_wRegWrite1_lam_Inst_Arith_SubO (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (cv.Num y_v3)
        (cv.Num y_v2) (cv.Num y_v1) := by replayed

/- HOL4: from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_Arith_Shif x_v x_r y_v1 y_v2 y_v0) =
  cv_wRegWrite1_lam_Inst_Arith_Shif (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (cv$Num y_v1)
    (cv$Num y_v2) (from_ast_ast_shift y_v0) -/
theorem cv_wRegWrite1_lam_Inst_Arith_Shif_thm (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v1 : Nat) (y_v2 : Nat) (y_v0 : shift) :
    from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_Arith_Shif x_v x_r y_v1 y_v2 y_v0) =
      cv_wRegWrite1_lam_Inst_Arith_Shif (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (cv.Num y_v1)
        (cv.Num y_v2) (from_ast_ast_shift y_v0) := by replayed

/- HOL4: from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_Arith_Shif_2 x_v x_r y_v2 y_v1 y_v0) =
  cv_wRegWrite1_lam_Inst_Arith_Shif_2 (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (from_int y_v2)
    (cv$Num y_v1) (from_ast_ast_shift y_v0) -/
theorem cv_wRegWrite1_lam_Inst_Arith_Shif_2_thm (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v2 : Int) (y_v1 : Nat) (y_v0 : shift) :
    from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_Arith_Shif_2 x_v x_r y_v2 y_v1 y_v0) =
      cv_wRegWrite1_lam_Inst_Arith_Shif_2 (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (from_int y_v2)
        (cv.Num y_v1) (from_ast_ast_shift y_v0) := by replayed

/- HOL4: from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_Arith_IMul x_v x_r y_v3 y_v2 y_v1) =
  cv_wRegWrite1_lam_Inst_Arith_IMul (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (cv$Num y_v3)
    (cv$Num y_v2) (cv$Num y_v1) -/
theorem cv_wRegWrite1_lam_Inst_Arith_IMul_thm (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v3 : Nat) (y_v2 : Nat) (y_v1 : Nat) :
    from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_Arith_IMul x_v x_r y_v3 y_v2 y_v1) =
      cv_wRegWrite1_lam_Inst_Arith_IMul (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (cv.Num y_v3)
        (cv.Num y_v2) (cv.Num y_v1) := by replayed

/- HOL4: from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_Arith_Div x_v x_r y_v2 y_v1) =
  cv_wRegWrite1_lam_Inst_Arith_Div (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (cv$Num y_v2)
    (cv$Num y_v1) -/
theorem cv_wRegWrite1_lam_Inst_Arith_Div_thm (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v2 : Nat) (y_v1 : Nat) :
    from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_Arith_Div x_v x_r y_v2 y_v1) =
      cv_wRegWrite1_lam_Inst_Arith_Div (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (cv.Num y_v2)
        (cv.Num y_v1) := by replayed

/- HOL4: from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_Arith_Bino x_v x_r y_v1 y_v2 y_v0) =
  cv_wRegWrite1_lam_Inst_Arith_Bino (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (cv$Num y_v1)
    (cv$Num y_v2) (from_asm_asm_binop y_v0) -/
theorem cv_wRegWrite1_lam_Inst_Arith_Bino_thm (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v1 : Nat) (y_v2 : Nat) (y_v0 : binop) :
    from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_Arith_Bino x_v x_r y_v1 y_v2 y_v0) =
      cv_wRegWrite1_lam_Inst_Arith_Bino (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (cv.Num y_v1)
        (cv.Num y_v2) (from_asm_asm_binop y_v0) := by replayed

/- HOL4: from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_Arith_Bino_2 x_v x_r y_v2 y_v1 y_v0) =
  cv_wRegWrite1_lam_Inst_Arith_Bino_2 (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (from_int y_v2)
    (cv$Num y_v1) (from_asm_asm_binop y_v0) -/
theorem cv_wRegWrite1_lam_Inst_Arith_Bino_2_thm (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v2 : Int) (y_v1 : Nat) (y_v0 : binop) :
    from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_Arith_Bino_2 x_v x_r y_v2 y_v1 y_v0) =
      cv_wRegWrite1_lam_Inst_Arith_Bino_2 (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (from_int y_v2)
        (cv.Num y_v1) (from_asm_asm_binop y_v0) := by replayed

/- HOL4: from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_Arith_AddO x_v x_r y_v3 y_v2 y_v1) =
  cv_wRegWrite1_lam_Inst_Arith_AddO (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (cv$Num y_v3)
    (cv$Num y_v2) (cv$Num y_v1) -/
theorem cv_wRegWrite1_lam_Inst_Arith_AddO_thm (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v3 : Nat) (y_v2 : Nat) (y_v1 : Nat) :
    from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_Arith_AddO x_v x_r y_v3 y_v2 y_v1) =
      cv_wRegWrite1_lam_Inst_Arith_AddO (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (cv.Num y_v3)
        (cv.Num y_v2) (cv.Num y_v1) := by replayed

/- HOL4: from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_Arith_AddC x_v x_r y_v3 y_v2 y_v1) =
  cv_wRegWrite1_lam_Inst_Arith_AddC (from_pair cv$Num (from_pair cv$Num cv$Num) x_v) (cv$Num x_r) (cv$Num y_v3)
    (cv$Num y_v2) (cv$Num y_v1) -/
theorem cv_wRegWrite1_lam_Inst_Arith_AddC_thm (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v3 : Nat) (y_v2 : Nat) (y_v1 : Nat) :
    from_stackLang_stackLang_prog (wRegWrite1_lam_Inst_Arith_AddC x_v x_r y_v3 y_v2 y_v1) =
      cv_wRegWrite1_lam_Inst_Arith_AddC (from_pair cv.Num (from_pair cv.Num cv.Num) x_v) (cv.Num x_r) (cv.Num y_v3)
        (cv.Num y_v2) (cv.Num y_v1) := by replayed

/- HOL4: cv$Num (max_var bits v) = cv_wordLang_max_var (cv$Num bits) (from_wordLang_wordLang_prog v) -/
theorem cv_wordLang_max_var_thm (bits : Nat) (v : wordLang.prog) :
    cv.Num (max_var bits v) = cv_wordLang_max_var (cv.Num bits) (from_wordLang_wordLang_prog v) := by replayed

/- HOL4: cv$Num (max_var_inst bits v) = cv_wordLang_max_var_inst (cv$Num bits) (from_asm_asm_inst v) -/
theorem cv_wordLang_max_var_inst_thm (bits : Nat) (v : inst) :
    cv.Num (max_var_inst bits v) = cv_wordLang_max_var_inst (cv.Num bits) (from_asm_asm_inst v) := by replayed

/- HOL4: (wordLang_max_var_exp_pre v ⇒ cv$Num (max_var_exp v) = cv_wordLang_max_var_exp (from_wordLang_wordLang_exp v)) ∧
  (backend_cv_max_var_exp_list_pre v ⇒
   cv$Num (max_var_exp_list v) = cv_backend_cv_max_var_exp_list (from_list from_wordLang_wordLang_exp v)) -/
theorem cv_wordLang_max_var_exp_thm (v : exp) :
    ∀ (v_1 : List exp),
      (wordLang_max_var_exp_pre v → cv.Num (max_var_exp v) = cv_wordLang_max_var_exp (from_wordLang_wordLang_exp v)) ∧
        (backend_cv_max_var_exp_list_pre v_1 →
          cv.Num (max_var_exp_list v_1) = cv_backend_cv_max_var_exp_list (from_list from_wordLang_wordLang_exp v_1)) := by replayed

/- HOL4: cv$Num (cutsets_max c) =
  cv_wordLang_cutsets_max (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit) c) -/
theorem cv_wordLang_cutsets_max_thm (c : spt Unit × spt Unit) :
    cv.Num (cutsets_max c) =
      cv_wordLang_cutsets_max (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit) c) := by replayed

/- HOL4: from_stackLang_stackLang_prog (wStackStore v x) =
  cv_word_to_stack_wStackStore (from_list (from_pair cv$Num cv$Num) v) (from_stackLang_stackLang_prog x) -/
theorem cv_word_to_stack_wStackStore_thm (v : List (Nat × Nat)) (x : stackLang.prog) :
    from_stackLang_stackLang_prog (wStackStore v x) =
      cv_word_to_stack_wStackStore (from_list (from_pair cv.Num cv.Num) v) (from_stackLang_stackLang_prog x) := by replayed

/- HOL4: from_stackLang_stackLang_prog (wStackLoad v x) =
  cv_word_to_stack_wStackLoad (from_list (from_pair cv$Num cv$Num) v) (from_stackLang_stackLang_prog x) -/
theorem cv_word_to_stack_wStackLoad_thm (v : List (Nat × Nat)) (x : stackLang.prog) :
    from_stackLang_stackLang_prog (wStackLoad v x) =
      cv_word_to_stack_wStackLoad (from_list (from_pair cv.Num cv.Num) v) (from_stackLang_stackLang_prog x) := by replayed

/- HOL4: from_list cv$Num (write_bitmap bits live k f) =
  cv_word_to_stack_write_bitmap (cv$Num bits) (from_sptree_sptree_spt from_unit live) (cv$Num k) (cv$Num f) -/
theorem cv_word_to_stack_write_bitmap_thm (bits : Nat) (live : spt Unit) (k : Nat) (f : Nat) :
    from_list cv.Num (write_bitmap bits live k f) =
      cv_word_to_stack_write_bitmap (cv.Num bits) (from_sptree_sptree_spt from_unit live) (cv.Num k) (cv.Num f) := by replayed

/- HOL4: from_pair (from_list (from_pair cv$Num cv$Num)) cv$Num (wReg2 r v) =
  cv_word_to_stack_wReg2 (cv$Num r) (from_pair cv$Num (from_pair cv$Num cv$Num) v) -/
theorem cv_word_to_stack_wReg2_thm (r : Nat) (v : Nat × Nat × Nat) :
    from_pair (from_list (from_pair cv.Num cv.Num)) cv.Num (wReg2 r v) =
      cv_word_to_stack_wReg2 (cv.Num r) (from_pair cv.Num (from_pair cv.Num cv.Num) v) := by replayed

/- HOL4: from_pair (from_list (from_pair cv$Num cv$Num)) cv$Num (wReg1 r v) =
  cv_word_to_stack_wReg1 (cv$Num r) (from_pair cv$Num (from_pair cv$Num cv$Num) v) -/
theorem cv_word_to_stack_wReg1_thm (r : Nat) (v : Nat × Nat × Nat) :
    from_pair (from_list (from_pair cv.Num cv.Num)) cv.Num (wReg1 r v) =
      cv_word_to_stack_wReg1 (cv.Num r) (from_pair cv.Num (from_pair cv.Num cv.Num) v) := by replayed

/- HOL4: from_list cv$Num (word_list xs d) = cv_word_to_stack_word_list (from_list b2c xs) (cv$Num d) -/
theorem cv_word_to_stack_word_list_thm (xs : List Prop) (d : Nat) :
    from_list cv.Num (word_list (List.map (fun x => decide x) xs) d) =
      cv_word_to_stack_word_list (from_list b2c xs) (cv.Num d) := by replayed

/- HOL4: from_stackLang_stackLang_prog (wMoveSingle v0 v) =
  cv_word_to_stack_wMoveSingle (from_pair (from_sum cv$Num cv$Num) (from_sum cv$Num cv$Num) v0)
    (from_pair cv$Num (from_pair cv$Num cv$Num) v) -/
theorem cv_word_to_stack_wMoveSingle_thm (v0 : (Nat ⊕ Nat) × (Nat ⊕ Nat)) (v : Nat × Nat × Nat) :
    from_stackLang_stackLang_prog (wMoveSingle v0 v) =
      cv_word_to_stack_wMoveSingle (from_pair (from_sum cv.Num cv.Num) (from_sum cv.Num cv.Num) v0)
        (from_pair cv.Num (from_pair cv.Num cv.Num) v) := by replayed

/- HOL4: from_stackLang_stackLang_prog (wMoveAux v kf) =
  cv_word_to_stack_wMoveAux (from_list (from_pair (from_sum cv$Num cv$Num) (from_sum cv$Num cv$Num)) v)
    (from_pair cv$Num (from_pair cv$Num cv$Num) kf) -/
theorem cv_word_to_stack_wMoveAux_thm (v : List ((Nat ⊕ Nat) × (Nat ⊕ Nat))) (kf : Nat × Nat × Nat) :
    from_stackLang_stackLang_prog (wMoveAux v kf) =
      cv_word_to_stack_wMoveAux (from_list (from_pair (from_sum cv.Num cv.Num) (from_sum cv.Num cv.Num)) v)
        (from_pair cv.Num (from_pair cv.Num cv.Num) kf) := by replayed

/- HOL4: from_stackLang_stackLang_prog (wMove xs v) =
  cv_word_to_stack_wMove (from_list (from_pair cv$Num cv$Num) xs) (from_pair cv$Num (from_pair cv$Num cv$Num) v) -/
theorem cv_word_to_stack_wMove_thm (xs : List (Nat × Nat)) (v : Nat × Nat × Nat) :
    from_stackLang_stackLang_prog (wMove xs v) =
      cv_word_to_stack_wMove (from_list (from_pair cv.Num cv.Num) xs) (from_pair cv.Num (from_pair cv.Num cv.Num) v) := by replayed

/- HOL4: from_pair from_stackLang_stackLang_prog (from_pair (from_misc_misc_app_list cv$Num) cv$Num)
    (wLive bits live bitmaps v) =
  cv_word_to_stack_wLive (cv$Num bits)
    (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit) live)
    (from_pair (from_misc_misc_app_list cv$Num) cv$Num bitmaps) (from_pair cv$Num (from_pair cv$Num cv$Num) v) -/
theorem cv_word_to_stack_wLive_thm (bits : Nat) (live : spt Unit × spt Unit) (bitmaps : app_list Nat × Nat) (v : Nat × Nat × Nat) :
    from_pair from_stackLang_stackLang_prog (from_pair (from_misc_misc_app_list cv.Num) cv.Num)
        (wLive bits live bitmaps v) =
      cv_word_to_stack_wLive (cv.Num bits)
        (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit) live)
        (from_pair (from_misc_misc_app_list cv.Num) cv.Num bitmaps) (from_pair cv.Num (from_pair cv.Num cv.Num) v) := by replayed

/- HOL4: from_stackLang_stackLang_prog (wInst aw v kf) =
  cv_word_to_stack_wInst (from_asm_asm_arch_width aw) (from_asm_asm_inst v)
    (from_pair cv$Num (from_pair cv$Num cv$Num) kf) -/
theorem cv_word_to_stack_wInst_thm (aw : arch_width) (v : inst) (kf : Nat × Nat × Nat) :
    from_stackLang_stackLang_prog (wInst aw v kf) =
      cv_word_to_stack_wInst (from_asm_asm_arch_width aw) (from_asm_asm_inst v)
        (from_pair cv.Num (from_pair cv.Num cv.Num) kf) := by replayed

/- HOL4: from_stackLang_stackLang_prog (store_consts_stub k) = cv_word_to_stack_store_consts_stub (cv$Num k) -/
theorem cv_word_to_stack_store_consts_stub_thm (k : Nat) :
    from_stackLang_stackLang_prog (store_consts_stub k) = cv_word_to_stack_store_consts_stub (cv.Num k) := by replayed

/- HOL4: from_stackLang_stackLang_prog (StackHandlerArgs perf dest arg_count v) =
  cv_word_to_stack_StackHandlerArgs (b2c perf) (from_sum cv$Num cv$Num dest) (cv$Num arg_count)
    (from_pair cv$Num (from_pair cv$Num cv$Num) v) -/
theorem cv_word_to_stack_StackHandlerArgs_thm (perf : Prop) (dest : Nat ⊕ Nat) (arg_count : Nat) (v : Nat × Nat × Nat) :
    from_stackLang_stackLang_prog (StackHandlerArgs (decide perf) dest arg_count v) =
      cv_word_to_stack_StackHandlerArgs (b2c perf) (from_sum cv.Num cv.Num dest) (cv.Num arg_count)
        (from_pair cv.Num (from_pair cv.Num cv.Num) v) := by replayed

/- HOL4: from_stackLang_stackLang_prog (StackArgs dest arg_count v) =
  cv_word_to_stack_StackArgs (from_sum cv$Num cv$Num dest) (cv$Num arg_count)
    (from_pair cv$Num (from_pair cv$Num cv$Num) v) -/
theorem cv_word_to_stack_StackArgs_thm (dest : Nat ⊕ Nat) (arg_count : Nat) (v : Nat × Nat × Nat) :
    from_stackLang_stackLang_prog (StackArgs dest arg_count v) =
      cv_word_to_stack_StackArgs (from_sum cv.Num cv.Num dest) (cv.Num arg_count)
        (from_pair cv.Num (from_pair cv.Num cv.Num) v) := by replayed

/- HOL4: from_stackLang_stackLang_prog (stack_move v start offset i p) =
  cv_word_to_stack_stack_move (cv$Num v) (cv$Num start) (cv$Num offset) (cv$Num i) (from_stackLang_stackLang_prog p) -/
theorem cv_word_to_stack_stack_move_thm (v : Nat) (start : Nat) (offset : Nat) (i : Nat) (p : stackLang.prog) :
    from_stackLang_stackLang_prog (stack_move v start offset i p) =
      cv_word_to_stack_stack_move (cv.Num v) (cv.Num start) (cv.Num offset) (cv.Num i) (from_stackLang_stackLang_prog p) := by replayed

/- HOL4: cv$Num (stack_free dest arg_count v) =
  cv_word_to_stack_stack_free (from_sum cv$Num cv$Num dest) (cv$Num arg_count)
    (from_pair cv$Num (from_pair cv$Num cv$Num) v) -/
theorem cv_word_to_stack_stack_free_thm (dest : Nat ⊕ Nat) (arg_count : Nat) (v : Nat × Nat × Nat) :
    cv.Num (word_to_stack.stack_free dest arg_count v) =
      cv_word_to_stack_stack_free (from_sum cv.Num cv.Num dest) (cv.Num arg_count)
        (from_pair cv.Num (from_pair cv.Num cv.Num) v) := by replayed

/- HOL4: from_stackLang_stackLang_prog (SeqStackFree n p) =
  cv_word_to_stack_SeqStackFree (cv$Num n) (from_stackLang_stackLang_prog p) -/
theorem cv_word_to_stack_SeqStackFree_thm (n : Nat) (p : stackLang.prog) :
    from_stackLang_stackLang_prog (SeqStackFree n p) =
      cv_word_to_stack_SeqStackFree (cv.Num n) (from_stackLang_stackLang_prog p) := by replayed

/- HOL4: from_stackLang_stackLang_prog (raise_stub perf k) = cv_word_to_stack_raise_stub (b2c perf) (cv$Num k) -/
theorem cv_word_to_stack_raise_stub_thm (perf : Prop) (k : Nat) :
    from_stackLang_stackLang_prog (raise_stub (decide perf) k) = cv_word_to_stack_raise_stub (b2c perf) (cv.Num k) := by replayed

/- HOL4: from_stackLang_stackLang_prog (PushHandler perf l1 l2 v) =
  cv_word_to_stack_PushHandler (b2c perf) (cv$Num l1) (cv$Num l2) (from_pair cv$Num (from_pair cv$Num cv$Num) v) -/
theorem cv_word_to_stack_PushHandler_thm (perf : Prop) (l1 : Nat) (l2 : Nat) (v : Nat × Nat × Nat) :
    from_stackLang_stackLang_prog (PushHandler (decide perf) l1 l2 v) =
      cv_word_to_stack_PushHandler (b2c perf) (cv.Num l1) (cv.Num l2) (from_pair cv.Num (from_pair cv.Num cv.Num) v) := by replayed

/- HOL4: from_stackLang_stackLang_prog (PopHandler perf v prog) =
  cv_word_to_stack_PopHandler (b2c perf) (from_pair cv$Num (from_pair cv$Num cv$Num) v)
    (from_stackLang_stackLang_prog prog) -/
theorem cv_word_to_stack_PopHandler_thm (perf : Prop) (v : Nat × Nat × Nat) (prog : stackLang.prog) :
    from_stackLang_stackLang_prog (PopHandler (decide perf) v prog) =
      cv_word_to_stack_PopHandler (b2c perf) (from_pair cv.Num (from_pair cv.Num cv.Num) v)
        (from_stackLang_stackLang_prog prog) := by replayed

/- HOL4: from_stackLang_stackLang_prog perf_call_suffix = cv_word_to_stack_perf_call_suffix (cv$Num 0) -/
theorem cv_word_to_stack_perf_call_suffix_thm :
    from_stackLang_stackLang_prog perf_call_suffix = cv_word_to_stack_perf_call_suffix (cv.Num 0) := by replayed

/- HOL4: from_stackLang_stackLang_prog (perf_call_prefix l1 l2 k) =
  cv_word_to_stack_perf_call_prefix (cv$Num l1) (cv$Num l2) (cv$Num k) -/
theorem cv_word_to_stack_perf_call_prefix_thm (l1 : Nat) (l2 : Nat) (k : Nat) :
    from_stackLang_stackLang_prog (perf_call_prefix l1 l2 k) =
      cv_word_to_stack_perf_call_prefix (cv.Num l1) (cv.Num l2) (cv.Num k) := by replayed

/- HOL4: cv$Num (num_stack_ret k vs) = cv_word_to_stack_num_stack_ret (cv$Num k) (from_list cv$Num vs) -/
theorem cv_word_to_stack_num_stack_ret_thm (k : Nat) (vs : List Nat) :
    cv.Num (num_stack_ret k vs) = cv_word_to_stack_num_stack_ret (cv.Num k) (from_list cv.Num vs) := by replayed

/- HOL4: from_stackLang_stackLang_prog (copy_ret perf is_handle v vs kont) =
  cv_word_to_stack_copy_ret (b2c perf) (b2c is_handle) (from_pair cv$Num (from_pair cv$Num cv$Num) v)
    (from_list cv$Num vs) (from_stackLang_stackLang_prog kont) -/
theorem cv_word_to_stack_copy_ret_thm (perf : Prop) (is_handle : Prop) (v : Nat × Nat × Nat) (vs : List Nat) (kont : stackLang.prog) :
    from_stackLang_stackLang_prog (copy_ret (decide perf) (decide is_handle) v vs kont) =
      cv_word_to_stack_copy_ret (b2c perf) (b2c is_handle) (from_pair cv.Num (from_pair cv.Num cv.Num) v)
        (from_list cv.Num vs) (from_stackLang_stackLang_prog kont) := by replayed

/- HOL4: from_stackLang_stackLang_prog (copy_ret_aux k f n) = cv_word_to_stack_copy_ret_aux (cv$Num k) (cv$Num f) (cv$Num n) -/
theorem cv_word_to_stack_copy_ret_aux_thm (k : Nat) (f : Nat) (n : Nat) :
    from_stackLang_stackLang_prog (copy_ret_aux k f n) = cv_word_to_stack_copy_ret_aux (cv.Num k) (cv.Num f) (cv.Num n) := by replayed

/- HOL4: word_to_stack_const_words_to_bitmap_pre bits ws ws_len ⇒
  from_list cv$Num (const_words_to_bitmap bits ws ws_len) =
  cv_word_to_stack_const_words_to_bitmap (cv$Num bits) (from_list (from_pair b2c from_int) ws) (cv$Num ws_len) -/
theorem cv_word_to_stack_const_words_to_bitmap_thm (bits : Nat) (ws : List (Prop × Int)) (ws_len : Nat) :
    word_to_stack_const_words_to_bitmap_pre bits ws ws_len →
      from_list cv.Num (const_words_to_bitmap bits ws ws_len) =
        cv_word_to_stack_const_words_to_bitmap (cv.Num bits) (from_list (from_pair b2c from_int) ws) (cv.Num ws_len) := by replayed

/- HOL4: cv$Num (chunk_to_bits v) = cv_word_to_stack_chunk_to_bits (from_list (from_pair b2c from_int) v) -/
theorem cv_word_to_stack_chunk_to_bits_thm (v : List (Prop × Int)) :
    cv.Num (chunk_to_bits v) = cv_word_to_stack_chunk_to_bits (from_list (from_pair b2c from_int) v) := by replayed

/- HOL4: from_list cv$Num (chunk_to_bitmap bits ws) =
  cv_word_to_stack_chunk_to_bitmap (cv$Num bits) (from_list (from_pair b2c from_int) ws) -/
theorem cv_word_to_stack_chunk_to_bitmap_thm (bits : Nat) (ws : List (Prop × Int)) :
    from_list cv.Num (chunk_to_bitmap bits ws) =
      cv_word_to_stack_chunk_to_bitmap (cv.Num bits) (from_list (from_pair b2c from_int) ws) := by replayed

/- HOL4: from_pair from_stackLang_stackLang_prog (from_sum cv$Num cv$Num) (call_dest v args kf) =
  cv_word_to_stack_call_dest (from_option cv$Num v) (from_list cv$Num args)
    (from_pair cv$Num (from_pair cv$Num cv$Num) kf) -/
theorem cv_word_to_stack_call_dest_thm (v : Option Nat) (args : List Nat) (kf : Nat × Nat × Nat) :
    from_pair from_stackLang_stackLang_prog (from_sum cv.Num cv.Num) (call_dest v args kf) =
      cv_word_to_stack_call_dest (from_option cv.Num v) (from_list cv.Num args)
        (from_pair cv.Num (from_pair cv.Num cv.Num) kf) := by replayed

/- HOL4: cv$Num (bits_to_word v) = cv_word_to_stack_bits_to_word (from_list b2c v) -/
theorem cv_word_to_stack_bits_to_word_thm (v : List Prop) :
    cv.Num (bits_to_word (List.map (fun x => decide x) v)) = cv_word_to_stack_bits_to_word (from_list b2c v) := by replayed

/- HOL4: from_option from_wordLang_wordLang_prog (try_if_hoist2 bits N p1 interm dummy p2) =
  cv_word_simp_try_if_hoist2 (cv$Num bits) (cv$Num N) (from_wordLang_wordLang_prog p1)
    (from_wordLang_wordLang_prog interm) (from_wordLang_wordLang_prog dummy) (from_wordLang_wordLang_prog p2) -/
theorem cv_word_simp_try_if_hoist2_thm (bits : Nat) (N : Nat) (p1 : wordLang.prog) (interm : wordLang.prog) (dummy : wordLang.prog) (p2 : wordLang.prog) :
    from_option from_wordLang_wordLang_prog (try_if_hoist2 bits N p1 interm dummy p2) =
      cv_word_simp_try_if_hoist2 (cv.Num bits) (cv.Num N) (from_wordLang_wordLang_prog p1)
        (from_wordLang_wordLang_prog interm) (from_wordLang_wordLang_prog dummy) (from_wordLang_wordLang_prog p2) := by replayed

/- HOL4: from_option from_wordLang_wordLang_prog (try_if_hoist1 bits p1 p2) =
  cv_word_simp_try_if_hoist1 (cv$Num bits) (from_wordLang_wordLang_prog p1) (from_wordLang_wordLang_prog p2) -/
theorem cv_word_simp_try_if_hoist1_thm (bits : Nat) (p1 : wordLang.prog) (p2 : wordLang.prog) :
    from_option from_wordLang_wordLang_prog (try_if_hoist1 bits p1 p2) =
      cv_word_simp_try_if_hoist1 (cv.Num bits) (from_wordLang_wordLang_prog p1) (from_wordLang_wordLang_prog p2) := by replayed

/- HOL4: from_option (from_list from_int) (strip_const v) = cv_word_simp_strip_const (from_list from_wordLang_wordLang_exp v) -/
theorem cv_word_simp_strip_const_thm (v : List exp) :
    from_option (from_list from_int) (strip_const v) = cv_word_simp_strip_const (from_list from_wordLang_wordLang_exp v) := by replayed

/- HOL4: from_wordLang_wordLang_prog (SmartSeq p1 p2) =
  cv_word_simp_SmartSeq (from_wordLang_wordLang_prog p1) (from_wordLang_wordLang_prog p2) -/
theorem cv_word_simp_SmartSeq_thm (p1 : wordLang.prog) (p2 : wordLang.prog) :
    from_wordLang_wordLang_prog (SmartSeq p1 p2) =
      cv_word_simp_SmartSeq (from_wordLang_wordLang_prog p1) (from_wordLang_wordLang_prog p2) := by replayed

/- HOL4: from_wordLang_wordLang_prog (simp_duplicate_if bits p) =
  cv_word_simp_simp_duplicate_if (cv$Num bits) (from_wordLang_wordLang_prog p) -/
theorem cv_word_simp_simp_duplicate_if_thm (bits : Nat) (p : wordLang.prog) :
    from_wordLang_wordLang_prog (simp_duplicate_if bits p) =
      cv_word_simp_simp_duplicate_if (cv.Num bits) (from_wordLang_wordLang_prog p) := by replayed

/- HOL4: from_wordLang_wordLang_prog (Seq_assoc p1 v) =
  cv_word_simp_Seq_assoc (from_wordLang_wordLang_prog p1) (from_wordLang_wordLang_prog v) -/
theorem cv_word_simp_Seq_assoc_thm (p1 : wordLang.prog) (v : wordLang.prog) :
    from_wordLang_wordLang_prog (Seq_assoc p1 v) =
      cv_word_simp_Seq_assoc (from_wordLang_wordLang_prog p1) (from_wordLang_wordLang_prog v) := by replayed

/- HOL4: cv$Num rewrite_duplicate_if_max_reassoc = cv_word_simp_rewrite_duplicate_if_max_reassoc (cv$Num 0) -/
theorem cv_word_simp_rewrite_duplicate_if_max_reassoc_thm :
    cv.Num rewrite_duplicate_if_max_reassoc = cv_word_simp_rewrite_duplicate_if_max_reassoc (cv.Num 0) := by replayed

/- HOL4: b2c (is_simple p) = cv_word_simp_is_simple (from_wordLang_wordLang_prog p) -/
theorem cv_word_simp_is_simple_thm (p : wordLang.prog) :
    b2c (is_simple p) = cv_word_simp_is_simple (from_wordLang_wordLang_prog p) := by replayed

/- HOL4: b2c (is_gc_const c) = cv_word_simp_is_gc_const (from_int c) -/
theorem cv_word_simp_is_gc_const_thm (c : Int) : b2c (is_gc_const c) = cv_word_simp_is_gc_const (from_int c) := by replayed

/- HOL4: word_simp_int_unsigned_pre bits i ⇒
  from_int (int_unsigned bits i) = cv_word_simp_int_unsigned (cv$Num bits) (from_int i) -/
theorem cv_word_simp_int_unsigned_thm (bits : Nat) (i : Int) :
    word_simp_int_unsigned_pre bits i →
      from_int (int_unsigned bits i) = cv_word_simp_int_unsigned (cv.Num bits) (from_int i) := by replayed

/- HOL4: from_int (int_signed bits i) = cv_word_simp_int_signed (cv$Num bits) (from_int i) -/
theorem cv_word_simp_int_signed_thm (bits : Nat) (i : Int) :
    from_int (int_signed bits i) = cv_word_simp_int_signed (cv.Num bits) (from_int i) := by replayed

/- HOL4: word_simp_int_sh_pre bits sh i j ⇒
  from_option from_int (int_sh bits sh i j) =
  cv_word_simp_int_sh (cv$Num bits) (from_ast_ast_shift sh) (from_int i) (from_int j) -/
theorem cv_word_simp_int_sh_thm (bits : Nat) (sh : shift) (i : Int) (j : Int) :
    word_simp_int_sh_pre bits sh i j →
      from_option from_int (int_sh bits sh i j) =
        cv_word_simp_int_sh (cv.Num bits) (from_ast_ast_shift sh) (from_int i) (from_int j) := by replayed

/- HOL4: from_option from_int (int_op op ws) = cv_word_simp_int_op (from_asm_asm_binop op) (from_list from_int ws) -/
theorem cv_word_simp_int_op_thm (op : binop) (ws : List Int) :
    from_option from_int (int_op op ws) = cv_word_simp_int_op (from_asm_asm_binop op) (from_list from_int ws) := by replayed

/- HOL4: b2c (int_cmp bits cmp i j) = cv_word_simp_int_cmp (cv$Num bits) (from_asm_asm_cmp cmp) (from_int i) (from_int j) -/
theorem cv_word_simp_int_cmp_thm (bits : Nat) (cmp : asm.cmp) (i : Int) (j : Int) :
    b2c (int_cmp bits cmp i j) = cv_word_simp_int_cmp (cv.Num bits) (from_asm_asm_cmp cmp) (from_int i) (from_int j) := by replayed

/- HOL4: from_option from_int (get_var_imm_cs v cs) =
  cv_word_simp_get_var_imm_cs (from_asm_asm_reg_imm v) (from_sptree_sptree_spt from_int cs) -/
theorem cv_word_simp_get_var_imm_cs_thm (v : reg_imm) (cs : spt Int) :
    from_option from_int (get_var_imm_cs v cs) =
      cv_word_simp_get_var_imm_cs (from_asm_asm_reg_imm v) (from_sptree_sptree_spt from_int cs) := by replayed

/- HOL4: from_wordLang_wordLang_prog (drop_consts cs v) =
  cv_word_simp_drop_consts (from_sptree_sptree_spt from_int cs) (from_list cv$Num v) -/
theorem cv_word_simp_drop_consts_thm (cs : spt Int) (v : List Nat) :
    from_wordLang_wordLang_prog (drop_consts cs v) =
      cv_word_simp_drop_consts (from_sptree_sptree_spt from_int cs) (from_list cv.Num v) := by replayed

/- HOL4: cv$Num (dest_Raise_num p) = cv_word_simp_dest_Raise_num (from_wordLang_wordLang_prog p) -/
theorem cv_word_simp_dest_Raise_num_thm (p : wordLang.prog) :
    cv.Num (dest_Raise_num p) = cv_word_simp_dest_Raise_num (from_wordLang_wordLang_prog p) := by replayed

/- HOL4: from_wordLang_wordLang_prog (const_fp bits p) = cv_word_simp_const_fp (cv$Num bits) (from_wordLang_wordLang_prog p) -/
theorem cv_word_simp_const_fp_thm (bits : Nat) (p : wordLang.prog) :
    from_wordLang_wordLang_prog (const_fp bits p) = cv_word_simp_const_fp (cv.Num bits) (from_wordLang_wordLang_prog p) := by replayed

/- HOL4: word_simp_const_fp_loop_pre bits v cs ⇒
  from_pair from_wordLang_wordLang_prog (from_sptree_sptree_spt from_int) (const_fp_loop bits v cs) =
  cv_word_simp_const_fp_loop (cv$Num bits) (from_wordLang_wordLang_prog v) (from_sptree_sptree_spt from_int cs) -/
theorem cv_word_simp_const_fp_loop_thm (bits : Nat) (v : wordLang.prog) (cs : spt Int) :
    word_simp_const_fp_loop_pre bits v cs →
      from_pair from_wordLang_wordLang_prog (from_sptree_sptree_spt from_int) (const_fp_loop bits v cs) =
        cv_word_simp_const_fp_loop (cv.Num bits) (from_wordLang_wordLang_prog v) (from_sptree_sptree_spt from_int cs) := by replayed

/- HOL4: from_sptree_sptree_spt from_int (const_fp_inst_cs bits v cs) =
  cv_word_simp_const_fp_inst_cs (cv$Num bits) (from_asm_asm_inst v) (from_sptree_sptree_spt from_int cs) -/
theorem cv_word_simp_const_fp_inst_cs_thm (bits : Nat) (v : inst) (cs : spt Int) :
    from_sptree_sptree_spt from_int (const_fp_inst_cs bits v cs) =
      cv_word_simp_const_fp_inst_cs (cv.Num bits) (from_asm_asm_inst v) (from_sptree_sptree_spt from_int cs) := by replayed

/- HOL4: from_pair cv$Num from_asm_asm_reg_imm (const_fp_if_args cmp lhs rhs cs) =
  cv_word_simp_const_fp_if_args (from_asm_asm_cmp cmp) (cv$Num lhs) (from_asm_asm_reg_imm rhs)
    (from_sptree_sptree_spt from_int cs) -/
theorem cv_word_simp_const_fp_if_args_thm (cmp : asm.cmp) (lhs : Nat) (rhs : reg_imm) (cs : spt Int) :
    from_pair cv.Num from_asm_asm_reg_imm (const_fp_if_args cmp lhs rhs cs) =
      cv_word_simp_const_fp_if_args (from_asm_asm_cmp cmp) (cv.Num lhs) (from_asm_asm_reg_imm rhs)
        (from_sptree_sptree_spt from_int cs) := by replayed

/- HOL4: (word_simp_const_fp_exp_pre bits v cs ⇒
   from_wordLang_wordLang_exp (const_fp_exp bits v cs) =
   cv_word_simp_const_fp_exp (cv$Num bits) (from_wordLang_wordLang_exp v) (from_sptree_sptree_spt from_int cs)) ∧
  (backend_cv_const_fp_exp_list_pre bits v cs ⇒
   from_list from_wordLang_wordLang_exp (const_fp_exp_list bits v cs) =
   cv_backend_cv_const_fp_exp_list (cv$Num bits) (from_list from_wordLang_wordLang_exp v)
     (from_sptree_sptree_spt from_int cs)) -/
theorem cv_word_simp_const_fp_exp_thm (bits : Nat) (v : exp) (cs : spt Int) :
    ∀ (v_1 : List exp),
      (word_simp_const_fp_exp_pre bits v cs →
          from_wordLang_wordLang_exp (const_fp_exp bits v cs) =
            cv_word_simp_const_fp_exp (cv.Num bits) (from_wordLang_wordLang_exp v) (from_sptree_sptree_spt from_int cs)) ∧
        (backend_cv_const_fp_exp_list_pre bits v_1 cs →
          from_list from_wordLang_wordLang_exp (const_fp_exp_list bits v_1 cs) =
            cv_backend_cv_const_fp_exp_list (cv.Num bits) (from_list from_wordLang_wordLang_exp v_1)
              (from_sptree_sptree_spt from_int cs)) := by replayed

/- HOL4: from_wordLang_wordLang_prog (compile_exp bits e) =
  cv_word_simp_compile_exp (cv$Num bits) (from_wordLang_wordLang_prog e) -/
theorem cv_word_simp_compile_exp_thm (bits : Nat) (e : wordLang.prog) :
    from_wordLang_wordLang_prog (compile_exp bits e) =
      cv_word_simp_compile_exp (cv.Num bits) (from_wordLang_wordLang_prog e) := by replayed

/- HOL4: b2c (cmp_symmetric v) = cv_word_simp_cmp_symmetric (from_asm_asm_cmp v) -/
theorem cv_word_simp_cmp_symmetric_thm (v : cmp) :
    b2c (cmp_symmetric v) = cv_word_simp_cmp_symmetric (from_asm_asm_cmp v) := by replayed

/- HOL4: from_sptree_sptree_spt f_a (all_names v) =
  cv_word_simp_all_names (from_pair (from_sptree_sptree_spt f_a) (from_sptree_sptree_spt f_a) v) -/
theorem cv_word_simp_all_names_thm {α : Type} [Nonempty α] (f_a : α → cv) (v : spt α × spt α) :
    from_sptree_sptree_spt f_a (all_names v) =
      cv_word_simp_all_names (from_pair (from_sptree_sptree_spt f_a) (from_sptree_sptree_spt f_a) v) := by replayed

/- HOL4: from_wordLang_wordLang_prog (remove_must_terminate v) =
  cv_word_remove_remove_must_terminate (from_wordLang_wordLang_prog v) -/
theorem cv_word_remove_remove_must_terminate_thm (v : wordLang.prog) :
    from_wordLang_wordLang_prog (remove_must_terminate v) =
      cv_word_remove_remove_must_terminate (from_wordLang_wordLang_prog v) := by replayed

/- HOL4: from_int (rm_const v) = cv_word_inst_rm_const (from_wordLang_wordLang_exp v) -/
theorem cv_word_inst_rm_const_thm (v : exp) :
    from_int (rm_const v) = cv_word_inst_rm_const (from_wordLang_wordLang_exp v) := by replayed

/- HOL4: from_wordLang_wordLang_exp (reduce_const op w rest) =
  cv_word_inst_reduce_const (from_asm_asm_binop op) (from_int w) (from_list from_wordLang_wordLang_exp rest) -/
theorem cv_word_inst_reduce_const_thm (op : binop) (w : Int) (rest : List exp) :
    from_wordLang_wordLang_exp (reduce_const op w rest) =
      cv_word_inst_reduce_const (from_asm_asm_binop op) (from_int w) (from_list from_wordLang_wordLang_exp rest) := by replayed

/- HOL4: (word_inst_pull_exp_pre v ⇒
   from_wordLang_wordLang_exp (pull_exp v) = cv_word_inst_pull_exp (from_wordLang_wordLang_exp v)) ∧
  (backend_cv_pull_exp_list_pre v ⇒
   from_list from_wordLang_wordLang_exp (pull_exp_list v) =
   cv_backend_cv_pull_exp_list (from_list from_wordLang_wordLang_exp v)) -/
theorem cv_word_inst_pull_exp_thm (v : exp) :
    ∀ (v_1 : List exp),
      (word_inst_pull_exp_pre v →
          from_wordLang_wordLang_exp (pull_exp v) = cv_word_inst_pull_exp (from_wordLang_wordLang_exp v)) ∧
        (backend_cv_pull_exp_list_pre v_1 →
          from_list from_wordLang_wordLang_exp (pull_exp_list v_1) =
            cv_backend_cv_pull_exp_list (from_list from_wordLang_wordLang_exp v_1)) := by replayed

/- HOL4: word_inst_optimize_consts_pre op ls ⇒
  from_wordLang_wordLang_exp (optimize_consts op ls) =
  cv_word_inst_optimize_consts (from_asm_asm_binop op) (from_list from_wordLang_wordLang_exp ls) -/
theorem cv_word_inst_optimize_consts_thm (op : binop) (ls : List exp) :
    word_inst_optimize_consts_pre op ls →
      from_wordLang_wordLang_exp (optimize_consts op ls) =
        cv_word_inst_optimize_consts (from_asm_asm_binop op) (from_list from_wordLang_wordLang_exp ls) := by replayed

/- HOL4: from_wordLang_wordLang_exp (op_consts v) = cv_word_inst_op_consts (from_asm_asm_binop v) -/
theorem cv_word_inst_op_consts_thm (v : binop) :
    from_wordLang_wordLang_exp (op_consts v) = cv_word_inst_op_consts (from_asm_asm_binop v) := by replayed

/- HOL4: b2c (is_const v) = cv_word_inst_is_const (from_wordLang_wordLang_exp v) -/
theorem cv_word_inst_is_const_thm (v : exp) :
    b2c (is_const v) = cv_word_inst_is_const (from_wordLang_wordLang_exp v) := by replayed

/- HOL4: (word_inst_flatten_exp_pre v ⇒
   from_wordLang_wordLang_exp (flatten_exp v) = cv_word_inst_flatten_exp (from_wordLang_wordLang_exp v)) ∧
  (backend_cv_flatten_exp_list_pre v ⇒
   from_list from_wordLang_wordLang_exp (flatten_exp_list v) =
   cv_backend_cv_flatten_exp_list (from_list from_wordLang_wordLang_exp v)) -/
theorem cv_word_inst_flatten_exp_thm (v : exp) :
    ∀ (v_1 : List exp),
      (word_inst_flatten_exp_pre v →
          from_wordLang_wordLang_exp (flatten_exp v) = cv_word_inst_flatten_exp (from_wordLang_wordLang_exp v)) ∧
        (backend_cv_flatten_exp_list_pre v_1 →
          from_list from_wordLang_wordLang_exp (flatten_exp_list v_1) =
            cv_backend_cv_flatten_exp_list (from_list from_wordLang_wordLang_exp v_1)) := by replayed

/- HOL4: from_wordLang_wordLang_exp (convert_sub v) = cv_word_inst_convert_sub (from_list from_wordLang_wordLang_exp v) -/
theorem cv_word_inst_convert_sub_thm (v : List exp) :
    from_wordLang_wordLang_exp (convert_sub v) = cv_word_inst_convert_sub (from_list from_wordLang_wordLang_exp v) := by replayed

/- HOL4: from_list (from_pair cv$Num (from_pair cv$Num from_wordLang_wordLang_prog)) (generated_bignum_stubs bits n) =
  cv_word_bignum_generated_bignum_stubs (cv$Num bits) (cv$Num n) -/
theorem cv_word_bignum_generated_bignum_stubs_thm (bits : Nat) (n : Nat) :
    from_list (from_pair cv.Num (from_pair cv.Num from_wordLang_wordLang_prog)) (generated_bignum_stubs bits n) =
      cv_word_bignum_generated_bignum_stubs (cv.Num bits) (cv.Num n) := by replayed

/- HOL4: from_wordLang_wordLang_prog (ssa_reconcile cur_ssa tgt_ssa ns) =
  cv_word_alloc_ssa_reconcile (from_sptree_sptree_spt cv$Num cur_ssa) (from_sptree_sptree_spt cv$Num tgt_ssa)
    (from_sptree_sptree_spt f_a ns) -/
theorem cv_word_alloc_ssa_reconcile_thm {α : Type} [Nonempty α] (cur_ssa : spt Nat) (tgt_ssa : spt Nat) (ns : spt α) (f_a : α → cv) :
    from_wordLang_wordLang_prog (ssa_reconcile cur_ssa tgt_ssa ns) =
      cv_word_alloc_ssa_reconcile (from_sptree_sptree_spt cv.Num cur_ssa) (from_sptree_sptree_spt cv.Num tgt_ssa)
        (from_sptree_sptree_spt f_a ns) := by replayed

/- HOL4: word_alloc_ssa_cc_trans_pre bits v ssa na lt ⇒
  from_pair from_wordLang_wordLang_prog (from_pair (from_sptree_sptree_spt cv$Num) cv$Num)
    (ssa_cc_trans bits v ssa na lt) =
  cv_word_alloc_ssa_cc_trans (cv$Num bits) (from_wordLang_wordLang_prog v) (from_sptree_sptree_spt cv$Num ssa)
    (cv$Num na)
    (from_list
       (from_pair (from_sptree_sptree_spt cv$Num)
          (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit))) lt) -/
theorem cv_word_alloc_ssa_cc_trans_thm (bits : Nat) (v : wordLang.prog) (ssa : spt Nat) (na : Nat) (lt : List (spt Nat × spt Unit × spt Unit)) :
    word_alloc_ssa_cc_trans_pre bits v ssa na lt →
      from_pair from_wordLang_wordLang_prog (from_pair (from_sptree_sptree_spt cv.Num) cv.Num)
          (ssa_cc_trans bits v ssa na lt) =
        cv_word_alloc_ssa_cc_trans (cv.Num bits) (from_wordLang_wordLang_prog v) (from_sptree_sptree_spt cv.Num ssa)
          (cv.Num na)
          (from_list
            (from_pair (from_sptree_sptree_spt cv.Num)
              (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit)))
            lt) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog (from_pair (from_sptree_sptree_spt cv$Num) cv$Num)
    (ssa_cc_trans_inst bits v ssa na) =
  cv_word_alloc_ssa_cc_trans_inst (cv$Num bits) (from_asm_asm_inst v) (from_sptree_sptree_spt cv$Num ssa) (cv$Num na) -/
theorem cv_word_alloc_ssa_cc_trans_inst_thm (bits : Nat) (v : inst) (ssa : spt Nat) (na : Nat) :
    from_pair from_wordLang_wordLang_prog (from_pair (from_sptree_sptree_spt cv.Num) cv.Num)
        (ssa_cc_trans_inst bits v ssa na) =
      cv_word_alloc_ssa_cc_trans_inst (cv.Num bits) (from_asm_asm_inst v) (from_sptree_sptree_spt cv.Num ssa) (cv.Num na) := by replayed

/- HOL4: (word_alloc_ssa_cc_trans_exp_pre t v ⇒
   from_wordLang_wordLang_exp (ssa_cc_trans_exp t v) =
   cv_word_alloc_ssa_cc_trans_exp (from_sptree_sptree_spt cv$Num t) (from_wordLang_wordLang_exp v)) ∧
  (backend_cv_ssa_cc_trans_exp_list_pre t v ⇒
   from_list from_wordLang_wordLang_exp (ssa_cc_trans_exp_list t v) =
   cv_backend_cv_ssa_cc_trans_exp_list (from_sptree_sptree_spt cv$Num t) (from_list from_wordLang_wordLang_exp v)) -/
theorem cv_word_alloc_ssa_cc_trans_exp_thm (t : spt Nat) (v : exp) :
    ∀ (v_1 : List exp),
      (word_alloc_ssa_cc_trans_exp_pre t v →
          from_wordLang_wordLang_exp (ssa_cc_trans_exp t v) =
            cv_word_alloc_ssa_cc_trans_exp (from_sptree_sptree_spt cv.Num t) (from_wordLang_wordLang_exp v)) ∧
        (backend_cv_ssa_cc_trans_exp_list_pre t v_1 →
          from_list from_wordLang_wordLang_exp (ssa_cc_trans_exp_list t v_1) =
            cv_backend_cv_ssa_cc_trans_exp_list (from_sptree_sptree_spt cv.Num t)
              (from_list from_wordLang_wordLang_exp v_1)) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog (from_pair (from_sptree_sptree_spt cv$Num) cv$Num) (setup_ssa bits n lim prog) =
  cv_word_alloc_setup_ssa (cv$Num bits) (cv$Num n) (cv$Num lim) (from_wordLang_wordLang_prog prog) -/
theorem cv_word_alloc_setup_ssa_thm (bits : Nat) (n : Nat) (lim : Nat) (prog : wordLang.prog) :
    from_pair from_wordLang_wordLang_prog (from_pair (from_sptree_sptree_spt cv.Num) cv.Num) (setup_ssa bits n lim prog) =
      cv_word_alloc_setup_ssa (cv.Num bits) (cv.Num n) (cv.Num lim) (from_wordLang_wordLang_prog prog) := by replayed

/- HOL4: word_alloc_remove_dead_pre bits v live nlive lt ⇒
  from_pair from_wordLang_wordLang_prog
    (from_pair (from_sptree_sptree_spt from_unit) (from_list from_stackLang_stackLang_store_name))
    (remove_dead bits v live nlive lt) =
  cv_word_alloc_remove_dead (cv$Num bits) (from_wordLang_wordLang_prog v) (from_sptree_sptree_spt from_unit live)
    (from_list from_stackLang_stackLang_store_name nlive)
    (from_list (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit)) lt) -/
theorem cv_word_alloc_remove_dead_thm (bits : Nat) (v : wordLang.prog) (live : spt Unit) (nlive : List store_name) (lt : List (spt Unit × spt Unit)) :
    word_alloc_remove_dead_pre bits v live nlive lt →
      from_pair from_wordLang_wordLang_prog
          (from_pair (from_sptree_sptree_spt from_unit) (from_list from_stackLang_stackLang_store_name))
          (remove_dead bits v live nlive lt) =
        cv_word_alloc_remove_dead (cv.Num bits) (from_wordLang_wordLang_prog v) (from_sptree_sptree_spt from_unit live)
          (from_list from_stackLang_stackLang_store_name nlive)
          (from_list (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit)) lt) := by replayed

/- HOL4: from_wordLang_wordLang_prog (remove_dead_prog bits prog) =
  cv_word_alloc_remove_dead_prog (cv$Num bits) (from_wordLang_wordLang_prog prog) -/
theorem cv_word_alloc_remove_dead_prog_thm (bits : Nat) (prog : wordLang.prog) :
    from_wordLang_wordLang_prog (remove_dead_prog bits prog) =
      cv_word_alloc_remove_dead_prog (cv.Num bits) (from_wordLang_wordLang_prog prog) := by replayed

/- HOL4: b2c (remove_dead_inst bits v live) =
  cv_word_alloc_remove_dead_inst (cv$Num bits) (from_asm_asm_inst v) (from_sptree_sptree_spt from_unit live) -/
theorem cv_word_alloc_remove_dead_inst_thm (bits : Nat) (v : inst) (live : spt Unit) :
    b2c (remove_dead_inst bits v live) =
      cv_word_alloc_remove_dead_inst (cv.Num bits) (from_asm_asm_inst v) (from_sptree_sptree_spt from_unit live) := by replayed

/- HOL4: cv$Num (priority v b) = cv_word_alloc_priority (from_option (from_sum from_unit from_unit) v) (b2c b) -/
theorem cv_word_alloc_priority_thm (v : Option (Unit ⊕ Unit)) (b : Prop) :
    cv.Num (priority v (decide b)) = cv_word_alloc_priority (from_option (from_sum from_unit from_unit) v) (b2c b) := by replayed

/- HOL4: from_option from_wordLang_wordLang_prog (oracle_colour_ok k col_opt tree prog ls) =
  cv_word_alloc_oracle_colour_ok (cv$Num k) (from_option (from_sptree_sptree_spt cv$Num) col_opt)
    (from_reg_alloc_reg_alloc_clash_tree tree) (from_wordLang_wordLang_prog prog)
    (from_list (from_pair cv$Num cv$Num) ls) -/
theorem cv_word_alloc_oracle_colour_ok_thm (k : Nat) (col_opt : Option (spt Nat)) (tree : clash_tree) (prog : wordLang.prog) (ls : List (Nat × Nat)) :
    from_option from_wordLang_wordLang_prog (oracle_colour_ok k col_opt tree prog ls) =
      cv_word_alloc_oracle_colour_ok (cv.Num k) (from_option (from_sptree_sptree_spt cv.Num) col_opt)
        (from_reg_alloc_reg_alloc_clash_tree tree) (from_wordLang_wordLang_prog prog)
        (from_list (from_pair cv.Num cv.Num) ls) := by replayed

/- HOL4: from_option (from_sum from_unit from_unit) (mk_prio el er) =
  cv_word_alloc_mk_prio (from_wordLang_wordLang_prog el) (from_wordLang_wordLang_prog er) -/
theorem cv_word_alloc_mk_prio_thm (el : wordLang.prog) (er : wordLang.prog) :
    from_option (from_sum from_unit from_unit) (mk_prio el er) =
      cv_word_alloc_mk_prio (from_wordLang_wordLang_prog el) (from_wordLang_wordLang_prog er) := by replayed

/- HOL4: from_pair (from_list (from_pair cv$Num cv$Num))
    (from_pair (from_list (from_pair cv$Num cv$Num))
       (from_pair cv$Num (from_pair (from_sptree_sptree_spt cv$Num) (from_sptree_sptree_spt cv$Num))))
    (merge_moves v ssa_L ssa_R na) =
  cv_word_alloc_merge_moves (from_list cv$Num v) (from_sptree_sptree_spt cv$Num ssa_L)
    (from_sptree_sptree_spt cv$Num ssa_R) (cv$Num na) -/
theorem cv_word_alloc_merge_moves_thm (v : List Nat) (ssa_L : spt Nat) (ssa_R : spt Nat) (na : Nat) :
    from_pair (from_list (from_pair cv.Num cv.Num))
        (from_pair (from_list (from_pair cv.Num cv.Num))
          (from_pair cv.Num (from_pair (from_sptree_sptree_spt cv.Num) (from_sptree_sptree_spt cv.Num))))
        (merge_moves v ssa_L ssa_R na) =
      cv_word_alloc_merge_moves (from_list cv.Num v) (from_sptree_sptree_spt cv.Num ssa_L)
        (from_sptree_sptree_spt cv.Num ssa_R) (cv.Num na) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog (from_pair (from_sptree_sptree_spt cv$Num) cv$Num)
    (loop_setup names exit_names ssa na) =
  cv_word_alloc_loop_setup (from_sptree_sptree_spt from_unit names) (from_sptree_sptree_spt from_unit exit_names)
    (from_sptree_sptree_spt cv$Num ssa) (cv$Num na) -/
theorem cv_word_alloc_loop_setup_thm (names : spt Unit) (exit_names : spt Unit) (ssa : spt Nat) (na : Nat) :
    from_pair from_wordLang_wordLang_prog (from_pair (from_sptree_sptree_spt cv.Num) cv.Num)
        (loop_setup names exit_names ssa na) =
      cv_word_alloc_loop_setup (from_sptree_sptree_spt from_unit names) (from_sptree_sptree_spt from_unit exit_names)
        (from_sptree_sptree_spt cv.Num ssa) (cv.Num na) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog (from_pair (from_sptree_sptree_spt cv$Num) cv$Num)
    (list_next_var_rename_move ssa n ls) =
  cv_word_alloc_list_next_var_rename_move (from_sptree_sptree_spt cv$Num ssa) (cv$Num n) (from_list cv$Num ls) -/
theorem cv_word_alloc_list_next_var_rename_move_thm (ssa : spt Nat) (n : Nat) (ls : List Nat) :
    from_pair from_wordLang_wordLang_prog (from_pair (from_sptree_sptree_spt cv.Num) cv.Num)
        (list_next_var_rename_move ssa n ls) =
      cv_word_alloc_list_next_var_rename_move (from_sptree_sptree_spt cv.Num ssa) (cv.Num n) (from_list cv.Num ls) := by replayed

/- HOL4: cv$Num (limit_var bits prog) = cv_word_alloc_limit_var (cv$Num bits) (from_wordLang_wordLang_prog prog) -/
theorem cv_word_alloc_limit_var_thm (bits : Nat) (prog : wordLang.prog) :
    cv.Num (limit_var bits prog) = cv_word_alloc_limit_var (cv.Num bits) (from_wordLang_wordLang_prog prog) := by replayed

/- HOL4: (word_alloc_get_reads_exp_pre v ⇒
   from_list cv$Num (get_reads_exp v) = cv_word_alloc_get_reads_exp (from_wordLang_wordLang_exp v)) ∧
  (backend_cv_get_reads_exp_list_pre v ⇒
   from_list cv$Num (get_reads_exp_list v) = cv_backend_cv_get_reads_exp_list (from_list from_wordLang_wordLang_exp v)) -/
theorem cv_word_alloc_get_reads_exp_thm (v : exp) :
    ∀ (v_1 : List exp),
      (word_alloc_get_reads_exp_pre v →
          from_list cv.Num (get_reads_exp v) = cv_word_alloc_get_reads_exp (from_wordLang_wordLang_exp v)) ∧
        (backend_cv_get_reads_exp_list_pre v_1 →
          from_list cv.Num (get_reads_exp_list v_1) =
            cv_backend_cv_get_reads_exp_list (from_list from_wordLang_wordLang_exp v_1)) := by replayed

/- HOL4: from_list (from_pair cv$Num (from_pair cv$Num cv$Num)) (get_prefs v acc) =
  cv_word_alloc_get_prefs (from_wordLang_wordLang_prog v) (from_list (from_pair cv$Num (from_pair cv$Num cv$Num)) acc) -/
theorem cv_word_alloc_get_prefs_thm (v : wordLang.prog) (acc : List (Nat × Nat × Nat)) :
    from_list (from_pair cv.Num (from_pair cv.Num cv.Num)) (get_prefs v acc) =
      cv_word_alloc_get_prefs (from_wordLang_wordLang_prog v) (from_list (from_pair cv.Num (from_pair cv.Num cv.Num)) acc) := by replayed

/- HOL4: from_sptree_sptree_spt from_unit (get_live bits v live lt) =
  cv_word_alloc_get_live (cv$Num bits) (from_wordLang_wordLang_prog v) (from_sptree_sptree_spt from_unit live)
    (from_list (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit)) lt) -/
theorem cv_word_alloc_get_live_thm (bits : Nat) (v : wordLang.prog) (live : spt Unit) (lt : List (spt Unit × spt Unit)) :
    from_sptree_sptree_spt from_unit (get_live bits v live lt) =
      cv_word_alloc_get_live (cv.Num bits) (from_wordLang_wordLang_prog v) (from_sptree_sptree_spt from_unit live)
        (from_list (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit)) lt) := by replayed

/- HOL4: from_sptree_sptree_spt from_unit (get_live_inst bits v live) =
  cv_word_alloc_get_live_inst (cv$Num bits) (from_asm_asm_inst v) (from_sptree_sptree_spt from_unit live) -/
theorem cv_word_alloc_get_live_inst_thm (bits : Nat) (v : inst) (live : spt Unit) :
    from_sptree_sptree_spt from_unit (get_live_inst bits v live) =
      cv_word_alloc_get_live_inst (cv.Num bits) (from_asm_asm_inst v) (from_sptree_sptree_spt from_unit live) := by replayed

/- HOL4: from_pair (from_list (from_pair cv$Num (from_pair cv$Num cv$Num))) (from_option (from_sptree_sptree_spt cv$Num))
    (get_heuristics alg fc prog) =
  cv_word_alloc_get_heuristics (cv$Num alg) (cv$Num fc) (from_wordLang_wordLang_prog prog) -/
theorem cv_word_alloc_get_heuristics_thm (alg : Nat) (fc : Nat) (prog : wordLang.prog) :
    from_pair (from_list (from_pair cv.Num (from_pair cv.Num cv.Num))) (from_option (from_sptree_sptree_spt cv.Num))
        (get_heuristics alg fc prog) =
      cv_word_alloc_get_heuristics (cv.Num alg) (cv.Num fc) (from_wordLang_wordLang_prog prog) := by replayed

/- HOL4: word_alloc_get_heu_pre fc v0 v ⇒
  from_pair (from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num)))))
    (from_sptree_sptree_spt from_unit) (get_heu fc v0 v) =
  cv_word_alloc_get_heu (cv$Num fc) (from_wordLang_wordLang_prog v0)
    (from_pair
       (from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num)))))
       (from_sptree_sptree_spt from_unit) v) -/
theorem cv_word_alloc_get_heu_thm (fc : Nat) (v0 : wordLang.prog) (v : spt (Nat × Nat × Nat × Nat × Nat) × spt Unit) :
    word_alloc_get_heu_pre fc v0 v →
      from_pair
          (from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num)))))
          (from_sptree_sptree_spt from_unit) (get_heu fc v0 v) =
        cv_word_alloc_get_heu (cv.Num fc) (from_wordLang_wordLang_prog v0)
          (from_pair
            (from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num)))))
            (from_sptree_sptree_spt from_unit) v) := by replayed

/- HOL4: from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num))))
    (get_heu_inst v tup) =
  cv_word_alloc_get_heu_inst (from_asm_asm_inst v)
    (from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num)))) tup) -/
theorem cv_word_alloc_get_heu_inst_thm (v : inst) (tup : spt (Nat × Nat × Nat × Nat × Nat)) :
    from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num))))
        (get_heu_inst v tup) =
      cv_word_alloc_get_heu_inst (from_asm_asm_inst v)
        (from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num)))) tup) := by replayed

/- HOL4: from_reg_alloc_reg_alloc_clash_tree (get_delta_inst bits v) =
  cv_word_alloc_get_delta_inst (cv$Num bits) (from_asm_asm_inst v) -/
theorem cv_word_alloc_get_delta_inst_thm (bits : Nat) (v : inst) :
    from_reg_alloc_reg_alloc_clash_tree (get_delta_inst bits v) =
      cv_word_alloc_get_delta_inst (cv.Num bits) (from_asm_asm_inst v) := by replayed

/- HOL4: from_reg_alloc_reg_alloc_clash_tree (get_clash_tree bits v lt) =
  cv_word_alloc_get_clash_tree (cv$Num bits) (from_wordLang_wordLang_prog v)
    (from_list (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit)) lt) -/
theorem cv_word_alloc_get_clash_tree_thm (bits : Nat) (v : wordLang.prog) (lt : List (spt Unit × spt Unit)) :
    from_reg_alloc_reg_alloc_clash_tree (get_clash_tree bits v lt) =
      cv_word_alloc_get_clash_tree (cv.Num bits) (from_wordLang_wordLang_prog v)
        (from_list (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit)) lt) := by replayed

/- HOL4: from_wordLang_wordLang_prog (full_ssa_cc_trans bits n prog) =
  cv_word_alloc_full_ssa_cc_trans (cv$Num bits) (cv$Num n) (from_wordLang_wordLang_prog prog) -/
theorem cv_word_alloc_full_ssa_cc_trans_thm (bits : Nat) (n : Nat) (prog : wordLang.prog) :
    from_wordLang_wordLang_prog (full_ssa_cc_trans bits n prog) =
      cv_word_alloc_full_ssa_cc_trans (cv.Num bits) (cv.Num n) (from_wordLang_wordLang_prog prog) := by replayed

/- HOL4: from_sptree_sptree_spt f_a (force_rename v ssa) =
  cv_word_alloc_force_rename (from_list (from_pair cv$Num f_a) v) (from_sptree_sptree_spt f_a ssa) -/
theorem cv_word_alloc_force_rename_thm {α : Type} [Nonempty α] (f_a : α → cv) (v : List (Nat × α)) (ssa : spt α) :
    from_sptree_sptree_spt f_a (force_rename v ssa) =
      cv_word_alloc_force_rename (from_list (from_pair cv.Num f_a) v) (from_sptree_sptree_spt f_a ssa) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog
    (from_pair from_wordLang_wordLang_prog (from_pair cv$Num (from_sptree_sptree_spt cv$Num)))
    (fix_inconsistencies prio ssa_L ssa_R na) =
  cv_word_alloc_fix_inconsistencies (from_option (from_sum from_unit from_unit) prio)
    (from_sptree_sptree_spt cv$Num ssa_L) (from_sptree_sptree_spt cv$Num ssa_R) (cv$Num na) -/
theorem cv_word_alloc_fix_inconsistencies_thm (prio : Option (Unit ⊕ Unit)) (ssa_L : spt Nat) (ssa_R : spt Nat) (na : Nat) :
    from_pair from_wordLang_wordLang_prog
        (from_pair from_wordLang_wordLang_prog (from_pair cv.Num (from_sptree_sptree_spt cv.Num)))
        (fix_inconsistencies prio ssa_L ssa_R na) =
      cv_word_alloc_fix_inconsistencies (from_option (from_sum from_unit from_unit) prio)
        (from_sptree_sptree_spt cv.Num ssa_L) (from_sptree_sptree_spt cv.Num ssa_R) (cv.Num na) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog
    (from_pair from_wordLang_wordLang_prog
       (from_pair cv$Num (from_pair (from_sptree_sptree_spt cv$Num) (from_sptree_sptree_spt cv$Num))))
    (fake_moves prio v ssa_L ssa_R na) =
  cv_word_alloc_fake_moves (from_option (from_sum from_unit from_unit) prio) (from_list cv$Num v)
    (from_sptree_sptree_spt cv$Num ssa_L) (from_sptree_sptree_spt cv$Num ssa_R) (cv$Num na) -/
theorem cv_word_alloc_fake_moves_thm (prio : Option (Unit ⊕ Unit)) (v : List Nat) (ssa_L : spt Nat) (ssa_R : spt Nat) (na : Nat) :
    from_pair from_wordLang_wordLang_prog
        (from_pair from_wordLang_wordLang_prog
          (from_pair cv.Num (from_pair (from_sptree_sptree_spt cv.Num) (from_sptree_sptree_spt cv.Num))))
        (fake_moves prio v ssa_L ssa_R na) =
      cv_word_alloc_fake_moves (from_option (from_sum from_unit from_unit) prio) (from_list cv.Num v)
        (from_sptree_sptree_spt cv.Num ssa_L) (from_sptree_sptree_spt cv.Num ssa_R) (cv.Num na) := by replayed

/- HOL4: from_wordLang_wordLang_prog (fake_move v) = cv_word_alloc_fake_move (cv$Num v) -/
theorem cv_word_alloc_fake_move_thm (v : Nat) :
    from_wordLang_wordLang_prog (fake_move v) = cv_word_alloc_fake_move (cv.Num v) := by replayed

/- HOL4: from_sptree_sptree_spt from_unit (add_call lr calls) =
  cv_word_alloc_add_call (from_sptree_sptree_spt f_a lr) (from_sptree_sptree_spt from_unit calls) -/
theorem cv_word_alloc_add_call_thm {α : Type} [Nonempty α] (lr : spt α) (calls : spt Unit) (f_a : α → cv) :
    from_sptree_sptree_spt from_unit (add_call lr calls) =
      cv_word_alloc_add_call (from_sptree_sptree_spt f_a lr) (from_sptree_sptree_spt from_unit calls) := by replayed

/- HOL4: from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num))))
    (add1_rhs_reg x t) =
  cv_word_alloc_add1_rhs_reg (cv$Num x)
    (from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num)))) t) -/
theorem cv_word_alloc_add1_rhs_reg_thm (x : Nat) (t : spt (Nat × Nat × Nat × Nat × Nat)) :
    from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num))))
        (add1_rhs_reg x t) =
      cv_word_alloc_add1_rhs_reg (cv.Num x)
        (from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num)))) t) := by replayed

/- HOL4: from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num))))
    (add1_rhs_mem x t) =
  cv_word_alloc_add1_rhs_mem (cv$Num x)
    (from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num)))) t) -/
theorem cv_word_alloc_add1_rhs_mem_thm (x : Nat) (t : spt (Nat × Nat × Nat × Nat × Nat)) :
    from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num))))
        (add1_rhs_mem x t) =
      cv_word_alloc_add1_rhs_mem (cv.Num x)
        (from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num)))) t) := by replayed

/- HOL4: from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num))))
    (add1_lhs_reg x t) =
  cv_word_alloc_add1_lhs_reg (cv$Num x)
    (from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num)))) t) -/
theorem cv_word_alloc_add1_lhs_reg_thm (x : Nat) (t : spt (Nat × Nat × Nat × Nat × Nat)) :
    from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num))))
        (add1_lhs_reg x t) =
      cv_word_alloc_add1_lhs_reg (cv.Num x)
        (from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num)))) t) := by replayed

/- HOL4: from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num))))
    (add1_lhs_mem x t) =
  cv_word_alloc_add1_lhs_mem (cv$Num x)
    (from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num)))) t) -/
theorem cv_word_alloc_add1_lhs_mem_thm (x : Nat) (t : spt (Nat × Nat × Nat × Nat × Nat)) :
    from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num))))
        (add1_lhs_mem x t) =
      cv_word_alloc_add1_lhs_mem (cv.Num x)
        (from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num)))) t) := by replayed

/- HOL4: from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num))))
    (add1_lhs_const x t) =
  cv_word_alloc_add1_lhs_const (cv$Num x)
    (from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num)))) t) -/
theorem cv_word_alloc_add1_lhs_const_thm (x : Nat) (t : spt (Nat × Nat × Nat × Nat × Nat)) :
    from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num))))
        (add1_lhs_const x t) =
      cv_word_alloc_add1_lhs_const (cv.Num x)
        (from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num)))) t) := by replayed

/- HOL4: cv$Num word64_tag = cv$Num 11 -/
theorem cv_word64_tag_thm : cv.Num word64_tag = cv.Num 11 := by replayed

/- HOL4: from_stackLang_stackLang_prog (list_Seq v) = cv_stackLang_list_Seq (from_list from_stackLang_stackLang_prog v) -/
theorem cv_stackLang_list_Seq_thm (v : List stackLang.prog) :
    from_stackLang_stackLang_prog (stackLang.list_Seq v) =
      cv_stackLang_list_Seq (from_list from_stackLang_stackLang_prog v) := by replayed

/- HOL4: from_labLang_labLang_sec (prog_to_section v) =
  cv_stack_to_lab_prog_to_section
    (from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata) v) -/
theorem cv_stack_to_lab_prog_to_section_thm (v : Nat × stackLang.prog × metadata) :
    from_labLang_labLang_sec (prog_to_section v) =
      cv_stack_to_lab_prog_to_section
        (from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata) v) := by replayed

/- HOL4: b2c (is_Seq v) = cv_stack_to_lab_is_Seq (from_stackLang_stackLang_prog v) -/
theorem cv_stack_to_lab_is_Seq_thm (v : stackLang.prog) :
    b2c (is_Seq v) = cv_stack_to_lab_is_Seq (from_stackLang_stackLang_prog v) := by replayed

/- HOL4: stack_to_lab_flatten_pre t p n m conts breaks ⇒
  from_pair (from_misc_misc_app_list from_labLang_labLang_line) (from_pair b2c cv$Num) (flatten t p n m conts breaks) =
  cv_stack_to_lab_flatten (b2c t) (from_stackLang_stackLang_prog p) (cv$Num n) (cv$Num m) (from_list cv$Num conts)
    (from_list cv$Num breaks) -/
theorem cv_stack_to_lab_flatten_thm (t : Prop) (p : stackLang.prog) (n : Nat) (m : Nat) (conts : List Nat) (breaks : List Nat) :
    stack_to_lab_flatten_pre t p n m conts breaks →
      from_pair (from_misc_misc_app_list from_labLang_labLang_line) (from_pair b2c cv.Num)
          (flatten t p n m conts breaks) =
        cv_stack_to_lab_flatten (b2c t) (from_stackLang_stackLang_prog p) (cv.Num n) (cv.Num m) (from_list cv.Num conts)
          (from_list cv.Num breaks) := by replayed

/- HOL4: from_list from_labLang_labLang_sec (compile aw stack_conf data_conf max_heap sp offset prog) =
  cv_stack_to_lab_compile (from_asm_asm_arch_width aw) (from_stack_to_lab_stack_to_lab_config stack_conf)
    (from_data_to_word_data_to_word_config data_conf) (cv$Num max_heap) (cv$Num sp) (from_pair from_int from_int offset)
    (from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
       prog) -/
theorem cv_stack_to_lab_compile_thm (aw : arch_width) (stack_conf : stack_to_lab.config) (data_conf : data_to_word.config) (max_heap : Nat) (sp : Nat) (offset : Int × Int) (prog : List (Nat × stackLang.prog × metadata)) :
    from_list from_labLang_labLang_sec (stack_to_lab.compile aw stack_conf data_conf max_heap sp offset prog) =
      cv_stack_to_lab_compile (from_asm_asm_arch_width aw) (from_stack_to_lab_stack_to_lab_config stack_conf)
        (from_data_to_word_data_to_word_config data_conf) (cv.Num max_heap) (cv.Num sp)
        (from_pair from_int from_int offset)
        (from_list
          (from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata)) prog) := by replayed

/- HOL4: from_labLang_labLang_line (compile_jump v) = cv_stack_to_lab_compile_jump (from_sum cv$Num cv$Num v) -/
theorem cv_stack_to_lab_compile_jump_thm (v : Nat ⊕ Nat) :
    from_labLang_labLang_line (compile_jump v) = cv_stack_to_lab_compile_jump (from_sum cv.Num cv.Num v) := by replayed

/- HOL4: from_int (word_offset aw n) = cv_stack_remove_word_offset (from_asm_asm_arch_width aw) (cv$Num n) -/
theorem cv_stack_remove_word_offset_thm (aw : arch_width) (n : Nat) :
    from_int (word_offset aw n) = cv_stack_remove_word_offset (from_asm_asm_arch_width aw) (cv.Num n) := by replayed

/- HOL4: from_stackLang_stackLang_prog (upshift aw r n) =
  cv_stack_remove_upshift (from_asm_asm_arch_width aw) (cv$Num r) (cv$Num n) -/
theorem cv_stack_remove_upshift_thm (aw : arch_width) (r : Nat) (n : Nat) :
    from_stackLang_stackLang_prog (upshift aw r n) =
      cv_stack_remove_upshift (from_asm_asm_arch_width aw) (cv.Num r) (cv.Num n) := by replayed

/- HOL4: from_int (store_offset aw name) =
  cv_stack_remove_store_offset (from_asm_asm_arch_width aw) (from_stackLang_stackLang_store_name name) -/
theorem cv_stack_remove_store_offset_thm (aw : arch_width) (name : store_name) :
    from_int (store_offset aw name) =
      cv_stack_remove_store_offset (from_asm_asm_arch_width aw) (from_stackLang_stackLang_store_name name) := by replayed

/- HOL4: from_stackLang_stackLang_prog (store_list_code aw a t v) =
  cv_stack_remove_store_list_code (from_asm_asm_arch_width aw) (cv$Num a) (cv$Num t)
    (from_list (from_sum from_int cv$Num) v) -/
theorem cv_stack_remove_store_list_code_thm (aw : arch_width) (a : Nat) (t : Nat) (v : List (Int ⊕ Nat)) :
    from_stackLang_stackLang_prog (store_list_code aw a t v) =
      cv_stack_remove_store_list_code (from_asm_asm_arch_width aw) (cv.Num a) (cv.Num t)
        (from_list (from_sum from_int cv.Num) v) := by replayed

/- HOL4: from_stackLang_stackLang_prog (stack_store aw k r n) =
  cv_stack_remove_stack_store (from_asm_asm_arch_width aw) (cv$Num k) (cv$Num r) (cv$Num n) -/
theorem cv_stack_remove_stack_store_thm (aw : arch_width) (k : Nat) (r : Nat) (n : Nat) :
    from_stackLang_stackLang_prog (stack_store aw k r n) =
      cv_stack_remove_stack_store (from_asm_asm_arch_width aw) (cv.Num k) (cv.Num r) (cv.Num n) := by replayed

/- HOL4: from_stackLang_stackLang_prog (stack_load aw r n) =
  cv_stack_remove_stack_load (from_asm_asm_arch_width aw) (cv$Num r) (cv$Num n) -/
theorem cv_stack_remove_stack_load_thm (aw : arch_width) (r : Nat) (n : Nat) :
    from_stackLang_stackLang_prog (stack_load aw r n) =
      cv_stack_remove_stack_load (from_asm_asm_arch_width aw) (cv.Num r) (cv.Num n) := by replayed

/- HOL4: from_stackLang_stackLang_prog (stack_free aw k n) =
  cv_stack_remove_stack_free (from_asm_asm_arch_width aw) (cv$Num k) (cv$Num n) -/
theorem cv_stack_remove_stack_free_thm (aw : arch_width) (k : Nat) (n : Nat) :
    from_stackLang_stackLang_prog (stack_remove.stack_free aw k n) =
      cv_stack_remove_stack_free (from_asm_asm_arch_width aw) (cv.Num k) (cv.Num n) := by replayed

/- HOL4: from_stackLang_stackLang_prog (stack_alloc aw jump k n) =
  cv_stack_remove_stack_alloc (from_asm_asm_arch_width aw) (b2c jump) (cv$Num k) (cv$Num n) -/
theorem cv_stack_remove_stack_alloc_thm (aw : arch_width) (jump : Prop) (k : Nat) (n : Nat) :
    from_stackLang_stackLang_prog (stack_alloc aw jump k n) =
      cv_stack_remove_stack_alloc (from_asm_asm_arch_width aw) (b2c jump) (cv.Num k) (cv.Num n) := by replayed

/- HOL4: from_stackLang_stackLang_prog (single_stack_free aw k n) =
  cv_stack_remove_single_stack_free (from_asm_asm_arch_width aw) (cv$Num k) (cv$Num n) -/
theorem cv_stack_remove_single_stack_free_thm (aw : arch_width) (k : Nat) (n : Nat) :
    from_stackLang_stackLang_prog (single_stack_free aw k n) =
      cv_stack_remove_single_stack_free (from_asm_asm_arch_width aw) (cv.Num k) (cv.Num n) := by replayed

/- HOL4: from_stackLang_stackLang_prog (single_stack_alloc aw jump k n) =
  cv_stack_remove_single_stack_alloc (from_asm_asm_arch_width aw) (b2c jump) (cv$Num k) (cv$Num n) -/
theorem cv_stack_remove_single_stack_alloc_thm (aw : arch_width) (jump : Prop) (k : Nat) (n : Nat) :
    from_stackLang_stackLang_prog (single_stack_alloc aw jump k n) =
      cv_stack_remove_single_stack_alloc (from_asm_asm_arch_width aw) (b2c jump) (cv.Num k) (cv.Num n) := by replayed

/- HOL4: from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata)
    (prog_comp aw jump off k v) =
  cv_stack_remove_prog_comp (from_asm_asm_arch_width aw) (b2c jump) (from_pair from_int from_int off) (cv$Num k)
    (from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata) v) -/
theorem cv_stack_remove_prog_comp_thm (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (v : Nat × stackLang.prog × metadata) :
    from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata)
        (stack_remove.prog_comp aw jump off k v) =
      cv_stack_remove_prog_comp (from_asm_asm_arch_width aw) (b2c jump) (from_pair from_int from_int off) (cv.Num k)
        (from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata) v) := by replayed

/- HOL4: from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
    (init_stubs aw gen_gc max_heap k start) =
  cv_stack_remove_init_stubs (from_asm_asm_arch_width aw) (b2c gen_gc) (cv$Num max_heap) (cv$Num k) (cv$Num start) -/
theorem cv_stack_remove_init_stubs_thm (aw : arch_width) (gen_gc : Prop) (max_heap : Nat) (k : Nat) (start : Nat) :
    from_list (from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
        (init_stubs aw gen_gc max_heap k start) =
      cv_stack_remove_init_stubs (from_asm_asm_arch_width aw) (b2c gen_gc) (cv.Num max_heap) (cv.Num k) (cv.Num start) := by replayed

/- HOL4: from_stackLang_stackLang_prog (init_memory aw k xs) =
  cv_stack_remove_init_memory (from_asm_asm_arch_width aw) (cv$Num k) (from_list (from_sum from_int cv$Num) xs) -/
theorem cv_stack_remove_init_memory_thm (aw : arch_width) (k : Nat) (xs : List (Int ⊕ Nat)) :
    from_stackLang_stackLang_prog (init_memory aw k xs) =
      cv_stack_remove_init_memory (from_asm_asm_arch_width aw) (cv.Num k) (from_list (from_sum from_int cv.Num) xs) := by replayed

/- HOL4: from_stackLang_stackLang_prog (init_code aw gen_gc max_heap k) =
  cv_stack_remove_init_code (from_asm_asm_arch_width aw) (b2c gen_gc) (cv$Num max_heap) (cv$Num k) -/
theorem cv_stack_remove_init_code_thm (aw : arch_width) (gen_gc : Prop) (max_heap : Nat) (k : Nat) :
    from_stackLang_stackLang_prog (init_code aw gen_gc max_heap k) =
      cv_stack_remove_init_code (from_asm_asm_arch_width aw) (b2c gen_gc) (cv.Num max_heap) (cv.Num k) := by replayed

/- HOL4: from_stackLang_stackLang_prog (halt_inst w) = cv_stack_remove_halt_inst (from_int w) -/
theorem cv_stack_remove_halt_inst_thm (w : Int) :
    from_stackLang_stackLang_prog (halt_inst w) = cv_stack_remove_halt_inst (from_int w) := by replayed

/- HOL4: from_stackLang_stackLang_prog (downshift aw r n) =
  cv_stack_remove_downshift (from_asm_asm_arch_width aw) (cv$Num r) (cv$Num n) -/
theorem cv_stack_remove_downshift_thm (aw : arch_width) (r : Nat) (n : Nat) :
    from_stackLang_stackLang_prog (downshift aw r n) =
      cv_stack_remove_downshift (from_asm_asm_arch_width aw) (cv.Num r) (cv.Num n) := by replayed

/- HOL4: from_stackLang_stackLang_prog (copy_loop aw t1 t2) =
  cv_stack_remove_copy_loop (from_asm_asm_arch_width aw) (cv$Num t1) (cv$Num t2) -/
theorem cv_stack_remove_copy_loop_thm (aw : arch_width) (t1 : Nat) (t2 : Nat) :
    from_stackLang_stackLang_prog (copy_loop aw t1 t2) =
      cv_stack_remove_copy_loop (from_asm_asm_arch_width aw) (cv.Num t1) (cv.Num t2) := by replayed

/- HOL4: from_stackLang_stackLang_prog (copy_each aw t1 t2) =
  cv_stack_remove_copy_each (from_asm_asm_arch_width aw) (cv$Num t1) (cv$Num t2) -/
theorem cv_stack_remove_copy_each_thm (aw : arch_width) (t1 : Nat) (t2 : Nat) :
    from_stackLang_stackLang_prog (copy_each aw t1 t2) =
      cv_stack_remove_copy_each (from_asm_asm_arch_width aw) (cv.Num t1) (cv.Num t2) := by replayed

/- HOL4: from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
    (compile aw jump off gen_gc max_heap k start prog) =
  cv_stack_remove_compile (from_asm_asm_arch_width aw) (b2c jump) (from_pair from_int from_int off) (b2c gen_gc)
    (cv$Num max_heap) (cv$Num k) (cv$Num start)
    (from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
       prog) -/
theorem cv_stack_remove_compile_thm (aw : arch_width) (jump : Prop) (off : Int × Int) (gen_gc : Prop) (max_heap : Nat) (k : Nat) (start : Nat) (prog : List (Nat × stackLang.prog × metadata)) :
    from_list (from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
        (stack_remove.compile aw jump off gen_gc max_heap k start prog) =
      cv_stack_remove_compile (from_asm_asm_arch_width aw) (b2c jump) (from_pair from_int from_int off) (b2c gen_gc)
        (cv.Num max_heap) (cv.Num k) (cv.Num start)
        (from_list
          (from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata)) prog) := by replayed

/- HOL4: from_stackLang_stackLang_prog (comp aw jump off k p) =
  cv_stack_remove_comp (from_asm_asm_arch_width aw) (b2c jump) (from_pair from_int from_int off) (cv$Num k)
    (from_stackLang_stackLang_prog p) -/
theorem cv_stack_remove_comp_thm (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (p : stackLang.prog) :
    from_stackLang_stackLang_prog (stack_remove.comp aw jump off k p) =
      cv_stack_remove_comp (from_asm_asm_arch_width aw) (b2c jump) (from_pair from_int from_int off) (cv.Num k)
        (from_stackLang_stackLang_prog p) := by replayed

/- HOL4: from_option cv$Num (seq_stack_alloc p) = cv_stack_rawcall_seq_stack_alloc (from_stackLang_stackLang_prog p) -/
theorem cv_stack_rawcall_seq_stack_alloc_thm (p : stackLang.prog) :
    from_option cv.Num (seq_stack_alloc p) = cv_stack_rawcall_seq_stack_alloc (from_stackLang_stackLang_prog p) := by replayed

/- HOL4: from_option (from_pair cv$Num cv$Num) (dest_case p1 p2) =
  cv_stack_rawcall_dest_case (from_stackLang_stackLang_prog p1) (from_stackLang_stackLang_prog p2) -/
theorem cv_stack_rawcall_dest_case_thm (p1 : stackLang.prog) (p2 : stackLang.prog) :
    from_option (from_pair cv.Num cv.Num) (dest_case p1 p2) =
      cv_stack_rawcall_dest_case (from_stackLang_stackLang_prog p1) (from_stackLang_stackLang_prog p2) := by replayed

/- HOL4: from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog f_a)) (compile prog) =
  cv_stack_rawcall_compile (from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog f_a)) prog) -/
theorem cv_stack_rawcall_compile_thm {α : Type} [Nonempty α] (f_a : α → cv) (prog : List (Nat × stackLang.prog × α)) :
    from_list (from_pair cv.Num (from_pair from_stackLang_stackLang_prog f_a)) (stack_rawcall.compile prog) =
      cv_stack_rawcall_compile (from_list (from_pair cv.Num (from_pair from_stackLang_stackLang_prog f_a)) prog) := by replayed

/- HOL4: from_stackLang_stackLang_prog (comp_top i p) =
  cv_stack_rawcall_comp_top (from_sptree_sptree_spt cv$Num i) (from_stackLang_stackLang_prog p) -/
theorem cv_stack_rawcall_comp_top_thm (i : spt Nat) (p : stackLang.prog) :
    from_stackLang_stackLang_prog (comp_top i p) =
      cv_stack_rawcall_comp_top (from_sptree_sptree_spt cv.Num i) (from_stackLang_stackLang_prog p) := by replayed

/- HOL4: from_stackLang_stackLang_prog (comp i p) =
  cv_stack_rawcall_comp (from_sptree_sptree_spt cv$Num i) (from_stackLang_stackLang_prog p) -/
theorem cv_stack_rawcall_comp_thm (i : spt Nat) (p : stackLang.prog) :
    from_stackLang_stackLang_prog (stack_rawcall.comp i p) =
      cv_stack_rawcall_comp (from_sptree_sptree_spt cv.Num i) (from_stackLang_stackLang_prog p) := by replayed

/- HOL4: from_stackLang_stackLang_prog (comp_seq p1 p2 i default) =
  cv_stack_rawcall_comp_seq (from_stackLang_stackLang_prog p1) (from_stackLang_stackLang_prog p2)
    (from_sptree_sptree_spt cv$Num i) (from_stackLang_stackLang_prog default) -/
theorem cv_stack_rawcall_comp_seq_thm (p1 : stackLang.prog) (p2 : stackLang.prog) (i : spt Nat) (default : stackLang.prog) :
    from_stackLang_stackLang_prog (comp_seq p1 p2 i default) =
      cv_stack_rawcall_comp_seq (from_stackLang_stackLang_prog p1) (from_stackLang_stackLang_prog p2)
        (from_sptree_sptree_spt cv.Num i) (from_stackLang_stackLang_prog default) := by replayed

/- HOL4: from_sptree_sptree_spt cv$Num (collect_info v f) =
  cv_stack_rawcall_collect_info (from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog f_a)) v)
    (from_sptree_sptree_spt cv$Num f) -/
theorem cv_stack_rawcall_collect_info_thm {α : Type} [Nonempty α] (v : List (Nat × stackLang.prog × α)) (f : spt Nat) (f_a : α → cv) :
    from_sptree_sptree_spt cv.Num (collect_info v f) =
      cv_stack_rawcall_collect_info (from_list (from_pair cv.Num (from_pair from_stackLang_stackLang_prog f_a)) v)
        (from_sptree_sptree_spt cv.Num f) := by replayed

/- HOL4: from_asm_asm_reg_imm (ri_find_name f v) =
  cv_stack_names_ri_find_name (from_sptree_sptree_spt cv$Num f) (from_asm_asm_reg_imm v) -/
theorem cv_stack_names_ri_find_name_thm (f : spt Nat) (v : reg_imm) :
    from_asm_asm_reg_imm (ri_find_name f v) =
      cv_stack_names_ri_find_name (from_sptree_sptree_spt cv.Num f) (from_asm_asm_reg_imm v) := by replayed

/- HOL4: from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata) (prog_comp f v) =
  cv_stack_names_prog_comp (from_sptree_sptree_spt cv$Num f)
    (from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata) v) -/
theorem cv_stack_names_prog_comp_thm (f : spt Nat) (v : Nat × stackLang.prog × metadata) :
    from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata)
        (stack_names.prog_comp f v) =
      cv_stack_names_prog_comp (from_sptree_sptree_spt cv.Num f)
        (from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata) v) := by replayed

/- HOL4: from_asm_asm_inst (inst_find_name f i) =
  cv_stack_names_inst_find_name (from_sptree_sptree_spt cv$Num f) (from_asm_asm_inst i) -/
theorem cv_stack_names_inst_find_name_thm (f : spt Nat) (i : inst) :
    from_asm_asm_inst (inst_find_name f i) =
      cv_stack_names_inst_find_name (from_sptree_sptree_spt cv.Num f) (from_asm_asm_inst i) := by replayed

/- HOL4: from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
    (compile f prog) =
  cv_stack_names_compile (from_sptree_sptree_spt cv$Num f)
    (from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
       prog) -/
theorem cv_stack_names_compile_thm (f : spt Nat) (prog : List (Nat × stackLang.prog × metadata)) :
    from_list (from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
        (stack_names.compile f prog) =
      cv_stack_names_compile (from_sptree_sptree_spt cv.Num f)
        (from_list
          (from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata)) prog) := by replayed

/- HOL4: from_stackLang_stackLang_prog (comp f p) =
  cv_stack_names_comp (from_sptree_sptree_spt cv$Num f) (from_stackLang_stackLang_prog p) -/
theorem cv_stack_names_comp_thm (f : spt Nat) (p : stackLang.prog) :
    from_stackLang_stackLang_prog (stack_names.comp f p) =
      cv_stack_names_comp (from_sptree_sptree_spt cv.Num f) (from_stackLang_stackLang_prog p) := by replayed

/- HOL4: cv$Num stack_err_lab = cv$Num 2 -/
theorem cv_stack_err_lab_thm : cv.Num stack_err_lab = cv.Num 2 := by replayed

/- HOL4: from_stackLang_stackLang_prog (word_gen_gc_partial_move_roots_bitmaps_code aw conf) =
  cv_stack_alloc_word_gen_gc_partial_move_roots_bitmaps_code (from_asm_asm_arch_width aw)
    (from_data_to_word_data_to_word_config conf) -/
theorem cv_stack_alloc_word_gen_gc_partial_move_roots_bitmaps_code_thm (aw : arch_width) (conf : data_to_word.config) :
    from_stackLang_stackLang_prog (word_gen_gc_partial_move_roots_bitmaps_code aw conf) =
      cv_stack_alloc_word_gen_gc_partial_move_roots_bitmaps_code (from_asm_asm_arch_width aw)
        (from_data_to_word_data_to_word_config conf) := by replayed

/- HOL4: from_stackLang_stackLang_prog (word_gen_gc_partial_move_ref_list_code aw conf) =
  cv_stack_alloc_word_gen_gc_partial_move_ref_list_code (from_asm_asm_arch_width aw)
    (from_data_to_word_data_to_word_config conf) -/
theorem cv_stack_alloc_word_gen_gc_partial_move_ref_list_code_thm (aw : arch_width) (conf : data_to_word.config) :
    from_stackLang_stackLang_prog (word_gen_gc_partial_move_ref_list_code aw conf) =
      cv_stack_alloc_word_gen_gc_partial_move_ref_list_code (from_asm_asm_arch_width aw)
        (from_data_to_word_data_to_word_config conf) := by replayed

/- HOL4: from_stackLang_stackLang_prog (word_gen_gc_partial_move_list_code aw conf) =
  cv_stack_alloc_word_gen_gc_partial_move_list_code (from_asm_asm_arch_width aw)
    (from_data_to_word_data_to_word_config conf) -/
theorem cv_stack_alloc_word_gen_gc_partial_move_list_code_thm (aw : arch_width) (conf : data_to_word.config) :
    from_stackLang_stackLang_prog (word_gen_gc_partial_move_list_code aw conf) =
      cv_stack_alloc_word_gen_gc_partial_move_list_code (from_asm_asm_arch_width aw)
        (from_data_to_word_data_to_word_config conf) := by replayed

/- HOL4: from_stackLang_stackLang_prog (word_gen_gc_partial_move_data_code aw conf) =
  cv_stack_alloc_word_gen_gc_partial_move_data_code (from_asm_asm_arch_width aw)
    (from_data_to_word_data_to_word_config conf) -/
theorem cv_stack_alloc_word_gen_gc_partial_move_data_code_thm (aw : arch_width) (conf : data_to_word.config) :
    from_stackLang_stackLang_prog (word_gen_gc_partial_move_data_code aw conf) =
      cv_stack_alloc_word_gen_gc_partial_move_data_code (from_asm_asm_arch_width aw)
        (from_data_to_word_data_to_word_config conf) := by replayed

/- HOL4: from_stackLang_stackLang_prog (word_gen_gc_partial_move_code aw conf) =
  cv_stack_alloc_word_gen_gc_partial_move_code (from_asm_asm_arch_width aw) (from_data_to_word_data_to_word_config conf) -/
theorem cv_stack_alloc_word_gen_gc_partial_move_code_thm (aw : arch_width) (conf : data_to_word.config) :
    from_stackLang_stackLang_prog (word_gen_gc_partial_move_code aw conf) =
      cv_stack_alloc_word_gen_gc_partial_move_code (from_asm_asm_arch_width aw)
        (from_data_to_word_data_to_word_config conf) := by replayed

/- HOL4: from_stackLang_stackLang_prog (word_gen_gc_partial_move_bitmaps_code aw conf) =
  cv_stack_alloc_word_gen_gc_partial_move_bitmaps_code (from_asm_asm_arch_width aw)
    (from_data_to_word_data_to_word_config conf) -/
theorem cv_stack_alloc_word_gen_gc_partial_move_bitmaps_code_thm (aw : arch_width) (conf : data_to_word.config) :
    from_stackLang_stackLang_prog (word_gen_gc_partial_move_bitmaps_code aw conf) =
      cv_stack_alloc_word_gen_gc_partial_move_bitmaps_code (from_asm_asm_arch_width aw)
        (from_data_to_word_data_to_word_config conf) := by replayed

/- HOL4: from_stackLang_stackLang_prog (word_gen_gc_partial_move_bitmap_code aw conf) =
  cv_stack_alloc_word_gen_gc_partial_move_bitmap_code (from_asm_asm_arch_width aw)
    (from_data_to_word_data_to_word_config conf) -/
theorem cv_stack_alloc_word_gen_gc_partial_move_bitmap_code_thm (aw : arch_width) (conf : data_to_word.config) :
    from_stackLang_stackLang_prog (word_gen_gc_partial_move_bitmap_code aw conf) =
      cv_stack_alloc_word_gen_gc_partial_move_bitmap_code (from_asm_asm_arch_width aw)
        (from_data_to_word_data_to_word_config conf) := by replayed

/- HOL4: from_stackLang_stackLang_prog (word_gen_gc_move_roots_bitmaps_code aw conf) =
  cv_stack_alloc_word_gen_gc_move_roots_bitmaps_code (from_asm_asm_arch_width aw)
    (from_data_to_word_data_to_word_config conf) -/
theorem cv_stack_alloc_word_gen_gc_move_roots_bitmaps_code_thm (aw : arch_width) (conf : data_to_word.config) :
    from_stackLang_stackLang_prog (word_gen_gc_move_roots_bitmaps_code aw conf) =
      cv_stack_alloc_word_gen_gc_move_roots_bitmaps_code (from_asm_asm_arch_width aw)
        (from_data_to_word_data_to_word_config conf) := by replayed

/- HOL4: from_stackLang_stackLang_prog (word_gen_gc_move_refs_code aw conf) =
  cv_stack_alloc_word_gen_gc_move_refs_code (from_asm_asm_arch_width aw) (from_data_to_word_data_to_word_config conf) -/
theorem cv_stack_alloc_word_gen_gc_move_refs_code_thm (aw : arch_width) (conf : data_to_word.config) :
    from_stackLang_stackLang_prog (word_gen_gc_move_refs_code aw conf) =
      cv_stack_alloc_word_gen_gc_move_refs_code (from_asm_asm_arch_width aw) (from_data_to_word_data_to_word_config conf) := by replayed

/- HOL4: from_stackLang_stackLang_prog (word_gen_gc_move_loop_code aw conf) =
  cv_stack_alloc_word_gen_gc_move_loop_code (from_asm_asm_arch_width aw) (from_data_to_word_data_to_word_config conf) -/
theorem cv_stack_alloc_word_gen_gc_move_loop_code_thm (aw : arch_width) (conf : data_to_word.config) :
    from_stackLang_stackLang_prog (word_gen_gc_move_loop_code aw conf) =
      cv_stack_alloc_word_gen_gc_move_loop_code (from_asm_asm_arch_width aw) (from_data_to_word_data_to_word_config conf) := by replayed

/- HOL4: from_stackLang_stackLang_prog (word_gen_gc_move_list_code aw conf) =
  cv_stack_alloc_word_gen_gc_move_list_code (from_asm_asm_arch_width aw) (from_data_to_word_data_to_word_config conf) -/
theorem cv_stack_alloc_word_gen_gc_move_list_code_thm (aw : arch_width) (conf : data_to_word.config) :
    from_stackLang_stackLang_prog (word_gen_gc_move_list_code aw conf) =
      cv_stack_alloc_word_gen_gc_move_list_code (from_asm_asm_arch_width aw) (from_data_to_word_data_to_word_config conf) := by replayed

/- HOL4: from_stackLang_stackLang_prog (word_gen_gc_move_data_code aw conf) =
  cv_stack_alloc_word_gen_gc_move_data_code (from_asm_asm_arch_width aw) (from_data_to_word_data_to_word_config conf) -/
theorem cv_stack_alloc_word_gen_gc_move_data_code_thm (aw : arch_width) (conf : data_to_word.config) :
    from_stackLang_stackLang_prog (word_gen_gc_move_data_code aw conf) =
      cv_stack_alloc_word_gen_gc_move_data_code (from_asm_asm_arch_width aw) (from_data_to_word_data_to_word_config conf) := by replayed

/- HOL4: from_stackLang_stackLang_prog (word_gen_gc_move_code aw conf) =
  cv_stack_alloc_word_gen_gc_move_code (from_asm_asm_arch_width aw) (from_data_to_word_data_to_word_config conf) -/
theorem cv_stack_alloc_word_gen_gc_move_code_thm (aw : arch_width) (conf : data_to_word.config) :
    from_stackLang_stackLang_prog (word_gen_gc_move_code aw conf) =
      cv_stack_alloc_word_gen_gc_move_code (from_asm_asm_arch_width aw) (from_data_to_word_data_to_word_config conf) := by replayed

/- HOL4: from_stackLang_stackLang_prog (word_gen_gc_move_bitmaps_code aw conf) =
  cv_stack_alloc_word_gen_gc_move_bitmaps_code (from_asm_asm_arch_width aw) (from_data_to_word_data_to_word_config conf) -/
theorem cv_stack_alloc_word_gen_gc_move_bitmaps_code_thm (aw : arch_width) (conf : data_to_word.config) :
    from_stackLang_stackLang_prog (word_gen_gc_move_bitmaps_code aw conf) =
      cv_stack_alloc_word_gen_gc_move_bitmaps_code (from_asm_asm_arch_width aw)
        (from_data_to_word_data_to_word_config conf) := by replayed

/- HOL4: from_stackLang_stackLang_prog (word_gen_gc_move_bitmap_code aw conf) =
  cv_stack_alloc_word_gen_gc_move_bitmap_code (from_asm_asm_arch_width aw) (from_data_to_word_data_to_word_config conf) -/
theorem cv_stack_alloc_word_gen_gc_move_bitmap_code_thm (aw : arch_width) (conf : data_to_word.config) :
    from_stackLang_stackLang_prog (word_gen_gc_move_bitmap_code aw conf) =
      cv_stack_alloc_word_gen_gc_move_bitmap_code (from_asm_asm_arch_width aw)
        (from_data_to_word_data_to_word_config conf) := by replayed

/- HOL4: from_stackLang_stackLang_prog (word_gc_partial_or_full gen_sizes partial_code full_code) =
  cv_stack_alloc_word_gc_partial_or_full (from_list f_a gen_sizes)
    (from_list from_stackLang_stackLang_prog partial_code) (from_list from_stackLang_stackLang_prog full_code) -/
theorem cv_stack_alloc_word_gc_partial_or_full_thm {α : Type} [Nonempty α] (gen_sizes : List α) (partial_code : List stackLang.prog) (full_code : List stackLang.prog) (f_a : α → cv) :
    from_stackLang_stackLang_prog (word_gc_partial_or_full gen_sizes partial_code full_code) =
      cv_stack_alloc_word_gc_partial_or_full (from_list f_a gen_sizes)
        (from_list from_stackLang_stackLang_prog partial_code) (from_list from_stackLang_stackLang_prog full_code) := by replayed

/- HOL4: from_stackLang_stackLang_prog (word_gc_move_roots_bitmaps_code aw conf) =
  cv_stack_alloc_word_gc_move_roots_bitmaps_code (from_asm_asm_arch_width aw)
    (from_data_to_word_data_to_word_config conf) -/
theorem cv_stack_alloc_word_gc_move_roots_bitmaps_code_thm (aw : arch_width) (conf : data_to_word.config) :
    from_stackLang_stackLang_prog (word_gc_move_roots_bitmaps_code aw conf) =
      cv_stack_alloc_word_gc_move_roots_bitmaps_code (from_asm_asm_arch_width aw)
        (from_data_to_word_data_to_word_config conf) := by replayed

/- HOL4: from_stackLang_stackLang_prog (word_gc_move_loop_code aw conf) =
  cv_stack_alloc_word_gc_move_loop_code (from_asm_asm_arch_width aw) (from_data_to_word_data_to_word_config conf) -/
theorem cv_stack_alloc_word_gc_move_loop_code_thm (aw : arch_width) (conf : data_to_word.config) :
    from_stackLang_stackLang_prog (word_gc_move_loop_code aw conf) =
      cv_stack_alloc_word_gc_move_loop_code (from_asm_asm_arch_width aw) (from_data_to_word_data_to_word_config conf) := by replayed

/- HOL4: from_stackLang_stackLang_prog (word_gc_move_list_code aw conf) =
  cv_stack_alloc_word_gc_move_list_code (from_asm_asm_arch_width aw) (from_data_to_word_data_to_word_config conf) -/
theorem cv_stack_alloc_word_gc_move_list_code_thm (aw : arch_width) (conf : data_to_word.config) :
    from_stackLang_stackLang_prog (word_gc_move_list_code aw conf) =
      cv_stack_alloc_word_gc_move_list_code (from_asm_asm_arch_width aw) (from_data_to_word_data_to_word_config conf) := by replayed

/- HOL4: from_stackLang_stackLang_prog (word_gc_move_code aw conf) =
  cv_stack_alloc_word_gc_move_code (from_asm_asm_arch_width aw) (from_data_to_word_data_to_word_config conf) -/
theorem cv_stack_alloc_word_gc_move_code_thm (aw : arch_width) (conf : data_to_word.config) :
    from_stackLang_stackLang_prog (word_gc_move_code aw conf) =
      cv_stack_alloc_word_gc_move_code (from_asm_asm_arch_width aw) (from_data_to_word_data_to_word_config conf) := by replayed

/- HOL4: from_stackLang_stackLang_prog (word_gc_move_bitmaps_code aw conf) =
  cv_stack_alloc_word_gc_move_bitmaps_code (from_asm_asm_arch_width aw) (from_data_to_word_data_to_word_config conf) -/
theorem cv_stack_alloc_word_gc_move_bitmaps_code_thm (aw : arch_width) (conf : data_to_word.config) :
    from_stackLang_stackLang_prog (word_gc_move_bitmaps_code aw conf) =
      cv_stack_alloc_word_gc_move_bitmaps_code (from_asm_asm_arch_width aw) (from_data_to_word_data_to_word_config conf) := by replayed

/- HOL4: from_stackLang_stackLang_prog (word_gc_move_bitmap_code aw conf) =
  cv_stack_alloc_word_gc_move_bitmap_code (from_asm_asm_arch_width aw) (from_data_to_word_data_to_word_config conf) -/
theorem cv_stack_alloc_word_gc_move_bitmap_code_thm (aw : arch_width) (conf : data_to_word.config) :
    from_stackLang_stackLang_prog (word_gc_move_bitmap_code aw conf) =
      cv_stack_alloc_word_gc_move_bitmap_code (from_asm_asm_arch_width aw) (from_data_to_word_data_to_word_config conf) := by replayed

/- HOL4: from_stackLang_stackLang_prog (word_gc_code aw conf) =
  cv_stack_alloc_word_gc_code (from_asm_asm_arch_width aw) (from_data_to_word_data_to_word_config conf) -/
theorem cv_stack_alloc_word_gc_code_thm (aw : arch_width) (conf : data_to_word.config) :
    from_stackLang_stackLang_prog (word_gc_code aw conf) =
      cv_stack_alloc_word_gc_code (from_asm_asm_arch_width aw) (from_data_to_word_data_to_word_config conf) := by replayed

/- HOL4: from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
    (stubs aw conf) = cv_stack_alloc_stubs (from_asm_asm_arch_width aw) (from_data_to_word_data_to_word_config conf) -/
theorem cv_stack_alloc_stubs_thm (aw : arch_width) (conf : data_to_word.config) :
    from_list (from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
        (stubs aw conf) =
      cv_stack_alloc_stubs (from_asm_asm_arch_width aw) (from_data_to_word_data_to_word_config conf) := by replayed

/- HOL4: from_list (from_pair cv$Num from_mlstring_mlstring_mlstring) (stub_names v) = cv_stack_alloc_stub_names (from_unit v) -/
theorem cv_stack_alloc_stub_names_thm (v : Unit) :
    from_list (from_pair cv.Num from_mlstring_mlstring_mlstring) (stub_names v) = cv_stack_alloc_stub_names (from_unit v) := by replayed

/- HOL4: from_stackLang_stackLang_prog (SetNewTrigger aw endh ib gs) =
  cv_stack_alloc_SetNewTrigger (from_asm_asm_arch_width aw) (cv$Num endh) (cv$Num ib) (from_list cv$Num gs) -/
theorem cv_stack_alloc_SetNewTrigger_thm (aw : arch_width) (endh : Nat) (ib : Nat) (gs : List Nat) :
    from_stackLang_stackLang_prog (SetNewTrigger aw endh ib gs) =
      cv_stack_alloc_SetNewTrigger (from_asm_asm_arch_width aw) (cv.Num endh) (cv.Num ib) (from_list cv.Num gs) := by replayed

/- HOL4: from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata) (prog_comp v) =
  cv_stack_alloc_prog_comp
    (from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata) v) -/
theorem cv_stack_alloc_prog_comp_thm (v : Nat × stackLang.prog × metadata) :
    from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata)
        (stack_alloc.prog_comp v) =
      cv_stack_alloc_prog_comp
        (from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata) v) := by replayed

/- HOL4: cv$Num (next_lab p aux) = cv_stack_alloc_next_lab (from_stackLang_stackLang_prog p) (cv$Num aux) -/
theorem cv_stack_alloc_next_lab_thm (p : stackLang.prog) (aux : Nat) :
    cv.Num (next_lab p aux) = cv_stack_alloc_next_lab (from_stackLang_stackLang_prog p) (cv.Num aux) := by replayed

/- HOL4: from_stackLang_stackLang_prog (memcpy_code aw) = cv_stack_alloc_memcpy_code (from_asm_asm_arch_width aw) -/
theorem cv_stack_alloc_memcpy_code_thm (aw : arch_width) :
    from_stackLang_stackLang_prog (memcpy_code aw) = cv_stack_alloc_memcpy_code (from_asm_asm_arch_width aw) := by replayed

/- HOL4: from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
    (compile aw c prog) =
  cv_stack_alloc_compile (from_asm_asm_arch_width aw) (from_data_to_word_data_to_word_config c)
    (from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
       prog) -/
theorem cv_stack_alloc_compile_thm (aw : arch_width) (c : data_to_word.config) (prog : List (Nat × stackLang.prog × metadata)) :
    from_list (from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
        (stack_alloc.compile aw c prog) =
      cv_stack_alloc_compile (from_asm_asm_arch_width aw) (from_data_to_word_data_to_word_config c)
        (from_list
          (from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata)) prog) := by replayed

/- HOL4: stack_alloc_comp_pre n m p ⇒
  from_pair from_stackLang_stackLang_prog cv$Num (comp n m p) =
  cv_stack_alloc_comp (cv$Num n) (cv$Num m) (from_stackLang_stackLang_prog p) -/
theorem cv_stack_alloc_comp_thm (n : Nat) (m : Nat) (p : stackLang.prog) :
    stack_alloc_comp_pre n m p →
      from_pair from_stackLang_stackLang_prog cv.Num (stack_alloc.comp n m p) =
        cv_stack_alloc_comp (cv.Num n) (cv.Num m) (from_stackLang_stackLang_prog p) := by replayed

/- HOL4: from_stackLang_stackLang_prog (clear_top_inst aw i n) =
  cv_stack_alloc_clear_top_inst (from_asm_asm_arch_width aw) (cv$Num i) (cv$Num n) -/
theorem cv_stack_alloc_clear_top_inst_thm (aw : arch_width) (i : Nat) (n : Nat) :
    from_stackLang_stackLang_prog (clear_top_inst aw i n) =
      cv_stack_alloc_clear_top_inst (from_asm_asm_arch_width aw) (cv.Num i) (cv.Num n) := by replayed

/- HOL4: cv$Num raise_stub_location = cv$Num 5 -/
theorem cv_raise_stub_location_thm : cv.Num raise_stub_location = cv.Num 5 := by replayed

/- HOL4: from_pair (from_list from_wordLang_wordLang_exp) (from_list from_wordLang_wordLang_exp) (PARTITION_is_const x_l) =
  cv_PARTITION_is_const (from_list from_wordLang_wordLang_exp x_l) -/
theorem cv_PARTITION_is_const_thm (x_l : List exp) :
    from_pair (from_list from_wordLang_wordLang_exp) (from_list from_wordLang_wordLang_exp) (PARTITION_is_const x_l) =
      cv_PARTITION_is_const (from_list from_wordLang_wordLang_exp x_l) := by replayed

/- HOL4: from_pair (from_list from_wordLang_wordLang_exp) (from_list from_wordLang_wordLang_exp)
    (PART_is_const_NIL_NIL x_l2 x_l1 x_v) =
  cv_PART_is_const_NIL_NIL (from_list from_wordLang_wordLang_exp x_l2) (from_list from_wordLang_wordLang_exp x_l1)
    (from_list from_wordLang_wordLang_exp x_v) -/
theorem cv_PART_is_const_NIL_NIL_thm (x_l2 : List exp) (x_l1 : List exp) (x_v : List exp) :
    from_pair (from_list from_wordLang_wordLang_exp) (from_list from_wordLang_wordLang_exp)
        (PART_is_const_NIL_NIL x_l2 x_l1 x_v) =
      cv_PART_is_const_NIL_NIL (from_list from_wordLang_wordLang_exp x_l2) (from_list from_wordLang_wordLang_exp x_l1)
        (from_list from_wordLang_wordLang_exp x_v) := by replayed

/- HOL4: multiword_n2mw_pre n ⇒ from_list from_word (n2mw n) = cv_multiword_n2mw (cv$Num n) -/
theorem cv_multiword_n2mw_thm (n : Nat) :
    multiword_n2mw_pre n → from_list (from_word : word (Fin 32) → cv) (n2mw n) = cv_multiword_n2mw (cv.Num n) := by replayed

/- HOL4: multiword_n2mw_pre' n ⇒ from_list from_word (n2mw n) = cv_multiword_n2mw' (cv$Num n) -/
theorem cv_multiword_n2mw'_thm (n : Nat) :
    multiword_n2mw_pre' n → from_list (from_word : word (Fin 64) → cv) (n2mw n) = cv_multiword_n2mw' (cv.Num n) := by replayed

/- HOL4: from_pair b2c (from_list from_word) (i2mw i) = cv_multiword_i2mw (from_int i) -/
theorem cv_multiword_i2mw_thm (i : Int) :
    from_pair b2c (from_list from_word : List (word (Fin 32)) → cv) (i2mw i) = cv_multiword_i2mw (from_int i) := by replayed

/- HOL4: from_pair b2c (from_list from_word) (i2mw i) = cv_multiword_i2mw' (from_int i) -/
theorem cv_multiword_i2mw'_thm (i : Int) :
    from_pair b2c (from_list from_word : List (word (Fin 64)) → cv) (i2mw i) = cv_multiword_i2mw' (from_int i) := by replayed

/- HOL4: cv$Num max_stack_alloc = cv$Num 255 -/
theorem cv_max_stack_alloc_thm : cv.Num max_stack_alloc = cv.Num 255 := by replayed

/- HOL4: from_sptree_sptree_spt cv$Num (mapi_lam_lam_get_spillcost___l x_pt y_v1) =
  cv_mapi_lam_lam_get_spillcost___l
    (from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num)))) x_pt)
    (from_sptree_sptree_spt from_unit y_v1) -/
theorem cv_mapi_lam_lam_get_spillcost___l_thm (x_pt : spt (Nat × Nat × Nat × Nat × Nat)) (y_v1 : spt Unit) :
    from_sptree_sptree_spt cv.Num (mapi_lam_lam_get_spillcost___l x_pt y_v1) =
      cv_mapi_lam_lam_get_spillcost___l
        (from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num)))) x_pt)
        (from_sptree_sptree_spt from_unit y_v1) := by replayed

/- HOL4: from_sptree_sptree_spt cv$Num (mapi0_lam_lam_get_spillcost___ x_v x_i y_y_v1) =
  cv_mapi0_lam_lam_get_spillcost___
    (from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num)))) x_v)
    (cv$Num x_i) (from_sptree_sptree_spt from_unit y_y_v1) -/
theorem cv_mapi0_lam_lam_get_spillcost____thm (x_v : spt (Nat × Nat × Nat × Nat × Nat)) (x_i : Nat) (y_y_v1 : spt Unit) :
    from_sptree_sptree_spt cv.Num (mapi0_lam_lam_get_spillcost___ x_v x_i y_y_v1) =
      cv_mapi0_lam_lam_get_spillcost___
        (from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num)))) x_v)
        (cv.Num x_i) (from_sptree_sptree_spt from_unit y_y_v1) := by replayed

/- HOL4: from_list from_int (MAP_w2i x_v) = cv_MAP_w2i (from_list from_word x_v) -/
theorem cv_MAP_w2i_thm (x_v : List (word (Fin 32))) :
    from_list from_int (MAP_w2i x_v) = cv_MAP_w2i (from_list from_word x_v) := by replayed

/- HOL4: from_list from_int (MAP_w2i_1 x_v) = cv_MAP_w2i_1 (from_list from_word x_v) -/
theorem cv_MAP_w2i_1_thm (x_v : List (word (Fin 64))) :
    from_list from_int (MAP_w2i_1 x_v) = cv_MAP_w2i_1 (from_list from_word x_v) := by replayed

/- HOL4: from_list from_int (MAP_rm_const x_v) = cv_MAP_rm_const (from_list from_wordLang_wordLang_exp x_v) -/
theorem cv_MAP_rm_const_thm (x_v : List exp) :
    from_list from_int (MAP_rm_const x_v) = cv_MAP_rm_const (from_list from_wordLang_wordLang_exp x_v) := by replayed

/- HOL4: from_list from_labLang_labLang_sec (MAP_prog_to_section x_v) =
  cv_MAP_prog_to_section
    (from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
       x_v) -/
theorem cv_MAP_prog_to_section_thm (x_v : List (Nat × stackLang.prog × metadata)) :
    from_list from_labLang_labLang_sec (MAP_prog_to_section x_v) =
      cv_MAP_prog_to_section
        (from_list
          (from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata)) x_v) := by replayed

/- HOL4: from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
    (MAP_prog_comp x_v y_f) =
  cv_MAP_prog_comp
    (from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
       x_v) (from_sptree_sptree_spt cv$Num y_f) -/
theorem cv_MAP_prog_comp_thm (x_v : List (Nat × stackLang.prog × metadata)) (y_f : spt Nat) :
    from_list (from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
        (MAP_prog_comp x_v y_f) =
      cv_MAP_prog_comp
        (from_list
          (from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata)) x_v)
        (from_sptree_sptree_spt cv.Num y_f) := by replayed

/- HOL4: from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
    (MAP_prog_comp_2 x_v) =
  cv_MAP_prog_comp_2
    (from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
       x_v) -/
theorem cv_MAP_prog_comp_2_thm (x_v : List (Nat × stackLang.prog × metadata)) :
    from_list (from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
        (MAP_prog_comp_2 x_v) =
      cv_MAP_prog_comp_2
        (from_list
          (from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata)) x_v) := by replayed

/- HOL4: from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
    (MAP_prog_comp_1 x_v y_k y_off y_jump y_aw) =
  cv_MAP_prog_comp_1
    (from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
       x_v) (cv$Num y_k) (from_pair from_int from_int y_off) (b2c y_jump) (from_asm_asm_arch_width y_aw) -/
theorem cv_MAP_prog_comp_1_thm (x_v : List (Nat × stackLang.prog × metadata)) (y_k : Nat) (y_off : Int × Int) (y_jump : Prop) (y_aw : arch_width) :
    from_list (from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata))
        (MAP_prog_comp_1 x_v y_k y_off y_jump y_aw) =
      cv_MAP_prog_comp_1
        (from_list
          (from_pair cv.Num (from_pair from_stackLang_stackLang_prog from_backend_common_backend_common_metadata)) x_v)
        (cv.Num y_k) (from_pair from_int from_int y_off) (b2c y_jump) (from_asm_asm_arch_width y_aw) := by replayed

/- HOL4: from_list (from_pair (from_sum cv$Num cv$Num) (from_sum cv$Num cv$Num)) (map_pair_format_var_format_var x_v y_v0) =
  cv_map_pair_format_var_format_var (from_list (from_pair (from_option cv$Num) (from_option cv$Num)) x_v) (cv$Num y_v0) -/
theorem cv_map_pair_format_var_format_var_thm (x_v : List (Option Nat × Option Nat)) (y_v0 : Nat) :
    from_list (from_pair (from_sum cv.Num cv.Num) (from_sum cv.Num cv.Num)) (map_pair_format_var_format_var x_v y_v0) =
      cv_map_pair_format_var_format_var (from_list (from_pair (from_option cv.Num) (from_option cv.Num)) x_v)
        (cv.Num y_v0) := by replayed

/- HOL4: from_list (from_pair cv$Num cv$Num) (map_pair_DIV2_DIV2 x_v) =
  cv_map_pair_DIV2_DIV2 (from_list (from_pair cv$Num cv$Num) x_v) -/
theorem cv_map_pair_DIV2_DIV2_thm (x_v : List (Nat × Nat)) :
    from_list (from_pair cv.Num cv.Num) (map_pair_DIV2_DIV2 x_v) =
      cv_map_pair_DIV2_DIV2 (from_list (from_pair cv.Num cv.Num) x_v) := by replayed

/- HOL4: from_list cv$Num (MAP_option_lookup x_v y_ssa) =
  cv_MAP_option_lookup (from_list cv$Num x_v) (from_sptree_sptree_spt cv$Num y_ssa) -/
theorem cv_MAP_option_lookup_thm (x_v : List Nat) (y_ssa : spt Nat) :
    from_list cv.Num (MAP_option_lookup x_v y_ssa) =
      cv_MAP_option_lookup (from_list cv.Num x_v) (from_sptree_sptree_spt cv.Num y_ssa) := by replayed

/- HOL4: from_list cv$Num (MAP_o_total_colour_SND x_v y_colour) =
  cv_MAP_o_total_colour_SND (from_list (from_pair cv$Num cv$Num) x_v) (from_sptree_sptree_spt cv$Num y_colour) -/
theorem cv_MAP_o_total_colour_SND_thm (x_v : List (Nat × Nat)) (y_colour : spt Nat) :
    from_list cv.Num (MAP_o_total_colour_SND x_v y_colour) =
      cv_MAP_o_total_colour_SND (from_list (from_pair cv.Num cv.Num) x_v) (from_sptree_sptree_spt cv.Num y_colour) := by replayed

/- HOL4: from_list from_word (MAP_o_n2w_ORD_explode x_v) = cv_MAP_o_n2w_ORD_explode (from_list from_char x_v) -/
theorem cv_MAP_o_n2w_ORD_explode_thm (x_v : List char) :
    from_list from_word (MAP_o_n2w_ORD_explode x_v) = cv_MAP_o_n2w_ORD_explode (from_list from_char x_v) := by replayed

/- HOL4: from_list (from_pair b2c from_int) (MAP_lookup_mem x_v y_m) =
  cv_MAP_lookup_mem (from_list cv$Num x_v) (from_sptree_sptree_spt (from_pair b2c from_int) y_m) -/
theorem cv_MAP_lookup_mem_thm (x_v : List Nat) (y_m : spt (Prop × Int)) :
    from_list (from_pair b2c from_int) (MAP_lookup_mem x_v y_m) =
      cv_MAP_lookup_mem (from_list cv.Num x_v) (from_sptree_sptree_spt (from_pair b2c from_int) y_m) := by replayed

/- HOL4: from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog f_a)) (MAP_lam_pair_CASE_lam_lam_pair x_v y_v) =
  cv_MAP_lam_pair_CASE_lam_lam_pair'' (from_list (from_pair cv$Num (from_pair from_stackLang_stackLang_prog f_a)) x_v)
    (from_sptree_sptree_spt cv$Num y_v) -/
theorem cv_MAP_lam_pair_CASE_lam_lam_pair''_thm {α : Type} [Nonempty α] (f_a : α → cv) (x_v : List (Nat × stackLang.prog × α)) (y_v : spt Nat) :
    from_list (from_pair cv.Num (from_pair from_stackLang_stackLang_prog f_a)) (MAP_lam_pair_CASE_lam_lam_pair x_v y_v) =
      cv_MAP_lam_pair_CASE_lam_lam_pair'' (from_list (from_pair cv.Num (from_pair from_stackLang_stackLang_prog f_a)) x_v)
        (from_sptree_sptree_spt cv.Num y_v) := by replayed

/- HOL4: from_list cv$Num (MAP_lam_pair_CASE_lam_lam_Num_ x_v y_bits) =
  cv_MAP_lam_pair_CASE_lam_lam_Num_ (from_list (from_pair b2c from_int) x_v) (cv$Num y_bits) -/
theorem cv_MAP_lam_pair_CASE_lam_lam_Num__thm (x_v : List (Prop × Int)) (y_bits : Nat) :
    from_list cv.Num (MAP_lam_pair_CASE_lam_lam_Num_ x_v y_bits) =
      cv_MAP_lam_pair_CASE_lam_lam_Num_ (from_list (from_pair b2c from_int) x_v) (cv.Num y_bits) := by replayed

/- HOL4: from_list (from_pair cv$Num from_unit) (MAP_lam_pair_CASE_lam_lam___op x_v y_y_v0) =
  cv_MAP_lam_pair_CASE_lam_lam___op (from_list (from_pair cv$Num from_unit) x_v) (from_sptree_sptree_spt cv$Num y_y_v0) -/
theorem cv_MAP_lam_pair_CASE_lam_lam___op_thm (x_v : List (Nat × Unit)) (y_y_v0 : spt Nat) :
    from_list (from_pair cv.Num from_unit) (MAP_lam_pair_CASE_lam_lam___op x_v y_y_v0) =
      cv_MAP_lam_pair_CASE_lam_lam___op (from_list (from_pair cv.Num from_unit) x_v)
        (from_sptree_sptree_spt cv.Num y_y_v0) := by replayed

/- HOL4: from_list cv$Num (MAP_lam_pair_CASE_lam_lam_____ x_v y_k y_f) =
  cv_MAP_lam_pair_CASE_lam_lam_____' (from_list (from_pair cv$Num from_unit) x_v) (cv$Num y_k) (cv$Num y_f) -/
theorem cv_MAP_lam_pair_CASE_lam_lam_____'_thm (x_v : List (Nat × Unit)) (y_k : Nat) (y_f : Nat) :
    from_list cv.Num (MAP_lam_pair_CASE_lam_lam_____ x_v y_k y_f) =
      cv_MAP_lam_pair_CASE_lam_lam_____' (from_list (from_pair cv.Num from_unit) x_v) (cv.Num y_k) (cv.Num y_f) := by replayed

/- HOL4: from_list (from_pair cv$Num (from_pair cv$Num cv$Num)) (MAP_lam_pair_CASE_lam_lam____ x_v y_v0) =
  cv_MAP_lam_pair_CASE_lam_lam____' (from_list (from_pair cv$Num cv$Num) x_v) (cv$Num y_v0) -/
theorem cv_MAP_lam_pair_CASE_lam_lam____'_thm (x_v : List (Nat × Nat)) (y_v0 : Nat) :
    from_list (from_pair cv.Num (from_pair cv.Num cv.Num)) (MAP_lam_pair_CASE_lam_lam____ x_v y_v0) =
      cv_MAP_lam_pair_CASE_lam_lam____' (from_list (from_pair cv.Num cv.Num) x_v) (cv.Num y_v0) := by replayed

/- HOL4: from_sptree_sptree_spt from_unit (map_lam_one x_v) = cv_map_lam_one (from_sptree_sptree_spt f_a x_v) -/
theorem cv_map_lam_one_thm {α : Type} [Nonempty α] (x_v : spt α) (f_a : α → cv) :
    from_sptree_sptree_spt from_unit (map_lam_one x_v) = cv_map_lam_one (from_sptree_sptree_spt f_a x_v) := by replayed

/- HOL4: from_list (from_list (from_pair cv$Num cv$Num)) (MAP_lam_LET_lam_option_CASE_NI x_v y_cur_ssa y_tgt_ssa) =
  cv_MAP_lam_LET_lam_option_CASE_NI (from_list cv$Num x_v) (from_sptree_sptree_spt cv$Num y_cur_ssa)
    (from_sptree_sptree_spt cv$Num y_tgt_ssa) -/
theorem cv_MAP_lam_LET_lam_option_CASE_NI_thm (x_v : List Nat) (y_cur_ssa : spt Nat) (y_tgt_ssa : spt Nat) :
    from_list (from_list (from_pair cv.Num cv.Num)) (MAP_lam_LET_lam_option_CASE_NI x_v y_cur_ssa y_tgt_ssa) =
      cv_MAP_lam_LET_lam_option_CASE_NI (from_list cv.Num x_v) (from_sptree_sptree_spt cv.Num y_cur_ssa)
        (from_sptree_sptree_spt cv.Num y_tgt_ssa) := by replayed

/- HOL4: from_list from_wordLang_wordLang_prog (MAP_lam_fake_move x_v) = cv_MAP_lam_fake_move (from_list cv$Num x_v) -/
theorem cv_MAP_lam_fake_move_thm (x_v : List Nat) :
    from_list from_wordLang_wordLang_prog (MAP_lam_fake_move x_v) = cv_MAP_lam_fake_move (from_list cv.Num x_v) := by replayed

/- HOL4: from_list (from_pair b2c from_int) (MAP_lam___F x_v) = cv_MAP_lam___F (from_list from_int x_v) -/
theorem cv_MAP_lam___F_thm (x_v : List Int) :
    from_list (from_pair b2c from_int) (MAP_lam___F x_v) = cv_MAP_lam___F (from_list from_int x_v) := by replayed

/- HOL4: from_list (from_pair cv$Num (from_pair cv$Num cv$Num)) (MAP_get_coalescecost x_v y_v) =
  cv_MAP_get_coalescecost (from_list (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num))) x_v)
    (from_sptree_sptree_spt cv$Num y_v) -/
theorem cv_MAP_get_coalescecost_thm (x_v : List (Nat × Nat × Nat × Nat)) (y_v : spt Nat) :
    from_list (from_pair cv.Num (from_pair cv.Num cv.Num)) (MAP_get_coalescecost x_v y_v) =
      cv_MAP_get_coalescecost (from_list (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num))) x_v)
        (from_sptree_sptree_spt cv.Num y_v) := by replayed

/- HOL4: from_list from_wordLang_wordLang_exp (MAP_Const x_v) = cv_MAP_Const (from_list from_int x_v) -/
theorem cv_MAP_Const_thm (x_v : List Int) :
    from_list from_wordLang_wordLang_exp (MAP_Const x_v) = cv_MAP_Const (from_list from_int x_v) := by replayed

/- HOL4: from_list b2c (MAP___bits_of_num_Num_int_not x_v) = cv_MAP___bits_of_num_Num_int_not (from_list b2c x_v) -/
theorem cv_MAP___bits_of_num_Num_int_not_thm (x_v : List Prop) :
    from_list b2c (MAP___bits_of_num_Num_int_not x_v) = cv_MAP___bits_of_num_Num_int_not (from_list b2c x_v) := by replayed

/- HOL4: from_word (i2w i) = cv_integer_word_i2w (from_int i) -/
theorem cv_integer_word_i2w_thm (i : Int) :
    from_word (i2w i : word (Fin 32)) = cv_integer_word_i2w (from_int i) := by replayed

/- HOL4: from_word (i2w i) = cv_integer_word_i2w' (from_int i) -/
theorem cv_integer_word_i2w'_thm (i : Int) :
    from_word (i2w i : word (Fin 64)) = cv_integer_word_i2w' (from_int i) := by replayed

/- HOL4: cv$Num (num_of_bits v) = cv_int_bitwise_num_of_bits (from_list b2c v) -/
theorem cv_int_bitwise_num_of_bits_thm (v : List Prop) :
    cv.Num (num_of_bits v) = cv_int_bitwise_num_of_bits (from_list b2c v) := by replayed

/- HOL4: from_int (int_xor x x0) = cv_int_bitwise_int_xor (from_int x) (from_int x0) -/
theorem cv_int_bitwise_int_xor_thm (x : Int) (x0 : Int) :
    from_int (int_xor x x0) = cv_int_bitwise_int_xor (from_int x) (from_int x0) := by replayed

/- HOL4: from_int (int_or x x0) = cv_int_bitwise_int_or (from_int x) (from_int x0) -/
theorem cv_int_bitwise_int_or_thm (x : Int) (x0 : Int) :
    from_int (int_or x x0) = cv_int_bitwise_int_or (from_int x) (from_int x0) := by replayed

/- HOL4: from_int (int_of_bits v) = cv_int_bitwise_int_of_bits (from_pair (from_list b2c) b2c v) -/
theorem cv_int_bitwise_int_of_bits_thm (v : List Prop × Prop) :
    from_int (int_of_bits v) = cv_int_bitwise_int_of_bits (from_pair (from_list b2c) b2c v) := by replayed

/- HOL4: from_int (int_not i) = cv_int_bitwise_int_not (from_int i) -/
theorem cv_int_bitwise_int_not_thm (i : Int) : from_int (int_not i) = cv_int_bitwise_int_not (from_int i) := by replayed

/- HOL4: from_int (int_and x x0) = cv_int_bitwise_int_and (from_int x) (from_int x0) -/
theorem cv_int_bitwise_int_and_thm (x : Int) (x0 : Int) :
    from_int (int_and x x0) = cv_int_bitwise_int_and (from_int x) (from_int x0) := by replayed

/- HOL4: from_list b2c (bits_of_num n) = cv_int_bitwise_bits_of_num (cv$Num n) -/
theorem cv_int_bitwise_bits_of_num_thm (n : Nat) :
    from_list b2c (bits_of_num n) = cv_int_bitwise_bits_of_num (cv.Num n) := by replayed

/- HOL4: from_pair (from_list b2c) b2c (bits_of_int i) = cv_int_bitwise_bits_of_int (from_int i) -/
theorem cv_int_bitwise_bits_of_int_thm (i : Int) :
    from_pair (from_list b2c) b2c (bits_of_int i) = cv_int_bitwise_bits_of_int (from_int i) := by replayed

/- HOL4: from_list b2c (genlist_0_lam_IN_LIST_TO_SET x_v y_v x_i) =
  cv_genlist_0_lam_IN_LIST_TO_SET (cv$Num x_v) (from_list cv$Num y_v) (cv$Num x_i) -/
theorem cv_genlist_0_lam_IN_LIST_TO_SET_thm (x_v : Nat) (y_v : List Nat) (x_i : Nat) :
    from_list b2c (genlist_0_lam_IN_LIST_TO_SET x_v y_v x_i) =
      cv_genlist_0_lam_IN_LIST_TO_SET (cv.Num x_v) (from_list cv.Num y_v) (cv.Num x_i) := by replayed

/- HOL4: from_list cv$Num (genlist_0_lam___2___1_LENGTH x_v x_i) = cv_genlist_0_lam___2___1_LENGTH (cv$Num x_v) (cv$Num x_i) -/
theorem cv_genlist_0_lam___2___1_LENGTH_thm (x_v : Nat) (x_i : Nat) :
    from_list cv.Num (genlist_0_lam___2___1_LENGTH x_v x_i) = cv_genlist_0_lam___2___1_LENGTH (cv.Num x_v) (cv.Num x_i) := by replayed

/- HOL4: cv$Num gc_stub_location = cv$Num 4 -/
theorem cv_gc_stub_location_thm : cv.Num gc_stub_location = cv.Num 4 := by replayed

/- HOL4: from_wordLang_wordLang_prog (FOLDR_Seq_Skip_MAP_lam_fake_mo x_v x_e) =
  cv_FOLDR_Seq_Skip_MAP_lam_fake_mo (from_list from_wordLang_wordLang_prog x_v) (from_wordLang_wordLang_prog x_e) -/
theorem cv_FOLDR_Seq_Skip_MAP_lam_fake_mo_thm (x_v : List wordLang.prog) (x_e : wordLang.prog) :
    from_wordLang_wordLang_prog (FOLDR_Seq_Skip_MAP_lam_fake_mo x_v x_e) =
      cv_FOLDR_Seq_Skip_MAP_lam_fake_mo (from_list from_wordLang_wordLang_prog x_v) (from_wordLang_wordLang_prog x_e) := by replayed

/- HOL4: from_int (FOLDR_int_xor_int_of_num_0 x_v x_e) = cv_FOLDR_int_xor_int_of_num_0 (from_list from_int x_v) (from_int x_e) -/
theorem cv_FOLDR_int_xor_int_of_num_0_thm (x_v : List Int) (x_e : Int) :
    from_int (FOLDR_int_xor_int_of_num_0 x_v x_e) = cv_FOLDR_int_xor_int_of_num_0 (from_list from_int x_v) (from_int x_e) := by replayed

/- HOL4: from_int (FOLDR_int_or_int_of_num_0 x_v x_e) = cv_FOLDR_int_or_int_of_num_0 (from_list from_int x_v) (from_int x_e) -/
theorem cv_FOLDR_int_or_int_of_num_0_thm (x_v : List Int) (x_e : Int) :
    from_int (FOLDR_int_or_int_of_num_0 x_v x_e) = cv_FOLDR_int_or_int_of_num_0 (from_list from_int x_v) (from_int x_e) := by replayed

/- HOL4: from_int (FOLDR_int_and_int_neg_int_of_n x_v x_e) =
  cv_FOLDR_int_and_int_neg_int_of_n (from_list from_int x_v) (from_int x_e) -/
theorem cv_FOLDR_int_and_int_neg_int_of_n_thm (x_v : List Int) (x_e : Int) :
    from_int (FOLDR_int_and_int_neg_int_of_n x_v x_e) =
      cv_FOLDR_int_and_int_neg_int_of_n (from_list from_int x_v) (from_int x_e) := by replayed

/- HOL4: from_int (FOLDR_int_add_int_of_num_0 x_v x_e) = cv_FOLDR_int_add_int_of_num_0 (from_list from_int x_v) (from_int x_e) -/
theorem cv_FOLDR_int_add_int_of_num_0_thm (x_v : List Int) (x_e : Int) :
    from_int (FOLDR_int_add_int_of_num_0 x_v x_e) = cv_FOLDR_int_add_int_of_num_0 (from_list from_int x_v) (from_int x_e) := by replayed

/- HOL4: from_sptree_sptree_spt from_unit (FOLDR_delete_MAP_FST x_v x_e) =
  cv_FOLDR_delete_MAP_FST (from_list cv$Num x_v) (from_sptree_sptree_spt from_unit x_e) -/
theorem cv_FOLDR_delete_MAP_FST_thm (x_v : List Nat) (x_e : spt Unit) :
    from_sptree_sptree_spt from_unit (FOLDR_delete_MAP_FST x_v x_e) =
      cv_FOLDR_delete_MAP_FST (from_list cv.Num x_v) (from_sptree_sptree_spt from_unit x_e) := by replayed

/- HOL4: from_sptree_sptree_spt from_int (FOLDR_delete_filter_v_is_gc_co x_v x_e) =
  cv_FOLDR_delete_filter_v_is_gc_co (from_list cv$Num x_v) (from_sptree_sptree_spt from_int x_e) -/
theorem cv_FOLDR_delete_filter_v_is_gc_co_thm (x_v : List Nat) (x_e : spt Int) :
    from_sptree_sptree_spt from_int (FOLDR_delete_filter_v_is_gc_co x_v x_e) =
      cv_FOLDR_delete_filter_v_is_gc_co (from_list cv.Num x_v) (from_sptree_sptree_spt from_int x_e) := by replayed

/- HOL4: from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num))))
    (FOLDR_add1_rhs_reg_MAP_SND x_v x_e) =
  cv_FOLDR_add1_rhs_reg_MAP_SND (from_list cv$Num x_v)
    (from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num)))) x_e) -/
theorem cv_FOLDR_add1_rhs_reg_MAP_SND_thm (x_v : List Nat) (x_e : spt (Nat × Nat × Nat × Nat × Nat)) :
    from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num))))
        (FOLDR_add1_rhs_reg_MAP_SND x_v x_e) =
      cv_FOLDR_add1_rhs_reg_MAP_SND (from_list cv.Num x_v)
        (from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num)))) x_e) := by replayed

/- HOL4: from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num))))
    (FOLDR_add1_lhs_reg_FOLDR_add1_ x_v x_e) =
  cv_FOLDR_add1_lhs_reg_FOLDR_add1_ (from_list cv$Num x_v)
    (from_sptree_sptree_spt (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num (from_pair cv$Num cv$Num)))) x_e) -/
theorem cv_FOLDR_add1_lhs_reg_FOLDR_add1__thm (x_v : List Nat) (x_e : spt (Nat × Nat × Nat × Nat × Nat)) :
    from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num))))
        (FOLDR_add1_lhs_reg_FOLDR_add1_ x_v x_e) =
      cv_FOLDR_add1_lhs_reg_FOLDR_add1_ (from_list cv.Num x_v)
        (from_sptree_sptree_spt (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num (from_pair cv.Num cv.Num)))) x_e) := by replayed

/- HOL4: from_sptree_sptree_spt from_int (filter_v_is_gc_const x_v) =
  cv_filter_v_is_gc_const (from_sptree_sptree_spt from_int x_v) -/
theorem cv_filter_v_is_gc_const_thm (x_v : spt Int) :
    from_sptree_sptree_spt from_int (filter_v_is_gc_const x_v) =
      cv_filter_v_is_gc_const (from_sptree_sptree_spt from_int x_v) := by replayed

/- HOL4: from_list (from_pair cv$Num cv$Num) (FILTER_lam_pair_CASE_lam_lam___2 x_v) =
  cv_FILTER_lam_pair_CASE_lam_lam___2' (from_list (from_pair cv$Num cv$Num) x_v) -/
theorem cv_FILTER_lam_pair_CASE_lam_lam___2'_thm (x_v : List (Nat × Nat)) :
    from_list (from_pair cv.Num cv.Num) (FILTER_lam_pair_CASE_lam_lam___2 x_v) =
      cv_FILTER_lam_pair_CASE_lam_lam___2' (from_list (from_pair cv.Num cv.Num) x_v) := by replayed

/- HOL4: from_list (from_pair cv$Num cv$Num) (FILTER_lam_pair_CASE_lam_lam___1 x_v y_v) =
  cv_FILTER_lam_pair_CASE_lam_lam___1' (from_list (from_pair cv$Num cv$Num) x_v) (from_list cv$Num y_v) -/
theorem cv_FILTER_lam_pair_CASE_lam_lam___1'_thm (x_v : List (Nat × Nat)) (y_v : List Nat) :
    from_list (from_pair cv.Num cv.Num) (FILTER_lam_pair_CASE_lam_lam___1 x_v y_v) =
      cv_FILTER_lam_pair_CASE_lam_lam___1' (from_list (from_pair cv.Num cv.Num) x_v) (from_list cv.Num y_v) := by replayed

/- HOL4: from_list (from_pair cv$Num cv$Num) (FILTER_lam_pair_CASE_lam_lam__ x_v y_live) =
  cv_FILTER_lam_pair_CASE_lam_lam__' (from_list (from_pair cv$Num cv$Num) x_v) (from_sptree_sptree_spt from_unit y_live) -/
theorem cv_FILTER_lam_pair_CASE_lam_lam__'_thm (x_v : List (Nat × Nat)) (y_live : spt Unit) :
    from_list (from_pair cv.Num cv.Num) (FILTER_lam_pair_CASE_lam_lam__ x_v y_live) =
      cv_FILTER_lam_pair_CASE_lam_lam__' (from_list (from_pair cv.Num cv.Num) x_v)
        (from_sptree_sptree_spt from_unit y_live) := by replayed

/- HOL4: from_list from_stackLang_stackLang_store_name (FILTER_lam_IN_LIST_TO_SET x_v y_v1) =
  cv_FILTER_lam_IN_LIST_TO_SET (from_list from_stackLang_stackLang_store_name x_v)
    (from_list from_stackLang_stackLang_store_name y_v1) -/
theorem cv_FILTER_lam_IN_LIST_TO_SET_thm (x_v : List store_name) (y_v1 : List store_name) :
    from_list from_stackLang_stackLang_store_name (FILTER_lam_IN_LIST_TO_SET x_v y_v1) =
      cv_FILTER_lam_IN_LIST_TO_SET (from_list from_stackLang_stackLang_store_name x_v)
        (from_list from_stackLang_stackLang_store_name y_v1) := by replayed

/- HOL4: from_list cv$Num (FILTER_lam___lookup_NONE x_v y_ssa) =
  cv_FILTER_lam___lookup_NONE (from_list cv$Num x_v) (from_sptree_sptree_spt cv$Num y_ssa) -/
theorem cv_FILTER_lam___lookup_NONE_thm (x_v : List Nat) (y_ssa : spt Nat) :
    from_list cv.Num (FILTER_lam___lookup_NONE x_v y_ssa) =
      cv_FILTER_lam___lookup_NONE (from_list cv.Num x_v) (from_sptree_sptree_spt cv.Num y_ssa) := by replayed

/- HOL4: from_list from_stackLang_stackLang_store_name (FILTER_lam____ x_v y_v1) =
  cv_FILTER_lam____ (from_list from_stackLang_stackLang_store_name x_v) (from_stackLang_stackLang_store_name y_v1) -/
theorem cv_FILTER_lam_____thm (x_v : List store_name) (y_v1 : store_name) :
    from_list from_stackLang_stackLang_store_name (FILTER_lam____ x_v y_v1) =
      cv_FILTER_lam____ (from_list from_stackLang_stackLang_store_name x_v) (from_stackLang_stackLang_store_name y_v1) := by replayed

/- HOL4: b2c (EVERY_lam_pair_CASE_lam_lam___ x_v y_v0) =
  cv_EVERY_lam_pair_CASE_lam_lam___ (from_list (from_pair cv$Num cv$Num) x_v) (from_sptree_sptree_spt cv$Num y_v0) -/
theorem cv_EVERY_lam_pair_CASE_lam_lam____thm (x_v : List (Nat × Nat)) (y_v0 : spt Nat) :
    b2c (EVERY_lam_pair_CASE_lam_lam___ x_v y_v0) =
      cv_EVERY_lam_pair_CASE_lam_lam___ (from_list (from_pair cv.Num cv.Num) x_v) (from_sptree_sptree_spt cv.Num y_v0) := by replayed

/- HOL4: from_wordLang_wordLang_prog (XorLoop_code c) = cv_data_to_word_XorLoop_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_XorLoop_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (XorLoop_code c) = cv_data_to_word_XorLoop_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog (WriteWord64 c header dest i) =
  cv_data_to_word_WriteWord64 (from_data_to_word_data_to_word_config c) (cv$Num header) (cv$Num dest) (cv$Num i) -/
theorem cv_data_to_word_WriteWord64_thm (c : data_to_word.config) (header : Nat) (dest : Nat) (i : Nat) :
    from_wordLang_wordLang_prog (WriteWord64 c header dest i) =
      cv_data_to_word_WriteWord64 (from_data_to_word_data_to_word_config c) (cv.Num header) (cv.Num dest) (cv.Num i) := by replayed

/- HOL4: from_wordLang_wordLang_prog (WriteWord64_on_32 c header dest i1 i2) =
  cv_data_to_word_WriteWord64_on_32 (from_data_to_word_data_to_word_config c) (cv$Num header) (cv$Num dest) (cv$Num i1)
    (cv$Num i2) -/
theorem cv_data_to_word_WriteWord64_on_32_thm (c : data_to_word.config) (header : Nat) (dest : Nat) (i1 : Nat) (i2 : Nat) :
    from_wordLang_wordLang_prog (WriteWord64_on_32 c header dest i1 i2) =
      cv_data_to_word_WriteWord64_on_32 (from_data_to_word_data_to_word_config c) (cv.Num header) (cv.Num dest)
        (cv.Num i1) (cv.Num i2) := by replayed

/- HOL4: from_wordLang_wordLang_prog (WriteWord32_on_32 c header dest i1) =
  cv_data_to_word_WriteWord32_on_32 (from_data_to_word_data_to_word_config c) (cv$Num header) (cv$Num dest) (cv$Num i1) -/
theorem cv_data_to_word_WriteWord32_on_32_thm (c : data_to_word.config) (header : Nat) (dest : Nat) (i1 : Nat) :
    from_wordLang_wordLang_prog (WriteWord32_on_32 c header dest i1) =
      cv_data_to_word_WriteWord32_on_32 (from_data_to_word_data_to_word_config c) (cv.Num header) (cv.Num dest)
        (cv.Num i1) := by replayed

/- HOL4: from_wordLang_wordLang_prog (WriteLastBytes c a b n) =
  cv_data_to_word_WriteLastBytes (from_data_to_word_data_to_word_config c) (cv$Num a) (cv$Num b) (cv$Num n) -/
theorem cv_data_to_word_WriteLastBytes_thm (c : data_to_word.config) (a : Nat) (b : Nat) (n : Nat) :
    from_wordLang_wordLang_prog (WriteLastBytes c a b n) =
      cv_data_to_word_WriteLastBytes (from_data_to_word_data_to_word_config c) (cv.Num a) (cv.Num b) (cv.Num n) := by replayed

/- HOL4: from_wordLang_wordLang_prog (WriteLastByte_aux offset a b n p) =
  cv_data_to_word_WriteLastByte_aux (from_int offset) (cv$Num a) (cv$Num b) (cv$Num n) (from_wordLang_wordLang_prog p) -/
theorem cv_data_to_word_WriteLastByte_aux_thm (offset : Int) (a : Nat) (b : Nat) (n : Nat) (p : wordLang.prog) :
    from_wordLang_wordLang_prog (WriteLastByte_aux offset a b n p) =
      cv_data_to_word_WriteLastByte_aux (from_int offset) (cv.Num a) (cv.Num b) (cv.Num n) (from_wordLang_wordLang_prog p) := by replayed

/- HOL4: from_list from_int (write_bytes c bs v) =
  cv_data_to_word_write_bytes (from_data_to_word_data_to_word_config c) (from_list from_word bs) (from_list from_int v) -/
theorem cv_data_to_word_write_bytes_thm (c : data_to_word.config) (bs : List (word (Fin 8))) (v : List Int) :
    from_list from_int (write_bytes c bs v) =
      cv_data_to_word_write_bytes (from_data_to_word_data_to_word_config c) (from_list from_word bs)
        (from_list from_int v) := by replayed

/- HOL4: from_wordLang_wordLang_prog (WordShiftVar64 sh) = cv_data_to_word_WordShiftVar64 (from_ast_ast_shift sh) -/
theorem cv_data_to_word_WordShiftVar64_thm (sh : shift) :
    from_wordLang_wordLang_prog (WordShiftVar64 sh) = cv_data_to_word_WordShiftVar64 (from_ast_ast_shift sh) := by replayed

/- HOL4: from_wordLang_wordLang_prog (WordShiftVar64_on_32 sh) = cv_data_to_word_WordShiftVar64_on_32 (from_ast_ast_shift sh) -/
theorem cv_data_to_word_WordShiftVar64_on_32_thm (sh : shift) :
    from_wordLang_wordLang_prog (WordShiftVar64_on_32 sh) = cv_data_to_word_WordShiftVar64_on_32 (from_ast_ast_shift sh) := by replayed

/- HOL4: from_wordLang_wordLang_prog (WordShift64_on_32 sh n) =
  cv_data_to_word_WordShift64_on_32 (from_ast_ast_shift sh) (cv$Num n) -/
theorem cv_data_to_word_WordShift64_on_32_thm (sh : shift) (n : Nat) :
    from_wordLang_wordLang_prog (WordShift64_on_32 sh n) =
      cv_data_to_word_WordShift64_on_32 (from_ast_ast_shift sh) (cv.Num n) := by replayed

/- HOL4: from_wordLang_wordLang_prog (WordOp64_on_32 opw) =
  cv_data_to_word_WordOp64_on_32 (from_backend_common_backend_common_opw opw) -/
theorem cv_data_to_word_WordOp64_on_32_thm (opw : backend_common.opw) :
    from_wordLang_wordLang_prog (WordOp64_on_32 opw) =
      cv_data_to_word_WordOp64_on_32 (from_backend_common_backend_common_opw opw) := by replayed

/- HOL4: from_wordLang_wordLang_prog (WordCopySub_code c) =
  cv_data_to_word_WordCopySub_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_WordCopySub_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (WordCopySub_code c) =
      cv_data_to_word_WordCopySub_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog (WordCopyLoop_code c) =
  cv_data_to_word_WordCopyLoop_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_WordCopyLoop_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (WordCopyLoop_code c) =
      cv_data_to_word_WordCopyLoop_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog (WordCopyAdd_code c) =
  cv_data_to_word_WordCopyAdd_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_WordCopyAdd_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (WordCopyAdd_code c) =
      cv_data_to_word_WordCopyAdd_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog (WordCopy_code c) =
  cv_data_to_word_WordCopy_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_WordCopy_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (WordCopy_code c) =
      cv_data_to_word_WordCopy_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_int (tag_mask conf) = cv_data_to_word_tag_mask (from_data_to_word_data_to_word_config conf) -/
theorem cv_data_to_word_tag_mask_thm (conf : data_to_word.config) :
    from_int (tag_mask conf) = cv_data_to_word_tag_mask (from_data_to_word_data_to_word_config conf) := by replayed

/- HOL4: from_wordLang_wordLang_prog Sub_code = cv_data_to_word_Sub_code (cv$Num 0) -/
theorem cv_data_to_word_Sub_code_thm :
    from_wordLang_wordLang_prog Sub_code = cv_data_to_word_Sub_code (cv.Num 0) := by replayed

/- HOL4: from_wordLang_wordLang_prog (StringCmpLoop_code c) =
  cv_data_to_word_StringCmpLoop_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_StringCmpLoop_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (StringCmpLoop_code c) =
      cv_data_to_word_StringCmpLoop_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog (StoreEach c v v0 offset) =
  cv_data_to_word_StoreEach (from_data_to_word_data_to_word_config c) (cv$Num v) (from_list cv$Num v0) (cv$Num offset) -/
theorem cv_data_to_word_StoreEach_thm (c : data_to_word.config) (v : Nat) (v0 : List Nat) (offset : Nat) :
    from_wordLang_wordLang_prog (StoreEach c v v0 offset) =
      cv_data_to_word_StoreEach (from_data_to_word_data_to_word_config c) (cv.Num v) (from_list cv.Num v0) (cv.Num offset) := by replayed

/- HOL4: from_wordLang_wordLang_prog (StoreAnyConsts r1 r2 r3 ws v) =
  cv_data_to_word_StoreAnyConsts (cv$Num r1) (cv$Num r2) (cv$Num r3) (from_list (from_pair b2c from_int) ws)
    (from_pair b2c from_int v) -/
theorem cv_data_to_word_StoreAnyConsts_thm (r1 : Nat) (r2 : Nat) (r3 : Nat) (ws : List (Prop × Int)) (v : Prop × Int) :
    from_wordLang_wordLang_prog (StoreAnyConsts r1 r2 r3 ws v) =
      cv_data_to_word_StoreAnyConsts (cv.Num r1) (cv.Num r2) (cv.Num r3) (from_list (from_pair b2c from_int) ws)
        (from_pair b2c from_int v) := by replayed

/- HOL4: from_wordLang_wordLang_prog (SmallnumUnsignedDiv c) =
  cv_data_to_word_SmallnumUnsignedDiv (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_SmallnumUnsignedDiv_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (SmallnumUnsignedDiv c) =
      cv_data_to_word_SmallnumUnsignedDiv (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog (SmallnumMul c dest v1 v2) =
  cv_data_to_word_SmallnumMul (from_data_to_word_data_to_word_config c) (cv$Num dest) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_SmallnumMul_thm (c : data_to_word.config) (dest : Nat) (v1 : Nat) (v2 : Nat) :
    from_wordLang_wordLang_prog (SmallnumMul c dest v1 v2) =
      cv_data_to_word_SmallnumMul (from_data_to_word_data_to_word_config c) (cv.Num dest) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_wordLang_wordLang_prog (SmallnumDivMod c) =
  cv_data_to_word_SmallnumDivMod (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_SmallnumDivMod_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (SmallnumDivMod c) =
      cv_data_to_word_SmallnumDivMod (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog (SmallnumDivMod_code c) =
  cv_data_to_word_SmallnumDivMod_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_SmallnumDivMod_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (SmallnumDivMod_code c) =
      cv_data_to_word_SmallnumDivMod_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog (SmallnumDivLoop bits v) = cv_data_to_word_SmallnumDivLoop (cv$Num bits) (cv$Num v) -/
theorem cv_data_to_word_SmallnumDivLoop_thm (bits : Nat) (v : Nat) :
    from_wordLang_wordLang_prog (SmallnumDivLoop bits v) = cv_data_to_word_SmallnumDivLoop (cv.Num bits) (cv.Num v) := by replayed

/- HOL4: from_wordLang_wordLang_prog (SmallnumDivCall is_mod secn l dest names v1 v2) =
  cv_data_to_word_SmallnumDivCall (b2c is_mod) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_SmallnumDivCall_thm (is_mod : Prop) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) (v2 : Nat) :
    from_wordLang_wordLang_prog (SmallnumDivCall is_mod secn l dest names v1 v2) =
      cv_data_to_word_SmallnumDivCall (b2c is_mod) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_wordLang_wordLang_prog (SmallnumDiv c is_mod secn l dest names v1 v2) =
  cv_data_to_word_SmallnumDiv (from_data_to_word_data_to_word_config c) (b2c is_mod) (cv$Num secn) (cv$Num l)
    (cv$Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_SmallnumDiv_thm (c : data_to_word.config) (is_mod : Prop) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) (v2 : Nat) :
    from_wordLang_wordLang_prog (SmallnumDiv c is_mod secn l dest names v1 v2) =
      cv_data_to_word_SmallnumDiv (from_data_to_word_data_to_word_config c) (b2c is_mod) (cv.Num secn) (cv.Num l)
        (cv.Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_wordLang_wordLang_prog (SmallnumCompare cmp dest v1 v2) =
  cv_data_to_word_SmallnumCompare (from_asm_asm_cmp cmp) (cv$Num dest) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_SmallnumCompare_thm (cmp : asm.cmp) (dest : Nat) (v1 : Nat) (v2 : Nat) :
    from_wordLang_wordLang_prog (SmallnumCompare cmp dest v1 v2) =
      cv_data_to_word_SmallnumCompare (from_asm_asm_cmp cmp) (cv.Num dest) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_int (Smallnum i) = cv_data_to_word_Smallnum (from_int i) -/
theorem cv_data_to_word_Smallnum_thm (i : Int) :
    from_int (Smallnum i) = cv_data_to_word_Smallnum (from_int i) := by replayed

/- HOL4: from_wordLang_wordLang_exp (SmallLsr e n) = cv_data_to_word_SmallLsr (from_wordLang_wordLang_exp e) (cv$Num n) -/
theorem cv_data_to_word_SmallLsr_thm (e : exp) (n : Nat) :
    from_wordLang_wordLang_exp (SmallLsr e n) = cv_data_to_word_SmallLsr (from_wordLang_wordLang_exp e) (cv.Num n) := by replayed

/- HOL4: from_wordLang_wordLang_prog (SmallDivMod is_mod v1 v2) =
  cv_data_to_word_SmallDivMod (b2c is_mod) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_SmallDivMod_thm (is_mod : Prop) (v1 : Nat) (v2 : Nat) :
    from_wordLang_wordLang_prog (SmallDivMod is_mod v1 v2) =
      cv_data_to_word_SmallDivMod (b2c is_mod) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_wordLang_wordLang_prog (SilentFFI c n names) =
  cv_data_to_word_SilentFFI (from_data_to_word_data_to_word_config c) (cv$Num n)
    (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit) names) -/
theorem cv_data_to_word_SilentFFI_thm (c : data_to_word.config) (n : Nat) (names : spt Unit × spt Unit) :
    from_wordLang_wordLang_prog (SilentFFI c n names) =
      cv_data_to_word_SilentFFI (from_data_to_word_data_to_word_config c) (cv.Num n)
        (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit) names) := by replayed

/- HOL4: from_wordLang_wordLang_exp (ShiftW8 bits sh e k) =
  cv_data_to_word_ShiftW8 (cv$Num bits) (from_ast_ast_shift sh) (from_wordLang_wordLang_exp e)
    (from_wordLang_wordLang_exp k) -/
theorem cv_data_to_word_ShiftW8_thm (bits : Nat) (sh : shift) (e : exp) (k : exp) :
    from_wordLang_wordLang_exp (ShiftW8 bits sh e k) =
      cv_data_to_word_ShiftW8 (cv.Num bits) (from_ast_ast_shift sh) (from_wordLang_wordLang_exp e)
        (from_wordLang_wordLang_exp k) := by replayed

/- HOL4: from_wordLang_wordLang_exp (ShiftVar bits sh v n) =
  cv_data_to_word_ShiftVar (cv$Num bits) (from_ast_ast_shift sh) (cv$Num v) (cv$Num n) -/
theorem cv_data_to_word_ShiftVar_thm (bits : Nat) (sh : shift) (v : Nat) (n : Nat) :
    from_wordLang_wordLang_exp (ShiftVar bits sh v n) =
      cv_data_to_word_ShiftVar (cv.Num bits) (from_ast_ast_shift sh) (cv.Num v) (cv.Num n) := by replayed

/- HOL4: from_wordLang_wordLang_prog (SetBool dest cmp r ri) =
  cv_data_to_word_SetBool (cv$Num dest) (from_asm_asm_cmp cmp) (cv$Num r) (from_asm_asm_reg_imm ri) -/
theorem cv_data_to_word_SetBool_thm (dest : Nat) (cmp : asm.cmp) (r : Nat) (ri : reg_imm) :
    from_wordLang_wordLang_prog (SetBool dest cmp r ri) =
      cv_data_to_word_SetBool (cv.Num dest) (from_asm_asm_cmp cmp) (cv.Num r) (from_asm_asm_reg_imm ri) := by replayed

/- HOL4: from_wordLang_wordLang_prog (ScanNeq_code c) = cv_data_to_word_ScanNeq_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_ScanNeq_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (ScanNeq_code c) = cv_data_to_word_ScanNeq_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog (ScanEq_code c) = cv_data_to_word_ScanEq_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_ScanEq_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (ScanEq_code c) = cv_data_to_word_ScanEq_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog (ScanByte_word_body c neq) =
  cv_data_to_word_ScanByte_word_body (from_data_to_word_data_to_word_config c) (b2c neq) -/
theorem cv_data_to_word_ScanByte_word_body_thm (c : data_to_word.config) (neq : Prop) :
    from_wordLang_wordLang_prog (ScanByte_word_body c neq) =
      cv_data_to_word_ScanByte_word_body (from_data_to_word_data_to_word_config c) (b2c neq) := by replayed

/- HOL4: from_wordLang_wordLang_prog (ScanByte_tail_code neq) = cv_data_to_word_ScanByte_tail_code (b2c neq) -/
theorem cv_data_to_word_ScanByte_tail_code_thm (neq : Prop) :
    from_wordLang_wordLang_prog (ScanByte_tail_code neq) = cv_data_to_word_ScanByte_tail_code (b2c neq) := by replayed

/- HOL4: from_wordLang_wordLang_prog (ScanByte_step neq) = cv_data_to_word_ScanByte_step (b2c neq) -/
theorem cv_data_to_word_ScanByte_step_thm (neq : Prop) :
    from_wordLang_wordLang_prog (ScanByte_step neq) = cv_data_to_word_ScanByte_step (b2c neq) := by replayed

/- HOL4: from_wordLang_wordLang_prog (ScanByte_code c neq) =
  cv_data_to_word_ScanByte_code (from_data_to_word_data_to_word_config c) (b2c neq) -/
theorem cv_data_to_word_ScanByte_code_thm (c : data_to_word.config) (neq : Prop) :
    from_wordLang_wordLang_prog (ScanByte_code c neq) =
      cv_data_to_word_ScanByte_code (from_data_to_word_data_to_word_config c) (b2c neq) := by replayed

/- HOL4: from_wordLang_wordLang_prog (ScanByte_bulk c neq) =
  cv_data_to_word_ScanByte_bulk (from_data_to_word_data_to_word_config c) (b2c neq) -/
theorem cv_data_to_word_ScanByte_bulk_thm (c : data_to_word.config) (neq : Prop) :
    from_wordLang_wordLang_prog (ScanByte_bulk c neq) =
      cv_data_to_word_ScanByte_bulk (from_data_to_word_data_to_word_config c) (b2c neq) := by replayed

/- HOL4: from_wordLang_wordLang_prog (Replicate_code c) =
  cv_data_to_word_Replicate_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_Replicate_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (Replicate_code c) =
      cv_data_to_word_Replicate_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog (RefByte_code c) = cv_data_to_word_RefByte_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_RefByte_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (RefByte_code c) = cv_data_to_word_RefByte_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog (RefArray_code c) =
  cv_data_to_word_RefArray_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_RefArray_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (RefArray_code c) =
      cv_data_to_word_RefArray_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_exp (real_offset conf r) =
  cv_data_to_word_real_offset (from_data_to_word_data_to_word_config conf) (cv$Num r) -/
theorem cv_data_to_word_real_offset_thm (conf : data_to_word.config) (r : Nat) :
    from_wordLang_wordLang_exp (real_offset conf r) =
      cv_data_to_word_real_offset (from_data_to_word_data_to_word_config conf) (cv.Num r) := by replayed

/- HOL4: from_wordLang_wordLang_exp (real_byte_offset conf r) =
  cv_data_to_word_real_byte_offset (from_data_to_word_data_to_word_config conf) (cv$Num r) -/
theorem cv_data_to_word_real_byte_offset_thm (conf : data_to_word.config) (r : Nat) :
    from_wordLang_wordLang_exp (real_byte_offset conf r) =
      cv_data_to_word_real_byte_offset (from_data_to_word_data_to_word_config conf) (cv.Num r) := by replayed

/- HOL4: from_wordLang_wordLang_exp (real_bit_offset conf r) =
  cv_data_to_word_real_bit_offset (from_data_to_word_data_to_word_config conf) (cv$Num r) -/
theorem cv_data_to_word_real_bit_offset_thm (conf : data_to_word.config) (r : Nat) :
    from_wordLang_wordLang_exp (real_bit_offset conf r) =
      cv_data_to_word_real_bit_offset (from_data_to_word_data_to_word_config conf) (cv.Num r) := by replayed

/- HOL4: from_wordLang_wordLang_exp (real_addr conf r) =
  cv_data_to_word_real_addr (from_data_to_word_data_to_word_config conf) (cv$Num r) -/
theorem cv_data_to_word_real_addr_thm (conf : data_to_word.config) (r : Nat) :
    from_wordLang_wordLang_exp (real_addr conf r) =
      cv_data_to_word_real_addr (from_data_to_word_data_to_word_config conf) (cv.Num r) := by replayed

/- HOL4: from_int (ptr_bits conf tag len) =
  cv_data_to_word_ptr_bits (from_data_to_word_data_to_word_config conf) (cv$Num tag) (cv$Num len) -/
theorem cv_data_to_word_ptr_bits_thm (conf : data_to_word.config) (tag : Nat) (len : Nat) :
    from_int (ptr_bits conf tag len) =
      cv_data_to_word_ptr_bits (from_data_to_word_data_to_word_config conf) (cv.Num tag) (cv.Num len) := by replayed

/- HOL4: from_option (from_pair (from_pair b2c from_int) (from_list (from_pair b2c from_int))) (parts_to_words c m i v off) =
  cv_data_to_word_parts_to_words (from_data_to_word_data_to_word_config c)
    (from_sptree_sptree_spt (from_pair b2c from_int) m) (cv$Num i) (from_list from_closLang_closLang_const_part v)
    (from_int off) -/
theorem cv_data_to_word_parts_to_words_thm (c : data_to_word.config) (m : spt (Prop × Int)) (i : Nat) (v : List const_part) (off : Int) :
    from_option (from_pair (from_pair b2c from_int) (from_list (from_pair b2c from_int))) (parts_to_words c m i v off) =
      cv_data_to_word_parts_to_words (from_data_to_word_data_to_word_config c)
        (from_sptree_sptree_spt (from_pair b2c from_int) m) (cv.Num i) (from_list from_closLang_closLang_const_part v)
        (from_int off) := by replayed

/- HOL4: from_option (from_pair (from_pair b2c from_int) (from_list (from_pair b2c from_int))) (part_to_words c m v offset) =
  cv_data_to_word_part_to_words (from_data_to_word_data_to_word_config c)
    (from_sptree_sptree_spt (from_pair b2c from_int) m) (from_closLang_closLang_const_part v) (from_int offset) -/
theorem cv_data_to_word_part_to_words_thm (c : data_to_word.config) (m : spt (Prop × Int)) (v : const_part) (offset : Int) :
    from_option (from_pair (from_pair b2c from_int) (from_list (from_pair b2c from_int))) (part_to_words c m v offset) =
      cv_data_to_word_part_to_words (from_data_to_word_data_to_word_config c)
        (from_sptree_sptree_spt (from_pair b2c from_int) m) (from_closLang_closLang_const_part v) (from_int offset) := by replayed

/- HOL4: from_wordLang_wordLang_prog Mul_code = cv_data_to_word_Mul_code (cv$Num 0) -/
theorem cv_data_to_word_Mul_code_thm :
    from_wordLang_wordLang_prog Mul_code = cv_data_to_word_Mul_code (cv.Num 0) := by replayed

/- HOL4: from_wordLang_wordLang_prog Mod_code = cv_data_to_word_Mod_code (cv$Num 0) -/
theorem cv_data_to_word_Mod_code_thm :
    from_wordLang_wordLang_prog Mod_code = cv_data_to_word_Mod_code (cv.Num 0) := by replayed

/- HOL4: from_wordLang_wordLang_prog (MemEqList c a v) =
  cv_data_to_word_MemEqList (from_data_to_word_data_to_word_config c) (from_int a) (from_list from_int v) -/
theorem cv_data_to_word_MemEqList_thm (c : data_to_word.config) (a : Int) (v : List Int) :
    from_wordLang_wordLang_prog (MemEqList c a v) =
      cv_data_to_word_MemEqList (from_data_to_word_data_to_word_config c) (from_int a) (from_list from_int v) := by replayed

/- HOL4: from_wordLang_wordLang_prog (MemCopy_code c) = cv_data_to_word_MemCopy_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_MemCopy_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (MemCopy_code c) = cv_data_to_word_MemCopy_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_int (maxout_bits n rep_len k) = cv_data_to_word_maxout_bits (cv$Num n) (cv$Num rep_len) (cv$Num k) -/
theorem cv_data_to_word_maxout_bits_thm (n : Nat) (rep_len : Nat) (k : Nat) :
    from_int (maxout_bits n rep_len k) = cv_data_to_word_maxout_bits (cv.Num n) (cv.Num rep_len) (cv.Num k) := by replayed

/- HOL4: from_wordLang_wordLang_prog (Maxout_bits_code rep_len k dest n) =
  cv_data_to_word_Maxout_bits_code (cv$Num rep_len) (cv$Num k) (cv$Num dest) (cv$Num n) -/
theorem cv_data_to_word_Maxout_bits_code_thm (rep_len : Nat) (k : Nat) (dest : Nat) (n : Nat) :
    from_wordLang_wordLang_prog (Maxout_bits_code rep_len k dest n) =
      cv_data_to_word_Maxout_bits_code (cv.Num rep_len) (cv.Num k) (cv.Num dest) (cv.Num n) := by replayed

/- HOL4: from_wordLang_wordLang_prog (MakeBytes c n) =
  cv_data_to_word_MakeBytes (from_data_to_word_data_to_word_config c) (cv$Num n) -/
theorem cv_data_to_word_MakeBytes_thm (c : data_to_word.config) (n : Nat) :
    from_wordLang_wordLang_prog (MakeBytes c n) =
      cv_data_to_word_MakeBytes (from_data_to_word_data_to_word_config c) (cv.Num n) := by replayed

/- HOL4: from_int (make_ptr conf nf tag len) =
  cv_data_to_word_make_ptr (from_data_to_word_data_to_word_config conf) (from_int nf) (f_a tag) (f_b len) -/
theorem cv_data_to_word_make_ptr_thm {α β : Type} [Nonempty α] [Nonempty β] (conf : data_to_word.config) (nf : Int) (tag : α) (len : β) (f_a : α → cv) (f_b : β → cv) :
    from_int (make_ptr conf nf tag len) =
      cv_data_to_word_make_ptr (from_data_to_word_data_to_word_config conf) (from_int nf) (f_a tag) (f_b len) := by replayed

/- HOL4: from_wordLang_wordLang_prog (Make_ptr_bits_code c tag len dest) =
  cv_data_to_word_Make_ptr_bits_code (from_data_to_word_data_to_word_config c) (cv$Num tag) (cv$Num len) (cv$Num dest) -/
theorem cv_data_to_word_Make_ptr_bits_code_thm (c : data_to_word.config) (tag : Nat) (len : Nat) (dest : Nat) :
    from_wordLang_wordLang_prog (Make_ptr_bits_code c tag len dest) =
      cv_data_to_word_Make_ptr_bits_code (from_data_to_word_data_to_word_config c) (cv.Num tag) (cv.Num len) (cv.Num dest) := by replayed

/- HOL4: cv$Num (make_header conf tag len) =
  cv_data_to_word_make_header (from_data_to_word_data_to_word_config conf) (cv$Num tag) (cv$Num len) -/
theorem cv_data_to_word_make_header_thm (conf : data_to_word.config) (tag : Nat) (len : Nat) :
    cv.Num (make_header conf tag len) =
      cv_data_to_word_make_header (from_data_to_word_data_to_word_config conf) (cv.Num tag) (cv.Num len) := by replayed

/- HOL4: cv$Num (make_byte_header conf cmp_by_contents len) =
  cv_data_to_word_make_byte_header (from_data_to_word_data_to_word_config conf) (b2c cmp_by_contents) (cv$Num len) -/
theorem cv_data_to_word_make_byte_header_thm (conf : data_to_word.config) (cmp_by_contents : Prop) (len : Nat) :
    cv.Num (make_byte_header conf cmp_by_contents len) =
      cv_data_to_word_make_byte_header (from_data_to_word_data_to_word_config conf) (b2c cmp_by_contents) (cv.Num len) := by replayed

/- HOL4: from_pair b2c from_int (lookup_mem m a) =
  cv_data_to_word_lookup_mem (from_sptree_sptree_spt (from_pair b2c from_int) m) (cv$Num a) -/
theorem cv_data_to_word_lookup_mem_thm (m : spt (Prop × Int)) (a : Nat) :
    from_pair b2c from_int (lookup_mem m a) =
      cv_data_to_word_lookup_mem (from_sptree_sptree_spt (from_pair b2c from_int) m) (cv.Num a) := by replayed

/- HOL4: from_wordLang_wordLang_prog (LongDiv_code c) = cv_data_to_word_LongDiv_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_LongDiv_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (LongDiv_code c) = cv_data_to_word_LongDiv_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog (LongDiv1_code c) =
  cv_data_to_word_LongDiv1_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_LongDiv1_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (LongDiv1_code c) =
      cv_data_to_word_LongDiv1_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog (LoadWord64 c i j) =
  cv_data_to_word_LoadWord64 (from_data_to_word_data_to_word_config c) (cv$Num i) (cv$Num j) -/
theorem cv_data_to_word_LoadWord64_thm (c : data_to_word.config) (i : Nat) (j : Nat) :
    from_wordLang_wordLang_prog (LoadWord64 c i j) =
      cv_data_to_word_LoadWord64 (from_data_to_word_data_to_word_config c) (cv.Num i) (cv.Num j) := by replayed

/- HOL4: from_wordLang_wordLang_prog (LoadBignum c header word1 k) =
  cv_data_to_word_LoadBignum (from_data_to_word_data_to_word_config c) (cv$Num header) (cv$Num word1) (cv$Num k) -/
theorem cv_data_to_word_LoadBignum_thm (c : data_to_word.config) (header : Nat) (word1 : Nat) (k : Nat) :
    from_wordLang_wordLang_prog (LoadBignum c header word1 k) =
      cv_data_to_word_LoadBignum (from_data_to_word_data_to_word_config c) (cv.Num header) (cv.Num word1) (cv.Num k) := by replayed

/- HOL4: from_wordLang_wordLang_prog (list_Seq v) = cv_data_to_word_list_Seq (from_list from_wordLang_wordLang_prog v) -/
theorem cv_data_to_word_list_Seq_thm (v : List wordLang.prog) :
    from_wordLang_wordLang_prog (data_to_word.list_Seq v) =
      cv_data_to_word_list_Seq (from_list from_wordLang_wordLang_prog v) := by replayed

/- HOL4: from_wordLang_wordLang_prog (InstallData_code c) =
  cv_data_to_word_InstallData_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_InstallData_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (InstallData_code c) =
      cv_data_to_word_InstallData_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog (Install_code c) = cv_data_to_word_Install_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_Install_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (Install_code c) = cv_data_to_word_Install_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog GiveUp = cv_data_to_word_GiveUp (cv$Num 0) -/
theorem cv_data_to_word_GiveUp_thm : from_wordLang_wordLang_prog GiveUp = cv_data_to_word_GiveUp (cv.Num 0) := by replayed

/- HOL4: data_to_word_get_lowerbits_pre conf w ⇒
  from_int (get_lowerbits conf w) =
  cv_data_to_word_get_lowerbits (from_data_to_word_data_to_word_config conf) (from_int w) -/
theorem cv_data_to_word_get_lowerbits_thm (conf : data_to_word.config) (w : Int) :
    data_to_word_get_lowerbits_pre conf w →
      from_int (get_lowerbits conf w) =
        cv_data_to_word_get_lowerbits (from_data_to_word_data_to_word_config conf) (from_int w) := by replayed

/- HOL4: from_wordLang_wordLang_prog (FromList_code c) =
  cv_data_to_word_FromList_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_FromList_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (FromList_code c) =
      cv_data_to_word_FromList_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog (FromList1_code c) =
  cv_data_to_word_FromList1_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_FromList1_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (FromList1_code c) =
      cv_data_to_word_FromList1_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (force_thunk c secn l ret loc v1) =
  cv_data_to_word_force_thunk (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l)
    (from_option (from_pair cv$Num (from_sptree_sptree_spt from_unit)) ret) (cv$Num loc) (cv$Num v1) -/
theorem cv_data_to_word_force_thunk_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (ret : Option (Nat × spt Unit)) (loc : Nat) (v1 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (force_thunk c secn l ret loc v1) =
      cv_data_to_word_force_thunk (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l)
        (from_option (from_pair cv.Num (from_sptree_sptree_spt from_unit)) ret) (cv.Num loc) (cv.Num v1) := by replayed

/- HOL4: from_wordLang_wordLang_prog (Equal_code c) = cv_data_to_word_Equal_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_Equal_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (Equal_code c) = cv_data_to_word_Equal_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog (Equal1_code c) = cv_data_to_word_Equal1_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_Equal1_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (Equal1_code c) = cv_data_to_word_Equal1_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_option cv$Num (encode_header conf tag len) =
  cv_data_to_word_encode_header (from_data_to_word_data_to_word_config conf) (cv$Num tag) (cv$Num len) -/
theorem cv_data_to_word_encode_header_thm (conf : data_to_word.config) (tag : Nat) (len : Nat) :
    from_option cv.Num (encode_header conf tag len) =
      cv_data_to_word_encode_header (from_data_to_word_data_to_word_config conf) (cv.Num tag) (cv.Num len) := by replayed

/- HOL4: from_wordLang_wordLang_prog Div_code = cv_data_to_word_Div_code (cv$Num 0) -/
theorem cv_data_to_word_Div_code_thm :
    from_wordLang_wordLang_prog Div_code = cv_data_to_word_Div_code (cv.Num 0) := by replayed

/- HOL4: from_option (from_pair (from_pair b2c from_int) (from_list (from_pair b2c from_int))) (const_parts_to_words c parts) =
  cv_data_to_word_const_parts_to_words (from_data_to_word_data_to_word_config c)
    (from_list from_closLang_closLang_const_part parts) -/
theorem cv_data_to_word_const_parts_to_words_thm (c : data_to_word.config) (parts : List const_part) :
    from_option (from_pair (from_pair b2c from_int) (from_list (from_pair b2c from_int))) (const_parts_to_words c parts) =
      cv_data_to_word_const_parts_to_words (from_data_to_word_data_to_word_config c)
        (from_list from_closLang_closLang_const_part parts) := by replayed

/- HOL4: from_pair cv$Num (from_pair cv$Num (from_pair from_wordLang_wordLang_prog f_a)) (compile_part c v) =
  cv_data_to_word_compile_part (from_data_to_word_data_to_word_config c)
    (from_pair cv$Num (from_pair cv$Num (from_pair from_dataLang_dataLang_prog f_a)) v) -/
theorem cv_data_to_word_compile_part_thm {α : Type} [Nonempty α] (f_a : α → cv) (c : data_to_word.config) (v : Nat × Nat × dataLang.prog × α) :
    from_pair cv.Num (from_pair cv.Num (from_pair from_wordLang_wordLang_prog f_a)) (compile_part c v) =
      cv_data_to_word_compile_part (from_data_to_word_data_to_word_config c)
        (from_pair cv.Num (from_pair cv.Num (from_pair from_dataLang_dataLang_prog f_a)) v) := by replayed

end backend_word_cv
