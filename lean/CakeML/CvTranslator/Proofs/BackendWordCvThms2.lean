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

/- HOL4: from_wordLang_wordLang_prog (Compare_code c) = cv_data_to_word_Compare_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_Compare_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (Compare_code c) = cv_data_to_word_Compare_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog (Compare1_code c) =
  cv_data_to_word_Compare1_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_Compare1_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (Compare1_code c) =
      cv_data_to_word_Compare1_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: data_to_word_comp_pre c secn l p ⇒
  from_pair from_wordLang_wordLang_prog cv$Num (comp c secn l p) =
  cv_data_to_word_comp (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l)
    (from_dataLang_dataLang_prog p) -/
theorem cv_data_to_word_comp_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (p : dataLang.prog) :
    data_to_word_comp_pre c secn l p →
      from_pair from_wordLang_wordLang_prog cv.Num (data_to_word.comp c secn l p) =
        cv_data_to_word_comp (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l)
          (from_dataLang_dataLang_prog p) := by replayed

/- HOL4: from_wordLang_wordLang_prog (ByteCopyWords_code c) =
  cv_data_to_word_ByteCopyWords_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_ByteCopyWords_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (ByteCopyWords_code c) =
      cv_data_to_word_ByteCopyWords_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog ByteCopySub_code = cv_data_to_word_ByteCopySub_code (cv$Num 0) -/
theorem cv_data_to_word_ByteCopySub_code_thm :
    from_wordLang_wordLang_prog ByteCopySub_code = cv_data_to_word_ByteCopySub_code (cv.Num 0) := by replayed

/- HOL4: from_wordLang_wordLang_prog (ByteCopyShiftWords_code c) =
  cv_data_to_word_ByteCopyShiftWords_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_ByteCopyShiftWords_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (ByteCopyShiftWords_code c) =
      cv_data_to_word_ByteCopyShiftWords_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog (ByteCopyNewInit_code c) =
  cv_data_to_word_ByteCopyNewInit_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_ByteCopyNewInit_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (ByteCopyNewInit_code c) =
      cv_data_to_word_ByteCopyNewInit_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog (ByteCopyNew_code c) =
  cv_data_to_word_ByteCopyNew_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_ByteCopyNew_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (ByteCopyNew_code c) =
      cv_data_to_word_ByteCopyNew_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog (ByteCopyLoop_code c) =
  cv_data_to_word_ByteCopyLoop_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_ByteCopyLoop_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (ByteCopyLoop_code c) =
      cv_data_to_word_ByteCopyLoop_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog (ByteCopyAlign_code c) =
  cv_data_to_word_ByteCopyAlign_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_ByteCopyAlign_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (ByteCopyAlign_code c) =
      cv_data_to_word_ByteCopyAlign_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog ByteCopyAdd_code = cv_data_to_word_ByteCopyAdd_code (cv$Num 0) -/
theorem cv_data_to_word_ByteCopyAdd_code_thm :
    from_wordLang_wordLang_prog ByteCopyAdd_code = cv_data_to_word_ByteCopyAdd_code (cv.Num 0) := by replayed

/- HOL4: from_wordLang_wordLang_prog (ByteCopy_code c) =
  cv_data_to_word_ByteCopy_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_ByteCopy_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (ByteCopy_code c) =
      cv_data_to_word_ByteCopy_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog (BignumHalt r) = cv_data_to_word_BignumHalt (cv$Num r) -/
theorem cv_data_to_word_BignumHalt_thm (r : Nat) :
    from_wordLang_wordLang_prog (BignumHalt r) = cv_data_to_word_BignumHalt (cv.Num r) := by replayed

/- HOL4: from_wordLang_wordLang_prog (AssignCmp dest v v1 v2) =
  cv_data_to_word_AssignCmp (cv$Num dest) (from_ast_ast_opb v) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_AssignCmp_thm (dest : Nat) (v : opb) (v1 : Nat) (v2 : Nat) :
    from_wordLang_wordLang_prog (AssignCmp dest v v1 v2) =
      cv_data_to_word_AssignCmp (cv.Num dest) (from_ast_ast_opb v) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_XorByte c secn l dest names v1 v2) =
  cv_data_to_word_assign_XorByte (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_XorByte_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_XorByte c secn l dest names v1 v2) =
      cv_data_to_word_assign_XorByte (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_WordToInt c secn l dest names v) =
  cv_data_to_word_assign_WordToInt (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v) -/
theorem cv_data_to_word_assign_WordToInt_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_WordToInt c secn l dest names v) =
      cv_data_to_word_assign_WordToInt (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_WordTest l dest test v1 v2) =
  cv_data_to_word_assign_WordTest (cv$Num l) (cv$Num dest) (from_ast_ast_test test) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_WordTest_thm (l : Nat) (dest : Nat) (test : ast.test) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_WordTest l dest test v1 v2) =
      cv_data_to_word_assign_WordTest (cv.Num l) (cv.Num dest) (from_ast_ast_test test) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_WordShiftW8 sh n c secn l dest names v1) =
  cv_data_to_word_assign_WordShiftW8 (from_ast_ast_shift sh) (cv$Num n) (from_data_to_word_data_to_word_config c)
    (cv$Num secn) (cv$Num l) (cv$Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) -/
theorem cv_data_to_word_assign_WordShiftW8_thm (sh : shift) (n : Nat) (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_WordShiftW8 sh n c secn l dest names v1) =
      cv_data_to_word_assign_WordShiftW8 (from_ast_ast_shift sh) (cv.Num n) (from_data_to_word_data_to_word_config c)
        (cv.Num secn) (cv.Num l) (cv.Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_WordShiftW64 sh n c secn l dest names v1) =
  cv_data_to_word_assign_WordShiftW64 (from_ast_ast_shift sh) (cv$Num n) (from_data_to_word_data_to_word_config c)
    (cv$Num secn) (cv$Num l) (cv$Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) -/
theorem cv_data_to_word_assign_WordShiftW64_thm (sh : shift) (n : Nat) (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_WordShiftW64 sh n c secn l dest names v1) =
      cv_data_to_word_assign_WordShiftW64 (from_ast_ast_shift sh) (cv.Num n) (from_data_to_word_data_to_word_config c)
        (cv.Num secn) (cv.Num l) (cv.Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_WordShiftVarW8 sh c secn l dest names v1 v2) =
  cv_data_to_word_assign_WordShiftVarW8 (from_ast_ast_shift sh) (from_data_to_word_data_to_word_config c) (cv$Num secn)
    (cv$Num l) (cv$Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_WordShiftVarW8_thm (sh : shift) (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_WordShiftVarW8 sh c secn l dest names v1 v2) =
      cv_data_to_word_assign_WordShiftVarW8 (from_ast_ast_shift sh) (from_data_to_word_data_to_word_config c)
        (cv.Num secn) (cv.Num l) (cv.Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1)
        (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_WordShiftVarW64 sh c secn l dest names v1 v2) =
  cv_data_to_word_assign_WordShiftVarW64 (from_ast_ast_shift sh) (from_data_to_word_data_to_word_config c) (cv$Num secn)
    (cv$Num l) (cv$Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_WordShiftVarW64_thm (sh : shift) (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_WordShiftVarW64 sh c secn l dest names v1 v2) =
      cv_data_to_word_assign_WordShiftVarW64 (from_ast_ast_shift sh) (from_data_to_word_data_to_word_config c)
        (cv.Num secn) (cv.Num l) (cv.Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1)
        (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_WordOpW8 opw c secn l dest names v1 v2) =
  cv_data_to_word_assign_WordOpW8 (from_backend_common_backend_common_opw opw) (from_data_to_word_data_to_word_config c)
    (cv$Num secn) (cv$Num l) (cv$Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1)
    (cv$Num v2) -/
theorem cv_data_to_word_assign_WordOpW8_thm (opw : backend_common.opw) (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_WordOpW8 opw c secn l dest names v1 v2) =
      cv_data_to_word_assign_WordOpW8 (from_backend_common_backend_common_opw opw)
        (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_WordOpW64 opw c secn l dest names v1 v2) =
  cv_data_to_word_assign_WordOpW64 (from_backend_common_backend_common_opw opw)
    (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_WordOpW64_thm (opw : backend_common.opw) (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_WordOpW64 opw c secn l dest names v1 v2) =
      cv_data_to_word_assign_WordOpW64 (from_backend_common_backend_common_opw opw)
        (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_WordFromWord b c secn l dest names v1) =
  cv_data_to_word_assign_WordFromWord (b2c b) (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l)
    (cv$Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) -/
theorem cv_data_to_word_assign_WordFromWord_thm (b : Prop) (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_WordFromWord b c secn l dest names v1) =
      cv_data_to_word_assign_WordFromWord (b2c b) (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l)
        (cv.Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_WordFromInt c secn l dest names v1) =
  cv_data_to_word_assign_WordFromInt (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) -/
theorem cv_data_to_word_assign_WordFromInt_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_WordFromInt c secn l dest names v1) =
      cv_data_to_word_assign_WordFromInt (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_UpdateThunk ev c l dest v1 v2) =
  cv_data_to_word_assign_UpdateThunk (from_ast_ast_thunk_mode ev) (from_data_to_word_data_to_word_config c) (cv$Num l)
    (cv$Num dest) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_UpdateThunk_thm (ev : thunk_mode) (c : data_to_word.config) (l : Nat) (dest : Nat) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_UpdateThunk ev c l dest v1 v2) =
      cv_data_to_word_assign_UpdateThunk (from_ast_ast_thunk_mode ev) (from_data_to_word_data_to_word_config c) (cv.Num l)
        (cv.Num dest) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_UpdateByte c l dest v1 v2 v3) =
  cv_data_to_word_assign_UpdateByte (from_data_to_word_data_to_word_config c) (cv$Num l) (cv$Num dest) (cv$Num v1)
    (cv$Num v2) (cv$Num v3) -/
theorem cv_data_to_word_assign_UpdateByte_thm (c : data_to_word.config) (l : Nat) (dest : Nat) (v1 : Nat) (v2 : Nat) (v3 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_UpdateByte c l dest v1 v2 v3) =
      cv_data_to_word_assign_UpdateByte (from_data_to_word_data_to_word_config c) (cv.Num l) (cv.Num dest) (cv.Num v1)
        (cv.Num v2) (cv.Num v3) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_UpdateBit c l dest v1 v2 v3) =
  cv_data_to_word_assign_UpdateBit (from_data_to_word_data_to_word_config c) (cv$Num l) (cv$Num dest) (cv$Num v1)
    (cv$Num v2) (cv$Num v3) -/
theorem cv_data_to_word_assign_UpdateBit_thm (c : data_to_word.config) (l : Nat) (dest : Nat) (v1 : Nat) (v2 : Nat) (v3 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_UpdateBit c l dest v1 v2 v3) =
      cv_data_to_word_assign_UpdateBit (from_data_to_word_data_to_word_config c) (cv.Num l) (cv.Num dest) (cv.Num v1)
        (cv.Num v2) (cv.Num v3) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_Update c l dest v1 v2 v3) =
  cv_data_to_word_assign_Update (from_data_to_word_data_to_word_config c) (cv$Num l) (cv$Num dest) (cv$Num v1)
    (cv$Num v2) (cv$Num v3) -/
theorem cv_data_to_word_assign_Update_thm (c : data_to_word.config) (l : Nat) (dest : Nat) (v1 : Nat) (v2 : Nat) (v3 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_Update c l dest v1 v2 v3) =
      cv_data_to_word_assign_Update (from_data_to_word_data_to_word_config c) (cv.Num l) (cv.Num dest) (cv.Num v1)
        (cv.Num v2) (cv.Num v3) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign c secn l dest op args names) =
  cv_data_to_word_assign (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_closLang_closLang_op op) (from_list cv$Num args) (from_option (from_sptree_sptree_spt from_unit) names) -/
theorem cv_data_to_word_assign_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (op : closLang.op) (args : List Nat) (names : Option (spt Unit)) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign c secn l dest op args names) =
      cv_data_to_word_assign (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_closLang_closLang_op op) (from_list cv.Num args) (from_option (from_sptree_sptree_spt from_unit) names) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_TagLenEq c secn l dest names tag len v1) =
  cv_data_to_word_assign_TagLenEq (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num tag) (cv$Num len) (cv$Num v1) -/
theorem cv_data_to_word_assign_TagLenEq_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (tag : Nat) (len : Nat) (v1 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_TagLenEq c secn l dest names tag len v1) =
      cv_data_to_word_assign_TagLenEq (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num tag) (cv.Num len) (cv.Num v1) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_TagEq c secn l dest names tag v1) =
  cv_data_to_word_assign_TagEq (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num tag) (cv$Num v1) -/
theorem cv_data_to_word_assign_TagEq_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (tag : Nat) (v1 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_TagEq c secn l dest names tag v1) =
      cv_data_to_word_assign_TagEq (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num tag) (cv.Num v1) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_Sub c secn l dest names v1 v2) =
  cv_data_to_word_assign_Sub (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_Sub_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_Sub c secn l dest names v1 v2) =
      cv_data_to_word_assign_Sub (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_StringCmp c secn l dest names b cmp v1 v2) =
  cv_data_to_word_assign_StringCmp (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (b2c b) (from_ast_ast_opb cmp) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_StringCmp_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (b : Prop) (cmp : opb) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_StringCmp c secn l dest names b cmp v1 v2) =
      cv_data_to_word_assign_StringCmp (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (b2c b) (from_ast_ast_opb cmp) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_Smallnum c secn op l dest names v1 v2) =
  cv_data_to_word_assign_Smallnum (from_data_to_word_data_to_word_config c) (cv$Num secn)
    (from_backend_common_backend_common_smallnum_op op) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_Smallnum_thm (c : data_to_word.config) (secn : Nat) (op : smallnum_op) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_Smallnum c secn op l dest names v1 v2) =
      cv_data_to_word_assign_Smallnum (from_data_to_word_data_to_word_config c) (cv.Num secn)
        (from_backend_common_backend_common_smallnum_op op) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_SetGlobalsPtr c l dest v1) =
  cv_data_to_word_assign_SetGlobalsPtr (from_data_to_word_data_to_word_config c) (cv$Num l) (cv$Num dest) (cv$Num v1) -/
theorem cv_data_to_word_assign_SetGlobalsPtr_thm (c : data_to_word.config) (l : Nat) (dest : Nat) (v1 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_SetGlobalsPtr c l dest v1) =
      cv_data_to_word_assign_SetGlobalsPtr (from_data_to_word_data_to_word_config c) (cv.Num l) (cv.Num dest) (cv.Num v1) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_SetGlobal c n l dest v1) =
  cv_data_to_word_assign_SetGlobal (from_data_to_word_data_to_word_config c) (cv$Num n) (cv$Num l) (cv$Num dest)
    (cv$Num v1) -/
theorem cv_data_to_word_assign_SetGlobal_thm (c : data_to_word.config) (n : Nat) (l : Nat) (dest : Nat) (v1 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_SetGlobal c n l dest v1) =
      cv_data_to_word_assign_SetGlobal (from_data_to_word_data_to_word_config c) (cv.Num n) (cv.Num l) (cv.Num dest)
        (cv.Num v1) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_ScanByte c secn l dest names neq start end needle array) =
  cv_data_to_word_assign_ScanByte (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (b2c neq) (cv$Num start) (cv$Num end) (cv$Num needle)
    (cv$Num array) -/
theorem cv_data_to_word_assign_ScanByte_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (neq : Prop) (start : Nat) («end» : Nat) (needle : Nat) (array : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_ScanByte c secn l dest names neq start «end» needle array) =
      cv_data_to_word_assign_ScanByte (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (b2c neq) (cv.Num start) (cv.Num «end») (cv.Num needle)
        (cv.Num array) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_RefByte c secn l dest names immutable v1 v2) =
  cv_data_to_word_assign_RefByte (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (b2c immutable) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_RefByte_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (immutable : Prop) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_RefByte c secn l dest names immutable v1 v2) =
      cv_data_to_word_assign_RefByte (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (b2c immutable) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_RefArray c secn l dest names v1 v2) =
  cv_data_to_word_assign_RefArray (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_RefArray_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_RefArray c secn l dest names v1 v2) =
      cv_data_to_word_assign_RefArray (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_Ref c secn l dest names args) =
  cv_data_to_word_assign_Ref (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (from_list cv$Num args) -/
theorem cv_data_to_word_assign_Ref_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (args : List Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_Ref c secn l dest names args) =
      cv_data_to_word_assign_Ref (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (from_list cv.Num args) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_PtrEq l dest v1 v2) =
  cv_data_to_word_assign_PtrEq (cv$Num l) (cv$Num dest) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_PtrEq_thm (l : Nat) (dest : Nat) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_PtrEq l dest v1 v2) =
      cv_data_to_word_assign_PtrEq (cv.Num l) (cv.Num dest) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_PolyCompare c secn l dest names v1 v2) =
  cv_data_to_word_assign_PolyCompare (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_PolyCompare_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_PolyCompare c secn l dest names v1 v2) =
      cv_data_to_word_assign_PolyCompare (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_MutCons c l dest tag args) =
  cv_data_to_word_assign_MutCons (from_data_to_word_data_to_word_config c) (cv$Num l) (cv$Num dest) (cv$Num tag)
    (from_list cv$Num args) -/
theorem cv_data_to_word_assign_MutCons_thm (c : data_to_word.config) (l : Nat) (dest : Nat) (tag : Nat) (args : List Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_MutCons c l dest tag args) =
      cv_data_to_word_assign_MutCons (from_data_to_word_data_to_word_config c) (cv.Num l) (cv.Num dest) (cv.Num tag)
        (from_list cv.Num args) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_Mult c secn l dest names v1 v2) =
  cv_data_to_word_assign_Mult (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_Mult_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_Mult c secn l dest names v1 v2) =
      cv_data_to_word_assign_Mult (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_Mod c secn l dest names v1 v2) =
  cv_data_to_word_assign_Mod (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_Mod_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_Mod c secn l dest names v1 v2) =
      cv_data_to_word_assign_Mod (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_ListAppend c secn l dest names v1 v2) =
  cv_data_to_word_assign_ListAppend (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_ListAppend_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_ListAppend c secn l dest names v1 v2) =
      cv_data_to_word_assign_ListAppend (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_LessEq c secn l dest names v1 v2) =
  cv_data_to_word_assign_LessEq (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_LessEq_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_LessEq c secn l dest names v1 v2) =
      cv_data_to_word_assign_LessEq (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_Less c secn l dest names v1 v2) =
  cv_data_to_word_assign_Less (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_Less_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_Less c secn l dest names v1 v2) =
      cv_data_to_word_assign_Less (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_LengthByte c secn l dest names v1) =
  cv_data_to_word_assign_LengthByte (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) -/
theorem cv_data_to_word_assign_LengthByte_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_LengthByte c secn l dest names v1) =
      cv_data_to_word_assign_LengthByte (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_LengthBlock c secn l dest names v1) =
  cv_data_to_word_assign_LengthBlock (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) -/
theorem cv_data_to_word_assign_LengthBlock_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_LengthBlock c secn l dest names v1) =
      cv_data_to_word_assign_LengthBlock (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_Length c secn l dest names v1) =
  cv_data_to_word_assign_Length (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) -/
theorem cv_data_to_word_assign_Length_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_Length c secn l dest names v1) =
      cv_data_to_word_assign_Length (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_LenEq c secn l dest names len v1) =
  cv_data_to_word_assign_LenEq (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num len) (cv$Num v1) -/
theorem cv_data_to_word_assign_LenEq_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (len : Nat) (v1 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_LenEq c secn l dest names len v1) =
      cv_data_to_word_assign_LenEq (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num len) (cv.Num v1) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_IsSmallnum aw allow_neg l dest v) =
  cv_data_to_word_assign_IsSmallnum (from_asm_asm_arch_width aw) (b2c allow_neg) (cv$Num l) (cv$Num dest) (cv$Num v) -/
theorem cv_data_to_word_assign_IsSmallnum_thm (aw : arch_width) (allow_neg : Prop) (l : Nat) (dest : Nat) (v : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_IsSmallnum aw allow_neg l dest v) =
      cv_data_to_word_assign_IsSmallnum (from_asm_asm_arch_width aw) (b2c allow_neg) (cv.Num l) (cv.Num dest) (cv.Num v) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_Install c secn l dest names v1 v2 v3) =
  cv_data_to_word_assign_Install (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) (cv$Num v2) (cv$Num v3) -/
theorem cv_data_to_word_assign_Install_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) (v2 : Nat) (v3 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_Install c secn l dest names v1 v2 v3) =
      cv_data_to_word_assign_Install (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) (cv.Num v2) (cv.Num v3) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_Global c n l dest) =
  cv_data_to_word_assign_Global (from_data_to_word_data_to_word_config c) (cv$Num n) (cv$Num l) (cv$Num dest) -/
theorem cv_data_to_word_assign_Global_thm (c : data_to_word.config) (n : Nat) (l : Nat) (dest : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_Global c n l dest) =
      cv_data_to_word_assign_Global (from_data_to_word_data_to_word_config c) (cv.Num n) (cv.Num l) (cv.Num dest) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_FromList c secn l dest names tag v1 v2) =
  cv_data_to_word_assign_FromList (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num tag) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_FromList_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (tag : Nat) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_FromList c secn l dest names tag v1 v2) =
      cv_data_to_word_assign_FromList (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num tag) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_FP_uop fpu c secn l dest names v1) =
  cv_data_to_word_assign_FP_uop (from_fpSem_fpSem_fp_uop fpu) (from_data_to_word_data_to_word_config c) (cv$Num secn)
    (cv$Num l) (cv$Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) -/
theorem cv_data_to_word_assign_FP_uop_thm (fpu : fp_uop) (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_FP_uop fpu c secn l dest names v1) =
      cv_data_to_word_assign_FP_uop (from_fpSem_fpSem_fp_uop fpu) (from_data_to_word_data_to_word_config c) (cv.Num secn)
        (cv.Num l) (cv.Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_FP_top fpt c secn l dest names v1 v2 v3) =
  cv_data_to_word_assign_FP_top (from_fpSem_fpSem_fp_top fpt) (from_data_to_word_data_to_word_config c) (cv$Num secn)
    (cv$Num l) (cv$Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) (cv$Num v2) (cv$Num v3) -/
theorem cv_data_to_word_assign_FP_top_thm (fpt : fp_top) (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) (v2 : Nat) (v3 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_FP_top fpt c secn l dest names v1 v2 v3) =
      cv_data_to_word_assign_FP_top (from_fpSem_fpSem_fp_top fpt) (from_data_to_word_data_to_word_config c) (cv.Num secn)
        (cv.Num l) (cv.Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) (cv.Num v2)
        (cv.Num v3) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_FP_cmp fpc c secn l dest names v1 v2) =
  cv_data_to_word_assign_FP_cmp (from_fpSem_fpSem_fp_cmp fpc) (from_data_to_word_data_to_word_config c) (cv$Num secn)
    (cv$Num l) (cv$Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_FP_cmp_thm (fpc : fp_cmp_t) (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_FP_cmp fpc c secn l dest names v1 v2) =
      cv_data_to_word_assign_FP_cmp (from_fpSem_fpSem_fp_cmp fpc) (from_data_to_word_data_to_word_config c) (cv.Num secn)
        (cv.Num l) (cv.Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_FP_bop fpb c secn l dest names v1 v2) =
  cv_data_to_word_assign_FP_bop (from_fpSem_fpSem_fp_bop fpb) (from_data_to_word_data_to_word_config c) (cv$Num secn)
    (cv$Num l) (cv$Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_FP_bop_thm (fpb : fp_bop) (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_FP_bop fpb c secn l dest names v1 v2) =
      cv_data_to_word_assign_FP_bop (from_fpSem_fpSem_fp_bop fpb) (from_data_to_word_data_to_word_config c) (cv.Num secn)
        (cv.Num l) (cv.Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_FinaliseCons l dest v1) =
  cv_data_to_word_assign_FinaliseCons (cv$Num l) (cv$Num dest) (cv$Num v1) -/
theorem cv_data_to_word_assign_FinaliseCons_thm (l : Nat) (dest : Nat) (v1 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_FinaliseCons l dest v1) =
      cv_data_to_word_assign_FinaliseCons (cv.Num l) (cv.Num dest) (cv.Num v1) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_FFI ffi_index c secn l dest names v1 v2) =
  cv_data_to_word_assign_FFI (from_mlstring_mlstring_mlstring ffi_index) (from_data_to_word_data_to_word_config c)
    (cv$Num secn) (cv$Num l) (cv$Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1)
    (cv$Num v2) -/
theorem cv_data_to_word_assign_FFI_thm (ffi_index : mlstring) (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_FFI ffi_index c secn l dest names v1 v2) =
      cv_data_to_word_assign_FFI (from_mlstring_mlstring_mlstring ffi_index) (from_data_to_word_data_to_word_config c)
        (cv.Num secn) (cv.Num l) (cv.Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1)
        (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_EqualConst p c secn l dest names v) =
  cv_data_to_word_assign_EqualConst (from_closLang_closLang_const_part p) (from_data_to_word_data_to_word_config c)
    (cv$Num secn) (cv$Num l) (cv$Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v) -/
theorem cv_data_to_word_assign_EqualConst_thm (p : const_part) (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_EqualConst p c secn l dest names v) =
      cv_data_to_word_assign_EqualConst (from_closLang_closLang_const_part p) (from_data_to_word_data_to_word_config c)
        (cv.Num secn) (cv.Num l) (cv.Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_Equal c secn l dest names v1 v2) =
  cv_data_to_word_assign_Equal (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_Equal_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_Equal c secn l dest names v1 v2) =
      cv_data_to_word_assign_Equal (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_ElemAt c n l dest v1) =
  cv_data_to_word_assign_ElemAt (from_data_to_word_data_to_word_config c) (cv$Num n) (cv$Num l) (cv$Num dest)
    (cv$Num v1) -/
theorem cv_data_to_word_assign_ElemAt_thm (c : data_to_word.config) (n : Nat) (l : Nat) (dest : Nat) (v1 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_ElemAt c n l dest v1) =
      cv_data_to_word_assign_ElemAt (from_data_to_word_data_to_word_config c) (cv.Num n) (cv.Num l) (cv.Num dest)
        (cv.Num v1) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_El c l dest v1 v2) =
  cv_data_to_word_assign_El (from_data_to_word_data_to_word_config c) (cv$Num l) (cv$Num dest) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_El_thm (c : data_to_word.config) (l : Nat) (dest : Nat) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_El c l dest v1 v2) =
      cv_data_to_word_assign_El (from_data_to_word_data_to_word_config c) (cv.Num l) (cv.Num dest) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_Div c secn l dest names v1 v2) =
  cv_data_to_word_assign_Div (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_Div_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_Div c secn l dest names v1 v2) =
      cv_data_to_word_assign_Div (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_DerefByte c l dest v1 v2) =
  cv_data_to_word_assign_DerefByte (from_data_to_word_data_to_word_config c) (cv$Num l) (cv$Num dest) (cv$Num v1)
    (cv$Num v2) -/
theorem cv_data_to_word_assign_DerefByte_thm (c : data_to_word.config) (l : Nat) (dest : Nat) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_DerefByte c l dest v1 v2) =
      cv_data_to_word_assign_DerefByte (from_data_to_word_data_to_word_config c) (cv.Num l) (cv.Num dest) (cv.Num v1)
        (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_DerefBit c l dest v1 v2) =
  cv_data_to_word_assign_DerefBit (from_data_to_word_data_to_word_config c) (cv$Num l) (cv$Num dest) (cv$Num v1)
    (cv$Num v2) -/
theorem cv_data_to_word_assign_DerefBit_thm (c : data_to_word.config) (l : Nat) (dest : Nat) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_DerefBit c l dest v1 v2) =
      cv_data_to_word_assign_DerefBit (from_data_to_word_data_to_word_config c) (cv.Num l) (cv.Num dest) (cv.Num v1)
        (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_CopyWord c secn l dest names args) =
  cv_data_to_word_assign_CopyWord (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (from_list cv$Num args) -/
theorem cv_data_to_word_assign_CopyWord_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (args : List Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_CopyWord c secn l dest names args) =
      cv_data_to_word_assign_CopyWord (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (from_list cv.Num args) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_CopyByte c secn l dest names args) =
  cv_data_to_word_assign_CopyByte (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (from_list cv$Num args) -/
theorem cv_data_to_word_assign_CopyByte_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (args : List Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_CopyByte c secn l dest names args) =
      cv_data_to_word_assign_CopyByte (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (from_list cv.Num args) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_Const i l dest) =
  cv_data_to_word_assign_Const (from_int i) (cv$Num l) (cv$Num dest) -/
theorem cv_data_to_word_assign_Const_thm (i : Int) (l : Nat) (dest : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_Const i l dest) =
      cv_data_to_word_assign_Const (from_int i) (cv.Num l) (cv.Num dest) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_ConsExtend c secn l dest names tag args) =
  cv_data_to_word_assign_ConsExtend (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num tag) (from_list cv$Num args) -/
theorem cv_data_to_word_assign_ConsExtend_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (tag : Nat) (args : List Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_ConsExtend c secn l dest names tag args) =
      cv_data_to_word_assign_ConsExtend (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num tag) (from_list cv.Num args) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_Cons c l dest tag args) =
  cv_data_to_word_assign_Cons (from_data_to_word_data_to_word_config c) (cv$Num l) (cv$Num dest) (cv$Num tag)
    (from_list cv$Num args) -/
theorem cv_data_to_word_assign_Cons_thm (c : data_to_word.config) (l : Nat) (dest : Nat) (tag : Nat) (args : List Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_Cons c l dest tag args) =
      cv_data_to_word_assign_Cons (from_data_to_word_data_to_word_config c) (cv.Num l) (cv.Num dest) (cv.Num tag)
        (from_list cv.Num args) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_ConfigGC c secn l dest names v1 v2) =
  cv_data_to_word_assign_ConfigGC (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (f_a v1) (f_b v2) -/
theorem cv_data_to_word_assign_ConfigGC_thm {α β : Type} [Nonempty α] [Nonempty β] (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : α) (v2 : β) (f_a : α → cv) (f_b : β → cv) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_ConfigGC c secn l dest names v1 v2) =
      cv_data_to_word_assign_ConfigGC (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (f_a v1) (f_b v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_Build c secn l dest names ps) =
  cv_data_to_word_assign_Build (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (from_list from_closLang_closLang_const_part ps) -/
theorem cv_data_to_word_assign_Build_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (ps : List const_part) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_Build c secn l dest names ps) =
      cv_data_to_word_assign_Build (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (from_list from_closLang_closLang_const_part ps) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_BoundsCheckByte c secn l dest names leq v1 v2) =
  cv_data_to_word_assign_BoundsCheckByte (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l)
    (cv$Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (b2c leq) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_BoundsCheckByte_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (leq : Prop) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_BoundsCheckByte c secn l dest names leq v1 v2) =
      cv_data_to_word_assign_BoundsCheckByte (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l)
        (cv.Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (b2c leq) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_BoundsCheckBlock c secn l dest names v1 v2) =
  cv_data_to_word_assign_BoundsCheckBlock (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l)
    (cv$Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_BoundsCheckBlock_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_BoundsCheckBlock c secn l dest names v1 v2) =
      cv_data_to_word_assign_BoundsCheckBlock (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l)
        (cv.Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_BoundsCheckBit c secn l dest names v1 v2) =
  cv_data_to_word_assign_BoundsCheckBit (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_BoundsCheckBit_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_BoundsCheckBit c secn l dest names v1 v2) =
      cv_data_to_word_assign_BoundsCheckBit (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l)
        (cv.Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_BoundsCheckArray c secn l dest names v1 v2) =
  cv_data_to_word_assign_BoundsCheckArray (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l)
    (cv$Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_BoundsCheckArray_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_BoundsCheckArray c secn l dest names v1 v2) =
      cv_data_to_word_assign_BoundsCheckArray (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l)
        (cv.Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_BoolTest l dest test v1 v2) =
  cv_data_to_word_assign_BoolTest (cv$Num l) (cv$Num dest) (from_ast_ast_test test) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_BoolTest_thm (l : Nat) (dest : Nat) (test : ast.test) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_BoolTest l dest test v1 v2) =
      cv_data_to_word_assign_BoolTest (cv.Num l) (cv.Num dest) (from_ast_ast_test test) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_BoolNot l dest v1) =
  cv_data_to_word_assign_BoolNot (cv$Num l) (cv$Num dest) (cv$Num v1) -/
theorem cv_data_to_word_assign_BoolNot_thm (l : Nat) (dest : Nat) (v1 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_BoolNot l dest v1) =
      cv_data_to_word_assign_BoolNot (cv.Num l) (cv.Num dest) (cv.Num v1) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_AllocThunk ev c secn l dest names arg) =
  cv_data_to_word_assign_AllocThunk (from_ast_ast_thunk_mode ev) (from_data_to_word_data_to_word_config c) (cv$Num secn)
    (cv$Num l) (cv$Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num arg) -/
theorem cv_data_to_word_assign_AllocThunk_thm (ev : thunk_mode) (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (arg : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_AllocThunk ev c secn l dest names arg) =
      cv_data_to_word_assign_AllocThunk (from_ast_ast_thunk_mode ev) (from_data_to_word_data_to_word_config c)
        (cv.Num secn) (cv.Num l) (cv.Num dest) (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num arg) := by replayed

/- HOL4: from_pair from_wordLang_wordLang_prog cv$Num (assign_Add c secn l dest names v1 v2) =
  cv_data_to_word_assign_Add (from_data_to_word_data_to_word_config c) (cv$Num secn) (cv$Num l) (cv$Num dest)
    (from_option (from_sptree_sptree_spt from_unit) names) (cv$Num v1) (cv$Num v2) -/
theorem cv_data_to_word_assign_Add_thm (c : data_to_word.config) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) (v2 : Nat) :
    from_pair from_wordLang_wordLang_prog cv.Num (assign_Add c secn l dest names v1 v2) =
      cv_data_to_word_assign_Add (from_data_to_word_data_to_word_config c) (cv.Num secn) (cv.Num l) (cv.Num dest)
        (from_option (from_sptree_sptree_spt from_unit) names) (cv.Num v1) (cv.Num v2) := by replayed

/- HOL4: from_wordLang_wordLang_prog (AppendMainLoop_code c) =
  cv_data_to_word_AppendMainLoop_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_AppendMainLoop_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (AppendMainLoop_code c) =
      cv_data_to_word_AppendMainLoop_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog (AppendLenLoop_code c) =
  cv_data_to_word_AppendLenLoop_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_AppendLenLoop_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (AppendLenLoop_code c) =
      cv_data_to_word_AppendLenLoop_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog (Append_code c) = cv_data_to_word_Append_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_Append_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (Append_code c) = cv_data_to_word_Append_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog (AnyHeader c r a t1 t2 t3) =
  cv_data_to_word_AnyHeader (from_data_to_word_data_to_word_config c) (cv$Num r) (b2c a) (from_word t1) (from_word t2)
    (from_word t3) -/
theorem cv_data_to_word_AnyHeader_thm (c : data_to_word.config) (r : Nat) (a : Prop) (t1 : word (Fin 5)) (t2 : word (Fin 5)) (t3 : word (Fin 5)) :
    from_wordLang_wordLang_prog (AnyHeader c r a t1 t2 t3) =
      cv_data_to_word_AnyHeader (from_data_to_word_data_to_word_config c) (cv.Num r) (b2c a) (from_word t1) (from_word t2)
        (from_word t3) := by replayed

/- HOL4: from_wordLang_wordLang_prog (AnyArith_code c) =
  cv_data_to_word_AnyArith_code (from_data_to_word_data_to_word_config c) -/
theorem cv_data_to_word_AnyArith_code_thm (c : data_to_word.config) :
    from_wordLang_wordLang_prog (AnyArith_code c) =
      cv_data_to_word_AnyArith_code (from_data_to_word_data_to_word_config c) := by replayed

/- HOL4: from_wordLang_wordLang_prog (AllocVar c limit names) =
  cv_data_to_word_AllocVar (from_data_to_word_data_to_word_config c) (cv$Num limit)
    (from_sptree_sptree_spt from_unit names) -/
theorem cv_data_to_word_AllocVar_thm (c : data_to_word.config) (limit : Nat) (names : spt Unit) :
    from_wordLang_wordLang_prog (AllocVar c limit names) =
      cv_data_to_word_AllocVar (from_data_to_word_data_to_word_config c) (cv.Num limit)
        (from_sptree_sptree_spt from_unit names) := by replayed

/- HOL4: from_int (all_ones m n) = cv_data_to_word_all_ones (cv$Num m) (cv$Num n) -/
theorem cv_data_to_word_all_ones_thm (m : Nat) (n : Nat) :
    from_int (all_ones m n) = cv_data_to_word_all_ones (cv.Num m) (cv.Num n) := by replayed

/- HOL4: from_wordLang_wordLang_prog (AddNumSize c src) =
  cv_data_to_word_AddNumSize (from_data_to_word_data_to_word_config c) (cv$Num src) -/
theorem cv_data_to_word_AddNumSize_thm (c : data_to_word.config) (src : Nat) :
    from_wordLang_wordLang_prog (AddNumSize c src) =
      cv_data_to_word_AddNumSize (from_data_to_word_data_to_word_config c) (cv.Num src) := by replayed

/- HOL4: from_wordLang_wordLang_prog Add_code = cv_data_to_word_Add_code (cv$Num 0) -/
theorem cv_data_to_word_Add_code_thm :
    from_wordLang_wordLang_prog Add_code = cv_data_to_word_Add_code (cv.Num 0) := by replayed

/- HOL4: from_word (set_byte a b w be) = cv_byte_set_byte (from_word a) (from_word b) (from_word w) (b2c be) -/
theorem cv_byte_set_byte_thm (a : word (Fin 32)) (b : word (Fin 8)) (w : word (Fin 32)) (be : Prop) :
    from_word (set_byte a b w be) = cv_byte_set_byte (from_word a) (from_word b) (from_word w) (b2c be) := by replayed

/- HOL4: from_word (set_byte a b w be) = cv_byte_set_byte' (from_word a) (from_word b) (from_word w) (b2c be) -/
theorem cv_byte_set_byte'_thm (a : word (Fin 64)) (b : word (Fin 8)) (w : word (Fin 64)) (be : Prop) :
    from_word (set_byte a b w be) = cv_byte_set_byte' (from_word a) (from_word b) (from_word w) (b2c be) := by replayed

/- HOL4: from_word (bytes_to_word k a bs w be) =
  cv_byte_bytes_to_word (cv$Num k) (from_word a) (from_list from_word bs) (from_word w) (b2c be) -/
theorem cv_byte_bytes_to_word_thm (k : Nat) (a : word (Fin 32)) (bs : List (word (Fin 8))) (w : word (Fin 32)) (be : Prop) :
    from_word (bytes_to_word k a bs w be) =
      cv_byte_bytes_to_word (cv.Num k) (from_word a) (from_list from_word bs) (from_word w) (b2c be) := by replayed

/- HOL4: from_word (bytes_to_word k a bs w be) =
  cv_byte_bytes_to_word' (cv$Num k) (from_word a) (from_list from_word bs) (from_word w) (b2c be) -/
theorem cv_byte_bytes_to_word'_thm (k : Nat) (a : word (Fin 64)) (bs : List (word (Fin 8))) (w : word (Fin 64)) (be : Prop) :
    from_word (bytes_to_word k a bs w be) =
      cv_byte_bytes_to_word' (cv.Num k) (from_word a) (from_list from_word bs) (from_word w) (b2c be) := by replayed

/- HOL4: cv$Num (byte_index a is_bigendian) = cv_byte_byte_index (from_word a) (b2c is_bigendian) -/
theorem cv_byte_byte_index_thm (a : word (Fin 32)) (is_bigendian : Prop) :
    cv.Num (byte_index a is_bigendian) = cv_byte_byte_index (from_word a) (b2c is_bigendian) := by replayed

/- HOL4: cv$Num (byte_index a is_bigendian) = cv_byte_byte_index' (from_word a) (b2c is_bigendian) -/
theorem cv_byte_byte_index'_thm (a : word (Fin 64)) (is_bigendian : Prop) :
    cv.Num (byte_index a is_bigendian) = cv_byte_byte_index' (from_word a) (b2c is_bigendian) := by replayed

/- HOL4: bits_xor_pre v0 v ⇒
  from_pair (from_list b2c) b2c (bits_xor v0 v) =
  cv_bits_xor (from_pair (from_list b2c) b2c v0) (from_pair (from_list b2c) b2c v) -/
theorem cv_bits_xor_thm (v0 : List Prop × Prop) (v : List Prop × Prop) :
    bits_xor_pre v0 v →
      from_pair (from_list b2c) b2c (bits_xor v0 v) =
        cv_bits_xor (from_pair (from_list b2c) b2c v0) (from_pair (from_list b2c) b2c v) := by replayed

/- HOL4: bits_or_pre v0 v ⇒
  from_pair (from_list b2c) b2c (bits_or v0 v) =
  cv_bits_or (from_pair (from_list b2c) b2c v0) (from_pair (from_list b2c) b2c v) -/
theorem cv_bits_or_thm (v0 : List Prop × Prop) (v : List Prop × Prop) :
    bits_or_pre v0 v →
      from_pair (from_list b2c) b2c (bits_or v0 v) =
        cv_bits_or (from_pair (from_list b2c) b2c v0) (from_pair (from_list b2c) b2c v) := by replayed

/- HOL4: bits_and_pre v0 v ⇒
  from_pair (from_list b2c) b2c (bits_and v0 v) =
  cv_bits_and (from_pair (from_list b2c) b2c v0) (from_pair (from_list b2c) b2c v) -/
theorem cv_bits_and_thm (v0 : List Prop × Prop) (v : List Prop × Prop) :
    bits_and_pre v0 v →
      from_pair (from_list b2c) b2c (bits_and v0 v) =
        cv_bits_and (from_pair (from_list b2c) b2c v0) (from_pair (from_list b2c) b2c v) := by replayed

/- HOL4: from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_wordLang_wordLang_prog f_a))) (map_compile_part c v) =
  cv_backend_cv_map_compile_part (from_data_to_word_data_to_word_config c)
    (from_list (from_pair cv$Num (from_pair cv$Num (from_pair from_dataLang_dataLang_prog f_a))) v) -/
theorem cv_backend_cv_map_compile_part_thm {α : Type} [Nonempty α] (f_a : α → cv) (c : data_to_word.config) (v : List (Nat × Nat × dataLang.prog × α)) :
    from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_wordLang_wordLang_prog f_a))) (map_compile_part c v) =
      cv_backend_cv_map_compile_part (from_data_to_word_data_to_word_config c)
        (from_list (from_pair cv.Num (from_pair cv.Num (from_pair from_dataLang_dataLang_prog f_a))) v) := by replayed

/- HOL4: backend_cv_every_stack_var'_pre m v ⇒
  b2c (every_stack_var' m v) = cv_backend_cv_every_stack_var' (cv$Num m) (from_wordLang_wordLang_prog v) -/
theorem cv_backend_cv_every_stack_var'_thm (m : Nat) (v : wordLang.prog) :
    backend_cv_every_stack_var'_pre m v →
      b2c (every_stack_var' m v) = cv_backend_cv_every_stack_var' (cv.Num m) (from_wordLang_wordLang_prog v) := by replayed

/- HOL4: from_asm_asm_inst (apply_colour_inst' colour v) =
  cv_backend_cv_apply_colour_inst' (from_sptree_sptree_spt cv$Num colour) (from_asm_asm_inst v) -/
theorem cv_backend_cv_apply_colour_inst'_thm (colour : spt Nat) (v : inst) :
    from_asm_asm_inst (apply_colour_inst' colour v) =
      cv_backend_cv_apply_colour_inst' (from_sptree_sptree_spt cv.Num colour) (from_asm_asm_inst v) := by replayed

/- HOL4: from_asm_asm_reg_imm (apply_colour_imm' colour v) =
  cv_backend_cv_apply_colour_imm' (from_sptree_sptree_spt cv$Num colour) (from_asm_asm_reg_imm v) -/
theorem cv_backend_cv_apply_colour_imm'_thm (colour : spt Nat) (v : reg_imm) :
    from_asm_asm_reg_imm (apply_colour_imm' colour v) =
      cv_backend_cv_apply_colour_imm' (from_sptree_sptree_spt cv.Num colour) (from_asm_asm_reg_imm v) := by replayed

/- HOL4: (backend_cv_apply_colour_exp'_pre colour v ⇒
   from_wordLang_wordLang_exp (apply_colour_exp' colour v) =
   cv_backend_cv_apply_colour_exp' (from_sptree_sptree_spt cv$Num colour) (from_wordLang_wordLang_exp v)) ∧
  (backend_cv_apply_colour_exp'_list_pre f v ⇒
   from_list from_wordLang_wordLang_exp (apply_colour_exp'_list f v) =
   cv_backend_cv_apply_colour_exp'_list (from_sptree_sptree_spt cv$Num f) (from_list from_wordLang_wordLang_exp v)) -/
theorem cv_backend_cv_apply_colour_exp'_thm (colour : spt Nat) (v : exp) (f : spt Nat) :
    ∀ (v_1 : List exp),
      (backend_cv_apply_colour_exp'_pre colour v →
          from_wordLang_wordLang_exp (apply_colour_exp' colour v) =
            cv_backend_cv_apply_colour_exp' (from_sptree_sptree_spt cv.Num colour) (from_wordLang_wordLang_exp v)) ∧
        (backend_cv_apply_colour_exp'_list_pre f v_1 →
          from_list from_wordLang_wordLang_exp (apply_colour_exp'_list f v_1) =
            cv_backend_cv_apply_colour_exp'_list (from_sptree_sptree_spt cv.Num f)
              (from_list from_wordLang_wordLang_exp v_1)) := by replayed

/- HOL4: backend_cv_apply_colour'_pre colour v ⇒
  from_wordLang_wordLang_prog (apply_colour' colour v) =
  cv_backend_cv_apply_colour' (from_sptree_sptree_spt cv$Num colour) (from_wordLang_wordLang_prog v) -/
theorem cv_backend_cv_apply_colour'_thm (colour : spt Nat) (v : wordLang.prog) :
    backend_cv_apply_colour'_pre colour v →
      from_wordLang_wordLang_prog (apply_colour' colour v) =
        cv_backend_cv_apply_colour' (from_sptree_sptree_spt cv.Num colour) (from_wordLang_wordLang_prog v) := by replayed

/- HOL4: from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit)
    (apply_nummaps_key_option_looku x_names y_v0) =
  cv_apply_nummaps_key_option_looku
    (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit) x_names)
    (from_sptree_sptree_spt cv$Num y_v0) -/
theorem cv_apply_nummaps_key_option_looku_thm (x_names : spt Unit × spt Unit) (y_v0 : spt Nat) :
    from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit)
        (apply_nummaps_key_option_looku x_names y_v0) =
      cv_apply_nummaps_key_option_looku
        (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit) x_names)
        (from_sptree_sptree_spt cv.Num y_v0) := by replayed

/- HOL4: from_sptree_sptree_spt from_unit (apply_nummap_key_option_lookup x_names y_v0) =
  cv_apply_nummap_key_option_lookup (from_sptree_sptree_spt from_unit x_names) (from_sptree_sptree_spt cv$Num y_v0) -/
theorem cv_apply_nummap_key_option_lookup_thm (x_names : spt Unit) (y_v0 : spt Nat) :
    from_sptree_sptree_spt from_unit (apply_nummap_key_option_lookup x_names y_v0) =
      cv_apply_nummap_key_option_lookup (from_sptree_sptree_spt from_unit x_names) (from_sptree_sptree_spt cv.Num y_v0) := by replayed

/- HOL4: T ⇒
  from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit)
    (apply_nummaps_key (option_lookup y_v0'⁵') x_names) =
  cv_apply_nummaps_key_option_looku
    (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit) x_names)
    (from_sptree_sptree_spt cv$Num y_v0'⁵') -/
theorem apply_nummaps_key_option_looku_ho (y_v0''''' : spt Nat) (x_names : spt Unit × spt Unit) :
    True →
      from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit)
          (apply_nummaps_key (option_lookup y_v0''''') x_names) =
        cv_apply_nummaps_key_option_looku
          (from_pair (from_sptree_sptree_spt from_unit) (from_sptree_sptree_spt from_unit) x_names)
          (from_sptree_sptree_spt cv.Num y_v0''''') := by replayed

/- HOL4: T ⇒
  from_sptree_sptree_spt from_unit (apply_nummap_key (option_lookup y_v0'') x_names) =
  cv_apply_nummap_key_option_lookup (from_sptree_sptree_spt from_unit x_names) (from_sptree_sptree_spt cv$Num y_v0'') -/
theorem apply_nummap_key_option_lookup_ho (y_v0'' : spt Nat) (x_names : spt Unit) :
    True →
      from_sptree_sptree_spt from_unit (apply_nummap_key (option_lookup y_v0'') x_names) =
        cv_apply_nummap_key_option_lookup (from_sptree_sptree_spt from_unit x_names)
          (from_sptree_sptree_spt cv.Num y_v0'') := by replayed

end backend_word_cv
