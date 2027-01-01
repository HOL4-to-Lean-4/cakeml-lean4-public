import CakeML.CvTranslator.Generated.FmapCv
import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.BasisCv
import CakeML.Basis.Pure.BasisCvSaved
import CakeML.Basis.Pure.Mlint
import CakeML.Basis.Pure.Mlsexp
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.BackendPasses
import CakeML.Compiler.Backend.Bvi
import CakeML.Compiler.Backend.BviInline
import CakeML.Compiler.Backend.BviTailrec
import CakeML.Compiler.Backend.BviTmc
import CakeML.Compiler.Backend.BviToData
import CakeML.Compiler.Backend.BvlHandle
import CakeML.Compiler.Backend.BvlInline
import CakeML.Compiler.Backend.ClosAnnotate
import CakeML.Compiler.Backend.ClosCall
import CakeML.Compiler.Backend.ClosKnown
import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.ClosOp
import CakeML.Compiler.Backend.ClosToBvl
import CakeML.Compiler.Backend.DataLang
import CakeML.Compiler.Backend.DataSimp
import CakeML.Compiler.Backend.DataSpace
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.DbVars
import CakeML.Compiler.Backend.DisplayLang
import CakeML.Compiler.Backend.FlatLang
import CakeML.Compiler.Backend.FlatPattern
import CakeML.Compiler.Backend.FlatToClos
import CakeML.Compiler.Backend.LabLang
import CakeML.Compiler.Backend.LabToTarget
import CakeML.Compiler.Backend.PatternMatching.PatternCommon
import CakeML.Compiler.Backend.PatternMatching.PatternComp
import CakeML.Compiler.Backend.PatternMatching.PatternExh
import CakeML.Compiler.Backend.PatternMatching.PatternSemantics
import CakeML.Compiler.Backend.PresLang
import CakeML.Compiler.Backend.SourceDce
import CakeML.Compiler.Backend.SourceLiftConsts
import CakeML.Compiler.Backend.SourceToFlat
import CakeML.Compiler.Backend.StackLang
import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.CvTranslator.CvStd
import CakeML.CvTranslator.ToDataCv
import CakeML.Misc.Misc
import CakeML.Semantics.Ast
import CakeML.Semantics.Ffi.Ffi
import CakeML.Semantics.FpSem
import CakeML.Semantics.Proofs.SourceCv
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


/- HOL4: ∀cv_x_v.
    cv_pair_size_lam_lam cv_x_v =
    cv_if (cv_ispair cv_x_v) (cv_add (cv$Num 1) (cv_add (cv_fst cv_x_v) (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_pair_size_lam_lam (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv_add (cv.Num 1) (cv_add (cv_fst cv_x_v) (cv_snd cv_x_v))) (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_list_size_pair_size_lam_lam cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv_add (cv$Num 1)
         (cv_add (cv_pair_size_lam_lam (cv_fst cv_x_v)) (cv_list_size_pair_size_lam_lam (cv_snd cv_x_v)))) (cv$Num 0) -/
def cv_list_size_pair_size_lam_lam (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_add (cv.Num 1) (cv_add (cv_pair_size_lam_lam (cv_fst cv_x_v)) (cv_list_size_pair_size_lam_lam (cv_snd cv_x_v))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_pair_size_lam_list_size_pair_s cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv_add (cv$Num 1) (cv_add (cv_fst cv_x_v) (cv_list_size_pair_size_lam_lam (cv_snd cv_x_v)))) (cv$Num 0) -/
def cv_pair_size_lam_list_size_pair_s (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv_add (cv.Num 1) (cv_add (cv_fst cv_x_v) (cv_list_size_pair_size_lam_lam (cv_snd cv_x_v))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_option_size_pair_size_lam_list cv_x_v =
    cv_if (cv_ispair cv_x_v) (cv_add (cv$Num 1) (cv_pair_size_lam_list_size_pair_s (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_option_size_pair_size_lam_list (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv_add (cv.Num 1) (cv_pair_size_lam_list_size_pair_s (cv_snd cv_x_v))) (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_pair_size_lam_option_size_pair cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv_add (cv$Num 1) (cv_add (cv_fst cv_x_v) (cv_option_size_pair_size_lam_list (cv_snd cv_x_v)))) (cv$Num 0) -/
def cv_pair_size_lam_option_size_pair (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_add (cv.Num 1) (cv_add (cv_fst cv_x_v) (cv_option_size_pair_size_lam_list (cv_snd cv_x_v)))) (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_option_size_pair_size_lam_opti cv_x_v =
    cv_if (cv_ispair cv_x_v) (cv_add (cv$Num 1) (cv_pair_size_lam_option_size_pair (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_option_size_pair_size_lam_opti (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv_add (cv.Num 1) (cv_pair_size_lam_option_size_pair (cv_snd cv_x_v))) (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_OPTION_MAP_Tick_rewrite_wrappe cv_x_v =
    cv_if (cv_ispair cv_x_v) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 4) (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_OPTION_MAP_Tick_rewrite_wrappe (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv_snd cv_x_v))) (cv.Num 0)

/- HOL4: from_closLang_closLang_const (ConstCons v0 v1) =
  cv$Pair (cv$Num 0) (cv$Pair (cv$Num v0) (from_list from_closLang_closLang_const v1)) ∧
  from_closLang_closLang_const (ConstInt v0) = cv$Pair (cv$Num 1) (from_int v0) ∧
  from_closLang_closLang_const (ConstStr v0) = cv$Pair (cv$Num 2) (from_mlstring_mlstring_mlstring v0) ∧
  from_closLang_closLang_const (ConstWord64 v0) = cv$Pair (cv$Num 3) (from_word v0) -/
def from_closLang_closLang_const : const → cv
  | ConstCons v0 v1 => cv.Pair (cv.Num 0) (cv.Pair (cv.Num v0) (from_list from_closLang_closLang_const v1))
  | ConstInt v0 => cv.Pair (cv.Num 1) (from_int v0)
  | ConstStr v0 => cv.Pair (cv.Num 2) (from_mlstring_mlstring_mlstring v0)
  | ConstWord64 v0 => cv.Pair (cv.Num 3) (from_word v0)

/- HOL4: (∀v0 v1.
     from_closLang_closLang_const_part (Con v0 v1) = cv$Pair (cv$Num 0) (cv$Pair (cv$Num v0) (from_list cv$Num v1))) ∧
  (∀v0. from_closLang_closLang_const_part (Int v0) = cv$Pair (cv$Num 1) (from_int v0)) ∧
  (∀v0. from_closLang_closLang_const_part (Str v0) = cv$Pair (cv$Num 2) (from_mlstring_mlstring_mlstring v0)) ∧
  ∀v0. from_closLang_closLang_const_part (W64 v0) = cv$Pair (cv$Num 3) (from_word v0) -/
def from_closLang_closLang_const_part : const_part → cv
  | closLang.Con v0 v1 => cv.Pair (cv.Num 0) (cv.Pair (cv.Num v0) (from_list cv.Num v1))
  | const_part.Int v0 => cv.Pair (cv.Num 1) (from_int v0)
  | Str v0 => cv.Pair (cv.Num 2) (from_mlstring_mlstring_mlstring v0)
  | W64 v0 => cv.Pair (cv.Num 3) (from_word v0)

/- HOL4: (∀v0. from_closLang_closLang_block_op (Cons v0) = cv$Pair (cv$Num 0) (cv$Num v0)) ∧
  (∀v0. from_closLang_closLang_block_op (ElemAt v0) = cv$Pair (cv$Num 1) (cv$Num v0)) ∧
  (∀v0 v1. from_closLang_closLang_block_op (TagLenEq v0 v1) = cv$Pair (cv$Num 2) (cv$Pair (cv$Num v0) (cv$Num v1))) ∧
  (∀v0. from_closLang_closLang_block_op (LenEq v0) = cv$Pair (cv$Num 3) (cv$Num v0)) ∧
  (∀v0. from_closLang_closLang_block_op (TagEq v0) = cv$Pair (cv$Num 4) (cv$Num v0)) ∧
  from_closLang_closLang_block_op LengthBlock = cv$Num 5 ∧
  (∀v0. from_closLang_closLang_block_op (BoolTest v0) = cv$Pair (cv$Num 6) (from_ast_ast_test v0)) ∧
  from_closLang_closLang_block_op BoolNot = cv$Num 7 ∧ from_closLang_closLang_block_op BoundsCheckBlock = cv$Num 8 ∧
  (∀v0. from_closLang_closLang_block_op (ConsExtend v0) = cv$Pair (cv$Num 9) (cv$Num v0)) ∧
  (∀v0. from_closLang_closLang_block_op (FromList v0) = cv$Pair (cv$Num 10) (cv$Num v0)) ∧
  from_closLang_closLang_block_op ListAppend = cv$Num 11 ∧
  (∀v0. from_closLang_closLang_block_op (Constant v0) = cv$Pair (cv$Num 12) (from_closLang_closLang_const v0)) ∧
  from_closLang_closLang_block_op Equal = cv$Num 13 ∧ from_closLang_closLang_block_op PolyCompare = cv$Num 14 ∧
  from_closLang_closLang_block_op PtrEqual = cv$Num 15 ∧
  (∀v0. from_closLang_closLang_block_op (EqualConst v0) = cv$Pair (cv$Num 16) (from_closLang_closLang_const_part v0)) ∧
  ∀v0. from_closLang_closLang_block_op (Build v0) = cv$Pair (cv$Num 17) (from_list from_closLang_closLang_const_part v0) -/
def from_closLang_closLang_block_op : block_op → cv
  | closLang.Cons v0 => cv.Pair (cv.Num 0) (cv.Num v0)
  | ElemAt v0 => cv.Pair (cv.Num 1) (cv.Num v0)
  | closLang.TagLenEq v0 v1 => cv.Pair (cv.Num 2) (cv.Pair (cv.Num v0) (cv.Num v1))
  | closLang.LenEq v0 => cv.Pair (cv.Num 3) (cv.Num v0)
  | TagEq v0 => cv.Pair (cv.Num 4) (cv.Num v0)
  | LengthBlock => cv.Num 5
  | BoolTest v0 => cv.Pair (cv.Num 6) (from_ast_ast_test v0)
  | BoolNot => cv.Num 7
  | BoundsCheckBlock => cv.Num 8
  | ConsExtend v0 => cv.Pair (cv.Num 9) (cv.Num v0)
  | FromList v0 => cv.Pair (cv.Num 10) (cv.Num v0)
  | ListAppend => cv.Num 11
  | Constant v0 => cv.Pair (cv.Num 12) (from_closLang_closLang_const v0)
  | closLang.Equal => cv.Num 13
  | PolyCompare => cv.Num 14
  | PtrEqual => cv.Num 15
  | EqualConst v0 => cv.Pair (cv.Num 16) (from_closLang_closLang_const_part v0)
  | Build v0 => cv.Pair (cv.Num 17) (from_list from_closLang_closLang_const_part v0)

/- HOL4: (∀v0. from_closLang_closLang_glob_op (Global v0) = cv$Pair (cv$Num 0) (cv$Num v0)) ∧
  (∀v0. from_closLang_closLang_glob_op (SetGlobal v0) = cv$Pair (cv$Num 1) (cv$Num v0)) ∧
  from_closLang_closLang_glob_op AllocGlobal = cv$Num 2 ∧ from_closLang_closLang_glob_op GlobalsPtr = cv$Num 3 ∧
  from_closLang_closLang_glob_op SetGlobalsPtr = cv$Num 4 -/
def from_closLang_closLang_glob_op : glob_op → cv
  | Global v0 => cv.Pair (cv.Num 0) (cv.Num v0)
  | SetGlobal v0 => cv.Pair (cv.Num 1) (cv.Num v0)
  | AllocGlobal => cv.Num 2
  | GlobalsPtr => cv.Num 3
  | SetGlobalsPtr => cv.Num 4

/- HOL4: from_backend_common_backend_common_smallnum_op SmallAdd = cv$Num 0 ∧
  from_backend_common_backend_common_smallnum_op SmallSub = cv$Num 1 ∧
  from_backend_common_backend_common_smallnum_op SmallMult = cv$Num 2 ∧
  from_backend_common_backend_common_smallnum_op SmallDiv = cv$Num 3 ∧
  from_backend_common_backend_common_smallnum_op SmallMod = cv$Num 4 ∧
  from_backend_common_backend_common_smallnum_op SmallLess = cv$Num 5 ∧
  from_backend_common_backend_common_smallnum_op SmallLessEq = cv$Num 6 ∧
  from_backend_common_backend_common_smallnum_op SmallGreater = cv$Num 7 ∧
  from_backend_common_backend_common_smallnum_op SmallGreaterEq = cv$Num 8 ∧
  from_backend_common_backend_common_smallnum_op SmallEqual = cv$Num 9 -/
def from_backend_common_backend_common_smallnum_op : smallnum_op → cv
  | SmallAdd => cv.Num 0
  | SmallSub => cv.Num 1
  | SmallMult => cv.Num 2
  | SmallDiv => cv.Num 3
  | SmallMod => cv.Num 4
  | SmallLess => cv.Num 5
  | SmallLessEq => cv.Num 6
  | SmallGreater => cv.Num 7
  | SmallGreaterEq => cv.Num 8
  | SmallEqual => cv.Num 9

/- HOL4: (∀v0. from_closLang_closLang_int_op (Const v0) = cv$Pair (cv$Num 0) (from_int v0)) ∧
  from_closLang_closLang_int_op Add = cv$Num 1 ∧ from_closLang_closLang_int_op Sub = cv$Num 2 ∧
  from_closLang_closLang_int_op Mult = cv$Num 3 ∧ from_closLang_closLang_int_op Div = cv$Num 4 ∧
  from_closLang_closLang_int_op Mod = cv$Num 5 ∧ from_closLang_closLang_int_op Less = cv$Num 6 ∧
  from_closLang_closLang_int_op LessEq = cv$Num 7 ∧ from_closLang_closLang_int_op Greater = cv$Num 8 ∧
  from_closLang_closLang_int_op GreaterEq = cv$Num 9 ∧
  (∀v0. from_closLang_closLang_int_op (IsSmallnum v0) = cv$Pair (cv$Num 10) (b2c v0)) ∧
  ∀v0.
    from_closLang_closLang_int_op (Smallnum v0) =
    cv$Pair (cv$Num 11) (from_backend_common_backend_common_smallnum_op v0) -/
def from_closLang_closLang_int_op : int_op → cv
  | closLang.Const v0 => cv.Pair (cv.Num 0) (from_int v0)
  | int_op.Add => cv.Num 1
  | int_op.Sub => cv.Num 2
  | Mult => cv.Num 3
  | int_op.Div => cv.Num 4
  | int_op.Mod => cv.Num 5
  | closLang.Less => cv.Num 6
  | LessEq => cv.Num 7
  | closLang.Greater => cv.Num 8
  | GreaterEq => cv.Num 9
  | IsSmallnum v0 => cv.Pair (cv.Num 10) (b2c v0)
  | Smallnum v0 => cv.Pair (cv.Num 11) (from_backend_common_backend_common_smallnum_op v0)

/- HOL4: from_closLang_closLang_mem_op Ref = cv$Num 0 ∧ from_closLang_closLang_mem_op Update = cv$Num 1 ∧
  from_closLang_closLang_mem_op El = cv$Num 2 ∧ from_closLang_closLang_mem_op Length = cv$Num 3 ∧
  from_closLang_closLang_mem_op LengthByte = cv$Num 4 ∧
  (∀v0. from_closLang_closLang_mem_op (RefByte v0) = cv$Pair (cv$Num 5) (b2c v0)) ∧
  from_closLang_closLang_mem_op RefArray = cv$Num 6 ∧
  (∀v0. from_closLang_closLang_mem_op (ScanByte v0) = cv$Pair (cv$Num 7) (b2c v0)) ∧
  from_closLang_closLang_mem_op DerefByte = cv$Num 8 ∧ from_closLang_closLang_mem_op UpdateByte = cv$Num 9 ∧
  from_closLang_closLang_mem_op DerefBit = cv$Num 10 ∧ from_closLang_closLang_mem_op UpdateBit = cv$Num 11 ∧
  from_closLang_closLang_mem_op ConcatByteVec = cv$Num 12 ∧
  (∀v0. from_closLang_closLang_mem_op (CopyWord v0) = cv$Pair (cv$Num 13) (b2c v0)) ∧
  (∀v0. from_closLang_closLang_mem_op (CopyByte v0) = cv$Pair (cv$Num 14) (b2c v0)) ∧
  from_closLang_closLang_mem_op FromListByte = cv$Num 15 ∧ from_closLang_closLang_mem_op ToListByte = cv$Num 16 ∧
  from_closLang_closLang_mem_op LengthByteVec = cv$Num 17 ∧ from_closLang_closLang_mem_op DerefByteVec = cv$Num 18 ∧
  (∀v0 v1.
     from_closLang_closLang_mem_op (StringCmp v0 v1) = cv$Pair (cv$Num 19) (cv$Pair (b2c v0) (from_ast_ast_opb v1))) ∧
  from_closLang_closLang_mem_op XorByte = cv$Num 20 ∧ from_closLang_closLang_mem_op BoundsCheckArray = cv$Num 21 ∧
  from_closLang_closLang_mem_op BoundsCheckBit = cv$Num 22 ∧
  (∀v0. from_closLang_closLang_mem_op (BoundsCheckByte v0) = cv$Pair (cv$Num 23) (b2c v0)) ∧
  (∀v0 v1. from_closLang_closLang_mem_op (MutCons v0 v1) = cv$Pair (cv$Num 24) (cv$Pair (cv$Num v0) (cv$Num v1))) ∧
  from_closLang_closLang_mem_op UpdateCons = cv$Num 25 ∧ from_closLang_closLang_mem_op FinaliseCons = cv$Num 26 ∧
  from_closLang_closLang_mem_op ConfigGC = cv$Num 27 -/
def from_closLang_closLang_mem_op : mem_op → cv
  | closLang.Ref => cv.Num 0
  | Update => cv.Num 1
  | closLang.El => cv.Num 2
  | Length => cv.Num 3
  | LengthByte => cv.Num 4
  | RefByte v0 => cv.Pair (cv.Num 5) (b2c v0)
  | RefArray => cv.Num 6
  | ScanByte v0 => cv.Pair (cv.Num 7) (b2c v0)
  | DerefByte => cv.Num 8
  | UpdateByte => cv.Num 9
  | DerefBit => cv.Num 10
  | UpdateBit => cv.Num 11
  | ConcatByteVec => cv.Num 12
  | CopyWord v0 => cv.Pair (cv.Num 13) (b2c v0)
  | CopyByte v0 => cv.Pair (cv.Num 14) (b2c v0)
  | FromListByte => cv.Num 15
  | ToListByte => cv.Num 16
  | LengthByteVec => cv.Num 17
  | DerefByteVec => cv.Num 18
  | StringCmp v0 v1 => cv.Pair (cv.Num 19) (cv.Pair (b2c v0) (from_ast_ast_opb v1))
  | XorByte => cv.Num 20
  | BoundsCheckArray => cv.Num 21
  | BoundsCheckBit => cv.Num 22
  | BoundsCheckByte v0 => cv.Pair (cv.Num 23) (b2c v0)
  | MutCons v0 v1 => cv.Pair (cv.Num 24) (cv.Pair (cv.Num v0) (cv.Num v1))
  | UpdateCons => cv.Num 25
  | FinaliseCons => cv.Num 26
  | ConfigGC => cv.Num 27

/- HOL4: from_backend_common_backend_common_opw Andw = cv$Num 0 ∧ from_backend_common_backend_common_opw Orw = cv$Num 1 ∧
  from_backend_common_backend_common_opw Xor = cv$Num 2 ∧ from_backend_common_backend_common_opw Add = cv$Num 3 ∧
  from_backend_common_backend_common_opw Sub = cv$Num 4 -/
def from_backend_common_backend_common_opw : opw → cv
  | Andw => cv.Num 0
  | Orw => cv.Num 1
  | backend_common.Xor => cv.Num 2
  | backend_common.Add => cv.Num 3
  | backend_common.Sub => cv.Num 4

/- HOL4: from_fpSem_fpSem_fp_bop FP_Add = cv$Num 0 ∧ from_fpSem_fpSem_fp_bop FP_Sub = cv$Num 1 ∧
  from_fpSem_fpSem_fp_bop FP_Mul = cv$Num 2 ∧ from_fpSem_fpSem_fp_bop FP_Div = cv$Num 3 -/
def from_fpSem_fpSem_fp_bop : fp_bop → cv
  | FP_Add => cv.Num 0
  | FP_Sub => cv.Num 1
  | FP_Mul => cv.Num 2
  | FP_Div => cv.Num 3

/- HOL4: from_fpSem_fpSem_fp_cmp FP_Less = cv$Num 0 ∧ from_fpSem_fpSem_fp_cmp FP_LessEqual = cv$Num 1 ∧
  from_fpSem_fpSem_fp_cmp FP_Greater = cv$Num 2 ∧ from_fpSem_fpSem_fp_cmp FP_GreaterEqual = cv$Num 3 ∧
  from_fpSem_fpSem_fp_cmp FP_Equal = cv$Num 4 -/
def from_fpSem_fpSem_fp_cmp : fp_cmp_t → cv
  | FP_Less => cv.Num 0
  | FP_LessEqual => cv.Num 1
  | FP_Greater => cv.Num 2
  | FP_GreaterEqual => cv.Num 3
  | FP_Equal => cv.Num 4

/- HOL4: from_fpSem_fpSem_fp_top FP_Fma = cv$Num 0 -/
def from_fpSem_fpSem_fp_top : fp_top → cv
  | FP_Fma => cv.Num 0

/- HOL4: from_fpSem_fpSem_fp_uop FP_Abs = cv$Num 0 ∧ from_fpSem_fpSem_fp_uop FP_Neg = cv$Num 1 ∧
  from_fpSem_fpSem_fp_uop FP_Sqrt = cv$Num 2 -/
def from_fpSem_fpSem_fp_uop : fp_uop → cv
  | FP_Abs => cv.Num 0
  | FP_Neg => cv.Num 1
  | FP_Sqrt => cv.Num 2

/- HOL4: (∀v0 v1.
     from_closLang_closLang_word_op (WordOpw v0 v1) =
     cv$Pair (cv$Num 0) (cv$Pair (from_ast_ast_word_size v0) (from_backend_common_backend_common_opw v1))) ∧
  (∀v0 v1 v2.
     from_closLang_closLang_word_op (WordShift v0 v1 v2) =
     cv$Pair (cv$Num 1) (cv$Pair (from_ast_ast_word_size v0) (cv$Pair (from_ast_ast_shift v1) (cv$Num v2)))) ∧
  (∀v0 v1.
     from_closLang_closLang_word_op (WordShiftVar v0 v1) =
     cv$Pair (cv$Num 2) (cv$Pair (from_ast_ast_word_size v0) (from_ast_ast_shift v1))) ∧
  (∀v0 v1.
     from_closLang_closLang_word_op (WordTest v0 v1) =
     cv$Pair (cv$Num 3) (cv$Pair (from_ast_ast_word_size v0) (from_ast_ast_test v1))) ∧
  from_closLang_closLang_word_op WordFromInt = cv$Num 4 ∧ from_closLang_closLang_word_op WordToInt = cv$Num 5 ∧
  (∀v0. from_closLang_closLang_word_op (WordFromWord v0) = cv$Pair (cv$Num 6) (b2c v0)) ∧
  (∀v0. from_closLang_closLang_word_op (FP_cmp v0) = cv$Pair (cv$Num 7) (from_fpSem_fpSem_fp_cmp v0)) ∧
  (∀v0. from_closLang_closLang_word_op (FP_uop v0) = cv$Pair (cv$Num 8) (from_fpSem_fpSem_fp_uop v0)) ∧
  (∀v0. from_closLang_closLang_word_op (FP_bop v0) = cv$Pair (cv$Num 9) (from_fpSem_fpSem_fp_bop v0)) ∧
  ∀v0. from_closLang_closLang_word_op (FP_top v0) = cv$Pair (cv$Num 10) (from_fpSem_fpSem_fp_top v0) -/
def from_closLang_closLang_word_op : word_op → cv
  | WordOpw v0 v1 =>
    cv.Pair (cv.Num 0) (cv.Pair (from_ast_ast_word_size v0) (from_backend_common_backend_common_opw v1))
  | WordShift v0 v1 v2 =>
    cv.Pair (cv.Num 1) (cv.Pair (from_ast_ast_word_size v0) (cv.Pair (from_ast_ast_shift v1) (cv.Num v2)))
  | WordShiftVar v0 v1 => cv.Pair (cv.Num 2) (cv.Pair (from_ast_ast_word_size v0) (from_ast_ast_shift v1))
  | WordTest v0 v1 => cv.Pair (cv.Num 3) (cv.Pair (from_ast_ast_word_size v0) (from_ast_ast_test v1))
  | WordFromInt => cv.Num 4
  | WordToInt => cv.Num 5
  | WordFromWord v0 => cv.Pair (cv.Num 6) (b2c v0)
  | FP_cmp v0 => cv.Pair (cv.Num 7) (from_fpSem_fpSem_fp_cmp v0)
  | FP_uop v0 => cv.Pair (cv.Num 8) (from_fpSem_fpSem_fp_uop v0)
  | FP_bop v0 => cv.Pair (cv.Num 9) (from_fpSem_fpSem_fp_bop v0)
  | FP_top v0 => cv.Pair (cv.Num 10) (from_fpSem_fpSem_fp_top v0)

/- HOL4: (∀v0. from_closLang_closLang_op (Label v0) = cv$Pair (cv$Num 0) (cv$Num v0)) ∧
  (∀v0. from_closLang_closLang_op (FFI v0) = cv$Pair (cv$Num 1) (from_mlstring_mlstring_mlstring v0)) ∧
  (∀v0. from_closLang_closLang_op (IntOp v0) = cv$Pair (cv$Num 2) (from_closLang_closLang_int_op v0)) ∧
  (∀v0. from_closLang_closLang_op (WordOp v0) = cv$Pair (cv$Num 3) (from_closLang_closLang_word_op v0)) ∧
  (∀v0. from_closLang_closLang_op (BlockOp v0) = cv$Pair (cv$Num 4) (from_closLang_closLang_block_op v0)) ∧
  (∀v0. from_closLang_closLang_op (GlobOp v0) = cv$Pair (cv$Num 5) (from_closLang_closLang_glob_op v0)) ∧
  (∀v0. from_closLang_closLang_op (MemOp v0) = cv$Pair (cv$Num 6) (from_closLang_closLang_mem_op v0)) ∧
  from_closLang_closLang_op Install = cv$Num 7 ∧
  ∀v0. from_closLang_closLang_op (ThunkOp v0) = cv$Pair (cv$Num 8) (from_ast_ast_thunk_op v0) -/
def from_closLang_closLang_op : closLang.op → cv
  | closLang.Label v0 => cv.Pair (cv.Num 0) (cv.Num v0)
  | closLang.FFI v0 => cv.Pair (cv.Num 1) (from_mlstring_mlstring_mlstring v0)
  | IntOp v0 => cv.Pair (cv.Num 2) (from_closLang_closLang_int_op v0)
  | WordOp v0 => cv.Pair (cv.Num 3) (from_closLang_closLang_word_op v0)
  | BlockOp v0 => cv.Pair (cv.Num 4) (from_closLang_closLang_block_op v0)
  | GlobOp v0 => cv.Pair (cv.Num 5) (from_closLang_closLang_glob_op v0)
  | MemOp v0 => cv.Pair (cv.Num 6) (from_closLang_closLang_mem_op v0)
  | closLang.Install => cv.Num 7
  | ThunkOp v0 => cv.Pair (cv.Num 8) (from_ast_ast_thunk_op v0)

/- HOL4: from_bvi_bvi_exp (Var v0) = cv$Pair (cv$Num 0) (cv$Num v0) ∧
  from_bvi_bvi_exp (If v0 v1 v2) =
  cv$Pair (cv$Num 1) (cv$Pair (from_bvi_bvi_exp v0) (cv$Pair (from_bvi_bvi_exp v1) (from_bvi_bvi_exp v2))) ∧
  from_bvi_bvi_exp (Let v0 v1) = cv$Pair (cv$Num 2) (cv$Pair (from_list from_bvi_bvi_exp v0) (from_bvi_bvi_exp v1)) ∧
  from_bvi_bvi_exp (Raise v0) = cv$Pair (cv$Num 3) (from_bvi_bvi_exp v0) ∧
  from_bvi_bvi_exp (Tick v0) = cv$Pair (cv$Num 4) (from_bvi_bvi_exp v0) ∧
  from_bvi_bvi_exp (Call v0 v1 v2 v3) =
  cv$Pair (cv$Num 5)
    (cv$Pair (cv$Num v0)
       (cv$Pair (from_option cv$Num v1) (cv$Pair (from_list from_bvi_bvi_exp v2) (from_option from_bvi_bvi_exp v3)))) ∧
  from_bvi_bvi_exp (Force v0 v1) = cv$Pair (cv$Num 6) (cv$Pair (cv$Num v0) (cv$Num v1)) ∧
  from_bvi_bvi_exp (Op v0 v1) =
  cv$Pair (cv$Num 7) (cv$Pair (from_closLang_closLang_op v0) (from_list from_bvi_bvi_exp v1)) ∧
  from_bvi_bvi_exp (LetCall v0 v1 v2 v3 v4) =
  cv$Pair (cv$Num 8)
    (cv$Pair (cv$Num v0)
       (cv$Pair (cv$Num v1) (cv$Pair (cv$Num v2) (cv$Pair (from_list from_bvi_bvi_exp v3) (from_bvi_bvi_exp v4))))) ∧
  from_bvi_bvi_exp (Return v0) = cv$Pair (cv$Num 9) (from_list from_bvi_bvi_exp v0) -/
def from_bvi_bvi_exp : bvi.exp → cv
  | bvi.Var v0 => cv.Pair (cv.Num 0) (cv.Num v0)
  | bvi.If v0 v1 v2 =>
    cv.Pair (cv.Num 1) (cv.Pair (from_bvi_bvi_exp v0) (cv.Pair (from_bvi_bvi_exp v1) (from_bvi_bvi_exp v2)))
  | bvi.Let v0 v1 => cv.Pair (cv.Num 2) (cv.Pair (from_list from_bvi_bvi_exp v0) (from_bvi_bvi_exp v1))
  | bvi.Raise v0 => cv.Pair (cv.Num 3) (from_bvi_bvi_exp v0)
  | bvi.Tick v0 => cv.Pair (cv.Num 4) (from_bvi_bvi_exp v0)
  | bvi.Call v0 v1 v2 v3 =>
    cv.Pair (cv.Num 5)
      (cv.Pair (cv.Num v0)
        (cv.Pair (from_option cv.Num v1) (cv.Pair (from_list from_bvi_bvi_exp v2) (from_option from_bvi_bvi_exp v3))))
  | bvi.Force v0 v1 => cv.Pair (cv.Num 6) (cv.Pair (cv.Num v0) (cv.Num v1))
  | bvi.Op v0 v1 =>
    cv.Pair (cv.Num 7) (cv.Pair (from_closLang_closLang_op v0) (from_list from_bvi_bvi_exp v1))
  | LetCall v0 v1 v2 v3 v4 =>
    cv.Pair (cv.Num 8)
      (cv.Pair (cv.Num v0)
        (cv.Pair (cv.Num v1) (cv.Pair (cv.Num v2) (cv.Pair (from_list from_bvi_bvi_exp v3) (from_bvi_bvi_exp v4)))))
  | bvi.Return v0 => cv.Pair (cv.Num 9) (from_list from_bvi_bvi_exp v0)

/- HOL4: ∀cv_x_v.
    cv_OPTION_MAP_FST_SND cv_x_v = cv_if (cv_ispair cv_x_v) (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_OPTION_MAP_FST_SND (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_x_v))) (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_Var_local_None_CONS_implod cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 3) (cv_fst cv_x_v)))
         (cv_MAP_Var_local_None_CONS_implod (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_Var_local_None_CONS_implod (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 3) (cv_fst cv_x_v)))
      (cv_MAP_Var_local_None_CONS_implod (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: (∀v0 v1 v2 v3.
     from_backend_common_backend_common_tra (SourceLoc v0 v1 v2 v3) =
     cv$Pair (cv$Num 0) (cv$Pair (cv$Num v0) (cv$Pair (cv$Num v1) (cv$Pair (cv$Num v2) (cv$Num v3))))) ∧
  (∀v0 v1.
     from_backend_common_backend_common_tra (v0 ▷ v1) =
     cv$Pair (cv$Num 1) (cv$Pair (from_backend_common_backend_common_tra v0) (cv$Num v1))) ∧
  (∀v0 v1.
     from_backend_common_backend_common_tra (Union v0 v1) =
     cv$Pair (cv$Num 2)
       (cv$Pair (from_backend_common_backend_common_tra v0) (from_backend_common_backend_common_tra v1))) ∧
  from_backend_common_backend_common_tra None = cv$Num 3 -/
def from_backend_common_backend_common_tra : tra → cv
  | SourceLoc v0 v1 v2 v3 =>
    cv.Pair (cv.Num 0) (cv.Pair (cv.Num v0) (cv.Pair (cv.Num v1) (cv.Pair (cv.Num v2) (cv.Num v3))))
  | backend_common.Cons v0 v1 =>
    cv.Pair (cv.Num 1) (cv.Pair (from_backend_common_backend_common_tra v0) (cv.Num v1))
  | backend_common.Union v0 v1 =>
    cv.Pair (cv.Num 2) (cv.Pair (from_backend_common_backend_common_tra v0) (from_backend_common_backend_common_tra v1))
  | backend_common.None => cv.Num 3

/- HOL4: (∀v0. from_flatLang_flatLang_op (Src v0) = cv$Pair (cv$Num 0) (from_ast_ast_op v0)) ∧
  (∀v0. from_flatLang_flatLang_op (GlobalVarAlloc v0) = cv$Pair (cv$Num 1) (cv$Num v0)) ∧
  (∀v0. from_flatLang_flatLang_op (GlobalVarInit v0) = cv$Pair (cv$Num 2) (cv$Num v0)) ∧
  (∀v0. from_flatLang_flatLang_op (GlobalVarLookup v0) = cv$Pair (cv$Num 3) (cv$Num v0)) ∧
  (∀v0 v1. from_flatLang_flatLang_op (TagLenEq v0 v1) = cv$Pair (cv$Num 4) (cv$Pair (cv$Num v0) (cv$Num v1))) ∧
  (∀v0. from_flatLang_flatLang_op (LenEq v0) = cv$Pair (cv$Num 5) (cv$Num v0)) ∧
  (∀v0. from_flatLang_flatLang_op (El v0) = cv$Pair (cv$Num 6) (cv$Num v0)) ∧ from_flatLang_flatLang_op Id = cv$Num 7 -/
def from_flatLang_flatLang_op : flatLang.op → cv
  | Src v0 => cv.Pair (cv.Num 0) (from_ast_ast_op v0)
  | GlobalVarAlloc v0 => cv.Pair (cv.Num 1) (cv.Num v0)
  | GlobalVarInit v0 => cv.Pair (cv.Num 2) (cv.Num v0)
  | GlobalVarLookup v0 => cv.Pair (cv.Num 3) (cv.Num v0)
  | flatLang.TagLenEq v0 v1 => cv.Pair (cv.Num 4) (cv.Pair (cv.Num v0) (cv.Num v1))
  | flatLang.LenEq v0 => cv.Pair (cv.Num 5) (cv.Num v0)
  | flatLang.El v0 => cv.Pair (cv.Num 6) (cv.Num v0)
  | flatLang.Id => cv.Num 7

/- HOL4: from_flatLang_flatLang_pat Pany = cv$Num 0 ∧
  from_flatLang_flatLang_pat (Pvar v0) = cv$Pair (cv$Num 1) (from_mlstring_mlstring_mlstring v0) ∧
  from_flatLang_flatLang_pat (Plit v0) = cv$Pair (cv$Num 2) (from_ast_ast_lit v0) ∧
  from_flatLang_flatLang_pat (Pcon v0 v1) =
  cv$Pair (cv$Num 3)
    (cv$Pair (from_option (from_pair cv$Num (from_option (from_pair cv$Num (from_list (from_pair cv$Num cv$Num))))) v0)
       (from_list from_flatLang_flatLang_pat v1)) ∧
  from_flatLang_flatLang_pat (Pas v0 v1) =
  cv$Pair (cv$Num 4) (cv$Pair (from_flatLang_flatLang_pat v0) (from_mlstring_mlstring_mlstring v1)) ∧
  from_flatLang_flatLang_pat (Pref v0) = cv$Pair (cv$Num 5) (from_flatLang_flatLang_pat v0) -/
def from_flatLang_flatLang_pat : flatLang.pat → cv
  | Pany => cv.Num 0
  | Pvar v0 => cv.Pair (cv.Num 1) (from_mlstring_mlstring_mlstring v0)
  | Plit v0 => cv.Pair (cv.Num 2) (from_ast_ast_lit v0)
  | Pcon v0 v1 =>
    cv.Pair (cv.Num 3)
      (cv.Pair (from_option (from_pair cv.Num (from_option (from_pair cv.Num (from_list (from_pair cv.Num cv.Num))))) v0)
        (from_list from_flatLang_flatLang_pat v1))
  | Pas v0 v1 =>
    cv.Pair (cv.Num 4) (cv.Pair (from_flatLang_flatLang_pat v0) (from_mlstring_mlstring_mlstring v1))
  | Pref v0 => cv.Pair (cv.Num 5) (from_flatLang_flatLang_pat v0)

/- HOL4: from_flatLang_flatLang_exp (Raise v0 v1) =
  cv$Pair (cv$Num 0) (cv$Pair (from_backend_common_backend_common_tra v0) (from_flatLang_flatLang_exp v1)) ∧
  from_flatLang_flatLang_exp (Handle v0 v1 v2) =
  cv$Pair (cv$Num 1)
    (cv$Pair (from_backend_common_backend_common_tra v0)
       (cv$Pair (from_flatLang_flatLang_exp v1)
          (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) v2))) ∧
  from_flatLang_flatLang_exp (Lit v0 v1) =
  cv$Pair (cv$Num 2) (cv$Pair (from_backend_common_backend_common_tra v0) (from_ast_ast_lit v1)) ∧
  from_flatLang_flatLang_exp (Con v0 v1 v2) =
  cv$Pair (cv$Num 3)
    (cv$Pair (from_backend_common_backend_common_tra v0)
       (cv$Pair (from_option (from_pair cv$Num (from_option cv$Num)) v1) (from_list from_flatLang_flatLang_exp v2))) ∧
  from_flatLang_flatLang_exp (Var_local v0 v1) =
  cv$Pair (cv$Num 4) (cv$Pair (from_backend_common_backend_common_tra v0) (from_mlstring_mlstring_mlstring v1)) ∧
  from_flatLang_flatLang_exp (Fun v0 v1 v2) =
  cv$Pair (cv$Num 5)
    (cv$Pair (from_mlstring_mlstring_mlstring v0)
       (cv$Pair (from_mlstring_mlstring_mlstring v1) (from_flatLang_flatLang_exp v2))) ∧
  from_flatLang_flatLang_exp (App v0 v1 v2) =
  cv$Pair (cv$Num 6)
    (cv$Pair (from_backend_common_backend_common_tra v0)
       (cv$Pair (from_flatLang_flatLang_op v1) (from_list from_flatLang_flatLang_exp v2))) ∧
  from_flatLang_flatLang_exp (If v0 v1 v2 v3) =
  cv$Pair (cv$Num 7)
    (cv$Pair (from_backend_common_backend_common_tra v0)
       (cv$Pair (from_flatLang_flatLang_exp v1)
          (cv$Pair (from_flatLang_flatLang_exp v2) (from_flatLang_flatLang_exp v3)))) ∧
  from_flatLang_flatLang_exp (Mat v0 v1 v2) =
  cv$Pair (cv$Num 8)
    (cv$Pair (from_backend_common_backend_common_tra v0)
       (cv$Pair (from_flatLang_flatLang_exp v1)
          (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) v2))) ∧
  from_flatLang_flatLang_exp (Let v0 v1 v2 v3) =
  cv$Pair (cv$Num 9)
    (cv$Pair (from_backend_common_backend_common_tra v0)
       (cv$Pair (from_option from_mlstring_mlstring_mlstring v1)
          (cv$Pair (from_flatLang_flatLang_exp v2) (from_flatLang_flatLang_exp v3)))) ∧
  from_flatLang_flatLang_exp (Letrec v0 v1 v2) =
  cv$Pair (cv$Num 10)
    (cv$Pair (from_mlstring_mlstring_mlstring v0)
       (cv$Pair
          (from_list
             (from_pair from_mlstring_mlstring_mlstring
                (from_pair from_mlstring_mlstring_mlstring from_flatLang_flatLang_exp)) v1)
          (from_flatLang_flatLang_exp v2))) ∧
  from_flatLang_flatLang_exp (Tick v0 v1) =
  cv$Pair (cv$Num 11) (cv$Pair (from_backend_common_backend_common_tra v0) (from_flatLang_flatLang_exp v1)) -/
def from_flatLang_flatLang_exp : flatLang.exp → cv
  | flatLang.Raise v0 v1 =>
    cv.Pair (cv.Num 0) (cv.Pair (from_backend_common_backend_common_tra v0) (from_flatLang_flatLang_exp v1))
  | flatLang.Handle v0 v1 v2 =>
    cv.Pair (cv.Num 1)
      (cv.Pair (from_backend_common_backend_common_tra v0)
        (cv.Pair (from_flatLang_flatLang_exp v1)
          (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) v2)))
  | flatLang.Lit v0 v1 =>
    cv.Pair (cv.Num 2) (cv.Pair (from_backend_common_backend_common_tra v0) (from_ast_ast_lit v1))
  | flatLang.Con v0 v1 v2 =>
    cv.Pair (cv.Num 3)
      (cv.Pair (from_backend_common_backend_common_tra v0)
        (cv.Pair (from_option (from_pair cv.Num (from_option cv.Num)) v1) (from_list from_flatLang_flatLang_exp v2)))
  | Var_local v0 v1 =>
    cv.Pair (cv.Num 4) (cv.Pair (from_backend_common_backend_common_tra v0) (from_mlstring_mlstring_mlstring v1))
  | Fun v0 v1 v2 =>
    cv.Pair (cv.Num 5)
      (cv.Pair (from_mlstring_mlstring_mlstring v0)
        (cv.Pair (from_mlstring_mlstring_mlstring v1) (from_flatLang_flatLang_exp v2)))
  | flatLang.App v0 v1 v2 =>
    cv.Pair (cv.Num 6)
      (cv.Pair (from_backend_common_backend_common_tra v0)
        (cv.Pair (from_flatLang_flatLang_op v1) (from_list from_flatLang_flatLang_exp v2)))
  | flatLang.If v0 v1 v2 v3 =>
    cv.Pair (cv.Num 7)
      (cv.Pair (from_backend_common_backend_common_tra v0)
        (cv.Pair (from_flatLang_flatLang_exp v1)
          (cv.Pair (from_flatLang_flatLang_exp v2) (from_flatLang_flatLang_exp v3))))
  | Mat v0 v1 v2 =>
    cv.Pair (cv.Num 8)
      (cv.Pair (from_backend_common_backend_common_tra v0)
        (cv.Pair (from_flatLang_flatLang_exp v1)
          (from_list (from_pair from_flatLang_flatLang_pat from_flatLang_flatLang_exp) v2)))
  | flatLang.Let v0 v1 v2 v3 =>
    cv.Pair (cv.Num 9)
      (cv.Pair (from_backend_common_backend_common_tra v0)
        (cv.Pair (from_option from_mlstring_mlstring_mlstring v1)
          (cv.Pair (from_flatLang_flatLang_exp v2) (from_flatLang_flatLang_exp v3))))
  | flatLang.Letrec v0 v1 v2 =>
    cv.Pair (cv.Num 10)
      (cv.Pair (from_mlstring_mlstring_mlstring v0)
        (cv.Pair
          (from_list
            (from_pair from_mlstring_mlstring_mlstring
              (from_pair from_mlstring_mlstring_mlstring from_flatLang_flatLang_exp))
            v1)
          (from_flatLang_flatLang_exp v2)))
  | flatLang.Tick v0 v1 =>
    cv.Pair (cv.Num 11) (cv.Pair (from_backend_common_backend_common_tra v0) (from_flatLang_flatLang_exp v1))

/- HOL4: ∀cv_x_v.
    cv_MAP_Var cv_x_v =
    cv_if (cv_ispair cv_x_v) (cv$Pair (cv$Pair (cv$Num 0) (cv_fst cv_x_v)) (cv_MAP_Var (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_Var (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv.Pair (cv.Pair (cv.Num 0) (cv_fst cv_x_v)) (cv_MAP_Var (cv_snd cv_x_v))) (cv.Num 0)

/- HOL4: from_bvl_bvl_exp (Var v0) = cv$Pair (cv$Num 0) (cv$Num v0) ∧
  from_bvl_bvl_exp (If v0 v1 v2) =
  cv$Pair (cv$Num 1) (cv$Pair (from_bvl_bvl_exp v0) (cv$Pair (from_bvl_bvl_exp v1) (from_bvl_bvl_exp v2))) ∧
  from_bvl_bvl_exp (Let v0 v1) = cv$Pair (cv$Num 2) (cv$Pair (from_list from_bvl_bvl_exp v0) (from_bvl_bvl_exp v1)) ∧
  from_bvl_bvl_exp (Raise v0) = cv$Pair (cv$Num 3) (from_bvl_bvl_exp v0) ∧
  from_bvl_bvl_exp (Handle v0 v1) = cv$Pair (cv$Num 4) (cv$Pair (from_bvl_bvl_exp v0) (from_bvl_bvl_exp v1)) ∧
  from_bvl_bvl_exp (Tick v0) = cv$Pair (cv$Num 5) (from_bvl_bvl_exp v0) ∧
  from_bvl_bvl_exp (Call v0 v1 v2) =
  cv$Pair (cv$Num 6) (cv$Pair (cv$Num v0) (cv$Pair (from_option cv$Num v1) (from_list from_bvl_bvl_exp v2))) ∧
  from_bvl_bvl_exp (Force v0 v1) = cv$Pair (cv$Num 7) (cv$Pair (cv$Num v0) (cv$Num v1)) ∧
  from_bvl_bvl_exp (Op v0 v1) =
  cv$Pair (cv$Num 8) (cv$Pair (from_closLang_closLang_op v0) (from_list from_bvl_bvl_exp v1)) -/
def from_bvl_bvl_exp : bvl.exp → cv
  | bvl.Var v0 => cv.Pair (cv.Num 0) (cv.Num v0)
  | bvl.If v0 v1 v2 =>
    cv.Pair (cv.Num 1) (cv.Pair (from_bvl_bvl_exp v0) (cv.Pair (from_bvl_bvl_exp v1) (from_bvl_bvl_exp v2)))
  | bvl.Let v0 v1 => cv.Pair (cv.Num 2) (cv.Pair (from_list from_bvl_bvl_exp v0) (from_bvl_bvl_exp v1))
  | bvl.Raise v0 => cv.Pair (cv.Num 3) (from_bvl_bvl_exp v0)
  | bvl.Handle v0 v1 => cv.Pair (cv.Num 4) (cv.Pair (from_bvl_bvl_exp v0) (from_bvl_bvl_exp v1))
  | bvl.Tick v0 => cv.Pair (cv.Num 5) (from_bvl_bvl_exp v0)
  | bvl.Call v0 v1 v2 =>
    cv.Pair (cv.Num 6) (cv.Pair (cv.Num v0) (cv.Pair (from_option cv.Num v1) (from_list from_bvl_bvl_exp v2)))
  | bvl.Force v0 v1 => cv.Pair (cv.Num 7) (cv.Pair (cv.Num v0) (cv.Num v1))
  | bvl.Op v0 v1 =>
    cv.Pair (cv.Num 8) (cv.Pair (from_closLang_closLang_op v0) (from_list from_bvl_bvl_exp v1))

/- HOL4: ∀cv_x_v.
    cv_MAP_UNCURRY_lam_UNCURRY_lam_la cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (let
            cv0 = cv_fst (cv_snd (cv_fst cv_x_v))
          in
            cv_if (cv_ispair cv0)
              (cv$Pair (cv_fst (cv_fst cv_x_v))
                 (cv$Pair (cv_fst cv0)
                    (cv$Pair (cv_snd cv0) (cv$Pair (cv_snd (cv_snd (cv_fst cv_x_v))) (cv$Pair (cv$Num 1) (cv$Num 0))))))
              (cv$Num 0)) (cv_MAP_UNCURRY_lam_UNCURRY_lam_la (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_UNCURRY_lam_UNCURRY_lam_la (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (let cv0 := cv_fst (cv_snd (cv_fst cv_x_v));
      cv_if (cv_ispair cv0)
        (cv.Pair (cv_fst (cv_fst cv_x_v))
          (cv.Pair (cv_fst cv0)
            (cv.Pair (cv_snd cv0) (cv.Pair (cv_snd (cv_snd (cv_fst cv_x_v))) (cv.Pair (cv.Num 1) (cv.Num 0))))))
        (cv.Num 0))
      (cv_MAP_UNCURRY_lam_UNCURRY_lam_la (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: from_backend_common_backend_common_annotation MustInline = cv$Num 0 ∧
  from_backend_common_backend_common_annotation Stub = cv$Num 1 ∧
  from_backend_common_backend_common_annotation BVI_Worker = cv$Num 2 -/
def from_backend_common_backend_common_annotation : annotation → cv
  | MustInline => cv.Num 0
  | Stub => cv.Num 1
  | BVI_Worker => cv.Num 2

/- HOL4: ∀v0 v1.
    from_backend_common_backend_common_metadata (Metadata v0 v1) =
    cv$Pair (from_mlstring_mlstring_mlstring v0) (from_list from_backend_common_backend_common_annotation v1) -/
def from_backend_common_backend_common_metadata : metadata → cv
  | Metadata v0 v1 =>
    cv.Pair (from_mlstring_mlstring_mlstring v0) (from_list from_backend_common_backend_common_annotation v1)

/- HOL4: ∀cv_s. cv_presLang_string_imp cv_s = cv$Pair (cv$Num 1) cv_s -/
def cv_presLang_string_imp (cv_s : cv) : cv := cv.Pair (cv.Num 1) cv_s

/- HOL4: ∀cv_x_v.
    cv_MAP_string_imp_num_to_varn_lis cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_presLang_string_imp (cv_fst cv_x_v)) (cv_MAP_string_imp_num_to_varn_lis (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_string_imp_num_to_varn_lis (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv_presLang_string_imp (cv_fst cv_x_v)) (cv_MAP_string_imp_num_to_varn_lis (cv_snd cv_x_v))) (cv.Num 0)

/- HOL4: from_displayLang_displayLang_sExp (Item v0 v1 v2) =
  cv$Pair (cv$Num 0)
    (cv$Pair (from_option from_backend_common_backend_common_tra v0)
       (cv$Pair (from_mlstring_mlstring_mlstring v1) (from_list from_displayLang_displayLang_sExp v2))) ∧
  from_displayLang_displayLang_sExp (String v0) = cv$Pair (cv$Num 1) (from_mlstring_mlstring_mlstring v0) ∧
  from_displayLang_displayLang_sExp (Tuple v0) = cv$Pair (cv$Num 2) (from_list from_displayLang_displayLang_sExp v0) ∧
  from_displayLang_displayLang_sExp (List v0) = cv$Pair (cv$Num 3) (from_list from_displayLang_displayLang_sExp v0) -/
def from_displayLang_displayLang_sExp : sExp → cv
  | Item v0 v1 v2 =>
    cv.Pair (cv.Num 0)
      (cv.Pair (from_option from_backend_common_backend_common_tra v0)
        (cv.Pair (from_mlstring_mlstring_mlstring v1) (from_list from_displayLang_displayLang_sExp v2)))
  | displayLang.String v0 => cv.Pair (cv.Num 1) (from_mlstring_mlstring_mlstring v0)
  | displayLang.Tuple v0 => cv.Pair (cv.Num 2) (from_list from_displayLang_displayLang_sExp v0)
  | displayLang.List v0 => cv.Pair (cv.Num 3) (from_list from_displayLang_displayLang_sExp v0)

/- HOL4: ∀cv_x_v.
    cv_MAP_String cv_x_v =
    cv_if (cv_ispair cv_x_v) (cv$Pair (cv$Pair (cv$Num 1) (cv_fst cv_x_v)) (cv_MAP_String (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_String (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv.Pair (cv.Pair (cv.Num 1) (cv_fst cv_x_v)) (cv_MAP_String (cv_snd cv_x_v))) (cv.Num 0)

/- HOL4: ∀cv_tag.
    cv_backend_common_is_exn_tag cv_tag =
    cv_if (cv_sub (cv$Num 1) (cv_lt cv_tag (cv$Num 10))) (cv_eq (cv_mod cv_tag (cv$Num 2)) (cv$Num 0)) (cv$Num 0) -/
def cv_backend_common_is_exn_tag (cv_tag : cv) : cv :=
  cv_if (cv_sub (cv.Num 1) (cv_lt cv_tag (cv.Num 10))) (cv_eq (cv_mod cv_tag (cv.Num 2)) (cv.Num 0)) (cv.Num 0)

/- HOL4: ∀cv_n cv_acc.
    cv_num_size_acc cv_n cv_acc =
    cv_if (cv_lt cv_n (cv_exp (cv$Num 2) (cv$Num 32))) (cv_add cv_acc (cv$Num 2))
      (cv_num_size_acc (cv_div cv_n (cv_exp (cv$Num 2) (cv$Num 32))) (cv_add cv_acc (cv$Num 1))) -/
def cv_num_size_acc (cv_n : cv) (cv_acc : cv) : cv :=
  cv_if (cv_lt cv_n (cv_exp (cv.Num 2) (cv.Num 32))) (cv_add cv_acc (cv.Num 2))
    (cv_num_size_acc (cv_div cv_n (cv_exp (cv.Num 2) (cv.Num 32))) (cv_add cv_acc (cv.Num 1)))

/- HOL4: ∀cv_n. cv_data_space_num_size cv_n = cv_num_size_acc cv_n (cv$Num 0) -/
def cv_data_space_num_size (cv_n : cv) : cv := cv_num_size_acc cv_n (cv.Num 0)

/- HOL4: ∀cv_n. cv_integer_ABS cv_n = cv_if (cv_int_lt cv_n (cv$Num 0)) (cv_int_neg cv_n) cv_n -/
def cv_integer_ABS (cv_n : cv) : cv := cv_if (cv_int_lt cv_n (cv.Num 0)) (cv_int_neg cv_n) cv_n

/- HOL4: ∀cv_v.
    cv_data_space_part_space_req cv_v =
    cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Num 3)
         (cv_add (cv_div (cv_mlstring_strlen (cv_snd cv_v)) (cv$Num 4)) (cv$Num 2)))
      (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
         (cv_if (cv_lt (cv_abs (cv_integer_ABS (cv_snd cv_v))) (cv_exp (cv$Num 2) (cv$Num 29))) (cv$Num 0)
            (cv_data_space_num_size (cv_abs (cv_integer_ABS (cv_snd cv_v)))))
         (cv_if (cv_ispair cv_v)
            (let
               cv0 = cv_LENGTH (cv_snd (cv_snd cv_v))
             in
               cv_if
                 (cv_if (cv_eq cv0 (cv$Num 0)) (cv_sub (cv$Num 1) (cv_backend_common_is_exn_tag (cv_fst (cv_snd cv_v))))
                    (cv$Num 0)) (cv$Num 0) (cv_add cv0 (cv$Num 1))) (cv$Num 0))) -/
def cv_data_space_part_space_req (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Num 3)
      (cv_add (cv_div (cv_mlstring_strlen (cv_snd cv_v)) (cv.Num 4)) (cv.Num 2)))
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
      (cv_if (cv_lt (cv_abs (cv_integer_ABS (cv_snd cv_v))) (cv_exp (cv.Num 2) (cv.Num 29))) (cv.Num 0)
        (cv_data_space_num_size (cv_abs (cv_integer_ABS (cv_snd cv_v)))))
      (cv_if (cv_ispair cv_v)
        (let cv0 := cv_LENGTH (cv_snd (cv_snd cv_v));
        cv_if
          (cv_if (cv_eq cv0 (cv.Num 0)) (cv_sub (cv.Num 1) (cv_backend_common_is_exn_tag (cv_fst (cv_snd cv_v))))
            (cv.Num 0))
          (cv.Num 0) (cv_add cv0 (cv.Num 1)))
        (cv.Num 0)))

/- HOL4: ∀cv_x_v.
    cv_MAP_part_space_req cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_data_space_part_space_req (cv_fst cv_x_v)) (cv_MAP_part_space_req (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_part_space_req (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv_data_space_part_space_req (cv_fst cv_x_v)) (cv_MAP_part_space_req (cv_snd cv_x_v))) (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_ORD_explode cv_x_v =
    cv_if (cv_ispair cv_x_v) (cv$Pair (cv_fst cv_x_v) (cv_MAP_ORD_explode (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_ORD_explode (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv.Pair (cv_fst cv_x_v) (cv_MAP_ORD_explode (cv_snd cv_x_v))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_bvl_const_delete_var cv_v =
    cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
               (cv$Pair (cv$Num 8) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
               (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
            (cv$Pair (cv$Num 6)
               (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
         (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv$Pair (cv$Num 5) (cv_snd cv_v))
            (cv$Pair (cv$Num 4) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Pair (cv$Num 3) (cv_snd cv_v))
            (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
            (cv_if (cv_ispair cv_v)
               (cv$Pair (cv$Num 8) (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0))) (cv$Num 0)))) -/
def cv_bvl_const_delete_var (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
          (cv.Pair (cv.Num 8) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
          (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
        (cv.Pair (cv.Num 6)
          (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv.Pair (cv.Num 5) (cv_snd cv_v))
        (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Pair (cv.Num 3) (cv_snd cv_v))
        (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
        (cv_if (cv_ispair cv_v)
          (cv.Pair (cv.Num 8) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0))) (cv.Num 0))))

/- HOL4: ∀cv_x_v.
    cv_MAP_delete_var cv_x_v =
    cv_if (cv_ispair cv_x_v) (cv$Pair (cv_bvl_const_delete_var (cv_fst cv_x_v)) (cv_MAP_delete_var (cv_snd cv_x_v)))
      (cv$Num 0) -/
def cv_MAP_delete_var (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv.Pair (cv_bvl_const_delete_var (cv_fst cv_x_v)) (cv_MAP_delete_var (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_b. cv_backend_common_bool_to_tag cv_b = cv_if cv_b (cv$Num 1) (cv$Num 0) -/
def cv_backend_common_bool_to_tag (cv_b : cv) : cv := cv_if cv_b (cv.Num 1) (cv.Num 0)

/- HOL4: ∀cv_b.
    cv_bvl_Bool cv_b =
    cv$Pair (cv$Num 8)
      (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv_backend_common_bool_to_tag cv_b))) (cv$Num 0)) -/
def cv_bvl_Bool (cv_b : cv) : cv :=
  cv.Pair (cv.Num 8) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv_backend_common_bool_to_tag cv_b))) (cv.Num 0))

/- HOL4: ∀cv_v.
    cv_bvl_const_dest_EqualInt cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv$Num 0)
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 10) (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_snd cv_v)))
                           (cv_if (cv_lt (cv$Num 16) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                              (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0)
                                 (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_v))))
                                    (cv$Pair (cv$Num 1) (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)))) (cv$Num 0))
                        (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))) (cv$Num 0)) (cv$Num 0) -/
def cv_bvl_const_dest_EqualInt (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v)) (cv.Num 0)
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv.Num 0)
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 10) (cv_fst (cv_snd cv_v)))
                (cv_if (cv_lt (cv.Num 12) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv.Num 16) (cv_fst (cv_snd cv_v))) (cv.Num 0)
                    (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 0)
                      (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv.Num 1) (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_bvl_const_dest_simple cv_v =
    cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
               (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst (cv_snd cv_v)))) (cv$Num 0)
                     (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_snd cv_v))))
                        (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_snd cv_v)))) (cv$Num 0)
                           (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
                              (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))) (cv$Num 0)
                                 (cv_if (cv_NULL (cv_snd (cv_snd cv_v)))
                                    (cv$Pair (cv$Num 1) (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))) (cv$Num 0)))
                              (cv$Num 0))) (cv$Num 0))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_bvl_const_dest_simple (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
          (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_snd cv_v)))) (cv.Num 0)
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_snd cv_v))))
                (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_snd cv_v)))) (cv.Num 0)
                  (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
                    (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))) (cv.Num 0)
                      (cv_if (cv_NULL (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv.Num 1) (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))) (cv.Num 0)))
                    (cv.Num 0)))
                (cv.Num 0)))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_op cv_x.
    cv_bvl_const_SmartOp1 cv_op cv_x =
    (let
       cv0 = cv_bvl_const_dest_EqualInt cv_op
     in
       cv_if (cv_ispair cv0)
         (let
            cv1 = cv_bvl_const_dest_simple cv_x
          in
            cv_if (cv_ispair cv1) (cv_bvl_Bool (cv_eq (cv_snd cv1) (cv_snd cv0)))
              (cv$Pair (cv$Num 8) (cv$Pair cv_op (cv$Pair cv_x (cv$Num 0)))))
         (cv$Pair (cv$Num 8) (cv$Pair cv_op (cv$Pair cv_x (cv$Num 0))))) -/
def cv_bvl_const_SmartOp1 (cv_op : cv) (cv_x : cv) : cv :=
  let cv0 := cv_bvl_const_dest_EqualInt cv_op;
  cv_if (cv_ispair cv0)
    (let cv1 := cv_bvl_const_dest_simple cv_x;
    cv_if (cv_ispair cv1) (cv_bvl_Bool (cv_eq (cv_snd cv1) (cv_snd cv0)))
      (cv.Pair (cv.Num 8) (cv.Pair cv_op (cv.Pair cv_x (cv.Num 0)))))
    (cv.Pair (cv.Num 8) (cv.Pair cv_op (cv.Pair cv_x (cv.Num 0))))

/- HOL4: ∀cv_exp.
    cv_bvl_const_case_op_const cv_exp =
    cv_if (cv_lt (cv$Num 3) (cv_fst cv_exp))
      (cv_if (cv_lt (cv$Num 5) (cv_fst cv_exp))
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_exp))
            (cv_if (cv_lt (cv$Num 7) (cv_fst cv_exp))
               (cv_if (cv_ispair (cv_snd (cv_snd cv_exp)))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_exp))))
                     (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_exp))))))
                        (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_exp))))))
                           (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_exp))))))
                              (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_exp))))))
                                 (cv_if (cv_ispair (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_exp)))))))
                                    (cv_if
                                       (cv_lt (cv$Num 3)
                                          (cv_fst (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_exp))))))))
                                       (cv$Num 0)
                                       (cv_if
                                          (cv_lt (cv$Num 1)
                                             (cv_fst (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_exp))))))))
                                          (cv_if
                                             (cv_lt (cv$Num 2)
                                                (cv_fst (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_exp))))))))
                                             (cv$Num 0)
                                             (cv_if
                                                (cv_ispair
                                                   (cv_snd (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_exp))))))))
                                                (cv_if
                                                   (cv_lt (cv$Num 0)
                                                      (cv_fst
                                                         (cv_snd
                                                            (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_exp)))))))))
                                                   (cv$Num 0)
                                                   (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_exp)))))
                                                      (cv$Num 0)
                                                      (cv_if
                                                         (cv_NULL
                                                            (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_exp)))))))
                                                         (cv$Pair (cv$Num 1)
                                                            (cv$Pair (cv_fst (cv_snd cv_exp))
                                                               (cv$Pair (cv_fst (cv_snd (cv_snd cv_exp)))
                                                                  (cv_snd
                                                                     (cv_snd
                                                                        (cv_fst
                                                                           (cv_snd
                                                                              (cv_fst (cv_snd (cv_snd (cv_snd cv_exp)))))))))))
                                                         (cv$Num 0)))) (cv$Num 0))) (cv$Num 0))) (cv$Num 0)) (cv$Num 0))
                              (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
         (cv$Num 0)) (cv$Num 0) -/
def cv_bvl_const_case_op_const (cv_exp : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) (cv_fst cv_exp))
    (cv_if (cv_lt (cv.Num 5) (cv_fst cv_exp))
      (cv_if (cv_lt (cv.Num 6) (cv_fst cv_exp))
        (cv_if (cv_lt (cv.Num 7) (cv_fst cv_exp))
          (cv_if (cv_ispair (cv_snd (cv_snd cv_exp)))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_exp))))
              (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_exp))))))
                (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_exp))))))
                  (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_exp))))))
                    (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_exp))))))
                      (cv_if (cv_ispair (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_exp)))))))
                        (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_exp))))))))
                          (cv.Num 0)
                          (cv_if
                            (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_exp))))))))
                            (cv_if
                              (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_exp))))))))
                              (cv.Num 0)
                              (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_exp))))))))
                                (cv_if
                                  (cv_lt (cv.Num 0)
                                    (cv_fst (cv_snd (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_exp)))))))))
                                  (cv.Num 0)
                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_exp))))) (cv.Num 0)
                                    (cv_if (cv_NULL (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_exp)))))))
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair (cv_fst (cv_snd cv_exp))
                                          (cv.Pair (cv_fst (cv_snd (cv_snd cv_exp)))
                                            (cv_snd
                                              (cv_snd (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_exp)))))))))))
                                      (cv.Num 0))))
                                (cv.Num 0)))
                            (cv.Num 0)))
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

/- HOL4: ∀cv_x1 cv_c2.
    cv_mk_add_const cv_x1 cv_c2 =
    cv_if (cv_eq cv_c2 (cv$Num 0)) cv_x1
      (cv$Pair (cv$Num 8)
         (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 1))
            (cv$Pair cv_x1
               (cv$Pair (cv$Pair (cv$Num 8) (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) cv_c2)) (cv$Num 0)))
                  (cv$Num 0))))) -/
def cv_mk_add_const (cv_x1 : cv) (cv_c2 : cv) : cv :=
  cv_if (cv_eq cv_c2 (cv.Num 0)) cv_x1
    (cv.Pair (cv.Num 8)
      (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 1))
        (cv.Pair cv_x1
          (cv.Pair (cv.Pair (cv.Num 8) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) cv_c2)) (cv.Num 0)))
            (cv.Num 0)))))

/- HOL4: ∀cv_v.
    cv_bvl_const_SmartOp2 cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (let
            cv0 =
              cv$Pair (cv$Num 8)
                (cv$Pair (cv_fst cv_v) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_snd (cv_snd cv_v)) (cv$Num 0))))
          in
            cv_if (cv_eq (cv_fst cv_v) (cv$Pair (cv$Num 2) (cv$Num 1)))
              (let
                 cv1 =
                   cv$Pair (cv$Num 8)
                     (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 1))
                        (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_snd (cv_snd cv_v)) (cv$Num 0))));
                 cv2 = cv_bvl_const_dest_simple (cv_snd (cv_snd cv_v))
               in
                 cv_if (cv_ispair cv2)
                   (let
                      cv3 = cv_bvl_const_case_op_const (cv_fst (cv_snd cv_v))
                    in
                      cv_if (cv_ispair cv3)
                        (cv_if (cv_ispair (cv_snd cv3))
                           (cv_if (cv_ispair (cv_snd (cv_snd cv3)))
                              (cv_if (cv_eq (cv_fst (cv_snd cv3)) (cv$Pair (cv$Num 2) (cv$Num 1)))
                                 (cv_mk_add_const (cv_fst (cv_snd (cv_snd cv3)))
                                    (cv_int_add (cv_snd cv2) (cv_snd (cv_snd (cv_snd cv3)))))
                                 (cv_if (cv_eq (cv_fst (cv_snd cv3)) (cv$Pair (cv$Num 2) (cv$Num 2)))
                                    (cv$Pair (cv$Num 8)
                                       (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 2))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd cv3)))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 8)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Num 0)
                                                            (cv_int_add (cv_snd cv2) (cv_snd (cv_snd (cv_snd cv3))))))
                                                      (cv$Num 0))) (cv$Num 0))))) cv1)) (cv$Num 0)) (cv$Num 0))
                        (let
                           cv4 = cv_bvl_const_dest_simple (cv_fst (cv_snd cv_v))
                         in
                           cv_if (cv_ispair cv4)
                             (cv$Pair (cv$Num 8)
                                (cv$Pair
                                   (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv_int_add (cv_snd cv2) (cv_snd cv4))))
                                   (cv$Num 0))) (cv_mk_add_const (cv_fst (cv_snd cv_v)) (cv_snd cv2))))
                   (let
                      cv3 = cv_bvl_const_case_op_const (cv_fst (cv_snd cv_v))
                    in
                      cv_if (cv_ispair cv3)
                        (let
                           cv4 = cv_bvl_const_case_op_const (cv_snd (cv_snd cv_v))
                         in
                           cv_if (cv_ispair cv4)
                             (cv_if (cv_ispair (cv_snd cv4))
                                (cv_if (cv_ispair (cv_snd (cv_snd cv4)))
                                   (cv_if (cv_ispair (cv_snd cv3))
                                      (cv_if (cv_ispair (cv_snd (cv_snd cv3)))
                                         (cv_if
                                            (cv_if (cv_eq (cv_fst (cv_snd cv3)) (cv$Pair (cv$Num 2) (cv$Num 1)))
                                               (cv_eq (cv_fst (cv_snd cv4)) (cv$Pair (cv$Num 2) (cv$Num 1))) (cv$Num 0))
                                            (cv_mk_add_const
                                               (cv$Pair (cv$Num 8)
                                                  (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 1))
                                                     (cv$Pair (cv_fst (cv_snd (cv_snd cv3)))
                                                        (cv$Pair (cv_fst (cv_snd (cv_snd cv4))) (cv$Num 0)))))
                                               (cv_int_add (cv_snd (cv_snd (cv_snd cv4))) (cv_snd (cv_snd (cv_snd cv3)))))
                                            (cv_if
                                               (cv_if (cv_eq (cv_fst (cv_snd cv3)) (cv$Pair (cv$Num 2) (cv$Num 1)))
                                                  (cv_eq (cv_fst (cv_snd cv4)) (cv$Pair (cv$Num 2) (cv$Num 2)))
                                                  (cv$Num 0))
                                               (cv$Pair (cv$Num 8)
                                                  (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 2))
                                                     (cv$Pair
                                                        (cv$Pair (cv$Num 8)
                                                           (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 2))
                                                              (cv$Pair (cv_fst (cv_snd (cv_snd cv3)))
                                                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv4))) (cv$Num 0)))))
                                                        (cv$Pair
                                                           (cv$Pair (cv$Num 8)
                                                              (cv$Pair
                                                                 (cv$Pair (cv$Num 2)
                                                                    (cv$Pair (cv$Num 0)
                                                                       (cv_int_add (cv_snd (cv_snd (cv_snd cv4)))
                                                                          (cv_snd (cv_snd (cv_snd cv3)))))) (cv$Num 0)))
                                                           (cv$Num 0)))))
                                               (cv_if
                                                  (cv_if (cv_eq (cv_fst (cv_snd cv3)) (cv$Pair (cv$Num 2) (cv$Num 2)))
                                                     (cv_eq (cv_fst (cv_snd cv4)) (cv$Pair (cv$Num 2) (cv$Num 1)))
                                                     (cv$Num 0))
                                                  (cv_mk_add_const
                                                     (cv$Pair (cv$Num 8)
                                                        (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 2))
                                                           (cv$Pair (cv_fst (cv_snd (cv_snd cv3)))
                                                              (cv$Pair (cv_fst (cv_snd (cv_snd cv4))) (cv$Num 0)))))
                                                     (cv_int_add (cv_snd (cv_snd (cv_snd cv4)))
                                                        (cv_snd (cv_snd (cv_snd cv3))))) cv1))) (cv$Num 0)) (cv$Num 0))
                                   (cv$Num 0)) (cv$Num 0)) cv1) cv1))
              (cv_if (cv_eq (cv_fst cv_v) (cv$Pair (cv$Num 2) (cv$Num 2)))
                 (let
                    cv1 =
                      cv$Pair (cv$Num 8)
                        (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 2))
                           (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_snd (cv_snd cv_v)) (cv$Num 0))));
                    cv2 = cv_bvl_const_dest_simple (cv_snd (cv_snd cv_v))
                  in
                    cv_if (cv_ispair cv2)
                      (let
                         cv3 = cv_bvl_const_case_op_const (cv_fst (cv_snd cv_v))
                       in
                         cv_if (cv_ispair cv3)
                           (cv_if (cv_ispair (cv_snd cv3))
                              (cv_if (cv_ispair (cv_snd (cv_snd cv3)))
                                 (cv_if (cv_eq (cv_fst (cv_snd cv3)) (cv$Pair (cv$Num 2) (cv$Num 1)))
                                    (cv$Pair (cv$Num 8)
                                       (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 2))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd cv3)))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 8)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Num 0)
                                                            (cv_int_add (cv_snd cv2)
                                                               (cv_int_neg (cv_snd (cv_snd (cv_snd cv3))))))) (cv$Num 0)))
                                                (cv$Num 0)))))
                                    (cv_if (cv_eq (cv_fst (cv_snd cv3)) (cv$Pair (cv$Num 2) (cv$Num 2)))
                                       (cv_mk_add_const (cv_fst (cv_snd (cv_snd cv3)))
                                          (cv_int_add (cv_snd cv2) (cv_int_neg (cv_snd (cv_snd (cv_snd cv3)))))) cv1))
                                 (cv$Num 0)) (cv$Num 0))
                           (let
                              cv4 = cv_bvl_const_dest_simple (cv_fst (cv_snd cv_v))
                            in
                              cv_if (cv_ispair cv4)
                                (cv$Pair (cv$Num 8)
                                   (cv$Pair
                                      (cv$Pair (cv$Num 2)
                                         (cv$Pair (cv$Num 0) (cv_int_add (cv_snd cv2) (cv_int_neg (cv_snd cv4)))))
                                      (cv$Num 0))) cv1))
                      (let
                         cv3 = cv_bvl_const_case_op_const (cv_fst (cv_snd cv_v))
                       in
                         cv_if (cv_ispair cv3)
                           (let
                              cv4 = cv_bvl_const_case_op_const (cv_snd (cv_snd cv_v))
                            in
                              cv_if (cv_ispair cv4)
                                (cv_if (cv_ispair (cv_snd cv4))
                                   (cv_if (cv_ispair (cv_snd (cv_snd cv4)))
                                      (cv_if (cv_ispair (cv_snd cv3))
                                         (cv_if (cv_ispair (cv_snd (cv_snd cv3)))
                                            (cv_if
                                               (cv_if (cv_eq (cv_fst (cv_snd cv3)) (cv$Pair (cv$Num 2) (cv$Num 1)))
                                                  (cv_eq (cv_fst (cv_snd cv4)) (cv$Pair (cv$Num 2) (cv$Num 1)))
                                                  (cv$Num 0))
                                               (cv$Pair (cv$Num 8)
                                                  (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 1))
                                                     (cv$Pair
                                                        (cv$Pair (cv$Num 8)
                                                           (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 2))
                                                              (cv$Pair (cv_fst (cv_snd (cv_snd cv3)))
                                                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv4))) (cv$Num 0)))))
                                                        (cv$Pair
                                                           (cv$Pair (cv$Num 8)
                                                              (cv$Pair
                                                                 (cv$Pair (cv$Num 2)
                                                                    (cv$Pair (cv$Num 0)
                                                                       (cv_int_add (cv_snd (cv_snd (cv_snd cv4)))
                                                                          (cv_int_neg (cv_snd (cv_snd (cv_snd cv3)))))))
                                                                 (cv$Num 0))) (cv$Num 0)))))
                                               (cv_if
                                                  (cv_if (cv_eq (cv_fst (cv_snd cv3)) (cv$Pair (cv$Num 2) (cv$Num 1)))
                                                     (cv_eq (cv_fst (cv_snd cv4)) (cv$Pair (cv$Num 2) (cv$Num 2)))
                                                     (cv$Num 0))
                                                  (cv$Pair (cv$Num 8)
                                                     (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 2))
                                                        (cv$Pair
                                                           (cv$Pair (cv$Num 8)
                                                              (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 1))
                                                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv3)))
                                                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv4))) (cv$Num 0)))))
                                                           (cv$Pair
                                                              (cv$Pair (cv$Num 8)
                                                                 (cv$Pair
                                                                    (cv$Pair (cv$Num 2)
                                                                       (cv$Pair (cv$Num 0)
                                                                          (cv_int_add (cv_snd (cv_snd (cv_snd cv4)))
                                                                             (cv_int_neg (cv_snd (cv_snd (cv_snd cv3)))))))
                                                                    (cv$Num 0))) (cv$Num 0)))))
                                                  (cv_if
                                                     (cv_if
                                                        (cv_eq (cv_fst (cv_snd cv3)) (cv$Pair (cv$Num 2) (cv$Num 2)))
                                                        (cv_eq (cv_fst (cv_snd cv4)) (cv$Pair (cv$Num 2) (cv$Num 1)))
                                                        (cv$Num 0))
                                                     (cv_mk_add_const
                                                        (cv$Pair (cv$Num 8)
                                                           (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 1))
                                                              (cv$Pair (cv_fst (cv_snd (cv_snd cv3)))
                                                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv4))) (cv$Num 0)))))
                                                        (cv_int_add (cv_snd (cv_snd (cv_snd cv4)))
                                                           (cv_int_neg (cv_snd (cv_snd (cv_snd cv3)))))) cv1)))
                                            (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) cv1) cv1))
                 (cv_if (cv_eq (cv_fst cv_v) (cv$Pair (cv$Num 2) (cv$Num 3)))
                    (let
                       cv1 =
                         cv$Pair (cv$Num 8)
                           (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 3))
                              (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_snd (cv_snd cv_v)) (cv$Num 0))));
                       cv2 = cv_bvl_const_dest_simple (cv_snd (cv_snd cv_v))
                     in
                       cv_if (cv_ispair cv2)
                         (let
                            cv3 = cv_bvl_const_case_op_const (cv_fst (cv_snd cv_v))
                          in
                            cv_if (cv_ispair cv3)
                              (cv_if (cv_ispair (cv_snd cv3))
                                 (cv_if (cv_ispair (cv_snd (cv_snd cv3)))
                                    (cv_if (cv_eq (cv_fst (cv_snd cv3)) (cv$Pair (cv$Num 2) (cv$Num 3)))
                                       (cv$Pair (cv$Num 8)
                                          (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 3))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd cv3)))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 8)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 2)
                                                            (cv$Pair (cv$Num 0)
                                                               (cv_int_mul (cv_snd cv2) (cv_snd (cv_snd (cv_snd cv3))))))
                                                         (cv$Num 0))) (cv$Num 0))))) cv1) (cv$Num 0)) (cv$Num 0))
                              (let
                                 cv4 = cv_bvl_const_dest_simple (cv_fst (cv_snd cv_v))
                               in
                                 cv_if (cv_ispair cv4)
                                   (cv$Pair (cv$Num 8)
                                      (cv$Pair
                                         (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv_int_mul (cv_snd cv2) (cv_snd cv4))))
                                         (cv$Num 0)))
                                   (cv_if (cv_eq (cv_snd cv2) (cv$Num 1)) (cv_fst (cv_snd cv_v))
                                      (cv_if (cv_eq (cv_snd cv2) (cv_int_neg (cv$Num 1)))
                                         (let
                                            cv5 =
                                              cv$Pair (cv$Num 8)
                                                (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 2))
                                                   (cv$Pair (cv_fst (cv_snd cv_v))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 8)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                               (cv$Num 0))) (cv$Num 0))))
                                          in
                                            cv_if (cv_ispair cv3)
                                              (cv_if (cv_ispair (cv_snd cv3))
                                                 (cv_if (cv_ispair (cv_snd (cv_snd cv3)))
                                                    (cv_if (cv_eq (cv_fst (cv_snd cv3)) (cv$Pair (cv$Num 2) (cv$Num 1)))
                                                       (cv$Pair (cv$Num 8)
                                                          (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 2))
                                                             (cv$Pair (cv_fst (cv_snd (cv_snd cv3)))
                                                                (cv$Pair
                                                                   (cv$Pair (cv$Num 8)
                                                                      (cv$Pair
                                                                         (cv$Pair (cv$Num 2)
                                                                            (cv$Pair (cv$Num 0)
                                                                               (cv_int_neg
                                                                                  (cv_snd (cv_snd (cv_snd cv3))))))
                                                                         (cv$Num 0))) (cv$Num 0)))))
                                                       (cv_if
                                                          (cv_eq (cv_fst (cv_snd cv3)) (cv$Pair (cv$Num 2) (cv$Num 2)))
                                                          (cv_mk_add_const (cv_fst (cv_snd (cv_snd cv3)))
                                                             (cv_int_neg (cv_snd (cv_snd (cv_snd cv3))))) cv5))
                                                    (cv$Num 0)) (cv$Num 0))
                                              (cv_if (cv_ispair cv4)
                                                 (cv$Pair (cv$Num 8)
                                                    (cv$Pair
                                                       (cv$Pair (cv$Num 2)
                                                          (cv$Pair (cv$Num 0) (cv_int_neg (cv_snd cv4)))) (cv$Num 0)))
                                                 cv5)) cv1))))
                         (let
                            cv3 = cv_bvl_const_case_op_const (cv_fst (cv_snd cv_v))
                          in
                            cv_if (cv_ispair cv3)
                              (let
                                 cv4 = cv_bvl_const_case_op_const (cv_snd (cv_snd cv_v))
                               in
                                 cv_if (cv_ispair cv4)
                                   (cv_if (cv_ispair (cv_snd cv4))
                                      (cv_if (cv_ispair (cv_snd (cv_snd cv4)))
                                         (cv_if (cv_ispair (cv_snd cv3))
                                            (cv_if (cv_ispair (cv_snd (cv_snd cv3)))
                                               (cv_if
                                                  (cv_if (cv_eq (cv_fst (cv_snd cv3)) (cv$Pair (cv$Num 2) (cv$Num 3)))
                                                     (cv_eq (cv_fst (cv_snd cv4)) (cv$Pair (cv$Num 2) (cv$Num 3)))
                                                     (cv$Num 0))
                                                  (cv$Pair (cv$Num 8)
                                                     (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 3))
                                                        (cv$Pair
                                                           (cv$Pair (cv$Num 8)
                                                              (cv$Pair
                                                                 (cv$Pair (cv$Num 2)
                                                                    (cv$Pair (cv$Num 0)
                                                                       (cv_int_mul (cv_snd (cv_snd (cv_snd cv4)))
                                                                          (cv_snd (cv_snd (cv_snd cv3)))))) (cv$Num 0)))
                                                           (cv$Pair
                                                              (cv$Pair (cv$Num 8)
                                                                 (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 3))
                                                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv3)))
                                                                       (cv$Pair (cv_fst (cv_snd (cv_snd cv4)))
                                                                          (cv$Num 0))))) (cv$Num 0))))) cv1) (cv$Num 0))
                                            (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) cv1) cv1))
                    (cv_if
                       (cv_if (cv_eq (cv_fst cv_v) (cv$Pair (cv$Num 2) (cv$Num 4))) (cv$Num 1)
                          (cv_if (cv_eq (cv_fst cv_v) (cv$Pair (cv$Num 2) (cv$Num 5))) (cv$Num 1)
                             (cv_if (cv_eq (cv_fst cv_v) (cv$Pair (cv$Num 2) (cv$Num 6))) (cv$Num 1)
                                (cv_if (cv_eq (cv_fst cv_v) (cv$Pair (cv$Num 2) (cv$Num 7))) (cv$Num 1)
                                   (cv_if (cv_eq (cv_fst cv_v) (cv$Pair (cv$Num 2) (cv$Num 8))) (cv$Num 1)
                                      (cv_eq (cv_fst cv_v) (cv$Pair (cv$Num 2) (cv$Num 9))))))))
                       (let
                          cv1 = cv_bvl_const_dest_simple (cv_fst (cv_snd cv_v))
                        in
                          cv_if (cv_ispair cv1)
                            (let
                               cv2 = cv_bvl_const_dest_simple (cv_snd (cv_snd cv_v))
                             in
                               cv_if (cv_ispair cv2)
                                 (cv_if (cv_ispair (cv_fst cv_v))
                                    (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst cv_v))) cv0
                                       (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst cv_v)))
                                          (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst cv_v))) cv0
                                             (cv_if (cv_ispair (cv_snd (cv_fst cv_v))) cv0
                                                (cv_if (cv_lt (cv$Num 4) (cv_snd (cv_fst cv_v)))
                                                   (cv_if (cv_lt (cv$Num 6) (cv_snd (cv_fst cv_v)))
                                                      (cv_if (cv_lt (cv$Num 7) (cv_snd (cv_fst cv_v)))
                                                         (cv_if (cv_lt (cv$Num 8) (cv_snd (cv_fst cv_v)))
                                                            (cv_bvl_Bool
                                                               (cv_if (cv_int_lt (cv_snd cv2) (cv_snd cv1)) (cv$Num 0)
                                                                  (cv$Num 1)))
                                                            (cv_bvl_Bool (cv_int_lt (cv_snd cv1) (cv_snd cv2))))
                                                         (cv_bvl_Bool
                                                            (cv_if (cv_int_lt (cv_snd cv1) (cv_snd cv2)) (cv$Num 0)
                                                               (cv$Num 1))))
                                                      (cv_if (cv_lt (cv$Num 5) (cv_snd (cv_fst cv_v)))
                                                         (cv_bvl_Bool (cv_int_lt (cv_snd cv2) (cv_snd cv1)))
                                                         (cv_if (cv_eq (cv_snd cv1) (cv$Num 0)) cv0
                                                            (cv$Pair (cv$Num 8)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 2)
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv_int_mod (cv_snd cv2) (cv_snd cv1))))
                                                                  (cv$Num 0))))))
                                                   (cv_if (cv_lt (cv$Num 2) (cv_snd (cv_fst cv_v)))
                                                      (cv_if (cv_lt (cv$Num 3) (cv_snd (cv_fst cv_v)))
                                                         (cv_if (cv_eq (cv_snd cv1) (cv$Num 0)) cv0
                                                            (cv$Pair (cv$Num 8)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 2)
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv_int_div (cv_snd cv2) (cv_snd cv1))))
                                                                  (cv$Num 0)))) cv0) cv0)))) cv0)) cv0) cv0) cv0)
                       (cv_if (cv_eq (cv_fst cv_v) (cv$Pair (cv$Num 4) (cv$Num 13)))
                          (let
                             cv1 = cv_bvl_const_dest_simple (cv_fst (cv_snd cv_v))
                           in
                             cv_if (cv_ispair cv1)
                               (let
                                  cv2 = cv_bvl_const_dest_simple (cv_snd (cv_snd cv_v))
                                in
                                  cv_if (cv_ispair cv2) (cv_bvl_Bool (cv_eq (cv_snd cv2) (cv_snd cv1)))
                                    (cv$Pair (cv$Num 8)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 16) (cv$Pair (cv$Num 1) (cv_snd cv1))))
                                          (cv$Pair (cv_snd (cv_snd cv_v)) (cv$Num 0)))))
                               (let
                                  cv2 = cv_bvl_const_dest_simple (cv_snd (cv_snd cv_v))
                                in
                                  cv_if (cv_ispair cv2)
                                    (cv$Pair (cv$Num 8)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 16) (cv$Pair (cv$Num 1) (cv_snd cv2))))
                                          (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Num 0)))) cv0))
                          (cv_if (cv_eq (cv_fst cv_v) (cv$Pair (cv$Num 6) (cv$Num 2)))
                             (let
                                cv1 = cv_bvl_const_dest_simple (cv_fst (cv_snd cv_v))
                              in
                                cv_if (cv_ispair cv1)
                                  (cv_if (cv_int_lt (cv_snd cv1) (cv$Num 0)) cv0
                                     (cv$Pair (cv$Num 8)
                                        (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv_abs (cv_snd cv1))))
                                           (cv$Pair (cv_snd (cv_snd cv_v)) (cv$Num 0))))) cv0) cv0)))))) (cv$Num 0))
      (cv$Num 0) -/
def cv_bvl_const_SmartOp2 (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (let cv0 :=
        cv.Pair (cv.Num 8)
          (cv.Pair (cv_fst cv_v) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_snd (cv_snd cv_v)) (cv.Num 0))));
      cv_if (cv_eq (cv_fst cv_v) (cv.Pair (cv.Num 2) (cv.Num 1)))
        (let cv1 :=
          cv.Pair (cv.Num 8)
            (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 1))
              (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_snd (cv_snd cv_v)) (cv.Num 0))));
        let cv2 := cv_bvl_const_dest_simple (cv_snd (cv_snd cv_v));
        cv_if (cv_ispair cv2)
          (let cv3 := cv_bvl_const_case_op_const (cv_fst (cv_snd cv_v));
          cv_if (cv_ispair cv3)
            (cv_if (cv_ispair (cv_snd cv3))
              (cv_if (cv_ispair (cv_snd (cv_snd cv3)))
                (cv_if (cv_eq (cv_fst (cv_snd cv3)) (cv.Pair (cv.Num 2) (cv.Num 1)))
                  (cv_mk_add_const (cv_fst (cv_snd (cv_snd cv3)))
                    (cv_int_add (cv_snd cv2) (cv_snd (cv_snd (cv_snd cv3)))))
                  (cv_if (cv_eq (cv_fst (cv_snd cv3)) (cv.Pair (cv.Num 2) (cv.Num 2)))
                    (cv.Pair (cv.Num 8)
                      (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 2))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv3)))
                          (cv.Pair
                            (cv.Pair (cv.Num 8)
                              (cv.Pair
                                (cv.Pair (cv.Num 2)
                                  (cv.Pair (cv.Num 0) (cv_int_add (cv_snd cv2) (cv_snd (cv_snd (cv_snd cv3))))))
                                (cv.Num 0)))
                            (cv.Num 0)))))
                    cv1))
                (cv.Num 0))
              (cv.Num 0))
            (let cv4 := cv_bvl_const_dest_simple (cv_fst (cv_snd cv_v));
            cv_if (cv_ispair cv4)
              (cv.Pair (cv.Num 8)
                (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv_int_add (cv_snd cv2) (cv_snd cv4)))) (cv.Num 0)))
              (cv_mk_add_const (cv_fst (cv_snd cv_v)) (cv_snd cv2))))
          (let cv3 := cv_bvl_const_case_op_const (cv_fst (cv_snd cv_v));
          cv_if (cv_ispair cv3)
            (let cv4 := cv_bvl_const_case_op_const (cv_snd (cv_snd cv_v));
            cv_if (cv_ispair cv4)
              (cv_if (cv_ispair (cv_snd cv4))
                (cv_if (cv_ispair (cv_snd (cv_snd cv4)))
                  (cv_if (cv_ispair (cv_snd cv3))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv3)))
                      (cv_if
                        (cv_if (cv_eq (cv_fst (cv_snd cv3)) (cv.Pair (cv.Num 2) (cv.Num 1)))
                          (cv_eq (cv_fst (cv_snd cv4)) (cv.Pair (cv.Num 2) (cv.Num 1))) (cv.Num 0))
                        (cv_mk_add_const
                          (cv.Pair (cv.Num 8)
                            (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 1))
                              (cv.Pair (cv_fst (cv_snd (cv_snd cv3)))
                                (cv.Pair (cv_fst (cv_snd (cv_snd cv4))) (cv.Num 0)))))
                          (cv_int_add (cv_snd (cv_snd (cv_snd cv4))) (cv_snd (cv_snd (cv_snd cv3)))))
                        (cv_if
                          (cv_if (cv_eq (cv_fst (cv_snd cv3)) (cv.Pair (cv.Num 2) (cv.Num 1)))
                            (cv_eq (cv_fst (cv_snd cv4)) (cv.Pair (cv.Num 2) (cv.Num 2))) (cv.Num 0))
                          (cv.Pair (cv.Num 8)
                            (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 2))
                              (cv.Pair
                                (cv.Pair (cv.Num 8)
                                  (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 2))
                                    (cv.Pair (cv_fst (cv_snd (cv_snd cv3)))
                                      (cv.Pair (cv_fst (cv_snd (cv_snd cv4))) (cv.Num 0)))))
                                (cv.Pair
                                  (cv.Pair (cv.Num 8)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 2)
                                        (cv.Pair (cv.Num 0)
                                          (cv_int_add (cv_snd (cv_snd (cv_snd cv4))) (cv_snd (cv_snd (cv_snd cv3))))))
                                      (cv.Num 0)))
                                  (cv.Num 0)))))
                          (cv_if
                            (cv_if (cv_eq (cv_fst (cv_snd cv3)) (cv.Pair (cv.Num 2) (cv.Num 2)))
                              (cv_eq (cv_fst (cv_snd cv4)) (cv.Pair (cv.Num 2) (cv.Num 1))) (cv.Num 0))
                            (cv_mk_add_const
                              (cv.Pair (cv.Num 8)
                                (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 2))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd cv3)))
                                    (cv.Pair (cv_fst (cv_snd (cv_snd cv4))) (cv.Num 0)))))
                              (cv_int_add (cv_snd (cv_snd (cv_snd cv4))) (cv_snd (cv_snd (cv_snd cv3)))))
                            cv1)))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0))
              cv1)
            cv1))
        (cv_if (cv_eq (cv_fst cv_v) (cv.Pair (cv.Num 2) (cv.Num 2)))
          (let cv1 :=
            cv.Pair (cv.Num 8)
              (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 2))
                (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_snd (cv_snd cv_v)) (cv.Num 0))));
          let cv2 := cv_bvl_const_dest_simple (cv_snd (cv_snd cv_v));
          cv_if (cv_ispair cv2)
            (let cv3 := cv_bvl_const_case_op_const (cv_fst (cv_snd cv_v));
            cv_if (cv_ispair cv3)
              (cv_if (cv_ispair (cv_snd cv3))
                (cv_if (cv_ispair (cv_snd (cv_snd cv3)))
                  (cv_if (cv_eq (cv_fst (cv_snd cv3)) (cv.Pair (cv.Num 2) (cv.Num 1)))
                    (cv.Pair (cv.Num 8)
                      (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 2))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv3)))
                          (cv.Pair
                            (cv.Pair (cv.Num 8)
                              (cv.Pair
                                (cv.Pair (cv.Num 2)
                                  (cv.Pair (cv.Num 0)
                                    (cv_int_add (cv_snd cv2) (cv_int_neg (cv_snd (cv_snd (cv_snd cv3)))))))
                                (cv.Num 0)))
                            (cv.Num 0)))))
                    (cv_if (cv_eq (cv_fst (cv_snd cv3)) (cv.Pair (cv.Num 2) (cv.Num 2)))
                      (cv_mk_add_const (cv_fst (cv_snd (cv_snd cv3)))
                        (cv_int_add (cv_snd cv2) (cv_int_neg (cv_snd (cv_snd (cv_snd cv3))))))
                      cv1))
                  (cv.Num 0))
                (cv.Num 0))
              (let cv4 := cv_bvl_const_dest_simple (cv_fst (cv_snd cv_v));
              cv_if (cv_ispair cv4)
                (cv.Pair (cv.Num 8)
                  (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv_int_add (cv_snd cv2) (cv_int_neg (cv_snd cv4)))))
                    (cv.Num 0)))
                cv1))
            (let cv3 := cv_bvl_const_case_op_const (cv_fst (cv_snd cv_v));
            cv_if (cv_ispair cv3)
              (let cv4 := cv_bvl_const_case_op_const (cv_snd (cv_snd cv_v));
              cv_if (cv_ispair cv4)
                (cv_if (cv_ispair (cv_snd cv4))
                  (cv_if (cv_ispair (cv_snd (cv_snd cv4)))
                    (cv_if (cv_ispair (cv_snd cv3))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv3)))
                        (cv_if
                          (cv_if (cv_eq (cv_fst (cv_snd cv3)) (cv.Pair (cv.Num 2) (cv.Num 1)))
                            (cv_eq (cv_fst (cv_snd cv4)) (cv.Pair (cv.Num 2) (cv.Num 1))) (cv.Num 0))
                          (cv.Pair (cv.Num 8)
                            (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 1))
                              (cv.Pair
                                (cv.Pair (cv.Num 8)
                                  (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 2))
                                    (cv.Pair (cv_fst (cv_snd (cv_snd cv3)))
                                      (cv.Pair (cv_fst (cv_snd (cv_snd cv4))) (cv.Num 0)))))
                                (cv.Pair
                                  (cv.Pair (cv.Num 8)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 2)
                                        (cv.Pair (cv.Num 0)
                                          (cv_int_add (cv_snd (cv_snd (cv_snd cv4)))
                                            (cv_int_neg (cv_snd (cv_snd (cv_snd cv3)))))))
                                      (cv.Num 0)))
                                  (cv.Num 0)))))
                          (cv_if
                            (cv_if (cv_eq (cv_fst (cv_snd cv3)) (cv.Pair (cv.Num 2) (cv.Num 1)))
                              (cv_eq (cv_fst (cv_snd cv4)) (cv.Pair (cv.Num 2) (cv.Num 2))) (cv.Num 0))
                            (cv.Pair (cv.Num 8)
                              (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 2))
                                (cv.Pair
                                  (cv.Pair (cv.Num 8)
                                    (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 1))
                                      (cv.Pair (cv_fst (cv_snd (cv_snd cv3)))
                                        (cv.Pair (cv_fst (cv_snd (cv_snd cv4))) (cv.Num 0)))))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 8)
                                      (cv.Pair
                                        (cv.Pair (cv.Num 2)
                                          (cv.Pair (cv.Num 0)
                                            (cv_int_add (cv_snd (cv_snd (cv_snd cv4)))
                                              (cv_int_neg (cv_snd (cv_snd (cv_snd cv3)))))))
                                        (cv.Num 0)))
                                    (cv.Num 0)))))
                            (cv_if
                              (cv_if (cv_eq (cv_fst (cv_snd cv3)) (cv.Pair (cv.Num 2) (cv.Num 2)))
                                (cv_eq (cv_fst (cv_snd cv4)) (cv.Pair (cv.Num 2) (cv.Num 1))) (cv.Num 0))
                              (cv_mk_add_const
                                (cv.Pair (cv.Num 8)
                                  (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 1))
                                    (cv.Pair (cv_fst (cv_snd (cv_snd cv3)))
                                      (cv.Pair (cv_fst (cv_snd (cv_snd cv4))) (cv.Num 0)))))
                                (cv_int_add (cv_snd (cv_snd (cv_snd cv4))) (cv_int_neg (cv_snd (cv_snd (cv_snd cv3))))))
                              cv1)))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0))
                cv1)
              cv1))
          (cv_if (cv_eq (cv_fst cv_v) (cv.Pair (cv.Num 2) (cv.Num 3)))
            (let cv1 :=
              cv.Pair (cv.Num 8)
                (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 3))
                  (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_snd (cv_snd cv_v)) (cv.Num 0))));
            let cv2 := cv_bvl_const_dest_simple (cv_snd (cv_snd cv_v));
            cv_if (cv_ispair cv2)
              (let cv3 := cv_bvl_const_case_op_const (cv_fst (cv_snd cv_v));
              cv_if (cv_ispair cv3)
                (cv_if (cv_ispair (cv_snd cv3))
                  (cv_if (cv_ispair (cv_snd (cv_snd cv3)))
                    (cv_if (cv_eq (cv_fst (cv_snd cv3)) (cv.Pair (cv.Num 2) (cv.Num 3)))
                      (cv.Pair (cv.Num 8)
                        (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 3))
                          (cv.Pair (cv_fst (cv_snd (cv_snd cv3)))
                            (cv.Pair
                              (cv.Pair (cv.Num 8)
                                (cv.Pair
                                  (cv.Pair (cv.Num 2)
                                    (cv.Pair (cv.Num 0) (cv_int_mul (cv_snd cv2) (cv_snd (cv_snd (cv_snd cv3))))))
                                  (cv.Num 0)))
                              (cv.Num 0)))))
                      cv1)
                    (cv.Num 0))
                  (cv.Num 0))
                (let cv4 := cv_bvl_const_dest_simple (cv_fst (cv_snd cv_v));
                cv_if (cv_ispair cv4)
                  (cv.Pair (cv.Num 8)
                    (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv_int_mul (cv_snd cv2) (cv_snd cv4))))
                      (cv.Num 0)))
                  (cv_if (cv_eq (cv_snd cv2) (cv.Num 1)) (cv_fst (cv_snd cv_v))
                    (cv_if (cv_eq (cv_snd cv2) (cv_int_neg (cv.Num 1)))
                      (let cv5 :=
                        cv.Pair (cv.Num 8)
                          (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 2))
                            (cv.Pair (cv_fst (cv_snd cv_v))
                              (cv.Pair
                                (cv.Pair (cv.Num 8)
                                  (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0)))
                                (cv.Num 0))));
                      cv_if (cv_ispair cv3)
                        (cv_if (cv_ispair (cv_snd cv3))
                          (cv_if (cv_ispair (cv_snd (cv_snd cv3)))
                            (cv_if (cv_eq (cv_fst (cv_snd cv3)) (cv.Pair (cv.Num 2) (cv.Num 1)))
                              (cv.Pair (cv.Num 8)
                                (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 2))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd cv3)))
                                    (cv.Pair
                                      (cv.Pair (cv.Num 8)
                                        (cv.Pair
                                          (cv.Pair (cv.Num 2)
                                            (cv.Pair (cv.Num 0) (cv_int_neg (cv_snd (cv_snd (cv_snd cv3))))))
                                          (cv.Num 0)))
                                      (cv.Num 0)))))
                              (cv_if (cv_eq (cv_fst (cv_snd cv3)) (cv.Pair (cv.Num 2) (cv.Num 2)))
                                (cv_mk_add_const (cv_fst (cv_snd (cv_snd cv3)))
                                  (cv_int_neg (cv_snd (cv_snd (cv_snd cv3)))))
                                cv5))
                            (cv.Num 0))
                          (cv.Num 0))
                        (cv_if (cv_ispair cv4)
                          (cv.Pair (cv.Num 8)
                            (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv_int_neg (cv_snd cv4)))) (cv.Num 0)))
                          cv5))
                      cv1))))
              (let cv3 := cv_bvl_const_case_op_const (cv_fst (cv_snd cv_v));
              cv_if (cv_ispair cv3)
                (let cv4 := cv_bvl_const_case_op_const (cv_snd (cv_snd cv_v));
                cv_if (cv_ispair cv4)
                  (cv_if (cv_ispair (cv_snd cv4))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv4)))
                      (cv_if (cv_ispair (cv_snd cv3))
                        (cv_if (cv_ispair (cv_snd (cv_snd cv3)))
                          (cv_if
                            (cv_if (cv_eq (cv_fst (cv_snd cv3)) (cv.Pair (cv.Num 2) (cv.Num 3)))
                              (cv_eq (cv_fst (cv_snd cv4)) (cv.Pair (cv.Num 2) (cv.Num 3))) (cv.Num 0))
                            (cv.Pair (cv.Num 8)
                              (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 3))
                                (cv.Pair
                                  (cv.Pair (cv.Num 8)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 2)
                                        (cv.Pair (cv.Num 0)
                                          (cv_int_mul (cv_snd (cv_snd (cv_snd cv4))) (cv_snd (cv_snd (cv_snd cv3))))))
                                      (cv.Num 0)))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 8)
                                      (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 3))
                                        (cv.Pair (cv_fst (cv_snd (cv_snd cv3)))
                                          (cv.Pair (cv_fst (cv_snd (cv_snd cv4))) (cv.Num 0)))))
                                    (cv.Num 0)))))
                            cv1)
                          (cv.Num 0))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv.Num 0))
                  cv1)
                cv1))
            (cv_if
              (cv_if (cv_eq (cv_fst cv_v) (cv.Pair (cv.Num 2) (cv.Num 4))) (cv.Num 1)
                (cv_if (cv_eq (cv_fst cv_v) (cv.Pair (cv.Num 2) (cv.Num 5))) (cv.Num 1)
                  (cv_if (cv_eq (cv_fst cv_v) (cv.Pair (cv.Num 2) (cv.Num 6))) (cv.Num 1)
                    (cv_if (cv_eq (cv_fst cv_v) (cv.Pair (cv.Num 2) (cv.Num 7))) (cv.Num 1)
                      (cv_if (cv_eq (cv_fst cv_v) (cv.Pair (cv.Num 2) (cv.Num 8))) (cv.Num 1)
                        (cv_eq (cv_fst cv_v) (cv.Pair (cv.Num 2) (cv.Num 9))))))))
              (let cv1 := cv_bvl_const_dest_simple (cv_fst (cv_snd cv_v));
              cv_if (cv_ispair cv1)
                (let cv2 := cv_bvl_const_dest_simple (cv_snd (cv_snd cv_v));
                cv_if (cv_ispair cv2)
                  (cv_if (cv_ispair (cv_fst cv_v))
                    (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst cv_v))) cv0
                      (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst cv_v)))
                        (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst cv_v))) cv0
                          (cv_if (cv_ispair (cv_snd (cv_fst cv_v))) cv0
                            (cv_if (cv_lt (cv.Num 4) (cv_snd (cv_fst cv_v)))
                              (cv_if (cv_lt (cv.Num 6) (cv_snd (cv_fst cv_v)))
                                (cv_if (cv_lt (cv.Num 7) (cv_snd (cv_fst cv_v)))
                                  (cv_if (cv_lt (cv.Num 8) (cv_snd (cv_fst cv_v)))
                                    (cv_bvl_Bool (cv_if (cv_int_lt (cv_snd cv2) (cv_snd cv1)) (cv.Num 0) (cv.Num 1)))
                                    (cv_bvl_Bool (cv_int_lt (cv_snd cv1) (cv_snd cv2))))
                                  (cv_bvl_Bool (cv_if (cv_int_lt (cv_snd cv1) (cv_snd cv2)) (cv.Num 0) (cv.Num 1))))
                                (cv_if (cv_lt (cv.Num 5) (cv_snd (cv_fst cv_v)))
                                  (cv_bvl_Bool (cv_int_lt (cv_snd cv2) (cv_snd cv1)))
                                  (cv_if (cv_eq (cv_snd cv1) (cv.Num 0)) cv0
                                    (cv.Pair (cv.Num 8)
                                      (cv.Pair
                                        (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv_int_mod (cv_snd cv2) (cv_snd cv1))))
                                        (cv.Num 0))))))
                              (cv_if (cv_lt (cv.Num 2) (cv_snd (cv_fst cv_v)))
                                (cv_if (cv_lt (cv.Num 3) (cv_snd (cv_fst cv_v)))
                                  (cv_if (cv_eq (cv_snd cv1) (cv.Num 0)) cv0
                                    (cv.Pair (cv.Num 8)
                                      (cv.Pair
                                        (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv_int_div (cv_snd cv2) (cv_snd cv1))))
                                        (cv.Num 0))))
                                  cv0)
                                cv0))))
                        cv0))
                    cv0)
                  cv0)
                cv0)
              (cv_if (cv_eq (cv_fst cv_v) (cv.Pair (cv.Num 4) (cv.Num 13)))
                (let cv1 := cv_bvl_const_dest_simple (cv_fst (cv_snd cv_v));
                cv_if (cv_ispair cv1)
                  (let cv2 := cv_bvl_const_dest_simple (cv_snd (cv_snd cv_v));
                  cv_if (cv_ispair cv2) (cv_bvl_Bool (cv_eq (cv_snd cv2) (cv_snd cv1)))
                    (cv.Pair (cv.Num 8)
                      (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 16) (cv.Pair (cv.Num 1) (cv_snd cv1))))
                        (cv.Pair (cv_snd (cv_snd cv_v)) (cv.Num 0)))))
                  (let cv2 := cv_bvl_const_dest_simple (cv_snd (cv_snd cv_v));
                  cv_if (cv_ispair cv2)
                    (cv.Pair (cv.Num 8)
                      (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 16) (cv.Pair (cv.Num 1) (cv_snd cv2))))
                        (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Num 0))))
                    cv0))
                (cv_if (cv_eq (cv_fst cv_v) (cv.Pair (cv.Num 6) (cv.Num 2)))
                  (let cv1 := cv_bvl_const_dest_simple (cv_fst (cv_snd cv_v));
                  cv_if (cv_ispair cv1)
                    (cv_if (cv_int_lt (cv_snd cv1) (cv.Num 0)) cv0
                      (cv.Pair (cv.Num 8)
                        (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) (cv_abs (cv_snd cv1))))
                          (cv.Pair (cv_snd (cv_snd cv_v)) (cv.Num 0)))))
                    cv0)
                  cv0))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_op cv_x1 cv_x2.
    cv_bvl_const_SmartOp_flip cv_op cv_x1 cv_x2 =
    (let
       cv0 = cv_bvl_const_dest_simple cv_x1
     in
       cv_if (cv_ispair cv0)
         (cv_if
            (cv_if (cv_eq cv_op (cv$Pair (cv$Num 2) (cv$Num 1))) (cv$Num 1)
               (cv_eq cv_op (cv$Pair (cv$Num 2) (cv$Num 3)))) (cv$Pair cv_op (cv$Pair cv_x2 cv_x1))
            (cv_if (cv_eq cv_op (cv$Pair (cv$Num 2) (cv$Num 2)))
               (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 1))
                  (cv$Pair cv_x2
                     (cv$Pair (cv$Num 8)
                        (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv_int_neg (cv_snd cv0)))) (cv$Num 0)))))
               (cv$Pair cv_op (cv$Pair cv_x1 cv_x2)))) (cv$Pair cv_op (cv$Pair cv_x1 cv_x2))) -/
def cv_bvl_const_SmartOp_flip (cv_op : cv) (cv_x1 : cv) (cv_x2 : cv) : cv :=
  let cv0 := cv_bvl_const_dest_simple cv_x1;
  cv_if (cv_ispair cv0)
    (cv_if
      (cv_if (cv_eq cv_op (cv.Pair (cv.Num 2) (cv.Num 1))) (cv.Num 1) (cv_eq cv_op (cv.Pair (cv.Num 2) (cv.Num 3))))
      (cv.Pair cv_op (cv.Pair cv_x2 cv_x1))
      (cv_if (cv_eq cv_op (cv.Pair (cv.Num 2) (cv.Num 2)))
        (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 1))
          (cv.Pair cv_x2
            (cv.Pair (cv.Num 8)
              (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv_int_neg (cv_snd cv0)))) (cv.Num 0)))))
        (cv.Pair cv_op (cv.Pair cv_x1 cv_x2))))
    (cv.Pair cv_op (cv.Pair cv_x1 cv_x2))

/- HOL4: ∀cv_op cv_xs.
    cv_bvl_const_SmartOp cv_op cv_xs =
    cv_if (cv_ispair cv_xs)
      (cv_if (cv_ispair (cv_snd cv_xs))
         (cv_if (cv_ispair (cv_snd (cv_snd cv_xs))) (cv$Pair (cv$Num 8) (cv$Pair cv_op cv_xs))
            (cv_bvl_const_SmartOp2 (cv_bvl_const_SmartOp_flip cv_op (cv_fst cv_xs) (cv_fst (cv_snd cv_xs)))))
         (cv_bvl_const_SmartOp1 cv_op (cv_fst cv_xs))) (cv$Pair (cv$Num 8) (cv$Pair cv_op cv_xs)) -/
def cv_bvl_const_SmartOp (cv_op : cv) (cv_xs : cv) : cv :=
  cv_if (cv_ispair cv_xs)
    (cv_if (cv_ispair (cv_snd cv_xs))
      (cv_if (cv_ispair (cv_snd (cv_snd cv_xs))) (cv.Pair (cv.Num 8) (cv.Pair cv_op cv_xs))
        (cv_bvl_const_SmartOp2 (cv_bvl_const_SmartOp_flip cv_op (cv_fst cv_xs) (cv_fst (cv_snd cv_xs)))))
      (cv_bvl_const_SmartOp1 cv_op (cv_fst cv_xs)))
    (cv.Pair (cv.Num 8) (cv.Pair cv_op cv_xs))

/- HOL4: ∀cv_v cv_ys.
    cv_bvl_const_extract cv_v cv_ys =
    cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
               (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst (cv_snd cv_v))))
                     (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_fst (cv_snd cv_v)))) (cv$Num 0)
                        (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_fst (cv_snd cv_v)))) (cv$Num 0)
                           (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
                              (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))) (cv$Num 0)
                                 (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))) (cv$Num 0)
                                    (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))) (cv$Num 0)
                                       (cv_if (cv_NULL (cv_snd (cv_snd cv_v)))
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Num 8)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair (cv$Num 0) (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                                   (cv$Num 0)))) (cv$Num 0))))) (cv$Num 0))))
                     (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_snd cv_v))))
                        (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_snd cv_v)))) (cv$Num 0)
                           (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
                              (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))) (cv$Num 0)
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 8)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 2)
                                             (cv$Pair (cv$Num 0) (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) (cv$Num 0)))))
                              (cv$Num 0))) (cv$Num 0))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_ispair cv_v)
               (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv_add (cv_add (cv_snd cv_v) (cv_LENGTH cv_ys)) (cv$Num 1))))
               (cv$Num 0)))) -/
def cv_bvl_const_extract (cv_v : cv) (cv_ys : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
          (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_snd cv_v))))
              (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_fst (cv_snd cv_v)))) (cv.Num 0)
                (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_fst (cv_snd cv_v)))) (cv.Num 0)
                  (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
                    (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))) (cv.Num 0)
                      (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))) (cv.Num 0)
                        (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))) (cv.Num 0)
                          (cv_if (cv_NULL (cv_snd (cv_snd cv_v)))
                            (cv.Pair (cv.Num 1)
                              (cv.Pair (cv.Num 8)
                                (cv.Pair
                                  (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                  (cv.Num 0))))
                            (cv.Num 0)))))
                    (cv.Num 0))))
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_snd cv_v))))
                (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_snd cv_v)))) (cv.Num 0)
                  (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
                    (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))) (cv.Num 0)
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 8)
                          (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                            (cv.Num 0)))))
                    (cv.Num 0)))
                (cv.Num 0)))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Num 0)
        (cv_if (cv_ispair cv_v)
          (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv_add (cv_add (cv_snd cv_v) (cv_LENGTH cv_ys)) (cv.Num 1))))
          (cv.Num 0))))

/- HOL4: ∀cv_v.
    cv_bvl_const_extract_list cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair (cv_bvl_const_extract (cv_fst cv_v) (cv_snd cv_v)) (cv_bvl_const_extract_list (cv_snd cv_v))) (cv$Num 0) -/
def cv_bvl_const_extract_list (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv.Pair (cv_bvl_const_extract (cv_fst cv_v) (cv_snd cv_v)) (cv_bvl_const_extract_list (cv_snd cv_v))) (cv.Num 0)

/- HOL4: (∀cv_v cv_env.
     cv_bvl_const_compile_sing cv_env cv_v =
     cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                (cv_bvl_const_SmartOp (cv_fst (cv_snd cv_v)) (cv_bvl_const_compile_list cv_env (cv_snd (cv_snd cv_v))))
                (let
                   cv0 = cv_oEL (cv_snd (cv_snd cv_v)) cv_env
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd (cv_snd cv0))))
                           (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                           (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv0))))
                              (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                              (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv0))))
                                 (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                                 (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                                    (cv$Pair (cv$Num 7)
                                       (cv$Pair (cv_fst (cv_snd cv_v))
                                          (cv_add (cv_snd (cv_snd cv_v)) (cv_snd (cv_snd (cv_snd cv0)))))) (cv$Num 0)))))
                        (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                     (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
             (cv$Pair (cv$Num 6)
                (cv$Pair (cv_fst (cv_snd cv_v))
                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv_bvl_const_compile_list cv_env (cv_snd (cv_snd (cv_snd cv_v))))))))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv$Pair (cv$Num 5) (cv_bvl_const_compile_sing cv_env (cv_snd cv_v)))
             (cv$Pair (cv$Num 4)
                (cv$Pair (cv_bvl_const_compile_sing cv_env (cv_fst (cv_snd cv_v)))
                   (cv_bvl_const_compile_sing (cv$Pair (cv$Num 0) cv_env) (cv_snd (cv_snd cv_v)))))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Pair (cv$Num 3) (cv_bvl_const_compile_sing cv_env (cv_snd cv_v)))
             (let
                cv0 = cv_bvl_const_compile_list cv_env (cv_fst (cv_snd cv_v))
              in
                cv$Pair (cv$Num 2)
                  (cv$Pair (cv_MAP_delete_var cv0)
                     (cv_bvl_const_compile_sing (cv_APPEND (cv_bvl_const_extract_list cv0) cv_env)
                        (cv_snd (cv_snd cv_v))))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (let
                cv0 = cv_bvl_const_compile_sing cv_env (cv_fst (cv_snd cv_v));
                cv1 = cv_bvl_const_compile_sing cv_env (cv_fst (cv_snd (cv_snd cv_v)));
                cv2 = cv_bvl_const_compile_sing cv_env (cv_snd (cv_snd (cv_snd cv_v)))
              in
                cv_if (cv_eq cv0 (cv_bvl_Bool (cv$Num 1))) cv1
                  (cv_if (cv_eq cv0 (cv_bvl_Bool (cv$Num 0))) cv2 (cv$Pair (cv$Num 1) (cv$Pair cv0 (cv$Pair cv1 cv2)))))
             (cv_if (cv_ispair cv_v)
                (let
                   cv0 = cv_oEL (cv_snd cv_v) cv_env
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd (cv_snd cv0))))
                           (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd (cv_snd cv0))))
                              (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd (cv_snd cv0))))
                                 (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd (cv_snd cv0))))
                                    (cv$Pair (cv$Num 8)
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                    (cv$Pair (cv$Num 7)
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                 (cv$Pair (cv$Num 6)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
                              (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd (cv_snd cv0))))
                                 (cv$Pair (cv$Num 5) (cv_snd (cv_snd (cv_snd cv0))))
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                           (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv0))))
                              (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd (cv_snd cv0))))
                                 (cv$Pair (cv$Num 3) (cv_snd (cv_snd (cv_snd cv0))))
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                              (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv0))))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                                 (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                                    (cv$Pair (cv$Num 0) (cv_add (cv_snd cv_v) (cv_snd (cv_snd (cv_snd cv0)))))
                                    (cv$Num 0))))) (cv$Pair (cv$Num 0) (cv_snd cv_v)))
                     (cv$Pair (cv$Num 0) (cv_snd cv_v))) (cv$Num 0))))) ∧
  ∀cv_v cv_env.
    cv_bvl_const_compile_list cv_env cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair (cv_bvl_const_compile_sing cv_env (cv_fst cv_v)) (cv_bvl_const_compile_list cv_env (cv_snd cv_v)))
      (cv$Num 0) -/
mutual
def cv_bvl_const_compile_sing : cv → cv → cv
  | cv_env, cv_v =>
    if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
            cv_bvl_const_SmartOp (cv_fst (cv_snd cv_v)) (cv_bvl_const_compile_list cv_env (cv_snd (cv_snd cv_v)))
          else
            let cv0 := cv_oEL (cv_snd (cv_snd cv_v)) cv_env;
            cv_if (cv_ispair cv0)
              (cv_if (cv_ispair (cv_snd cv0))
                (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd (cv_snd cv0))))
                  (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                  (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv0))))
                    (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                    (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv0))))
                      (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                        (cv.Pair (cv.Num 7)
                          (cv.Pair (cv_fst (cv_snd cv_v)) (cv_add (cv_snd (cv_snd cv_v)) (cv_snd (cv_snd (cv_snd cv0))))))
                        (cv.Num 0)))))
                (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
              (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
        else
          cv.Pair (cv.Num 6)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                (cv_bvl_const_compile_list cv_env (cv_snd (cv_snd (cv_snd cv_v))))))
      else
        if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
          cv.Pair (cv.Num 5) (cv_bvl_const_compile_sing cv_env (cv_snd cv_v))
        else
          cv.Pair (cv.Num 4)
            (cv.Pair (cv_bvl_const_compile_sing cv_env (cv_fst (cv_snd cv_v)))
              (cv_bvl_const_compile_sing (cv.Pair (cv.Num 0) cv_env) (cv_snd (cv_snd cv_v))))
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          cv.Pair (cv.Num 3) (cv_bvl_const_compile_sing cv_env (cv_snd cv_v))
        else
          let cv0 := cv_bvl_const_compile_list cv_env (cv_fst (cv_snd cv_v));
          cv.Pair (cv.Num 2)
            (cv.Pair (cv_MAP_delete_var cv0)
              (cv_bvl_const_compile_sing (cv_APPEND (cv_bvl_const_extract_list cv0) cv_env) (cv_snd (cv_snd cv_v))))
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          let cv0 := cv_bvl_const_compile_sing cv_env (cv_fst (cv_snd cv_v));
          let cv1 := cv_bvl_const_compile_sing cv_env (cv_fst (cv_snd (cv_snd cv_v)));
          let cv2 := cv_bvl_const_compile_sing cv_env (cv_snd (cv_snd (cv_snd cv_v)));
          cv_if (cv_eq cv0 (cv_bvl_Bool (cv.Num 1))) cv1
            (cv_if (cv_eq cv0 (cv_bvl_Bool (cv.Num 0))) cv2 (cv.Pair (cv.Num 1) (cv.Pair cv0 (cv.Pair cv1 cv2))))
        else
          cv_if (cv_ispair cv_v)
            (let cv0 := cv_oEL (cv_snd cv_v) cv_env;
            cv_if (cv_ispair cv0)
              (cv_if (cv_ispair (cv_snd cv0))
                (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd (cv_snd cv0))))
                  (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd (cv_snd cv0))))
                    (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd (cv_snd cv0))))
                      (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd (cv_snd cv0))))
                        (cv.Pair (cv.Num 8)
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                        (cv.Pair (cv.Num 7)
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                      (cv.Pair (cv.Num 6)
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
                    (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd (cv_snd cv0))))
                      (cv.Pair (cv.Num 5) (cv_snd (cv_snd (cv_snd cv0))))
                      (cv.Pair (cv.Num 4)
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                  (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv0))))
                    (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd (cv_snd cv0))))
                      (cv.Pair (cv.Num 3) (cv_snd (cv_snd (cv_snd cv0))))
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                    (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv0))))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                        (cv.Pair (cv.Num 0) (cv_add (cv_snd cv_v) (cv_snd (cv_snd (cv_snd cv0))))) (cv.Num 0)))))
                (cv.Pair (cv.Num 0) (cv_snd cv_v)))
              (cv.Pair (cv.Num 0) (cv_snd cv_v)))
            (cv.Num 0)
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_bvl_const_compile_list : cv → cv → cv
  | cv_env, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      cv.Pair (cv_bvl_const_compile_sing cv_env (cv_fst cv_v)) (cv_bvl_const_compile_list cv_env (cv_snd cv_v))
    else cv.Num 0
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_x. cv_bvl_const_compile_exp cv_x = cv_bvl_const_compile_sing (cv$Num 0) cv_x -/
def cv_bvl_const_compile_exp (cv_x : cv) : cv := cv_bvl_const_compile_sing (cv.Num 0) cv_x

/- HOL4: ∀cv_y_fvs cv_x_v.
    cv_FILTER_lam_IS_SOME_lookup cv_x_v cv_y_fvs =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_ispair (cv_lookup (cv_fst cv_x_v) cv_y_fvs))
         (cv$Pair (cv_fst cv_x_v) (cv_FILTER_lam_IS_SOME_lookup (cv_snd cv_x_v) cv_y_fvs))
         (cv_FILTER_lam_IS_SOME_lookup (cv_snd cv_x_v) cv_y_fvs)) (cv$Num 0) -/
def cv_FILTER_lam_IS_SOME_lookup (cv_x_v : cv) (cv_y_fvs : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_ispair (cv_lookup (cv_fst cv_x_v) cv_y_fvs))
      (cv.Pair (cv_fst cv_x_v) (cv_FILTER_lam_IS_SOME_lookup (cv_snd cv_x_v) cv_y_fvs))
      (cv_FILTER_lam_IS_SOME_lookup (cv_snd cv_x_v) cv_y_fvs))
    (cv.Num 0)

/- HOL4: ∀cv_xs cv_x. cv_bvl_handle_SmartLet cv_xs cv_x = cv_if (cv_NULL cv_xs) cv_x (cv$Pair (cv$Num 2) (cv$Pair cv_xs cv_x)) -/
def cv_bvl_handle_SmartLet (cv_xs : cv) (cv_x : cv) : cv :=
  cv_if (cv_NULL cv_xs) cv_x (cv.Pair (cv.Num 2) (cv.Pair cv_xs cv_x))

/- HOL4: ∀cv_x_v cv_x_i.
    cv_genlist_0_I cv_x_v cv_x_i =
    cv_if (cv_lt (cv$Num 0) cv_x_v)
      (let cv0 = cv_sub cv_x_v (cv$Num 1) in cv$Pair cv_x_i (cv_genlist_0_I cv0 (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_genlist_0_I (cv_x_v : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_x_v)
    (let cv0 := cv_sub cv_x_v (cv.Num 1);
    cv.Pair cv_x_i (cv_genlist_0_I cv0 (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_y_v cv_x_v cv_x_i.
    cv_genlist_0_lam_LET_lam_option_C cv_x_v cv_y_v cv_x_i =
    cv_if (cv_lt (cv$Num 0) cv_x_v)
      (let
         cv0 = cv_sub cv_x_v (cv$Num 1)
       in
         cv$Pair
           (let
              cv1 = cv_ALOOKUP cv_y_v cv_x_i
            in
              cv_if (cv_ispair cv1) (cv$Pair (cv$Num 0) (cv_snd cv1))
                (cv$Pair (cv$Num 8) (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0))))
           (cv_genlist_0_lam_LET_lam_option_C cv0 cv_y_v (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_genlist_0_lam_LET_lam_option_C (cv_x_v : cv) (cv_y_v : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_x_v)
    (let cv0 := cv_sub cv_x_v (cv.Num 1);
    cv.Pair
      (let cv1 := cv_ALOOKUP cv_y_v cv_x_i;
      cv_if (cv_ispair cv1) (cv.Pair (cv.Num 0) (cv_snd cv1))
        (cv.Pair (cv.Num 8) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0))))
      (cv_genlist_0_lam_LET_lam_option_C cv0 cv_y_v (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_i.
    cv_list_mapi_0_lam_lam__ cv_x_v cv_x_i =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Pair (cv_fst cv_x_v) cv_x_i) (cv_list_mapi_0_lam_lam__ (cv_snd cv_x_v) (cv_add cv_x_i (cv$Num 1))))
      (cv$Num 0) -/
def cv_list_mapi_0_lam_lam__ (cv_x_v : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Pair (cv_fst cv_x_v) cv_x_i) (cv_list_mapi_0_lam_lam__ (cv_snd cv_x_v) (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_env_length cv_fvs cv_body.
    cv_bvl_handle_LetLet cv_env_length cv_fvs cv_body =
    (let
       cv0 = cv_genlist_0_I cv_env_length (cv$Num 0);
       cv1 = cv_FILTER_lam_IS_SOME_lookup cv0 cv_fvs;
       cv2 = cv_list_mapi_0_lam_lam__ cv1 (cv$Num 0);
       cv3 = cv_genlist_0_lam_LET_lam_option_C cv_env_length cv2 (cv$Num 0)
     in
       cv$Pair (cv$Num 2) (cv$Pair (cv_MAP_Var cv1) (cv_bvl_handle_SmartLet cv3 cv_body))) -/
def cv_bvl_handle_LetLet (cv_env_length : cv) (cv_fvs : cv) (cv_body : cv) : cv :=
  let cv0 := cv_genlist_0_I cv_env_length (cv.Num 0);
  let cv1 := cv_FILTER_lam_IS_SOME_lookup cv0 cv_fvs;
  let cv2 := cv_list_mapi_0_lam_lam__ cv1 (cv.Num 0);
  let cv3 := cv_genlist_0_lam_LET_lam_option_C cv_env_length cv2 (cv.Num 0);
  cv.Pair (cv.Num 2) (cv.Pair (cv_MAP_Var cv1) (cv_bvl_handle_SmartLet cv3 cv_body))

/- HOL4: ∀cv_v cv_s cv_n.
    cv_db_vars_db_to_set_acc cv_n cv_v cv_s =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_db_vars_db_to_set_acc cv_n (cv_fst (cv_snd cv_v))
               (cv_db_vars_db_to_set_acc cv_n (cv_snd (cv_snd cv_v)) cv_s))
            (cv_db_vars_db_to_set_acc (cv_add cv_n (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v)) cv_s))
         (cv_if (cv_lt (cv_snd cv_v) cv_n) cv_s (cv_insert (cv_sub (cv_snd cv_v) cv_n) (cv$Num 0) cv_s))) cv_s -/
def cv_db_vars_db_to_set_acc (cv_n : cv) (cv_v : cv) (cv_s : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv_db_vars_db_to_set_acc cv_n (cv_fst (cv_snd cv_v))
          (cv_db_vars_db_to_set_acc cv_n (cv_snd (cv_snd cv_v)) cv_s))
        (cv_db_vars_db_to_set_acc (cv_add cv_n (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v)) cv_s))
      (cv_if (cv_lt (cv_snd cv_v) cv_n) cv_s (cv_insert (cv_sub (cv_snd cv_v) cv_n) (cv.Num 0) cv_s)))
    cv_s

/- HOL4: ∀cv_db. cv_db_vars_db_to_set cv_db = cv_db_vars_db_to_set_acc (cv$Num 0) cv_db (cv$Num 0) -/
def cv_db_vars_db_to_set (cv_db : cv) : cv := cv_db_vars_db_to_set_acc (cv.Num 0) cv_db (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDL_lam_lam_Union_Var_Empty cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv_FOLDL_lam_lam_Union_Var_Empty (cv_snd cv_x_v)
         (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 1) (cv_fst cv_x_v)) cv_x_e))) cv_x_e -/
def cv_FOLDL_lam_lam_Union_Var_Empty (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_FOLDL_lam_lam_Union_Var_Empty (cv_snd cv_x_v)
      (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 1) (cv_fst cv_x_v)) cv_x_e)))
    cv_x_e

/- HOL4: ∀cv_vs. cv_db_vars_vars_from_list cv_vs = cv_FOLDL_lam_lam_Union_Var_Empty cv_vs (cv$Num 0) -/
def cv_db_vars_vars_from_list (cv_vs : cv) : cv := cv_FOLDL_lam_lam_Union_Var_Empty cv_vs (cv.Num 0)

/- HOL4: ∀cv_e cv_env_size cv_live cv_s cv_limit cv_nr.
    cv_bvl_handle_OptionalLetLet_sing cv_e cv_env_size cv_live cv_s cv_limit cv_nr =
    cv_if (cv_lt cv_s cv_limit) (cv$Pair cv_e (cv$Pair cv_live (cv$Pair cv_s cv_nr)))
      (let
         cv0 = cv_db_vars_db_to_set cv_live;
         cv1 = cv_db_vars_vars_from_list (cv_map_fst (cv_toAList cv0))
       in
         cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv_bvl_handle_LetLet cv_env_size cv0 cv_e)))
           (cv$Pair cv1 (cv$Pair (cv$Num 0) cv_nr))) -/
def cv_bvl_handle_OptionalLetLet_sing (cv_e : cv) (cv_env_size : cv) (cv_live : cv) (cv_s : cv) (cv_limit : cv) (cv_nr : cv) : cv :=
  cv_if (cv_lt cv_s cv_limit) (cv.Pair cv_e (cv.Pair cv_live (cv.Pair cv_s cv_nr)))
    (let cv0 := cv_db_vars_db_to_set cv_live;
    let cv1 := cv_db_vars_vars_from_list (cv_map_fst (cv_toAList cv0));
    cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv_bvl_handle_LetLet cv_env_size cv0 cv_e)))
      (cv.Pair cv1 (cv.Pair (cv.Num 0) cv_nr)))

/- HOL4: ∀cv_t1 cv_t2.
    cv_db_vars_mk_Union cv_t1 cv_t2 =
    cv_if (cv_eq cv_t1 (cv$Num 0)) cv_t2
      (cv_if (cv_eq cv_t2 (cv$Num 0)) cv_t1 (cv$Pair (cv$Num 3) (cv$Pair cv_t1 cv_t2))) -/
def cv_db_vars_mk_Union (cv_t1 : cv) (cv_t2 : cv) : cv :=
  cv_if (cv_eq cv_t1 (cv.Num 0)) cv_t2 (cv_if (cv_eq cv_t2 (cv.Num 0)) cv_t1 (cv.Pair (cv.Num 3) (cv.Pair cv_t1 cv_t2)))

/- HOL4: (∀cv_v cv_n cv_l.
     cv_bvl_handle_compile_sing cv_l cv_n cv_v =
     cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                (let
                   cv0 = cv_bvl_handle_compile_list cv_l cv_n (cv_snd (cv_snd cv_v))
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                           (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Pair (cv$Num 8) (cv$Num 2)))
                              (cv$Pair (cv$Pair (cv$Num 8) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_fst cv0)))
                                 (cv$Pair (cv_fst (cv_snd cv0))
                                    (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd cv0))) (cv$Num 1)) (cv$Num 0))))
                              (cv_bvl_handle_OptionalLetLet_sing
                                 (cv$Pair (cv$Num 8) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_fst cv0))) cv_n
                                 (cv_fst (cv_snd cv0)) (cv_add (cv_fst (cv_snd (cv_snd cv0))) (cv$Num 1)) cv_l
                                 (cv_snd (cv_snd (cv_snd cv0))))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                (cv_if (cv_lt (cv_snd (cv_snd cv_v)) cv_n)
                   (cv$Pair (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                      (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_snd cv_v))) (cv$Pair (cv$Num 1) (cv$Num 0))))
                   (cv$Pair
                      (cv$Pair (cv$Num 8) (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))
                      (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 1))))))
             (let
                cv0 = cv_bvl_handle_compile_list cv_l cv_n (cv_snd (cv_snd (cv_snd cv_v)))
              in
                cv_if (cv_ispair cv0)
                  (cv_if (cv_ispair (cv_snd cv0))
                     (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                        (cv_bvl_handle_OptionalLetLet_sing
                           (cv$Pair (cv$Num 6)
                              (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst cv0))))
                           cv_n (cv_fst (cv_snd cv0)) (cv_add (cv_fst (cv_snd (cv_snd cv0))) (cv$Num 1)) cv_l (cv$Num 0))
                        (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
             (let
                cv0 = cv_bvl_handle_compile_sing cv_l cv_n (cv_snd cv_v)
              in
                cv_if (cv_ispair cv0)
                  (cv_if (cv_ispair (cv_snd cv0))
                     (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                        (cv$Pair (cv$Pair (cv$Num 5) (cv_fst cv0))
                           (cv$Pair (cv_fst (cv_snd cv0))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0)))))) (cv$Num 0))
                     (cv$Num 0)) (cv$Num 0))
             (let
                cv0 = cv_bvl_handle_compile_sing cv_l cv_n (cv_fst (cv_snd cv_v))
              in
                cv_if (cv_ispair cv0)
                  (cv_if (cv_ispair (cv_snd cv0))
                     (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                        (cv_if (cv_snd (cv_snd (cv_snd cv0)))
                           (cv$Pair (cv_fst cv0)
                              (cv$Pair (cv_fst (cv_snd cv0)) (cv$Pair (cv_fst (cv_snd (cv_snd cv0))) (cv$Num 1))))
                           (let
                              cv1 = cv_bvl_handle_compile_sing cv_l (cv_add cv_n (cv$Num 1)) (cv_snd (cv_snd cv_v))
                            in
                              cv_if (cv_ispair cv1)
                                (cv_if (cv_ispair (cv_snd cv1))
                                   (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
                                      (cv$Pair
                                         (cv$Pair (cv$Num 4)
                                            (cv$Pair
                                               (cv_bvl_handle_LetLet cv_n (cv_db_vars_db_to_set (cv_fst (cv_snd cv0)))
                                                  (cv_fst cv0)) (cv_fst cv1)))
                                         (cv$Pair
                                            (cv_db_vars_mk_Union (cv_fst (cv_snd cv0))
                                               (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv1)))))
                                            (cv$Pair (cv_fst (cv_snd (cv_snd cv1))) (cv_snd (cv_snd (cv_snd cv1))))))
                                      (cv$Num 0)) (cv$Num 0)) (cv$Num 0))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (let
                cv0 = cv_bvl_handle_compile_sing cv_l cv_n (cv_snd cv_v)
              in
                cv_if (cv_ispair cv0)
                  (cv_if (cv_ispair (cv_snd cv0))
                     (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                        (cv_bvl_handle_OptionalLetLet_sing (cv$Pair (cv$Num 3) (cv_fst cv0)) cv_n (cv_fst (cv_snd cv0))
                           (cv_add (cv_fst (cv_snd (cv_snd cv0))) (cv$Num 1)) cv_l (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                  (cv$Num 0))
             (cv_if (cv_NULL (cv_fst (cv_snd cv_v))) (cv_bvl_handle_compile_sing cv_l cv_n (cv_snd (cv_snd cv_v)))
                (let
                   cv0 = cv_LENGTH (cv_fst (cv_snd cv_v));
                   cv1 = cv_bvl_handle_compile_list cv_l cv_n (cv_fst (cv_snd cv_v))
                 in
                   cv_if (cv_ispair cv1)
                     (cv_if (cv_ispair (cv_snd cv1))
                        (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
                           (let
                              cv2 = cv_bvl_handle_compile_sing cv_l (cv_add cv_n cv0) (cv_snd (cv_snd cv_v))
                            in
                              cv_if (cv_ispair cv2)
                                (cv_if (cv_ispair (cv_snd cv2))
                                   (cv_if (cv_ispair (cv_snd (cv_snd cv2)))
                                      (cv_bvl_handle_OptionalLetLet_sing
                                         (cv$Pair (cv$Num 2) (cv$Pair (cv_fst cv1) (cv_fst cv2))) cv_n
                                         (cv_db_vars_mk_Union (cv_fst (cv_snd cv1))
                                            (cv$Pair (cv$Num 2) (cv$Pair cv0 (cv_fst (cv_snd cv2)))))
                                         (cv_add (cv_add (cv_fst (cv_snd (cv_snd cv1))) (cv_fst (cv_snd (cv_snd cv2))))
                                            (cv$Num 1)) cv_l
                                         (cv_if (cv_snd (cv_snd (cv_snd cv1))) (cv_snd (cv_snd (cv_snd cv2))) (cv$Num 0)))
                                      (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (let
                cv0 = cv_bvl_handle_compile_sing cv_l cv_n (cv_fst (cv_snd cv_v))
              in
                cv_if (cv_ispair cv0)
                  (cv_if (cv_ispair (cv_snd cv0))
                     (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                        (let
                           cv1 = cv_bvl_handle_compile_sing cv_l cv_n (cv_fst (cv_snd (cv_snd cv_v)))
                         in
                           cv_if (cv_ispair cv1)
                             (cv_if (cv_ispair (cv_snd cv1))
                                (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
                                   (let
                                      cv2 = cv_bvl_handle_compile_sing cv_l cv_n (cv_snd (cv_snd (cv_snd cv_v)))
                                    in
                                      cv_if (cv_ispair cv2)
                                        (cv_if (cv_ispair (cv_snd cv2))
                                           (cv_if (cv_ispair (cv_snd (cv_snd cv2)))
                                              (cv_bvl_handle_OptionalLetLet_sing
                                                 (cv$Pair (cv$Num 1)
                                                    (cv$Pair (cv_fst cv0) (cv$Pair (cv_fst cv1) (cv_fst cv2)))) cv_n
                                                 (cv_db_vars_mk_Union (cv_fst (cv_snd cv0))
                                                    (cv_db_vars_mk_Union (cv_fst (cv_snd cv1)) (cv_fst (cv_snd cv2))))
                                                 (cv_add
                                                    (cv_add
                                                       (cv_add (cv_fst (cv_snd (cv_snd cv0)))
                                                          (cv_fst (cv_snd (cv_snd cv1)))) (cv_fst (cv_snd (cv_snd cv2))))
                                                    (cv$Num 1)) cv_l
                                                 (cv_if (cv_snd (cv_snd (cv_snd cv0)))
                                                    (cv_if (cv_snd (cv_snd (cv_snd cv1))) (cv_snd (cv_snd (cv_snd cv2)))
                                                       (cv$Num 0)) (cv$Num 0))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                                   (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
             (cv_if (cv_ispair cv_v)
                (cv_if (cv_lt (cv_snd cv_v) cv_n)
                   (cv$Pair (cv$Pair (cv$Num 0) (cv_snd cv_v))
                      (cv$Pair (cv$Pair (cv$Num 1) (cv_snd cv_v)) (cv$Pair (cv$Num 1) (cv$Num 1))))
                   (cv$Pair
                      (cv$Pair (cv$Num 8) (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))
                      (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 1))))) (cv$Num 0))))) ∧
  ∀cv_v cv_n cv_l.
    cv_bvl_handle_compile_list cv_l cv_n cv_v =
    cv_if (cv_ispair cv_v)
      (let
         cv0 = cv_bvl_handle_compile_sing cv_l cv_n (cv_fst cv_v)
       in
         cv_if (cv_ispair cv0)
           (cv_if (cv_ispair (cv_snd cv0))
              (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                 (let
                    cv1 = cv_bvl_handle_compile_list cv_l cv_n (cv_snd cv_v)
                  in
                    cv_if (cv_ispair cv1)
                      (cv_if (cv_ispair (cv_snd cv1))
                         (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
                            (cv$Pair (cv$Pair (cv_fst cv0) (cv_fst cv1))
                               (cv$Pair (cv_db_vars_mk_Union (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1)))
                                  (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd cv0))) (cv_fst (cv_snd (cv_snd cv1))))
                                     (cv_if (cv_snd (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv1))) (cv$Num 0)))))
                            (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
      (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 1)))) -/
mutual
def cv_bvl_handle_compile_sing : cv → cv → cv → cv
  | cv_l, cv_n, cv_v =>
    if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
            let cv0 := cv_bvl_handle_compile_list cv_l cv_n (cv_snd (cv_snd cv_v));
            cv_if (cv_ispair cv0)
              (cv_if (cv_ispair (cv_snd cv0))
                (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                  (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv.Pair (cv.Num 8) (cv.Num 2)))
                    (cv.Pair (cv.Pair (cv.Num 8) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_fst cv0)))
                      (cv.Pair (cv_fst (cv_snd cv0))
                        (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd cv0))) (cv.Num 1)) (cv.Num 0))))
                    (cv_bvl_handle_OptionalLetLet_sing (cv.Pair (cv.Num 8) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_fst cv0)))
                      cv_n (cv_fst (cv_snd cv0)) (cv_add (cv_fst (cv_snd (cv_snd cv0))) (cv.Num 1)) cv_l
                      (cv_snd (cv_snd (cv_snd cv0)))))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Num 0)
          else
            cv_if (cv_lt (cv_snd (cv_snd cv_v)) cv_n)
              (cv.Pair (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_snd cv_v))) (cv.Pair (cv.Num 1) (cv.Num 0))))
              (cv.Pair (cv.Pair (cv.Num 8) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0)))
                (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 1))))
        else
          let cv0 := cv_bvl_handle_compile_list cv_l cv_n (cv_snd (cv_snd (cv_snd cv_v)));
          cv_if (cv_ispair cv0)
            (cv_if (cv_ispair (cv_snd cv0))
              (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                (cv_bvl_handle_OptionalLetLet_sing
                  (cv.Pair (cv.Num 6)
                    (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst cv0))))
                  cv_n (cv_fst (cv_snd cv0)) (cv_add (cv_fst (cv_snd (cv_snd cv0))) (cv.Num 1)) cv_l (cv.Num 0))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0)
      else
        if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
          let cv0 := cv_bvl_handle_compile_sing cv_l cv_n (cv_snd cv_v);
          cv_if (cv_ispair cv0)
            (cv_if (cv_ispair (cv_snd cv0))
              (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                (cv.Pair (cv.Pair (cv.Num 5) (cv_fst cv0))
                  (cv.Pair (cv_fst (cv_snd cv0)) (cv.Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0))))))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0)
        else
          let cv0 := cv_bvl_handle_compile_sing cv_l cv_n (cv_fst (cv_snd cv_v));
          if h : c2b (cv_ispair cv0) then
            if h : c2b (cv_ispair (cv_snd cv0)) then
              if h : c2b (cv_ispair (cv_snd (cv_snd cv0))) then
                if h : c2b (cv_snd (cv_snd (cv_snd cv0))) then
                  cv.Pair (cv_fst cv0) (cv.Pair (cv_fst (cv_snd cv0)) (cv.Pair (cv_fst (cv_snd (cv_snd cv0))) (cv.Num 1)))
                else
                  let cv1 := cv_bvl_handle_compile_sing cv_l (cv_add cv_n (cv.Num 1)) (cv_snd (cv_snd cv_v));
                  cv_if (cv_ispair cv1)
                    (cv_if (cv_ispair (cv_snd cv1))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
                        (cv.Pair
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv_bvl_handle_LetLet cv_n (cv_db_vars_db_to_set (cv_fst (cv_snd cv0))) (cv_fst cv0))
                              (cv_fst cv1)))
                          (cv.Pair
                            (cv_db_vars_mk_Union (cv_fst (cv_snd cv0))
                              (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv1)))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv1))) (cv_snd (cv_snd (cv_snd cv1))))))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv.Num 0)
              else cv.Num 0
            else cv.Num 0
          else cv.Num 0
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          let cv0 := cv_bvl_handle_compile_sing cv_l cv_n (cv_snd cv_v);
          cv_if (cv_ispair cv0)
            (cv_if (cv_ispair (cv_snd cv0))
              (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                (cv_bvl_handle_OptionalLetLet_sing (cv.Pair (cv.Num 3) (cv_fst cv0)) cv_n (cv_fst (cv_snd cv0))
                  (cv_add (cv_fst (cv_snd (cv_snd cv0))) (cv.Num 1)) cv_l (cv.Num 0))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0)
        else
          if h : c2b (cv_NULL (cv_fst (cv_snd cv_v))) then cv_bvl_handle_compile_sing cv_l cv_n (cv_snd (cv_snd cv_v))
          else
            let cv0 := cv_LENGTH (cv_fst (cv_snd cv_v));
            let cv1 := cv_bvl_handle_compile_list cv_l cv_n (cv_fst (cv_snd cv_v));
            if h : c2b (cv_ispair cv1) then
              if h : c2b (cv_ispair (cv_snd cv1)) then
                if h : c2b (cv_ispair (cv_snd (cv_snd cv1))) then
                  let cv2 := cv_bvl_handle_compile_sing cv_l (cv_add cv_n cv0) (cv_snd (cv_snd cv_v));
                  cv_if (cv_ispair cv2)
                    (cv_if (cv_ispair (cv_snd cv2))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv2)))
                        (cv_bvl_handle_OptionalLetLet_sing (cv.Pair (cv.Num 2) (cv.Pair (cv_fst cv1) (cv_fst cv2))) cv_n
                          (cv_db_vars_mk_Union (cv_fst (cv_snd cv1))
                            (cv.Pair (cv.Num 2) (cv.Pair cv0 (cv_fst (cv_snd cv2)))))
                          (cv_add (cv_add (cv_fst (cv_snd (cv_snd cv1))) (cv_fst (cv_snd (cv_snd cv2)))) (cv.Num 1)) cv_l
                          (cv_if (cv_snd (cv_snd (cv_snd cv1))) (cv_snd (cv_snd (cv_snd cv2))) (cv.Num 0)))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv.Num 0)
                else cv.Num 0
              else cv.Num 0
            else cv.Num 0
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          let cv0 := cv_bvl_handle_compile_sing cv_l cv_n (cv_fst (cv_snd cv_v));
          if h : c2b (cv_ispair cv0) then
            if h : c2b (cv_ispair (cv_snd cv0)) then
              if h : c2b (cv_ispair (cv_snd (cv_snd cv0))) then
                let cv1 := cv_bvl_handle_compile_sing cv_l cv_n (cv_fst (cv_snd (cv_snd cv_v)));
                if h : c2b (cv_ispair cv1) then
                  if h : c2b (cv_ispair (cv_snd cv1)) then
                    if h : c2b (cv_ispair (cv_snd (cv_snd cv1))) then
                      let cv2 := cv_bvl_handle_compile_sing cv_l cv_n (cv_snd (cv_snd (cv_snd cv_v)));
                      cv_if (cv_ispair cv2)
                        (cv_if (cv_ispair (cv_snd cv2))
                          (cv_if (cv_ispair (cv_snd (cv_snd cv2)))
                            (cv_bvl_handle_OptionalLetLet_sing
                              (cv.Pair (cv.Num 1) (cv.Pair (cv_fst cv0) (cv.Pair (cv_fst cv1) (cv_fst cv2)))) cv_n
                              (cv_db_vars_mk_Union (cv_fst (cv_snd cv0))
                                (cv_db_vars_mk_Union (cv_fst (cv_snd cv1)) (cv_fst (cv_snd cv2))))
                              (cv_add
                                (cv_add (cv_add (cv_fst (cv_snd (cv_snd cv0))) (cv_fst (cv_snd (cv_snd cv1))))
                                  (cv_fst (cv_snd (cv_snd cv2))))
                                (cv.Num 1))
                              cv_l
                              (cv_if (cv_snd (cv_snd (cv_snd cv0)))
                                (cv_if (cv_snd (cv_snd (cv_snd cv1))) (cv_snd (cv_snd (cv_snd cv2))) (cv.Num 0))
                                (cv.Num 0)))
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
            (cv_if (cv_lt (cv_snd cv_v) cv_n)
              (cv.Pair (cv.Pair (cv.Num 0) (cv_snd cv_v))
                (cv.Pair (cv.Pair (cv.Num 1) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv.Num 1))))
              (cv.Pair (cv.Pair (cv.Num 8) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0)))
                (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 1)))))
            (cv.Num 0)
  termination_by _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_bvl_handle_compile_list : cv → cv → cv → cv
  | cv_l, cv_n, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      let cv0 := cv_bvl_handle_compile_sing cv_l cv_n (cv_fst cv_v);
      if h : c2b (cv_ispair cv0) then
        if h : c2b (cv_ispair (cv_snd cv0)) then
          if h : c2b (cv_ispair (cv_snd (cv_snd cv0))) then
            let cv1 := cv_bvl_handle_compile_list cv_l cv_n (cv_snd cv_v);
            cv_if (cv_ispair cv1)
              (cv_if (cv_ispair (cv_snd cv1))
                (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
                  (cv.Pair (cv.Pair (cv_fst cv0) (cv_fst cv1))
                    (cv.Pair (cv_db_vars_mk_Union (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1)))
                      (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd cv0))) (cv_fst (cv_snd (cv_snd cv1))))
                        (cv_if (cv_snd (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv1))) (cv.Num 0)))))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Num 0)
          else cv.Num 0
        else cv.Num 0
      else cv.Num 0
    else cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 1)))
  termination_by _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: (∀cv_v.
     cv_bvl_handle_can_raise cv_v =
     cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Pair (cv$Num 8) (cv$Num 2))) (cv$Num 1)
                   (cv_bvl_handle_can_raise1 (cv_snd (cv_snd cv_v)))) (cv$Num 1)) (cv$Num 1))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv_bvl_handle_can_raise (cv_snd cv_v))
             (cv_bvl_handle_can_raise (cv_snd (cv_snd cv_v)))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Num 1)
             (cv_if (cv_bvl_handle_can_raise (cv_snd (cv_snd cv_v))) (cv$Num 1)
                (cv_bvl_handle_can_raise1 (cv_fst (cv_snd cv_v)))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv_if (cv_bvl_handle_can_raise (cv_fst (cv_snd cv_v))) (cv$Num 1)
                (cv_if (cv_bvl_handle_can_raise (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 1)
                   (cv_bvl_handle_can_raise (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)))) ∧
  ∀cv_v.
    cv_bvl_handle_can_raise1 cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_bvl_handle_can_raise (cv_fst cv_v)) (cv$Num 1) (cv_bvl_handle_can_raise1 (cv_snd cv_v))) (cv$Num 0) -/
mutual
def cv_bvl_handle_can_raise (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
          (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv.Pair (cv.Num 8) (cv.Num 2))) (cv.Num 1)
            (cv_bvl_handle_can_raise1 (cv_snd (cv_snd cv_v))))
          (cv.Num 1))
        (cv.Num 1))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv_bvl_handle_can_raise (cv_snd cv_v))
        (cv_bvl_handle_can_raise (cv_snd (cv_snd cv_v)))))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Num 1)
        (cv_if (cv_bvl_handle_can_raise (cv_snd (cv_snd cv_v))) (cv.Num 1)
          (cv_bvl_handle_can_raise1 (cv_fst (cv_snd cv_v)))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv_if (cv_bvl_handle_can_raise (cv_fst (cv_snd cv_v))) (cv.Num 1)
          (cv_if (cv_bvl_handle_can_raise (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 1)
            (cv_bvl_handle_can_raise (cv_snd (cv_snd (cv_snd cv_v))))))
        (cv.Num 0)))
def cv_bvl_handle_can_raise1 (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_bvl_handle_can_raise (cv_fst cv_v)) (cv.Num 1) (cv_bvl_handle_can_raise1 (cv_snd cv_v))) (cv.Num 0)
end

/- HOL4: ∀cv_v.
    cv_bvl_handle_dest_handle_If cv_v =
    cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) (cv$Num 0)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
            (cv_if (cv_bvl_handle_can_raise (cv_fst (cv_snd cv_v))) (cv$Num 0)
               (cv_if (cv_bvl_handle_can_raise (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv_if (cv_bvl_handle_can_raise (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
                  (cv_if (cv_bvl_handle_can_raise (cv_snd (cv_snd (cv_snd cv_v))))
                     (cv_if (cv_bvl_handle_can_raise (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0)
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv_fst (cv_snd cv_v))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
                     (cv$Num 0)))) (cv$Num 0))) -/
def cv_bvl_handle_dest_handle_If (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) (cv_fst cv_v)) (cv.Num 0)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv_if (cv_bvl_handle_can_raise (cv_fst (cv_snd cv_v))) (cv.Num 0)
          (cv_if (cv_bvl_handle_can_raise (cv_fst (cv_snd (cv_snd cv_v))))
            (cv_if (cv_bvl_handle_can_raise (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
            (cv_if (cv_bvl_handle_can_raise (cv_snd (cv_snd (cv_snd cv_v))))
              (cv_if (cv_bvl_handle_can_raise (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 0)
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
              (cv.Num 0))))
        (cv.Num 0)))
theorem cv_bvl_handle_dest_handle_If_le (v : cv) : cvp (cv_bvl_handle_dest_handle_If v) = 1 → sizeOf (cv_fst (cv_snd (cv_snd (cv_bvl_handle_dest_handle_If v)))) < sizeOf v ∧ sizeOf (cv_fst (cv_snd (cv_snd (cv_snd (cv_bvl_handle_dest_handle_If v))))) < sizeOf v ∧ sizeOf (cv_snd (cv_snd (cv_snd (cv_snd (cv_bvl_handle_dest_handle_If v))))) < sizeOf v := by cv_le [cv_bvl_handle_dest_handle_If]

/- HOL4: ∀cv_v.
    cv_bvl_handle_dest_handle_Let cv_v =
    cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) (cv$Num 0)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_bvl_handle_can_raise1 (cv_fst (cv_snd cv_v))) (cv$Num 0)
               (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))) (cv$Num 0)) -/
def cv_bvl_handle_dest_handle_Let (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) (cv_fst cv_v)) (cv.Num 0)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Num 0)
        (cv_if (cv_bvl_handle_can_raise1 (cv_fst (cv_snd cv_v))) (cv.Num 0)
          (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
      (cv.Num 0))
theorem cv_bvl_handle_dest_handle_Let_le (v : cv) : cvp (cv_bvl_handle_dest_handle_Let v) = 1 → sizeOf (cv_snd (cv_bvl_handle_dest_handle_Let v)) < sizeOf v := by cv_le [cv_bvl_handle_dest_handle_Let]

/- HOL4: ∀cv_v.
    cv_bvl_handle_dest_handle_Raise cv_v =
    cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) (cv$Num 0)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_if (cv_bvl_handle_can_raise (cv_snd cv_v)) (cv$Num 0) (cv$Pair (cv$Num 1) (cv_snd cv_v))) (cv$Num 0))
         (cv$Num 0)) -/
def cv_bvl_handle_dest_handle_Raise (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) (cv_fst cv_v)) (cv.Num 0)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv_if (cv_bvl_handle_can_raise (cv_snd cv_v)) (cv.Num 0) (cv.Pair (cv.Num 1) (cv_snd cv_v))) (cv.Num 0))
      (cv.Num 0))
theorem cv_bvl_handle_dest_handle_Raise_le (v : cv) : sizeOf (cv_snd (cv_bvl_handle_dest_handle_Raise v)) ≤ sizeOf v := by cv_le [cv_bvl_handle_dest_handle_Raise]

/- HOL4: (∀cv_v cv_l cv_d.
     cv_bvl_handle_handle_adj_vars cv_l cv_d cv_v =
     cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                (cv$Pair (cv$Num 8)
                   (cv$Pair (cv_fst (cv_snd cv_v)) (cv_bvl_handle_handle_adj_vars1 cv_l cv_d (cv_snd (cv_snd cv_v)))))
                (cv$Pair (cv$Num 7)
                   (cv$Pair (cv_fst (cv_snd cv_v))
                      (cv_if (cv_lt (cv_snd (cv_snd cv_v)) cv_l) (cv_snd (cv_snd cv_v))
                         (cv_add (cv_snd (cv_snd cv_v)) cv_d)))))
             (cv$Pair (cv$Num 6)
                (cv$Pair (cv_fst (cv_snd cv_v))
                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv_bvl_handle_handle_adj_vars1 cv_l cv_d (cv_snd (cv_snd (cv_snd cv_v))))))))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
             (cv$Pair (cv$Num 5) (cv_bvl_handle_handle_adj_vars cv_l cv_d (cv_snd cv_v)))
             (cv$Pair (cv$Num 4)
                (cv$Pair (cv_bvl_handle_handle_adj_vars cv_l cv_d (cv_fst (cv_snd cv_v)))
                   (cv_bvl_handle_handle_adj_vars (cv_add cv_l (cv$Num 1)) cv_d (cv_snd (cv_snd cv_v)))))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv$Pair (cv$Num 3) (cv_bvl_handle_handle_adj_vars cv_l cv_d (cv_snd cv_v)))
             (cv$Pair (cv$Num 2)
                (cv$Pair (cv_bvl_handle_handle_adj_vars1 cv_l cv_d (cv_fst (cv_snd cv_v)))
                   (cv_bvl_handle_handle_adj_vars (cv_add cv_l (cv_LENGTH (cv_fst (cv_snd cv_v)))) cv_d
                      (cv_snd (cv_snd cv_v))))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv$Pair (cv$Num 1)
                (cv$Pair (cv_bvl_handle_handle_adj_vars cv_l cv_d (cv_fst (cv_snd cv_v)))
                   (cv$Pair (cv_bvl_handle_handle_adj_vars cv_l cv_d (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv_bvl_handle_handle_adj_vars cv_l cv_d (cv_snd (cv_snd (cv_snd cv_v)))))))
             (cv_if (cv_ispair cv_v)
                (cv$Pair (cv$Num 0) (cv_if (cv_lt (cv_snd cv_v) cv_l) (cv_snd cv_v) (cv_add (cv_snd cv_v) cv_d)))
                (cv$Num 0))))) ∧
  ∀cv_v cv_l cv_d.
    cv_bvl_handle_handle_adj_vars1 cv_l cv_d cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair (cv_bvl_handle_handle_adj_vars cv_l cv_d (cv_fst cv_v))
         (cv_bvl_handle_handle_adj_vars1 cv_l cv_d (cv_snd cv_v))) (cv$Num 0) -/
mutual
def cv_bvl_handle_handle_adj_vars : cv → cv → cv → cv
  | cv_l, cv_d, cv_v =>
    if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
            cv.Pair (cv.Num 8)
              (cv.Pair (cv_fst (cv_snd cv_v)) (cv_bvl_handle_handle_adj_vars1 cv_l cv_d (cv_snd (cv_snd cv_v))))
          else
            cv.Pair (cv.Num 7)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv_if (cv_lt (cv_snd (cv_snd cv_v)) cv_l) (cv_snd (cv_snd cv_v)) (cv_add (cv_snd (cv_snd cv_v)) cv_d)))
        else
          cv.Pair (cv.Num 6)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                (cv_bvl_handle_handle_adj_vars1 cv_l cv_d (cv_snd (cv_snd (cv_snd cv_v))))))
      else
        if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
          cv.Pair (cv.Num 5) (cv_bvl_handle_handle_adj_vars cv_l cv_d (cv_snd cv_v))
        else
          cv.Pair (cv.Num 4)
            (cv.Pair (cv_bvl_handle_handle_adj_vars cv_l cv_d (cv_fst (cv_snd cv_v)))
              (cv_bvl_handle_handle_adj_vars (cv_add cv_l (cv.Num 1)) cv_d (cv_snd (cv_snd cv_v))))
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          cv.Pair (cv.Num 3) (cv_bvl_handle_handle_adj_vars cv_l cv_d (cv_snd cv_v))
        else
          cv.Pair (cv.Num 2)
            (cv.Pair (cv_bvl_handle_handle_adj_vars1 cv_l cv_d (cv_fst (cv_snd cv_v)))
              (cv_bvl_handle_handle_adj_vars (cv_add cv_l (cv_LENGTH (cv_fst (cv_snd cv_v)))) cv_d
                (cv_snd (cv_snd cv_v))))
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          cv.Pair (cv.Num 1)
            (cv.Pair (cv_bvl_handle_handle_adj_vars cv_l cv_d (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv_bvl_handle_handle_adj_vars cv_l cv_d (cv_fst (cv_snd (cv_snd cv_v))))
                (cv_bvl_handle_handle_adj_vars cv_l cv_d (cv_snd (cv_snd (cv_snd cv_v))))))
        else
          cv_if (cv_ispair cv_v)
            (cv.Pair (cv.Num 0) (cv_if (cv_lt (cv_snd cv_v) cv_l) (cv_snd cv_v) (cv_add (cv_snd cv_v) cv_d))) (cv.Num 0)
  termination_by _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_bvl_handle_handle_adj_vars1 : cv → cv → cv → cv
  | cv_l, cv_d, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      cv.Pair (cv_bvl_handle_handle_adj_vars cv_l cv_d (cv_fst cv_v))
        (cv_bvl_handle_handle_adj_vars1 cv_l cv_d (cv_snd cv_v))
    else cv.Num 0
  termination_by _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: (∀cv_v.
     cv_bvl_handle_handle_simp cv_v =
     cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                (cv$Pair (cv$Num 8)
                   (cv$Pair (cv_fst (cv_snd cv_v)) (cv_bvl_handle_handle_simp_list (cv_snd (cv_snd cv_v)))))
                (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
             (cv$Pair (cv$Num 6)
                (cv$Pair (cv_fst (cv_snd cv_v))
                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv_bvl_handle_handle_simp_list (cv_snd (cv_snd (cv_snd cv_v))))))))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv$Pair (cv$Num 5) (cv_bvl_handle_handle_simp (cv_snd cv_v)))
             (cv_bvl_handle_make_handle (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)) (cv$Num 0))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Pair (cv$Num 3) (cv_bvl_handle_handle_simp (cv_snd cv_v)))
             (cv$Pair (cv$Num 2)
                (cv$Pair (cv_bvl_handle_handle_simp_list (cv_fst (cv_snd cv_v)))
                   (cv_bvl_handle_handle_simp (cv_snd (cv_snd cv_v))))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv$Pair (cv$Num 1)
                (cv$Pair (cv_bvl_handle_handle_simp (cv_fst (cv_snd cv_v)))
                   (cv$Pair (cv_bvl_handle_handle_simp (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv_bvl_handle_handle_simp (cv_snd (cv_snd (cv_snd cv_v)))))))
             (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv_snd cv_v)) (cv$Num 0))))) ∧
  (∀cv_v.
     cv_bvl_handle_handle_simp_list cv_v =
     cv_if (cv_ispair cv_v)
       (cv$Pair (cv_bvl_handle_handle_simp (cv_fst cv_v)) (cv_bvl_handle_handle_simp_list (cv_snd cv_v))) (cv$Num 0)) ∧
  ∀cv_x2 cv_x1 cv_l.
    cv_bvl_handle_make_handle cv_x1 cv_x2 cv_l =
    (let
       cv0 = cv_bvl_handle_dest_handle_Raise cv_x1
     in
       cv_if (cv_ispair cv0)
         (cv$Pair (cv$Num 2)
            (cv$Pair (cv$Pair (cv_snd cv0) (cv$Num 0))
               (cv_bvl_handle_handle_adj_vars (cv$Num 1) cv_l (cv_bvl_handle_handle_simp cv_x2))))
         (let
            cv1 = cv_bvl_handle_dest_handle_Let cv_x1
          in
            cv_if (cv_ispair cv1)
              (cv_if (cv_ispair (cv_snd cv1))
                 (cv$Pair (cv$Num 2)
                    (cv$Pair (cv_bvl_handle_handle_simp_list (cv_fst (cv_snd cv1)))
                       (cv_bvl_handle_make_handle (cv_snd (cv_snd cv1)) cv_x2
                          (cv_add cv_l (cv_LENGTH (cv_fst (cv_snd cv1))))))) (cv$Num 0))
              (let
                 cv2 = cv_bvl_handle_dest_handle_If cv_x1
               in
                 cv_if (cv_ispair cv2)
                   (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv2)))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv2)))
                         (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv2))))
                            (cv$Pair (cv$Num 1)
                               (cv$Pair (cv_bvl_handle_handle_simp (cv_fst (cv_snd (cv_snd cv2))))
                                  (cv$Pair (cv_bvl_handle_handle_simp (cv_fst (cv_snd (cv_snd (cv_snd cv2)))))
                                     (cv_bvl_handle_make_handle (cv_snd (cv_snd (cv_snd (cv_snd cv2)))) cv_x2 cv_l))))
                            (cv$Num 0)) (cv$Num 0))
                      (cv_if (cv_ispair (cv_snd cv2))
                         (cv_if (cv_ispair (cv_snd (cv_snd cv2)))
                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv2))))
                               (cv$Pair (cv$Num 1)
                                  (cv$Pair (cv_bvl_handle_handle_simp (cv_fst (cv_snd (cv_snd cv2))))
                                     (cv$Pair
                                        (cv_bvl_handle_make_handle (cv_fst (cv_snd (cv_snd (cv_snd cv2)))) cv_x2 cv_l)
                                        (cv_bvl_handle_handle_simp (cv_snd (cv_snd (cv_snd (cv_snd cv2))))))))
                               (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
                   (cv$Pair (cv$Num 4)
                      (cv$Pair (cv_bvl_handle_handle_simp cv_x1)
                         (cv_bvl_handle_handle_adj_vars (cv$Num 1) cv_l (cv_bvl_handle_handle_simp cv_x2))))))) -/
mutual
def cv_bvl_handle_handle_simp : cv → cv
  | cv_v =>
    if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
            cv.Pair (cv.Num 8) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_bvl_handle_handle_simp_list (cv_snd (cv_snd cv_v))))
          else cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))
        else
          cv.Pair (cv.Num 6)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_bvl_handle_handle_simp_list (cv_snd (cv_snd (cv_snd cv_v))))))
      else
        if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then cv.Pair (cv.Num 5) (cv_bvl_handle_handle_simp (cv_snd cv_v))
        else cv_bvl_handle_make_handle (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)) (cv.Num 0)
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then cv.Pair (cv.Num 3) (cv_bvl_handle_handle_simp (cv_snd cv_v))
        else
          cv.Pair (cv.Num 2)
            (cv.Pair (cv_bvl_handle_handle_simp_list (cv_fst (cv_snd cv_v)))
              (cv_bvl_handle_handle_simp (cv_snd (cv_snd cv_v))))
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          cv.Pair (cv.Num 1)
            (cv.Pair (cv_bvl_handle_handle_simp (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv_bvl_handle_handle_simp (cv_fst (cv_snd (cv_snd cv_v))))
                (cv_bvl_handle_handle_simp (cv_snd (cv_snd (cv_snd cv_v))))))
        else cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 0) (cv_snd cv_v)) (cv.Num 0)
  termination_by v => (sizeOf v, 0)
  decreasing_by all_goals decreasing_with cv_less
def cv_bvl_handle_handle_simp_list : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      cv.Pair (cv_bvl_handle_handle_simp (cv_fst cv_v)) (cv_bvl_handle_handle_simp_list (cv_snd cv_v))
    else cv.Num 0
  termination_by v => (sizeOf v, 0)
  decreasing_by all_goals decreasing_with cv_less
def cv_bvl_handle_make_handle : cv → cv → cv → cv
  | cv_x1, cv_x2, cv_l =>
    let cv0 := cv_bvl_handle_dest_handle_Raise cv_x1;
    if h : c2b (cv_ispair cv0) then
      cv.Pair (cv.Num 2)
        (cv.Pair (cv.Pair (cv_snd cv0) (cv.Num 0))
          (cv_bvl_handle_handle_adj_vars (cv.Num 1) cv_l (cv_bvl_handle_handle_simp cv_x2)))
    else
      let cv1 := cv_bvl_handle_dest_handle_Let cv_x1;
      if h : c2b (cv_ispair cv1) then
        if h : c2b (cv_ispair (cv_snd cv1)) then
          cv.Pair (cv.Num 2)
            (cv.Pair (cv_bvl_handle_handle_simp_list (cv_fst (cv_snd cv1)))
              (cv_bvl_handle_make_handle (cv_snd (cv_snd cv1)) cv_x2 (cv_add cv_l (cv_LENGTH (cv_fst (cv_snd cv1))))))
        else cv.Num 0
      else
        let cv2 := cv_bvl_handle_dest_handle_If cv_x1;
        if h : c2b (cv_ispair cv2) then
          if h : c2b (cv_lt (cv.Num 0) (cv_fst (cv_snd cv2))) then
            if h : c2b (cv_ispair (cv_snd (cv_snd cv2))) then
              if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd cv2)))) then
                cv.Pair (cv.Num 1)
                  (cv.Pair (cv_bvl_handle_handle_simp (cv_fst (cv_snd (cv_snd cv2))))
                    (cv.Pair (cv_bvl_handle_handle_simp (cv_fst (cv_snd (cv_snd (cv_snd cv2)))))
                      (cv_bvl_handle_make_handle (cv_snd (cv_snd (cv_snd (cv_snd cv2)))) cv_x2 cv_l)))
              else cv.Num 0
            else cv.Num 0
          else
            if h : c2b (cv_ispair (cv_snd cv2)) then
              if h : c2b (cv_ispair (cv_snd (cv_snd cv2))) then
                if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd cv2)))) then
                  cv.Pair (cv.Num 1)
                    (cv.Pair (cv_bvl_handle_handle_simp (cv_fst (cv_snd (cv_snd cv2))))
                      (cv.Pair (cv_bvl_handle_make_handle (cv_fst (cv_snd (cv_snd (cv_snd cv2)))) cv_x2 cv_l)
                        (cv_bvl_handle_handle_simp (cv_snd (cv_snd (cv_snd (cv_snd cv2)))))))
                else cv.Num 0
              else cv.Num 0
            else cv.Num 0
        else
          cv.Pair (cv.Num 4)
            (cv.Pair (cv_bvl_handle_handle_simp cv_x1)
              (cv_bvl_handle_handle_adj_vars (cv.Num 1) cv_l (cv_bvl_handle_handle_simp cv_x2)))
  termination_by x1 x2 _ => (sizeOf x1 + sizeOf x2, 1)
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_cut_size cv_arity cv_e.
    cv_bvl_handle_compile_exp cv_cut_size cv_arity cv_e =
    cv_fst (cv_bvl_handle_compile_sing cv_cut_size cv_arity (cv_bvl_handle_handle_simp (cv_bvl_const_compile_exp cv_e))) -/
def cv_bvl_handle_compile_exp (cv_cut_size : cv) (cv_arity : cv) (cv_e : cv) : cv :=
  cv_fst (cv_bvl_handle_compile_sing cv_cut_size cv_arity (cv_bvl_handle_handle_simp (cv_bvl_const_compile_exp cv_e)))

/- HOL4: ∀cv_v.
    cv_bvl_handle_dest_Seq cv_v =
    cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) (cv$Num 0)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
               (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))) (cv$Num 0)
                     (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0)
                        (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0)
                           (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0)
                              (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                                 (cv_if (cv_eq (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 1))
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv_fst (cv_fst (cv_snd cv_v))) (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))))
                                    (cv$Num 0)) (cv$Num 0)))))) (cv$Num 0)) (cv$Num 0))) (cv$Num 0)) -/
def cv_bvl_handle_dest_Seq (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) (cv_fst cv_v)) (cv.Num 0)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Num 0)
        (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
          (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))) (cv.Num 0)
              (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 0)
                (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 0)
                  (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 0)
                    (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                      (cv_if (cv_eq (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 1))
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv_fst (cv_fst (cv_snd cv_v))) (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))))
                        (cv.Num 0))
                      (cv.Num 0))))))
            (cv.Num 0))
          (cv.Num 0)))
      (cv.Num 0))
theorem cv_bvl_handle_dest_Seq_le (v : cv) : cvp (cv_bvl_handle_dest_Seq v) = 1 → sizeOf (cv_snd (cv_bvl_handle_dest_Seq v)) < sizeOf v := by cv_le [cv_bvl_handle_dest_Seq]

/- HOL4: ∀cv_e cv_cut_size cv_acc.
    cv_bvl_handle_compile_seqs cv_cut_size cv_e cv_acc =
    (let
       cv0 = cv_bvl_handle_dest_Seq cv_e
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_snd cv0))
            (cv_bvl_handle_compile_seqs cv_cut_size (cv_fst (cv_snd cv0))
               (cv$Pair (cv$Num 1) (cv_bvl_handle_compile_seqs cv_cut_size (cv_snd (cv_snd cv0)) cv_acc))) (cv$Num 0))
         (let
            cv1 = cv_bvl_handle_compile_exp cv_cut_size (cv$Num 0) cv_e
          in
            cv_if (cv_ispair cv_acc)
              (cv$Pair (cv$Num 2)
                 (cv$Pair (cv$Pair cv1 (cv$Num 0))
                    (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv_snd cv_acc)))))))
              cv1)) -/
def cv_bvl_handle_compile_seqs (cv_cut_size : cv) (cv_e : cv) (cv_acc : cv) : cv :=
  let cv0 := cv_bvl_handle_dest_Seq cv_e;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_snd cv0))
      (cv_bvl_handle_compile_seqs cv_cut_size (cv_fst (cv_snd cv0))
        (cv.Pair (cv.Num 1) (cv_bvl_handle_compile_seqs cv_cut_size (cv_snd (cv_snd cv0)) cv_acc)))
      (cv.Num 0))
    (let cv1 := cv_bvl_handle_compile_exp cv_cut_size (cv.Num 0) cv_e;
    cv_if (cv_ispair cv_acc)
      (cv.Pair (cv.Num 2)
        (cv.Pair (cv.Pair cv1 (cv.Num 0))
          (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv_snd cv_acc)))))))
      cv1)

/- HOL4: ∀cv_split_seq cv_cut_size cv_arity cv_e.
    cv_bvl_handle_compile_any cv_split_seq cv_cut_size cv_arity cv_e =
    cv_if (cv_if (cv_eq cv_arity (cv$Num 0)) cv_split_seq (cv$Num 0))
      (cv_bvl_handle_compile_seqs cv_cut_size cv_e (cv$Num 0)) (cv_bvl_handle_compile_exp cv_cut_size cv_arity cv_e) -/
def cv_bvl_handle_compile_any (cv_split_seq : cv) (cv_cut_size : cv) (cv_arity : cv) (cv_e : cv) : cv :=
  cv_if (cv_if (cv_eq cv_arity (cv.Num 0)) cv_split_seq (cv.Num 0))
    (cv_bvl_handle_compile_seqs cv_cut_size cv_e (cv.Num 0)) (cv_bvl_handle_compile_exp cv_cut_size cv_arity cv_e)

/- HOL4: ∀cv_n cv_v0 cv_v.
    cv_bvl_inline_var_list cv_n cv_v0 cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst (cv_fst cv0)))) (cv$Num 0)
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_fst cv0)))) (cv$Num 0)
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_fst cv0)))) (cv$Num 0)
                     (cv_if (cv_ispair (cv_fst (cv_fst cv0)))
                        (cv_if (cv_ispair (cv_snd cv0))
                           (cv_if (cv_eq (cv_snd (cv_fst (cv_fst cv0))) cv_n)
                              (cv_bvl_inline_var_list (cv_add cv_n (cv$Num 1)) (cv_snd (cv_fst cv0))
                                 (cv_snd (cv_snd cv0))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))))
            (cv_if (cv_ispair (cv_snd cv0)) (cv$Num 0) (cv$Num 1))) (cv$Num 0)) -/
def cv_bvl_inline_var_list (cv_n : cv) (cv_v0 : cv) (cv_v : cv) : cv :=
  let cv0 := cv.Pair cv_v0 cv_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_fst cv0))
      (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_fst cv0)))) (cv.Num 0)
        (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_fst cv0)))) (cv.Num 0)
          (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_fst cv0)))) (cv.Num 0)
            (cv_if (cv_ispair (cv_fst (cv_fst cv0)))
              (cv_if (cv_ispair (cv_snd cv0))
                (cv_if (cv_eq (cv_snd (cv_fst (cv_fst cv0))) cv_n)
                  (cv_bvl_inline_var_list (cv_add cv_n (cv.Num 1)) (cv_snd (cv_fst cv0)) (cv_snd (cv_snd cv0)))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Num 0)))))
      (cv_if (cv_ispair (cv_snd cv0)) (cv.Num 0) (cv.Num 1)))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_args.
    cv_bvl_inline_dest_op cv_v cv_args =
    cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
               (cv_if (cv_bvl_inline_var_list (cv$Num 0) (cv_snd (cv_snd cv_v)) cv_args)
                  (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_bvl_inline_dest_op (cv_v : cv) (cv_args : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
          (cv_if (cv_bvl_inline_var_list (cv.Num 0) (cv_snd (cv_snd cv_v)) cv_args)
            (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_v))) (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: (∀cv_v.
     cv_bvl_inline_let_op_one cv_v =
     cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                (cv$Pair (cv$Num 8) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_bvl_inline_let_op_list (cv_snd (cv_snd cv_v)))))
                (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
             (cv$Pair (cv$Num 6)
                (cv$Pair (cv_fst (cv_snd cv_v))
                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_bvl_inline_let_op_list (cv_snd (cv_snd (cv_snd cv_v))))))))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv$Pair (cv$Num 5) (cv_bvl_inline_let_op_one (cv_snd cv_v)))
             (cv$Pair (cv$Num 4)
                (cv$Pair (cv_bvl_inline_let_op_one (cv_fst (cv_snd cv_v)))
                   (cv_bvl_inline_let_op_one (cv_snd (cv_snd cv_v)))))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Pair (cv$Num 3) (cv_bvl_inline_let_op_one (cv_snd cv_v)))
             (let
                cv0 = cv_bvl_inline_let_op_list (cv_fst (cv_snd cv_v));
                cv1 = cv_bvl_inline_let_op_one (cv_snd (cv_snd cv_v));
                cv2 = cv_bvl_inline_dest_op cv1 cv0
              in
                cv_if (cv_ispair cv2) (cv$Pair (cv$Num 8) (cv$Pair (cv_snd cv2) cv0))
                  (cv$Pair (cv$Num 2) (cv$Pair cv0 cv1))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv$Pair (cv$Num 1)
                (cv$Pair (cv_bvl_inline_let_op_one (cv_fst (cv_snd cv_v)))
                   (cv$Pair (cv_bvl_inline_let_op_one (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv_bvl_inline_let_op_one (cv_snd (cv_snd (cv_snd cv_v)))))))
             (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv_snd cv_v)) (cv$Num 0))))) ∧
  ∀cv_v.
    cv_bvl_inline_let_op_list cv_v =
    cv_if (cv_ispair cv_v) (cv$Pair (cv_bvl_inline_let_op_one (cv_fst cv_v)) (cv_bvl_inline_let_op_list (cv_snd cv_v)))
      (cv$Num 0) -/
mutual
def cv_bvl_inline_let_op_one (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
          (cv.Pair (cv.Num 8) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_bvl_inline_let_op_list (cv_snd (cv_snd cv_v)))))
          (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
        (cv.Pair (cv.Num 6)
          (cv.Pair (cv_fst (cv_snd cv_v))
            (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_bvl_inline_let_op_list (cv_snd (cv_snd (cv_snd cv_v))))))))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv.Pair (cv.Num 5) (cv_bvl_inline_let_op_one (cv_snd cv_v)))
        (cv.Pair (cv.Num 4)
          (cv.Pair (cv_bvl_inline_let_op_one (cv_fst (cv_snd cv_v)))
            (cv_bvl_inline_let_op_one (cv_snd (cv_snd cv_v)))))))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Pair (cv.Num 3) (cv_bvl_inline_let_op_one (cv_snd cv_v)))
        (let cv0 := cv_bvl_inline_let_op_list (cv_fst (cv_snd cv_v));
        let cv1 := cv_bvl_inline_let_op_one (cv_snd (cv_snd cv_v));
        let cv2 := cv_bvl_inline_dest_op cv1 cv0;
        cv_if (cv_ispair cv2) (cv.Pair (cv.Num 8) (cv.Pair (cv_snd cv2) cv0)) (cv.Pair (cv.Num 2) (cv.Pair cv0 cv1))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv_bvl_inline_let_op_one (cv_fst (cv_snd cv_v)))
            (cv.Pair (cv_bvl_inline_let_op_one (cv_fst (cv_snd (cv_snd cv_v))))
              (cv_bvl_inline_let_op_one (cv_snd (cv_snd (cv_snd cv_v)))))))
        (cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 0) (cv_snd cv_v)) (cv.Num 0))))
def cv_bvl_inline_let_op_list (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv.Pair (cv_bvl_inline_let_op_one (cv_fst cv_v)) (cv_bvl_inline_let_op_list (cv_snd cv_v)))
    (cv.Num 0)
end

/- HOL4: ∀cv_x. cv_bvl_inline_let_op_sing cv_x = cv_bvl_inline_let_op_one cv_x -/
def cv_bvl_inline_let_op_sing (cv_x : cv) : cv := cv_bvl_inline_let_op_one cv_x

/- HOL4: (∀cv_v.
     cv_bvl_inline_remove_ticks_sing cv_v =
     cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                (cv$Pair (cv$Num 8)
                   (cv$Pair (cv_fst (cv_snd cv_v)) (cv_bvl_inline_remove_ticks_list (cv_snd (cv_snd cv_v)))))
                (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
             (cv$Pair (cv$Num 6)
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv_bvl_inline_remove_ticks_list (cv_snd (cv_snd (cv_snd cv_v))))))))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv_bvl_inline_remove_ticks_sing (cv_snd cv_v))
             (cv$Pair (cv$Num 4)
                (cv$Pair (cv_bvl_inline_remove_ticks_sing (cv_fst (cv_snd cv_v)))
                   (cv_bvl_inline_remove_ticks_sing (cv_snd (cv_snd cv_v)))))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Pair (cv$Num 3) (cv_bvl_inline_remove_ticks_sing (cv_snd cv_v)))
             (cv$Pair (cv$Num 2)
                (cv$Pair (cv_bvl_inline_remove_ticks_list (cv_fst (cv_snd cv_v)))
                   (cv_bvl_inline_remove_ticks_sing (cv_snd (cv_snd cv_v))))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv$Pair (cv$Num 1)
                (cv$Pair (cv_bvl_inline_remove_ticks_sing (cv_fst (cv_snd cv_v)))
                   (cv$Pair (cv_bvl_inline_remove_ticks_sing (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv_bvl_inline_remove_ticks_sing (cv_snd (cv_snd (cv_snd cv_v)))))))
             (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv_snd cv_v)) (cv$Num 0))))) ∧
  ∀cv_v.
    cv_bvl_inline_remove_ticks_list cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair (cv_bvl_inline_remove_ticks_sing (cv_fst cv_v)) (cv_bvl_inline_remove_ticks_list (cv_snd cv_v)))
      (cv$Num 0) -/
mutual
def cv_bvl_inline_remove_ticks_sing (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
          (cv.Pair (cv.Num 8) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_bvl_inline_remove_ticks_list (cv_snd (cv_snd cv_v)))))
          (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
        (cv.Pair (cv.Num 6)
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
              (cv_bvl_inline_remove_ticks_list (cv_snd (cv_snd (cv_snd cv_v))))))))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv_bvl_inline_remove_ticks_sing (cv_snd cv_v))
        (cv.Pair (cv.Num 4)
          (cv.Pair (cv_bvl_inline_remove_ticks_sing (cv_fst (cv_snd cv_v)))
            (cv_bvl_inline_remove_ticks_sing (cv_snd (cv_snd cv_v)))))))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Pair (cv.Num 3) (cv_bvl_inline_remove_ticks_sing (cv_snd cv_v)))
        (cv.Pair (cv.Num 2)
          (cv.Pair (cv_bvl_inline_remove_ticks_list (cv_fst (cv_snd cv_v)))
            (cv_bvl_inline_remove_ticks_sing (cv_snd (cv_snd cv_v))))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv_bvl_inline_remove_ticks_sing (cv_fst (cv_snd cv_v)))
            (cv.Pair (cv_bvl_inline_remove_ticks_sing (cv_fst (cv_snd (cv_snd cv_v))))
              (cv_bvl_inline_remove_ticks_sing (cv_snd (cv_snd (cv_snd cv_v)))))))
        (cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 0) (cv_snd cv_v)) (cv.Num 0))))
def cv_bvl_inline_remove_ticks_list (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv.Pair (cv_bvl_inline_remove_ticks_sing (cv_fst cv_v)) (cv_bvl_inline_remove_ticks_list (cv_snd cv_v))) (cv.Num 0)
end

/- HOL4: ∀cv_split_seq cv_cut_size cv_v.
    cv_bvl_inline_optimise cv_split_seq cv_cut_size cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
            (cv$Pair (cv_fst cv_v)
               (cv$Pair (cv_fst (cv_snd cv_v))
                  (cv$Pair
                     (cv_bvl_handle_compile_any cv_split_seq cv_cut_size (cv_fst (cv_snd cv_v))
                        (cv_bvl_inline_let_op_sing (cv_bvl_inline_remove_ticks_sing (cv_fst (cv_snd (cv_snd cv_v))))))
                     (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_bvl_inline_optimise (cv_split_seq : cv) (cv_cut_size : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
        (cv.Pair (cv_fst cv_v)
          (cv.Pair (cv_fst (cv_snd cv_v))
            (cv.Pair
              (cv_bvl_handle_compile_any cv_split_seq cv_cut_size (cv_fst (cv_snd cv_v))
                (cv_bvl_inline_let_op_sing (cv_bvl_inline_remove_ticks_sing (cv_fst (cv_snd (cv_snd cv_v))))))
              (cv_snd (cv_snd (cv_snd cv_v))))))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_y_split_seq cv_y_cut_size cv_x_v.
    cv_MAP_optimise cv_x_v cv_y_cut_size cv_y_split_seq =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_bvl_inline_optimise cv_y_split_seq cv_y_cut_size (cv_fst cv_x_v))
         (cv_MAP_optimise (cv_snd cv_x_v) cv_y_cut_size cv_y_split_seq)) (cv$Num 0) -/
def cv_MAP_optimise (cv_x_v : cv) (cv_y_cut_size : cv) (cv_y_split_seq : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv_bvl_inline_optimise cv_y_split_seq cv_y_cut_size (cv_fst cv_x_v))
      (cv_MAP_optimise (cv_snd cv_x_v) cv_y_cut_size cv_y_split_seq))
    (cv.Num 0)

/- HOL4: ∀cv_c. cv_string_char_size cv_c = cv$Num 0 -/
def cv_string_char_size (cv_c : cv) : cv := cv.Num 0

/- HOL4: ∀cv_x_v.
    cv_list_size_char_size cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv_add (cv$Num 1) (cv_add (cv_string_char_size (cv_fst cv_x_v)) (cv_list_size_char_size (cv_snd cv_x_v))))
      (cv$Num 0) -/
def cv_list_size_char_size (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_add (cv.Num 1) (cv_add (cv_string_char_size (cv_fst cv_x_v)) (cv_list_size_char_size (cv_snd cv_x_v))))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_mlstring_mlstring_size cv_v =
    cv_if (cv_ispair cv_v) (cv_add (cv$Num 1) (cv_list_size_char_size (cv_snd cv_v))) (cv$Num 0) -/
def cv_mlstring_mlstring_size (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_add (cv.Num 1) (cv_list_size_char_size (cv_snd cv_v))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_ast_lit_size cv_v =
    cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv_add (cv$Num 1) (cv_snd cv_v))
      (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv_add (cv$Num 1) (cv_mlstring_mlstring_size (cv_snd cv_v)))
            (cv_add (cv$Num 1) (cv_string_char_size (cv_snd cv_v)))) (cv_if (cv_ispair cv_v) (cv$Num 1) (cv$Num 0))) -/
def cv_ast_lit_size (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv_add (cv.Num 1) (cv_snd cv_v))
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv_add (cv.Num 1) (cv_mlstring_mlstring_size (cv_snd cv_v)))
        (cv_add (cv.Num 1) (cv_string_char_size (cv_snd cv_v))))
      (cv_if (cv_ispair cv_v) (cv.Num 1) (cv.Num 0)))

/- HOL4: (∀cv_v.
     cv_pat_size_alt cv_v =
     cv_if (cv_ispair cv_v)
       (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv_add (cv$Num 1) (cv_pat_size_alt (cv_snd cv_v)))
                (cv_add (cv$Num 1)
                   (cv_add (cv_pat_size_alt (cv_fst (cv_snd cv_v))) (cv_mlstring_mlstring_size (cv_snd (cv_snd cv_v))))))
             (cv_add (cv$Num 1)
                (cv_add (cv_option_size_pair_size_lam_opti (cv_fst (cv_snd cv_v)))
                   (cv_pat_sizes_alt (cv_snd (cv_snd cv_v))))))
          (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv_add (cv$Num 1) (cv_ast_lit_size (cv_snd cv_v)))
             (cv_add (cv$Num 1) (cv_mlstring_mlstring_size (cv_snd cv_v))))) (cv$Num 0)) ∧
  ∀cv_v.
    cv_pat_sizes_alt cv_v =
    cv_if (cv_ispair cv_v) (cv_add (cv$Num 1) (cv_add (cv_pat_size_alt (cv_fst cv_v)) (cv_pat_sizes_alt (cv_snd cv_v))))
      (cv$Num 0) -/
mutual
def cv_pat_size_alt (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv_add (cv.Num 1) (cv_pat_size_alt (cv_snd cv_v)))
          (cv_add (cv.Num 1)
            (cv_add (cv_pat_size_alt (cv_fst (cv_snd cv_v))) (cv_mlstring_mlstring_size (cv_snd (cv_snd cv_v))))))
        (cv_add (cv.Num 1)
          (cv_add (cv_option_size_pair_size_lam_opti (cv_fst (cv_snd cv_v)))
            (cv_pat_sizes_alt (cv_snd (cv_snd cv_v))))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv_add (cv.Num 1) (cv_ast_lit_size (cv_snd cv_v)))
        (cv_add (cv.Num 1) (cv_mlstring_mlstring_size (cv_snd cv_v)))))
    (cv.Num 0)
def cv_pat_sizes_alt (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_add (cv.Num 1) (cv_add (cv_pat_size_alt (cv_fst cv_v)) (cv_pat_sizes_alt (cv_snd cv_v))))
    (cv.Num 0)
end

/- HOL4: ∀cv_p. cv_flatLang_pat_size cv_p = cv_pat_size_alt cv_p -/
def cv_flatLang_pat_size (cv_p : cv) : cv := cv_pat_size_alt cv_p

/- HOL4: ∀cv_x_v.
    cv_MAP_o_pat_size_FST cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_flatLang_pat_size (cv_fst (cv_fst cv_x_v))) (cv_MAP_o_pat_size_FST (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_o_pat_size_FST (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv_flatLang_pat_size (cv_fst (cv_fst cv_x_v))) (cv_MAP_o_pat_size_FST (cv_snd cv_x_v))) (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_o_pat_size_FST_1 cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_flatLang_pat_size (cv_fst (cv_fst cv_x_v))) (cv_MAP_o_pat_size_FST_1 (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_o_pat_size_FST_1 (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv_flatLang_pat_size (cv_fst (cv_fst cv_x_v))) (cv_MAP_o_pat_size_FST_1 (cv_snd cv_x_v))) (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_o_FST_SND cv_x_v =
    cv_if (cv_ispair cv_x_v) (cv$Pair (cv_fst (cv_snd (cv_fst cv_x_v))) (cv_MAP_o_FST_SND (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_o_FST_SND (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv.Pair (cv_fst (cv_snd (cv_fst cv_x_v))) (cv_MAP_o_FST_SND (cv_snd cv_x_v))) (cv.Num 0)

/- HOL4: from_bvi_tailrec_bvi_tailrec_assoc_op Plus = cv$Num 0 ∧ from_bvi_tailrec_bvi_tailrec_assoc_op Times = cv$Num 1 ∧
  from_bvi_tailrec_bvi_tailrec_assoc_op Append = cv$Num 2 ∧ from_bvi_tailrec_bvi_tailrec_assoc_op Noop = cv$Num 3 -/
def from_bvi_tailrec_bvi_tailrec_assoc_op : assoc_op → cv
  | assoc_op.Plus => cv.Num 0
  | assoc_op.Times => cv.Num 1
  | assoc_op.Append => cv.Num 2
  | assoc_op.Noop => cv.Num 3

/- HOL4: from_bvi_tailrec_bvi_tailrec_v_ty Int = cv$Num 0 ∧ from_bvi_tailrec_bvi_tailrec_v_ty List = cv$Num 1 ∧
  from_bvi_tailrec_bvi_tailrec_v_ty Any = cv$Num 2 -/
def from_bvi_tailrec_bvi_tailrec_v_ty : v_ty → cv
  | v_ty.Int => cv.Num 0
  | v_ty.List => cv.Num 1
  | v_ty.Any => cv.Num 2

/- HOL4: ∀cv_x_v.
    cv_MAP_o_FST_o_SND_SND cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_x_v)))) (cv_MAP_o_FST_o_SND_SND (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_o_FST_o_SND_SND (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_x_v)))) (cv_MAP_o_FST_o_SND_SND (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: from_closLang_closLang_exp (Var v0 v1) =
  cv$Pair (cv$Num 0) (cv$Pair (from_backend_common_backend_common_tra v0) (cv$Num v1)) ∧
  from_closLang_closLang_exp (If v0 v1 v2 v3) =
  cv$Pair (cv$Num 1)
    (cv$Pair (from_backend_common_backend_common_tra v0)
       (cv$Pair (from_closLang_closLang_exp v1)
          (cv$Pair (from_closLang_closLang_exp v2) (from_closLang_closLang_exp v3)))) ∧
  from_closLang_closLang_exp (Let v0 v1 v2) =
  cv$Pair (cv$Num 2)
    (cv$Pair (from_backend_common_backend_common_tra v0)
       (cv$Pair (from_list from_closLang_closLang_exp v1) (from_closLang_closLang_exp v2))) ∧
  from_closLang_closLang_exp (Raise v0 v1) =
  cv$Pair (cv$Num 3) (cv$Pair (from_backend_common_backend_common_tra v0) (from_closLang_closLang_exp v1)) ∧
  from_closLang_closLang_exp (Handle v0 v1 v2) =
  cv$Pair (cv$Num 4)
    (cv$Pair (from_backend_common_backend_common_tra v0)
       (cv$Pair (from_closLang_closLang_exp v1) (from_closLang_closLang_exp v2))) ∧
  from_closLang_closLang_exp (Tick v0 v1) =
  cv$Pair (cv$Num 5) (cv$Pair (from_backend_common_backend_common_tra v0) (from_closLang_closLang_exp v1)) ∧
  from_closLang_closLang_exp (Call v0 v1 v2 v3) =
  cv$Pair (cv$Num 6)
    (cv$Pair (from_backend_common_backend_common_tra v0)
       (cv$Pair (cv$Num v1) (cv$Pair (cv$Num v2) (from_list from_closLang_closLang_exp v3)))) ∧
  from_closLang_closLang_exp (App v0 v1 v2 v3) =
  cv$Pair (cv$Num 7)
    (cv$Pair (from_backend_common_backend_common_tra v0)
       (cv$Pair (from_option cv$Num v1)
          (cv$Pair (from_closLang_closLang_exp v2) (from_list from_closLang_closLang_exp v3)))) ∧
  from_closLang_closLang_exp (Fn v0 v1 v2 v3 v4) =
  cv$Pair (cv$Num 8)
    (cv$Pair (from_mlstring_mlstring_mlstring v0)
       (cv$Pair (from_option cv$Num v1)
          (cv$Pair (from_option (from_list cv$Num) v2) (cv$Pair (cv$Num v3) (from_closLang_closLang_exp v4))))) ∧
  from_closLang_closLang_exp (Letrec v0 v1 v2 v3 v4) =
  cv$Pair (cv$Num 9)
    (cv$Pair (from_list from_mlstring_mlstring_mlstring v0)
       (cv$Pair (from_option cv$Num v1)
          (cv$Pair (from_option (from_list cv$Num) v2)
             (cv$Pair (from_list (from_pair cv$Num from_closLang_closLang_exp) v3) (from_closLang_closLang_exp v4))))) ∧
  from_closLang_closLang_exp (Op v0 v1 v2) =
  cv$Pair (cv$Num 10)
    (cv$Pair (from_backend_common_backend_common_tra v0)
       (cv$Pair (from_closLang_closLang_op v1) (from_list from_closLang_closLang_exp v2))) -/
def from_closLang_closLang_exp : closLang.exp → cv
  | closLang.Var v0 v1 =>
    cv.Pair (cv.Num 0) (cv.Pair (from_backend_common_backend_common_tra v0) (cv.Num v1))
  | closLang.If v0 v1 v2 v3 =>
    cv.Pair (cv.Num 1)
      (cv.Pair (from_backend_common_backend_common_tra v0)
        (cv.Pair (from_closLang_closLang_exp v1)
          (cv.Pair (from_closLang_closLang_exp v2) (from_closLang_closLang_exp v3))))
  | closLang.Let v0 v1 v2 =>
    cv.Pair (cv.Num 2)
      (cv.Pair (from_backend_common_backend_common_tra v0)
        (cv.Pair (from_list from_closLang_closLang_exp v1) (from_closLang_closLang_exp v2)))
  | closLang.Raise v0 v1 =>
    cv.Pair (cv.Num 3) (cv.Pair (from_backend_common_backend_common_tra v0) (from_closLang_closLang_exp v1))
  | closLang.Handle v0 v1 v2 =>
    cv.Pair (cv.Num 4)
      (cv.Pair (from_backend_common_backend_common_tra v0)
        (cv.Pair (from_closLang_closLang_exp v1) (from_closLang_closLang_exp v2)))
  | closLang.Tick v0 v1 =>
    cv.Pair (cv.Num 5) (cv.Pair (from_backend_common_backend_common_tra v0) (from_closLang_closLang_exp v1))
  | closLang.Call v0 v1 v2 v3 =>
    cv.Pair (cv.Num 6)
      (cv.Pair (from_backend_common_backend_common_tra v0)
        (cv.Pair (cv.Num v1) (cv.Pair (cv.Num v2) (from_list from_closLang_closLang_exp v3))))
  | closLang.App v0 v1 v2 v3 =>
    cv.Pair (cv.Num 7)
      (cv.Pair (from_backend_common_backend_common_tra v0)
        (cv.Pair (from_option cv.Num v1)
          (cv.Pair (from_closLang_closLang_exp v2) (from_list from_closLang_closLang_exp v3))))
  | Fn v0 v1 v2 v3 v4 =>
    cv.Pair (cv.Num 8)
      (cv.Pair (from_mlstring_mlstring_mlstring v0)
        (cv.Pair (from_option cv.Num v1)
          (cv.Pair (from_option (from_list cv.Num) v2) (cv.Pair (cv.Num v3) (from_closLang_closLang_exp v4)))))
  | closLang.Letrec v0 v1 v2 v3 v4 =>
    cv.Pair (cv.Num 9)
      (cv.Pair (from_list from_mlstring_mlstring_mlstring v0)
        (cv.Pair (from_option cv.Num v1)
          (cv.Pair (from_option (from_list cv.Num) v2)
            (cv.Pair (from_list (from_pair cv.Num from_closLang_closLang_exp) v3) (from_closLang_closLang_exp v4)))))
  | closLang.Op v0 v1 v2 =>
    cv.Pair (cv.Num 10)
      (cv.Pair (from_backend_common_backend_common_tra v0)
        (cv.Pair (from_closLang_closLang_op v1) (from_list from_closLang_closLang_exp v2)))

/- HOL4: ∀cv_x_v.
    cv_MAP_num_to_str_MAP_FST_toSorte cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_mlint_num_to_str (cv_fst cv_x_v)) (cv_MAP_num_to_str_MAP_FST_toSorte (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_num_to_str_MAP_FST_toSorte (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv_mlint_num_to_str (cv_fst cv_x_v)) (cv_MAP_num_to_str_MAP_FST_toSorte (cv_snd cv_x_v))) (cv.Num 0)

/- HOL4: ∀cv_n. cv_presLang_num_to_display cv_n = cv$Pair (cv$Num 1) (cv_mlint_num_to_str cv_n) -/
def cv_presLang_num_to_display (cv_n : cv) : cv := cv.Pair (cv.Num 1) (cv_mlint_num_to_str cv_n)

/- HOL4: ∀cv_x_v.
    cv_MAP_num_to_display cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_presLang_num_to_display (cv_fst cv_x_v)) (cv_MAP_num_to_display (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_num_to_display (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv_presLang_num_to_display (cv_fst cv_x_v)) (cv_MAP_num_to_display (cv_snd cv_x_v))) (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_lam_Var cv_x_v =
    cv_if (cv_ispair cv_x_v) (cv$Pair (cv$Pair (cv$Num 0) (cv_fst cv_x_v)) (cv_MAP_lam_Var (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_lam_Var (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv.Pair (cv.Pair (cv.Num 0) (cv_fst cv_x_v)) (cv_MAP_lam_Var (cv_snd cv_x_v))) (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_lam_SOME_FST cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_fst cv_x_v))) (cv_MAP_lam_SOME_FST (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_lam_SOME_FST (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_fst cv_x_v))) (cv_MAP_lam_SOME_FST (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_presLang_id_to_display cv_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
      (cv$Pair (cv$Num 0)
         (cv$Pair (cv$Num 0)
            (cv$Pair
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 76) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 103) (cv$Num 0))))))
               (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_v)))
                  (cv$Pair (cv_presLang_id_to_display (cv_snd (cv_snd cv_v))) (cv$Num 0))))))
      (cv_if (cv_ispair cv_v)
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 0)
               (cv$Pair
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 83)
                        (cv$Pair (cv$Num 104)
                           (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 116) (cv$Num 0)))))))
                  (cv$Pair (cv$Pair (cv$Num 1) (cv_snd cv_v)) (cv$Num 0))))) (cv$Num 0)) -/
def cv_presLang_id_to_display (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
    (cv.Pair (cv.Num 0)
      (cv.Pair (cv.Num 0)
        (cv.Pair
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 76) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 103) (cv.Num 0))))))
          (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_v)))
            (cv.Pair (cv_presLang_id_to_display (cv_snd (cv_snd cv_v))) (cv.Num 0))))))
    (cv_if (cv_ispair cv_v)
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 0)
          (cv.Pair
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 83)
                (cv.Pair (cv.Num 104) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 116) (cv.Num 0)))))))
            (cv.Pair (cv.Pair (cv.Num 1) (cv_snd cv_v)) (cv.Num 0)))))
      (cv.Num 0))

/- HOL4: (∀cv_c.
     cv_presLang_ast_t_to_display cv_c =
     cv_if (cv_lt (cv$Num 1) (cv_fst cv_c))
       (cv_if (cv_lt (cv$Num 2) (cv_fst cv_c))
          (cv$Pair (cv$Num 0)
             (cv$Pair (cv$Num 0)
                (cv$Pair
                   (cv$Pair (cv$Num 0)
                      (cv$Pair (cv$Num 65)
                         (cv$Pair (cv$Num 116)
                            (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 112) (cv$Num 0)))))))
                   (cv$Pair (cv$Pair (cv$Num 2) (cv_presLang_ast_t_to_display_list (cv_fst (cv_snd cv_c))))
                      (cv$Pair (cv_presLang_id_to_display (cv_snd (cv_snd cv_c))) (cv$Num 0))))))
          (cv$Pair (cv$Num 0)
             (cv$Pair (cv$Num 0)
                (cv$Pair
                   (cv$Pair (cv$Num 0)
                      (cv$Pair (cv$Num 65)
                         (cv$Pair (cv$Num 116)
                            (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 112) (cv$Num 0)))))))
                   (cv$Pair (cv$Pair (cv$Num 2) (cv_presLang_ast_t_to_display_list (cv_snd cv_c))) (cv$Num 0))))))
       (cv_if (cv_lt (cv$Num 0) (cv_fst cv_c))
          (cv$Pair (cv$Num 0)
             (cv$Pair (cv$Num 0)
                (cv$Pair
                   (cv$Pair (cv$Num 0)
                      (cv$Pair (cv$Num 65)
                         (cv$Pair (cv$Num 116)
                            (cv$Pair (cv$Num 102) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 110) (cv$Num 0)))))))
                   (cv$Pair (cv_presLang_ast_t_to_display (cv_fst (cv_snd cv_c)))
                      (cv$Pair (cv_presLang_ast_t_to_display (cv_snd (cv_snd cv_c))) (cv$Num 0))))))
          (cv_if (cv_ispair cv_c)
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Num 0)
                   (cv$Pair
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv$Num 65)
                            (cv$Pair (cv$Num 116)
                               (cv$Pair (cv$Num 118) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 114) (cv$Num 0)))))))
                      (cv$Pair (cv$Pair (cv$Num 1) (cv_snd cv_c)) (cv$Num 0))))) (cv$Num 0)))) ∧
  ∀cv_v.
    cv_presLang_ast_t_to_display_list cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair (cv_presLang_ast_t_to_display (cv_fst cv_v)) (cv_presLang_ast_t_to_display_list (cv_snd cv_v)))
      (cv$Num 0) -/
mutual
def cv_presLang_ast_t_to_display (cv_c : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) (cv_fst cv_c))
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_c))
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 0)
          (cv.Pair
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 65)
                (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 112) (cv.Num 0)))))))
            (cv.Pair (cv.Pair (cv.Num 2) (cv_presLang_ast_t_to_display_list (cv_fst (cv_snd cv_c))))
              (cv.Pair (cv_presLang_id_to_display (cv_snd (cv_snd cv_c))) (cv.Num 0))))))
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 0)
          (cv.Pair
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 65)
                (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 112) (cv.Num 0)))))))
            (cv.Pair (cv.Pair (cv.Num 2) (cv_presLang_ast_t_to_display_list (cv_snd cv_c))) (cv.Num 0))))))
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_c))
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 0)
          (cv.Pair
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 65)
                (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 102) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 110) (cv.Num 0)))))))
            (cv.Pair (cv_presLang_ast_t_to_display (cv_fst (cv_snd cv_c)))
              (cv.Pair (cv_presLang_ast_t_to_display (cv_snd (cv_snd cv_c))) (cv.Num 0))))))
      (cv_if (cv_ispair cv_c)
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 65)
                  (cv.Pair (cv.Num 116)
                    (cv.Pair (cv.Num 118) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 114) (cv.Num 0)))))))
              (cv.Pair (cv.Pair (cv.Num 1) (cv_snd cv_c)) (cv.Num 0)))))
        (cv.Num 0)))
def cv_presLang_ast_t_to_display_list (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv.Pair (cv_presLang_ast_t_to_display (cv_fst cv_v)) (cv_presLang_ast_t_to_display_list (cv_snd cv_v))) (cv.Num 0)
end

/- HOL4: ∀cv_x_v.
    cv_MAP_ast_t_to_display cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_presLang_ast_t_to_display (cv_fst cv_x_v)) (cv_MAP_ast_t_to_display (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_ast_t_to_display (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv_presLang_ast_t_to_display (cv_fst cv_x_v)) (cv_MAP_ast_t_to_display (cv_snd cv_x_v))) (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam_Tupl cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv$Pair (cv$Num 2)
               (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_fst cv_x_v)))
                  (cv$Pair (cv$Pair (cv$Num 2) (cv_MAP_ast_t_to_display (cv_snd (cv_fst cv_x_v)))) (cv$Num 0))))
            (cv$Num 0)) (cv_MAP_lam_pair_CASE_lam_lam_Tupl (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam_Tupl (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv.Pair (cv.Num 2)
          (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_fst cv_x_v)))
            (cv.Pair (cv.Pair (cv.Num 2) (cv_MAP_ast_t_to_display (cv_snd (cv_fst cv_x_v)))) (cv.Num 0))))
        (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam_Tupl (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam_Tupl_1 cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv$Pair (cv$Num 2)
               (cv$Pair (cv_presLang_num_to_display (cv_fst (cv_fst cv_x_v)))
                  (cv$Pair
                     (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 58) (cv$Pair (cv$Num 61) (cv$Num 0)))))
                     (cv$Pair (cv_presLang_num_to_display (cv_snd (cv_fst cv_x_v))) (cv$Num 0))))) (cv$Num 0))
         (cv_MAP_lam_pair_CASE_lam_lam_Tupl_1 (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam_Tupl_1 (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv.Pair (cv.Num 2)
          (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_fst cv_x_v)))
            (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 58) (cv.Pair (cv.Num 61) (cv.Num 0)))))
              (cv.Pair (cv_presLang_num_to_display (cv_snd (cv_fst cv_x_v))) (cv.Num 0)))))
        (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam_Tupl_1 (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam_pair cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_x_v))))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst cv_x_v)))))
                     (cv_fst (cv_snd (cv_snd (cv_fst cv_x_v)))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
         (cv_MAP_lam_pair_CASE_lam_lam_pair (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam_pair (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_x_v))))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst cv_x_v))))) (cv_fst (cv_snd (cv_snd (cv_fst cv_x_v))))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam_pair (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_y_v0 cv_y_v cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam_pair_9 cv_x_v cv_y_v cv_y_v0 =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_x_v))))
                  (cv$Pair (cv_fst (cv_fst cv_x_v))
                     (cv$Pair (cv_fst (cv_snd (cv_fst cv_x_v)))
                        (cv$Pair
                           (cv_bvl_handle_compile_any cv_y_v0 cv_y_v (cv_fst (cv_snd (cv_fst cv_x_v)))
                              (cv_fst (cv_snd (cv_snd (cv_fst cv_x_v))))) (cv_snd (cv_snd (cv_snd (cv_fst cv_x_v)))))))
                  (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
         (cv_MAP_lam_pair_CASE_lam_lam_pair_9 (cv_snd cv_x_v) cv_y_v cv_y_v0)) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam_pair_9 (cv_x_v : cv) (cv_y_v : cv) (cv_y_v0 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_x_v))))
            (cv.Pair (cv_fst (cv_fst cv_x_v))
              (cv.Pair (cv_fst (cv_snd (cv_fst cv_x_v)))
                (cv.Pair
                  (cv_bvl_handle_compile_any cv_y_v0 cv_y_v (cv_fst (cv_snd (cv_fst cv_x_v)))
                    (cv_fst (cv_snd (cv_snd (cv_fst cv_x_v)))))
                  (cv_snd (cv_snd (cv_snd (cv_fst cv_x_v)))))))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam_pair_9 (cv_snd cv_x_v) cv_y_v cv_y_v0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam_pair_8 cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_x_v))))
                  (cv$Pair (cv_fst (cv_fst cv_x_v))
                     (cv$Pair (cv_fst (cv_snd (cv_fst cv_x_v)))
                        (cv$Pair (cv_bvl_inline_let_op_sing (cv_fst (cv_snd (cv_snd (cv_fst cv_x_v)))))
                           (cv_snd (cv_snd (cv_snd (cv_fst cv_x_v))))))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
         (cv_MAP_lam_pair_CASE_lam_lam_pair_8 (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam_pair_8 (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_x_v))))
            (cv.Pair (cv_fst (cv_fst cv_x_v))
              (cv.Pair (cv_fst (cv_snd (cv_fst cv_x_v)))
                (cv.Pair (cv_bvl_inline_let_op_sing (cv_fst (cv_snd (cv_snd (cv_fst cv_x_v)))))
                  (cv_snd (cv_snd (cv_snd (cv_fst cv_x_v)))))))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam_pair_8 (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam_pair_7 cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_x_v))))
                  (cv$Pair (cv_fst (cv_fst cv_x_v))
                     (cv$Pair (cv_fst (cv_snd (cv_fst cv_x_v)))
                        (cv$Pair (cv_bvl_inline_remove_ticks_sing (cv_fst (cv_snd (cv_snd (cv_fst cv_x_v)))))
                           (cv_snd (cv_snd (cv_snd (cv_fst cv_x_v))))))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
         (cv_MAP_lam_pair_CASE_lam_lam_pair_7 (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam_pair_7 (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_x_v))))
            (cv.Pair (cv_fst (cv_fst cv_x_v))
              (cv.Pair (cv_fst (cv_snd (cv_fst cv_x_v)))
                (cv.Pair (cv_bvl_inline_remove_ticks_sing (cv_fst (cv_snd (cv_snd (cv_fst cv_x_v)))))
                  (cv_snd (cv_snd (cv_snd (cv_fst cv_x_v)))))))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam_pair_7 (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam_pair_6 cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_x_v)))) (cv_fst (cv_snd (cv_snd (cv_fst cv_x_v))))
                  (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv_MAP_lam_pair_CASE_lam_lam_pair_6 (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam_pair_6 (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_x_v)))) (cv_fst (cv_snd (cv_snd (cv_fst cv_x_v)))) (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam_pair_6 (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: (∀cv_v.
     cv_bvi_inline_remove_ticks_exp cv_v =
     cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                (cv$Pair (cv$Num 9) (cv_bvi_inline_remove_ticks_exps (cv_snd cv_v)))
                (cv$Pair (cv$Num 8)
                   (cv$Pair (cv_fst (cv_snd cv_v))
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv$Pair (cv_bvi_inline_remove_ticks_exps (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                               (cv_bvi_inline_remove_ticks_exp (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
             (cv$Pair (cv$Num 7)
                (cv$Pair (cv_fst (cv_snd cv_v)) (cv_bvi_inline_remove_ticks_exps (cv_snd (cv_snd cv_v))))))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (cv$Pair (cv$Num 6) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
             (cv$Pair (cv$Num 5)
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv$Pair (cv_bvi_inline_remove_ticks_exps (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                         (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv$Pair (cv$Num 1)
                               (cv_bvi_inline_remove_ticks_exp (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                            (cv$Num 0))))))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) (cv_bvi_inline_remove_ticks_exp (cv_snd cv_v))
                (cv$Pair (cv$Num 3) (cv_bvi_inline_remove_ticks_exp (cv_snd cv_v))))
             (cv$Pair (cv$Num 2)
                (cv$Pair (cv_bvi_inline_remove_ticks_exps (cv_fst (cv_snd cv_v)))
                   (cv_bvi_inline_remove_ticks_exp (cv_snd (cv_snd cv_v))))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv$Pair (cv$Num 1)
                (cv$Pair (cv_bvi_inline_remove_ticks_exp (cv_fst (cv_snd cv_v)))
                   (cv$Pair (cv_bvi_inline_remove_ticks_exp (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv_bvi_inline_remove_ticks_exp (cv_snd (cv_snd (cv_snd cv_v)))))))
             (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv_snd cv_v)) (cv$Num 0))))) ∧
  ∀cv_v.
    cv_bvi_inline_remove_ticks_exps cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair (cv_bvi_inline_remove_ticks_exp (cv_fst cv_v)) (cv_bvi_inline_remove_ticks_exps (cv_snd cv_v)))
      (cv$Num 0) -/
mutual
def cv_bvi_inline_remove_ticks_exp : cv → cv
  | cv_v =>
    if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
            cv.Pair (cv.Num 9) (cv_bvi_inline_remove_ticks_exps (cv_snd cv_v))
          else
            cv.Pair (cv.Num 8)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_bvi_inline_remove_ticks_exps (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                      (cv_bvi_inline_remove_ticks_exp (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
        else cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_bvi_inline_remove_ticks_exps (cv_snd (cv_snd cv_v))))
      else
        if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
          cv.Pair (cv.Num 6) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))
        else
          cv.Pair (cv.Num 5)
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                (cv.Pair (cv_bvi_inline_remove_ticks_exps (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                  (if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
                    cv.Pair (cv.Num 1) (cv_bvi_inline_remove_ticks_exp (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                  else cv.Num 0))))
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then cv_bvi_inline_remove_ticks_exp (cv_snd cv_v)
          else cv.Pair (cv.Num 3) (cv_bvi_inline_remove_ticks_exp (cv_snd cv_v))
        else
          cv.Pair (cv.Num 2)
            (cv.Pair (cv_bvi_inline_remove_ticks_exps (cv_fst (cv_snd cv_v)))
              (cv_bvi_inline_remove_ticks_exp (cv_snd (cv_snd cv_v))))
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          cv.Pair (cv.Num 1)
            (cv.Pair (cv_bvi_inline_remove_ticks_exp (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv_bvi_inline_remove_ticks_exp (cv_fst (cv_snd (cv_snd cv_v))))
                (cv_bvi_inline_remove_ticks_exp (cv_snd (cv_snd (cv_snd cv_v))))))
        else cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 0) (cv_snd cv_v)) (cv.Num 0)
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_bvi_inline_remove_ticks_exps : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      cv.Pair (cv_bvi_inline_remove_ticks_exp (cv_fst cv_v)) (cv_bvi_inline_remove_ticks_exps (cv_snd cv_v))
    else cv.Num 0
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam_pair_5 cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_x_v))))
                  (cv$Pair (cv_fst (cv_fst cv_x_v))
                     (cv$Pair (cv_fst (cv_snd (cv_fst cv_x_v)))
                        (cv$Pair (cv_bvi_inline_remove_ticks_exp (cv_fst (cv_snd (cv_snd (cv_fst cv_x_v)))))
                           (cv_snd (cv_snd (cv_snd (cv_fst cv_x_v))))))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
         (cv_MAP_lam_pair_CASE_lam_lam_pair_5 (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam_pair_5 (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_x_v))))
            (cv.Pair (cv_fst (cv_fst cv_x_v))
              (cv.Pair (cv_fst (cv_snd (cv_fst cv_x_v)))
                (cv.Pair (cv_bvi_inline_remove_ticks_exp (cv_fst (cv_snd (cv_snd (cv_fst cv_x_v)))))
                  (cv_snd (cv_snd (cv_snd (cv_fst cv_x_v)))))))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam_pair_5 (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_max_app.
    cv_clos_to_bvl_num_stubs cv_max_app =
    cv_add
      (cv_add (cv_add cv_max_app (cv_div (cv_mul cv_max_app (cv_sub cv_max_app (cv$Num 1))) (cv$Num 2))) (cv$Num 1))
      (cv$Num 1) -/
def cv_clos_to_bvl_num_stubs (cv_max_app : cv) : cv :=
  cv_add (cv_add (cv_add cv_max_app (cv_div (cv_mul cv_max_app (cv_sub cv_max_app (cv.Num 1))) (cv.Num 2))) (cv.Num 1))
    (cv.Num 1)

/- HOL4: ∀cv_x cv_sp cv_d.
    cv_misc_lookup_any cv_x cv_sp cv_d = (let cv0 = cv_lookup cv_x cv_sp in cv_if (cv_ispair cv0) (cv_snd cv0) cv_d) -/
def cv_misc_lookup_any (cv_x : cv) (cv_sp : cv) (cv_d : cv) : cv :=
  let cv0 := cv_lookup cv_x cv_sp;
  cv_if (cv_ispair cv0) (cv_snd cv0) cv_d

/- HOL4: ∀cv_y_v cv_y_max_app cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam_pair_4 cv_x_v cv_y_v cv_y_max_app =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
               (cv$Pair (cv_fst (cv_fst cv_x_v))
                  (cv$Pair (cv_fst (cv_snd (cv_fst cv_x_v)))
                     (cv$Pair (cv_snd (cv_snd (cv_fst cv_x_v)))
                        (cv$Pair
                           (cv_misc_lookup_any (cv_sub (cv_fst (cv_fst cv_x_v)) (cv_clos_to_bvl_num_stubs cv_y_max_app))
                              cv_y_v
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 117)
                                    (cv$Pair (cv$Num 110)
                                       (cv$Pair (cv$Num 107)
                                          (cv$Pair (cv$Num 110)
                                             (cv$Pair (cv$Num 111)
                                                (cv$Pair (cv$Num 119)
                                                   (cv$Pair (cv$Num 110)
                                                      (cv$Pair (cv$Num 95)
                                                         (cv$Pair (cv$Num 99)
                                                            (cv$Pair (cv$Num 108)
                                                               (cv$Pair (cv$Num 111)
                                                                  (cv$Pair (cv$Num 115)
                                                                     (cv$Pair (cv$Num 95)
                                                                        (cv$Pair (cv$Num 102)
                                                                           (cv$Pair (cv$Num 117)
                                                                              (cv$Pair (cv$Num 110) (cv$Num 0)))))))))))))))))))
                           (cv$Num 0))))) (cv$Num 0)) (cv$Num 0))
         (cv_MAP_lam_pair_CASE_lam_lam_pair_4 (cv_snd cv_x_v) cv_y_v cv_y_max_app)) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam_pair_4 (cv_x_v : cv) (cv_y_v : cv) (cv_y_max_app : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
          (cv.Pair (cv_fst (cv_fst cv_x_v))
            (cv.Pair (cv_fst (cv_snd (cv_fst cv_x_v)))
              (cv.Pair (cv_snd (cv_snd (cv_fst cv_x_v)))
                (cv.Pair
                  (cv_misc_lookup_any (cv_sub (cv_fst (cv_fst cv_x_v)) (cv_clos_to_bvl_num_stubs cv_y_max_app)) cv_y_v
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 117)
                        (cv.Pair (cv.Num 110)
                          (cv.Pair (cv.Num 107)
                            (cv.Pair (cv.Num 110)
                              (cv.Pair (cv.Num 111)
                                (cv.Pair (cv.Num 119)
                                  (cv.Pair (cv.Num 110)
                                    (cv.Pair (cv.Num 95)
                                      (cv.Pair (cv.Num 99)
                                        (cv.Pair (cv.Num 108)
                                          (cv.Pair (cv.Num 111)
                                            (cv.Pair (cv.Num 115)
                                              (cv.Pair (cv.Num 95)
                                                (cv.Pair (cv.Num 102)
                                                  (cv.Pair (cv.Num 117)
                                                    (cv.Pair (cv.Num 110) (cv.Num 0)))))))))))))))))))
                  (cv.Num 0)))))
          (cv.Num 0))
        (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam_pair_4 (cv_snd cv_x_v) cv_y_v cv_y_max_app))
    (cv.Num 0)

/- HOL4: ∀cv_y_md cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam_pair_3 cv_x_v cv_y_md =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
               (cv$Pair (cv_fst (cv_fst cv_x_v))
                  (cv$Pair (cv_fst (cv_snd (cv_fst cv_x_v))) (cv$Pair (cv_snd (cv_snd (cv_fst cv_x_v))) cv_y_md)))
               (cv$Num 0)) (cv$Num 0)) (cv_MAP_lam_pair_CASE_lam_lam_pair_3 (cv_snd cv_x_v) cv_y_md)) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam_pair_3 (cv_x_v : cv) (cv_y_md : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
          (cv.Pair (cv_fst (cv_fst cv_x_v))
            (cv.Pair (cv_fst (cv_snd (cv_fst cv_x_v))) (cv.Pair (cv_snd (cv_snd (cv_fst cv_x_v))) cv_y_md)))
          (cv.Num 0))
        (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam_pair_3 (cv_snd cv_x_v) cv_y_md))
    (cv.Num 0)

/- HOL4: ∀cv_op.
    cv_closLang_pure_op cv_op =
    cv_if (cv_ispair cv_op)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_op))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_op))
            (cv_if (cv_lt (cv$Num 6) (cv_fst cv_op)) (cv$Num 0)
               (cv_if (cv_ispair (cv_snd cv_op))
                  (cv_if (cv_lt (cv$Num 13) (cv_fst (cv_snd cv_op)))
                     (cv_if (cv_lt (cv$Num 19) (cv_fst (cv_snd cv_op))) (cv$Num 1)
                        (cv_if (cv_lt (cv$Num 14) (cv_fst (cv_snd cv_op))) (cv$Num 1)
                           (cv_if (cv_snd (cv_snd cv_op)) (cv$Num 1) (cv$Num 0))))
                     (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_op)))
                        (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_op)))
                           (cv_if (cv_snd (cv_snd cv_op)) (cv$Num 1) (cv$Num 0)) (cv$Num 1)) (cv$Num 0)))
                  (cv_if (cv_lt (cv$Num 11) (cv_snd cv_op))
                     (cv_if (cv_lt (cv$Num 18) (cv_snd cv_op))
                        (cv_if (cv_lt (cv$Num 22) (cv_snd cv_op)) (cv$Num 1)
                           (cv_if (cv_lt (cv$Num 20) (cv_snd cv_op)) (cv$Num 1) (cv$Num 0))) (cv$Num 1))
                     (cv_if (cv_lt (cv$Num 4) (cv_snd cv_op))
                        (cv_if (cv_lt (cv$Num 8) (cv_snd cv_op))
                           (cv_if (cv_lt (cv$Num 9) (cv_snd cv_op))
                              (cv_if (cv_lt (cv$Num 10) (cv_snd cv_op)) (cv$Num 0) (cv$Num 1)) (cv$Num 0))
                           (cv_if (cv_lt (cv$Num 6) (cv_snd cv_op)) (cv$Num 1) (cv$Num 0)))
                        (cv_if (cv_lt (cv$Num 1) (cv_snd cv_op)) (cv$Num 1) (cv$Num 0))))))
            (cv_if (cv_lt (cv$Num 4) (cv_fst cv_op))
               (cv_if (cv_ispair (cv_snd cv_op))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_op))) (cv$Num 0) (cv$Num 1))
                  (cv_if (cv_lt (cv$Num 2) (cv_snd cv_op)) (cv$Num 1) (cv$Num 0)))
               (cv_if (cv_ispair (cv_snd cv_op)) (cv$Num 1)
                  (cv_if (cv_lt (cv$Num 8) (cv_snd cv_op))
                     (cv_if (cv_lt (cv$Num 13) (cv_snd cv_op))
                        (cv_if (cv_lt (cv$Num 14) (cv_snd cv_op)) (cv$Num 0) (cv$Num 1)) (cv$Num 1)) (cv$Num 1)))))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_op)) (cv$Num 1)
            (cv_if (cv_lt (cv$Num 0) (cv_fst cv_op)) (cv$Num 0) (cv$Num 1)))) (cv$Num 0) -/
def cv_closLang_pure_op (cv_op : cv) : cv :=
  cv_if (cv_ispair cv_op)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_op))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_op))
        (cv_if (cv_lt (cv.Num 6) (cv_fst cv_op)) (cv.Num 0)
          (cv_if (cv_ispair (cv_snd cv_op))
            (cv_if (cv_lt (cv.Num 13) (cv_fst (cv_snd cv_op)))
              (cv_if (cv_lt (cv.Num 19) (cv_fst (cv_snd cv_op))) (cv.Num 1)
                (cv_if (cv_lt (cv.Num 14) (cv_fst (cv_snd cv_op))) (cv.Num 1)
                  (cv_if (cv_snd (cv_snd cv_op)) (cv.Num 1) (cv.Num 0))))
              (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_op)))
                (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_op))) (cv_if (cv_snd (cv_snd cv_op)) (cv.Num 1) (cv.Num 0))
                  (cv.Num 1))
                (cv.Num 0)))
            (cv_if (cv_lt (cv.Num 11) (cv_snd cv_op))
              (cv_if (cv_lt (cv.Num 18) (cv_snd cv_op))
                (cv_if (cv_lt (cv.Num 22) (cv_snd cv_op)) (cv.Num 1)
                  (cv_if (cv_lt (cv.Num 20) (cv_snd cv_op)) (cv.Num 1) (cv.Num 0)))
                (cv.Num 1))
              (cv_if (cv_lt (cv.Num 4) (cv_snd cv_op))
                (cv_if (cv_lt (cv.Num 8) (cv_snd cv_op))
                  (cv_if (cv_lt (cv.Num 9) (cv_snd cv_op))
                    (cv_if (cv_lt (cv.Num 10) (cv_snd cv_op)) (cv.Num 0) (cv.Num 1)) (cv.Num 0))
                  (cv_if (cv_lt (cv.Num 6) (cv_snd cv_op)) (cv.Num 1) (cv.Num 0)))
                (cv_if (cv_lt (cv.Num 1) (cv_snd cv_op)) (cv.Num 1) (cv.Num 0))))))
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_op))
          (cv_if (cv_ispair (cv_snd cv_op)) (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_op))) (cv.Num 0) (cv.Num 1))
            (cv_if (cv_lt (cv.Num 2) (cv_snd cv_op)) (cv.Num 1) (cv.Num 0)))
          (cv_if (cv_ispair (cv_snd cv_op)) (cv.Num 1)
            (cv_if (cv_lt (cv.Num 8) (cv_snd cv_op))
              (cv_if (cv_lt (cv.Num 13) (cv_snd cv_op)) (cv_if (cv_lt (cv.Num 14) (cv_snd cv_op)) (cv.Num 0) (cv.Num 1))
                (cv.Num 1))
              (cv.Num 1)))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_op)) (cv.Num 1)
        (cv_if (cv_lt (cv.Num 0) (cv_fst cv_op)) (cv.Num 0) (cv.Num 1))))
    (cv.Num 0)

/- HOL4: (∀cv_v.
     cv_pure_alt cv_v =
     cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
                (cv_if (cv_pure_alts (cv_snd (cv_snd (cv_snd cv_v))))
                   (cv_closLang_pure_op (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0))
                (cv_pure_alt (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) (cv$Num 1)) (cv$Num 0))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) (cv_pure_alt (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0))
             (cv_if (cv_pure_alts (cv_fst (cv_snd (cv_snd cv_v)))) (cv_pure_alt (cv_snd (cv_snd (cv_snd cv_v))))
                (cv$Num 0)))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv_if (cv_pure_alt (cv_fst (cv_snd (cv_snd cv_v))))
                (cv_if (cv_pure_alt (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                   (cv_pure_alt (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)) (cv$Num 0))
             (cv_if (cv_ispair cv_v) (cv$Num 1) (cv$Num 0))))) ∧
  ∀cv_v.
    cv_pure_alts cv_v =
    cv_if (cv_ispair cv_v) (cv_if (cv_pure_alt (cv_fst cv_v)) (cv_pure_alts (cv_snd cv_v)) (cv$Num 0)) (cv$Num 1) -/
mutual
def cv_pure_alt (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 8) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 9) (cv_fst cv_v))
          (cv_if (cv_pure_alts (cv_snd (cv_snd (cv_snd cv_v)))) (cv_closLang_pure_op (cv_fst (cv_snd (cv_snd cv_v))))
            (cv.Num 0))
          (cv_pure_alt (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
        (cv.Num 1))
      (cv.Num 0))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v)) (cv_pure_alt (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 0))
        (cv_if (cv_pure_alts (cv_fst (cv_snd (cv_snd cv_v)))) (cv_pure_alt (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv_if (cv_pure_alt (cv_fst (cv_snd (cv_snd cv_v))))
          (cv_if (cv_pure_alt (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
            (cv_pure_alt (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0))
          (cv.Num 0))
        (cv_if (cv_ispair cv_v) (cv.Num 1) (cv.Num 0))))
def cv_pure_alts (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_if (cv_pure_alt (cv_fst cv_v)) (cv_pure_alts (cv_snd cv_v)) (cv.Num 0)) (cv.Num 1)
end

/- HOL4: ∀cv_v. cv_closLang_pure cv_v = cv_pure_alt cv_v -/
def cv_closLang_pure (cv_v : cv) : cv := cv_pure_alt cv_v

/- HOL4: ∀cv_x_v.
    cv_EVERY_pure cv_x_v =
    cv_if (cv_ispair cv_x_v) (cv_if (cv_closLang_pure (cv_fst cv_x_v)) (cv_EVERY_pure (cv_snd cv_x_v)) (cv$Num 0))
      (cv$Num 1) -/
def cv_EVERY_pure (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv_if (cv_closLang_pure (cv_fst cv_x_v)) (cv_EVERY_pure (cv_snd cv_x_v)) (cv.Num 0))
    (cv.Num 1)

/- HOL4: ∀cv_t.
    cv_clos_annotate_const_0 cv_t =
    cv$Pair (cv$Num 10) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0))) -/
def cv_clos_annotate_const_0 (cv_t : cv) : cv :=
  cv.Pair (cv.Num 10) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0)))

/- HOL4: ∀cv_v cv_n.
    cv_db_vars_has_var cv_n cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_if (cv_db_vars_has_var cv_n (cv_fst (cv_snd cv_v))) (cv$Num 1)
               (cv_db_vars_has_var cv_n (cv_snd (cv_snd cv_v))))
            (cv_db_vars_has_var (cv_add cv_n (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v)))) (cv_eq cv_n (cv_snd cv_v)))
      (cv$Num 0) -/
def cv_db_vars_has_var (cv_n : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv_if (cv_db_vars_has_var cv_n (cv_fst (cv_snd cv_v))) (cv.Num 1)
          (cv_db_vars_has_var cv_n (cv_snd (cv_snd cv_v))))
        (cv_db_vars_has_var (cv_add cv_n (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v))))
      (cv_eq cv_n (cv_snd cv_v)))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_l.
    cv_clos_annotate_no_overlap cv_v cv_l =
    cv_if (cv_lt (cv$Num 0) cv_v)
      (let
         cv0 = cv_sub cv_v (cv$Num 1)
       in
         cv_if (cv_db_vars_has_var cv0 cv_l) (cv$Num 0) (cv_clos_annotate_no_overlap cv0 cv_l)) (cv$Num 1) -/
def cv_clos_annotate_no_overlap (cv_v : cv) (cv_l : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_v)
    (let cv0 := cv_sub cv_v (cv.Num 1);
    cv_if (cv_db_vars_has_var cv0 cv_l) (cv.Num 0) (cv_clos_annotate_no_overlap cv0 cv_l))
    (cv.Num 1)

/- HOL4: ∀cv_v.
    cv_db_vars_list_mk_Union cv_v =
    cv_if (cv_ispair cv_v) (cv_db_vars_mk_Union (cv_fst cv_v) (cv_db_vars_list_mk_Union (cv_snd cv_v))) (cv$Num 0) -/
def cv_db_vars_list_mk_Union (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_db_vars_mk_Union (cv_fst cv_v) (cv_db_vars_list_mk_Union (cv_snd cv_v))) (cv.Num 0)

/- HOL4: ∀cv_db. cv_db_vars_vars_to_list cv_db = cv_map_fst (cv_toAList (cv_db_vars_db_to_set cv_db)) -/
def cv_db_vars_vars_to_list (cv_db : cv) : cv := cv_map_fst (cv_toAList (cv_db_vars_db_to_set cv_db))

/- HOL4: (∀cv_v.
     cv_clos_annotate_alt_free_sing cv_v =
     cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
                (let
                   cv0 = cv_clos_annotate_alt_free_list (cv_snd (cv_snd (cv_snd cv_v)))
                 in
                   cv_if (cv_ispair cv0)
                     (cv$Pair
                        (cv$Pair (cv$Num 10)
                           (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst cv0))))
                        (cv_snd cv0)) (cv$Num 0))
                (let
                   cv0 = cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                   cv1 = cv_clos_annotate_alt_free_sing (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                 in
                   cv_if (cv_ispair cv1)
                     (let
                        cv2 = cv_clos_annotate_alt_free_letrec cv0 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                        cv3 = cv_map_fst cv2;
                        cv4 = cv_db_vars_list_mk_Union (cv_map_snd cv2)
                      in
                        cv$Pair
                          (cv$Pair (cv$Num 9)
                             (cv$Pair (cv_fst (cv_snd cv_v))
                                (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                   (cv$Pair (cv$Pair (cv$Num 1) (cv_db_vars_vars_to_list cv4))
                                      (cv$Pair cv3 (cv_fst cv1))))))
                          (cv_db_vars_mk_Union cv4
                             (cv$Pair (cv$Num 2)
                                (cv$Pair (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv_snd cv1)))))
                     (cv$Num 0)))
             (let
                cv0 = cv_clos_annotate_alt_free_sing (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
              in
                cv_if (cv_ispair cv0)
                  (let
                     cv1 = cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd cv0))
                   in
                     cv$Pair
                       (cv$Pair (cv$Num 8)
                          (cv$Pair (cv_fst (cv_snd cv_v))
                             (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                (cv$Pair (cv$Pair (cv$Num 1) (cv_db_vars_vars_to_list cv1))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_fst cv0)))))) cv1)
                  (cv$Num 0)))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
                (let
                   cv0 = cv_clos_annotate_alt_free_sing (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                 in
                   cv_if (cv_ispair cv0)
                     (let
                        cv1 = cv_clos_annotate_alt_free_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                      in
                        cv_if (cv_ispair cv1)
                          (cv$Pair
                             (cv$Pair (cv$Num 7)
                                (cv$Pair (cv_fst (cv_snd cv_v))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair (cv_fst cv0) (cv_fst cv1)))))
                             (cv_db_vars_mk_Union (cv_snd cv0) (cv_snd cv1))) (cv$Num 0)) (cv$Num 0))
                (let
                   cv0 = cv_clos_annotate_alt_free_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                 in
                   cv_if (cv_ispair cv0)
                     (cv$Pair
                        (cv$Pair (cv$Num 6)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst cv0))))) (cv_snd cv0))
                     (cv$Num 0)))
             (let
                cv0 = cv_clos_annotate_alt_free_sing (cv_snd (cv_snd cv_v))
              in
                cv_if (cv_ispair cv0)
                  (cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_fst cv0))) (cv_snd cv0)) (cv$Num 0))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
                (let
                   cv0 = cv_clos_annotate_alt_free_sing (cv_fst (cv_snd (cv_snd cv_v)))
                 in
                   cv_if (cv_ispair cv0)
                     (let
                        cv1 = cv_clos_annotate_alt_free_sing (cv_snd (cv_snd (cv_snd cv_v)))
                      in
                        cv_if (cv_ispair cv1)
                          (cv$Pair
                             (cv$Pair (cv$Num 4) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst cv0) (cv_fst cv1))))
                             (cv_db_vars_mk_Union (cv_snd cv0) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 1) (cv_snd cv1)))))
                          (cv$Num 0)) (cv$Num 0))
                (let
                   cv0 = cv_clos_annotate_alt_free_sing (cv_snd (cv_snd cv_v))
                 in
                   cv_if (cv_ispair cv0)
                     (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_fst cv0))) (cv_snd cv0))
                     (cv$Num 0)))
             (let
                cv0 = cv_LENGTH (cv_fst (cv_snd (cv_snd cv_v)));
                cv1 = cv_clos_annotate_alt_free_sing (cv_snd (cv_snd (cv_snd cv_v)))
              in
                cv_if (cv_ispair cv1)
                  (cv_if
                     (cv_if (cv_clos_annotate_no_overlap cv0 (cv_snd cv1))
                        (cv_EVERY_pure (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0))
                     (cv$Pair
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_REPLICATE cv0 (cv_clos_annotate_const_0 (cv_fst (cv_snd cv_v)))) (cv_fst cv1))))
                        (cv$Pair (cv$Num 2) (cv$Pair cv0 (cv_snd cv1))))
                     (let
                        cv2 = cv_clos_annotate_alt_free_list (cv_fst (cv_snd (cv_snd cv_v)))
                      in
                        cv_if (cv_ispair cv2)
                          (cv$Pair
                             (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst cv2) (cv_fst cv1))))
                             (cv_db_vars_mk_Union (cv_snd cv2)
                                (cv$Pair (cv$Num 2) (cv$Pair (cv_LENGTH (cv_fst (cv_snd (cv_snd cv_v)))) (cv_snd cv1)))))
                          (cv$Num 0))) (cv$Num 0)))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (let
                cv0 = cv_clos_annotate_alt_free_sing (cv_fst (cv_snd (cv_snd cv_v)))
              in
                cv_if (cv_ispair cv0)
                  (let
                     cv1 = cv_clos_annotate_alt_free_sing (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                   in
                     cv_if (cv_ispair cv1)
                       (let
                          cv2 = cv_clos_annotate_alt_free_sing (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                        in
                          cv_if (cv_ispair cv2)
                            (cv$Pair
                               (cv$Pair (cv$Num 1)
                                  (cv$Pair (cv_fst (cv_snd cv_v))
                                     (cv$Pair (cv_fst cv0) (cv$Pair (cv_fst cv1) (cv_fst cv2)))))
                               (cv_db_vars_mk_Union (cv_snd cv0) (cv_db_vars_mk_Union (cv_snd cv1) (cv_snd cv2))))
                            (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
             (cv_if (cv_ispair cv_v)
                (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                   (cv$Pair (cv$Num 1) (cv_snd (cv_snd cv_v)))) (cv$Num 0))))) ∧
  (∀cv_v.
     cv_clos_annotate_alt_free_list cv_v =
     cv_if (cv_ispair cv_v)
       (let
          cv0 = cv_clos_annotate_alt_free_sing (cv_fst cv_v)
        in
          cv_if (cv_ispair cv0)
            (let
               cv1 = cv_clos_annotate_alt_free_list (cv_snd cv_v)
             in
               cv_if (cv_ispair cv1)
                 (cv$Pair (cv$Pair (cv_fst cv0) (cv_fst cv1)) (cv_db_vars_mk_Union (cv_snd cv0) (cv_snd cv1)))
                 (cv$Num 0)) (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Num 0))) ∧
  ∀cv_v cv_m.
    cv_clos_annotate_alt_free_letrec cv_m cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (let
            cv0 = cv_clos_annotate_alt_free_sing (cv_snd (cv_fst cv_v))
          in
            cv_if (cv_ispair cv0)
              (cv$Pair
                 (cv$Pair (cv$Pair (cv_fst (cv_fst cv_v)) (cv_fst cv0))
                    (cv$Pair (cv$Num 2) (cv$Pair (cv_add (cv_fst (cv_fst cv_v)) cv_m) (cv_snd cv0))))
                 (cv_clos_annotate_alt_free_letrec cv_m (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
mutual
def cv_clos_annotate_alt_free_sing : cv → cv
  | cv_v =>
    if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
            let cv0 := cv_clos_annotate_alt_free_list (cv_snd (cv_snd (cv_snd cv_v)));
            cv_if (cv_ispair cv0)
              (cv.Pair
                (cv.Pair (cv.Num 10)
                  (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst cv0))))
                (cv_snd cv0))
              (cv.Num 0)
          else
            let cv0 := cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
            let cv1 := cv_clos_annotate_alt_free_sing (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
            if h : c2b (cv_ispair cv1) then
              let cv2 := cv_clos_annotate_alt_free_letrec cv0 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
              let cv3 := cv_map_fst cv2;
              let cv4 := cv_db_vars_list_mk_Union (cv_map_snd cv2);
              cv.Pair
                (cv.Pair (cv.Num 9)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv.Pair (cv.Num 1) (cv_db_vars_vars_to_list cv4)) (cv.Pair cv3 (cv_fst cv1))))))
                (cv_db_vars_mk_Union cv4
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv_snd cv1))))
            else cv.Num 0
        else
          let cv0 := cv_clos_annotate_alt_free_sing (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
          cv_if (cv_ispair cv0)
            (let cv1 := cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd cv0));
            cv.Pair
              (cv.Pair (cv.Num 8)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv.Pair (cv.Num 1) (cv_db_vars_vars_to_list cv1))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_fst cv0))))))
              cv1)
            (cv.Num 0)
      else
        if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
            let cv0 := cv_clos_annotate_alt_free_sing (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
            if h : c2b (cv_ispair cv0) then
              let cv1 := cv_clos_annotate_alt_free_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v))));
              cv_if (cv_ispair cv1)
                (cv.Pair
                  (cv.Pair (cv.Num 7)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv_fst cv0) (cv_fst cv1)))))
                  (cv_db_vars_mk_Union (cv_snd cv0) (cv_snd cv1)))
                (cv.Num 0)
            else cv.Num 0
          else
            let cv0 := cv_clos_annotate_alt_free_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v))));
            cv_if (cv_ispair cv0)
              (cv.Pair
                (cv.Pair (cv.Num 6)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst cv0)))))
                (cv_snd cv0))
              (cv.Num 0)
        else
          let cv0 := cv_clos_annotate_alt_free_sing (cv_snd (cv_snd cv_v));
          cv_if (cv_ispair cv0) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_fst cv0))) (cv_snd cv0))
            (cv.Num 0)
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
            let cv0 := cv_clos_annotate_alt_free_sing (cv_fst (cv_snd (cv_snd cv_v)));
            if h : c2b (cv_ispair cv0) then
              let cv1 := cv_clos_annotate_alt_free_sing (cv_snd (cv_snd (cv_snd cv_v)));
              cv_if (cv_ispair cv1)
                (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst cv0) (cv_fst cv1))))
                  (cv_db_vars_mk_Union (cv_snd cv0) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 1) (cv_snd cv1)))))
                (cv.Num 0)
            else cv.Num 0
          else
            let cv0 := cv_clos_annotate_alt_free_sing (cv_snd (cv_snd cv_v));
            cv_if (cv_ispair cv0)
              (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_fst cv0))) (cv_snd cv0)) (cv.Num 0)
        else
          let cv0 := cv_LENGTH (cv_fst (cv_snd (cv_snd cv_v)));
          let cv1 := cv_clos_annotate_alt_free_sing (cv_snd (cv_snd (cv_snd cv_v)));
          if h : c2b (cv_ispair cv1) then
            if h :
                c2b
                  (cv_if (cv_clos_annotate_no_overlap cv0 (cv_snd cv1)) (cv_EVERY_pure (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv.Num 0)) then
              cv.Pair
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_REPLICATE cv0 (cv_clos_annotate_const_0 (cv_fst (cv_snd cv_v)))) (cv_fst cv1))))
                (cv.Pair (cv.Num 2) (cv.Pair cv0 (cv_snd cv1)))
            else
              let cv2 := cv_clos_annotate_alt_free_list (cv_fst (cv_snd (cv_snd cv_v)));
              cv_if (cv_ispair cv2)
                (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst cv2) (cv_fst cv1))))
                  (cv_db_vars_mk_Union (cv_snd cv2)
                    (cv.Pair (cv.Num 2) (cv.Pair (cv_LENGTH (cv_fst (cv_snd (cv_snd cv_v)))) (cv_snd cv1)))))
                (cv.Num 0)
          else cv.Num 0
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          let cv0 := cv_clos_annotate_alt_free_sing (cv_fst (cv_snd (cv_snd cv_v)));
          if h : c2b (cv_ispair cv0) then
            let cv1 := cv_clos_annotate_alt_free_sing (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
            if h : c2b (cv_ispair cv1) then
              let cv2 := cv_clos_annotate_alt_free_sing (cv_snd (cv_snd (cv_snd (cv_snd cv_v))));
              cv_if (cv_ispair cv2)
                (cv.Pair
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst cv0) (cv.Pair (cv_fst cv1) (cv_fst cv2)))))
                  (cv_db_vars_mk_Union (cv_snd cv0) (cv_db_vars_mk_Union (cv_snd cv1) (cv_snd cv2))))
                (cv.Num 0)
            else cv.Num 0
          else cv.Num 0
        else
          cv_if (cv_ispair cv_v)
            (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
              (cv.Pair (cv.Num 1) (cv_snd (cv_snd cv_v))))
            (cv.Num 0)
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_clos_annotate_alt_free_list : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      let cv0 := cv_clos_annotate_alt_free_sing (cv_fst cv_v);
      if h : c2b (cv_ispair cv0) then
        let cv1 := cv_clos_annotate_alt_free_list (cv_snd cv_v);
        cv_if (cv_ispair cv1)
          (cv.Pair (cv.Pair (cv_fst cv0) (cv_fst cv1)) (cv_db_vars_mk_Union (cv_snd cv0) (cv_snd cv1))) (cv.Num 0)
      else cv.Num 0
    else cv.Pair (cv.Num 0) (cv.Num 0)
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_clos_annotate_alt_free_letrec : cv → cv → cv
  | cv_m, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        let cv0 := cv_clos_annotate_alt_free_sing (cv_snd (cv_fst cv_v));
        if h : c2b (cv_ispair cv0) then
          cv.Pair
            (cv.Pair (cv.Pair (cv_fst (cv_fst cv_v)) (cv_fst cv0))
              (cv.Pair (cv.Num 2) (cv.Pair (cv_add (cv_fst (cv_fst cv_v)) cv_m) (cv_snd cv0))))
            (cv_clos_annotate_alt_free_letrec cv_m (cv_snd cv_v))
        else cv.Num 0
      else cv.Num 0
    else cv.Num 0
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_y_v cv_x_v.
    cv_FILTER_lam__ cv_x_v cv_y_v =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_lt (cv_fst cv_x_v) cv_y_v) (cv$Pair (cv_fst cv_x_v) (cv_FILTER_lam__ (cv_snd cv_x_v) cv_y_v))
         (cv_FILTER_lam__ (cv_snd cv_x_v) cv_y_v)) (cv$Num 0) -/
def cv_FILTER_lam__ (cv_x_v : cv) (cv_y_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_lt (cv_fst cv_x_v) cv_y_v) (cv.Pair (cv_fst cv_x_v) (cv_FILTER_lam__ (cv_snd cv_x_v) cv_y_v))
      (cv_FILTER_lam__ (cv_snd cv_x_v) cv_y_v))
    (cv.Num 0)

/- HOL4: ∀cv_m cv_k.
    cv_misc_zlookup cv_m cv_k = (let cv0 = cv_lookup cv_k cv_m in cv_if (cv_ispair cv0) (cv_snd cv0) (cv$Num 0)) -/
def cv_misc_zlookup (cv_m : cv) (cv_k : cv) : cv :=
  let cv0 := cv_lookup cv_k cv_m;
  cv_if (cv_ispair cv0) (cv_snd cv0) (cv.Num 0)

/- HOL4: ∀cv_m cv_l cv_i cv_v.
    cv_clos_annotate_get_var cv_m cv_l cv_i cv_v =
    cv_if (cv_lt cv_v cv_l) cv_v (cv_add cv_l (cv_misc_zlookup cv_i (cv_sub cv_v cv_l))) -/
def cv_clos_annotate_get_var (cv_m : cv) (cv_l : cv) (cv_i : cv) (cv_v : cv) : cv :=
  cv_if (cv_lt cv_v cv_l) cv_v (cv_add cv_l (cv_misc_zlookup cv_i (cv_sub cv_v cv_l)))

/- HOL4: ∀cv_y_m cv_y_l cv_y_i cv_x_v.
    cv_MAP_get_var cv_x_v cv_y_i cv_y_l cv_y_m =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_clos_annotate_get_var cv_y_m cv_y_l cv_y_i (cv_fst cv_x_v))
         (cv_MAP_get_var (cv_snd cv_x_v) cv_y_i cv_y_l cv_y_m)) (cv$Num 0) -/
def cv_MAP_get_var (cv_x_v : cv) (cv_y_i : cv) (cv_y_l : cv) (cv_y_m : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv_clos_annotate_get_var cv_y_m cv_y_l cv_y_i (cv_fst cv_x_v))
      (cv_MAP_get_var (cv_snd cv_x_v) cv_y_i cv_y_l cv_y_m))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_n.
    cv_clos_annotate_shifted_env cv_n cv_v =
    cv_if (cv_ispair cv_v)
      (cv_insert (cv_fst cv_v) cv_n (cv_clos_annotate_shifted_env (cv_add cv_n (cv$Num 1)) (cv_snd cv_v))) (cv$Num 0) -/
def cv_clos_annotate_shifted_env (cv_n : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_insert (cv_fst cv_v) cv_n (cv_clos_annotate_shifted_env (cv_add cv_n (cv.Num 1)) (cv_snd cv_v))) (cv.Num 0)

/- HOL4: (∀cv_v cv_m cv_l cv_i.
     cv_clos_annotate_shift_sing cv_v cv_m cv_l cv_i =
     cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
                (let
                   cv0 = cv_clos_annotate_shift_list (cv_snd (cv_snd (cv_snd cv_v))) cv_m cv_l cv_i
                 in
                   cv$Pair (cv$Num 10) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) cv0)))
                (let
                   cv0 =
                     cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                       (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0);
                   cv1 = cv_add cv_m cv_l;
                   cv2 = cv_FILTER_lam__ cv0 cv1;
                   cv3 = cv_MAP_get_var cv2 cv_i cv_l cv_m;
                   cv4 = cv_clos_annotate_shifted_env (cv$Num 0) cv2;
                   cv5 = cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                   cv6 = cv_clos_annotate_shift_letrec cv5 cv1 cv4 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                   cv7 =
                     cv_clos_annotate_shift_sing (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_m
                       (cv_add cv_l (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) cv_i
                 in
                   cv$Pair (cv$Num 9)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair (cv$Pair (cv$Num 1) cv3) (cv$Pair cv6 cv7))))))
             (let
                cv0 = cv_add cv_m cv_l;
                cv1 =
                  cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0);
                cv2 = cv_FILTER_lam__ cv1 cv0;
                cv3 = cv_MAP_get_var cv2 cv_i cv_l cv_m;
                cv4 =
                  cv_clos_annotate_shift_sing (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv0
                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_clos_annotate_shifted_env (cv$Num 0) cv2)
              in
                cv$Pair (cv$Num 8)
                  (cv$Pair (cv_fst (cv_snd cv_v))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv$Pair (cv$Pair (cv$Num 1) cv3)
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv4))))))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
                (let
                   cv0 = cv_clos_annotate_shift_sing (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_m cv_l cv_i;
                   cv1 = cv_clos_annotate_shift_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) cv_m cv_l cv_i
                 in
                   cv$Pair (cv$Num 7)
                     (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair cv0 cv1))))
                (let
                   cv0 = cv_clos_annotate_shift_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) cv_m cv_l cv_i
                 in
                   cv$Pair (cv$Num 6)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv0)))))
             (let
                cv0 = cv_clos_annotate_shift_sing (cv_snd (cv_snd cv_v)) cv_m cv_l cv_i
              in
                cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) cv0))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
                (let
                   cv0 = cv_clos_annotate_shift_sing (cv_fst (cv_snd (cv_snd cv_v))) cv_m cv_l cv_i;
                   cv1 = cv_clos_annotate_shift_sing (cv_snd (cv_snd (cv_snd cv_v))) cv_m (cv_add cv_l (cv$Num 1)) cv_i
                 in
                   cv$Pair (cv$Num 4) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair cv0 cv1)))
                (let
                   cv0 = cv_clos_annotate_shift_sing (cv_snd (cv_snd cv_v)) cv_m cv_l cv_i
                 in
                   cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_v)) cv0)))
             (let
                cv0 = cv_clos_annotate_shift_list (cv_fst (cv_snd (cv_snd cv_v))) cv_m cv_l cv_i;
                cv1 =
                  cv_clos_annotate_shift_sing (cv_snd (cv_snd (cv_snd cv_v))) cv_m
                    (cv_add cv_l (cv_LENGTH (cv_fst (cv_snd (cv_snd cv_v))))) cv_i
              in
                cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair cv0 cv1))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (let
                cv0 = cv_clos_annotate_shift_sing (cv_fst (cv_snd (cv_snd cv_v))) cv_m cv_l cv_i;
                cv1 = cv_clos_annotate_shift_sing (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_m cv_l cv_i;
                cv2 = cv_clos_annotate_shift_sing (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) cv_m cv_l cv_i
              in
                cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair cv0 (cv$Pair cv1 cv2))))
             (cv_if (cv_ispair cv_v)
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv_fst (cv_snd cv_v)) (cv_clos_annotate_get_var cv_m cv_l cv_i (cv_snd (cv_snd cv_v)))))
                (cv$Num 0))))) ∧
  (∀cv_v cv_m cv_l cv_i.
     cv_clos_annotate_shift_list cv_v cv_m cv_l cv_i =
     cv_if (cv_ispair cv_v)
       (let
          cv0 = cv_clos_annotate_shift_sing (cv_fst cv_v) cv_m cv_l cv_i;
          cv1 = cv_clos_annotate_shift_list (cv_snd cv_v) cv_m cv_l cv_i
        in
          cv$Pair cv0 cv1) (cv$Num 0)) ∧
  ∀cv_v cv_new_i cv_k cv_fns_len.
    cv_clos_annotate_shift_letrec cv_fns_len cv_k cv_new_i cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (let
            cv0 =
              cv_clos_annotate_shift_sing (cv_snd (cv_fst cv_v)) cv_k (cv_add (cv_fst (cv_fst cv_v)) cv_fns_len)
                cv_new_i
          in
            cv$Pair (cv$Pair (cv_fst (cv_fst cv_v)) cv0)
              (cv_clos_annotate_shift_letrec cv_fns_len cv_k cv_new_i (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0) -/
mutual
def cv_clos_annotate_shift_sing : cv → cv → cv → cv → cv
  | cv_v, cv_m, cv_l, cv_i =>
    if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
            let cv0 := cv_clos_annotate_shift_list (cv_snd (cv_snd (cv_snd cv_v))) cv_m cv_l cv_i;
            cv.Pair (cv.Num 10) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) cv0))
          else
            let cv0 :=
              cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv.Num 0);
            let cv1 := cv_add cv_m cv_l;
            let cv2 := cv_FILTER_lam__ cv0 cv1;
            let cv3 := cv_MAP_get_var cv2 cv_i cv_l cv_m;
            let cv4 := cv_clos_annotate_shifted_env (cv.Num 0) cv2;
            let cv5 := cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
            let cv6 := cv_clos_annotate_shift_letrec cv5 cv1 cv4 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
            let cv7 :=
              cv_clos_annotate_shift_sing (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_m
                (cv_add cv_l (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) cv_i;
            cv.Pair (cv.Num 9)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv.Pair (cv.Num 1) cv3) (cv.Pair cv6 cv7))))
        else
          let cv0 := cv_add cv_m cv_l;
          let cv1 :=
            cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
              (cv.Num 0);
          let cv2 := cv_FILTER_lam__ cv1 cv0;
          let cv3 := cv_MAP_get_var cv2 cv_i cv_l cv_m;
          let cv4 :=
            cv_clos_annotate_shift_sing (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv0
              (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_clos_annotate_shifted_env (cv.Num 0) cv2);
          cv.Pair (cv.Num 8)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                (cv.Pair (cv.Pair (cv.Num 1) cv3) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv4))))
      else
        if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
            let cv0 := cv_clos_annotate_shift_sing (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_m cv_l cv_i;
            let cv1 := cv_clos_annotate_shift_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) cv_m cv_l cv_i;
            cv.Pair (cv.Num 7)
              (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair cv0 cv1)))
          else
            let cv0 := cv_clos_annotate_shift_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) cv_m cv_l cv_i;
            cv.Pair (cv.Num 6)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv0)))
        else
          let cv0 := cv_clos_annotate_shift_sing (cv_snd (cv_snd cv_v)) cv_m cv_l cv_i;
          cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) cv0)
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
            let cv0 := cv_clos_annotate_shift_sing (cv_fst (cv_snd (cv_snd cv_v))) cv_m cv_l cv_i;
            let cv1 := cv_clos_annotate_shift_sing (cv_snd (cv_snd (cv_snd cv_v))) cv_m (cv_add cv_l (cv.Num 1)) cv_i;
            cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair cv0 cv1))
          else
            let cv0 := cv_clos_annotate_shift_sing (cv_snd (cv_snd cv_v)) cv_m cv_l cv_i;
            cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_v)) cv0)
        else
          let cv0 := cv_clos_annotate_shift_list (cv_fst (cv_snd (cv_snd cv_v))) cv_m cv_l cv_i;
          let cv1 :=
            cv_clos_annotate_shift_sing (cv_snd (cv_snd (cv_snd cv_v))) cv_m
              (cv_add cv_l (cv_LENGTH (cv_fst (cv_snd (cv_snd cv_v))))) cv_i;
          cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair cv0 cv1))
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          let cv0 := cv_clos_annotate_shift_sing (cv_fst (cv_snd (cv_snd cv_v))) cv_m cv_l cv_i;
          let cv1 := cv_clos_annotate_shift_sing (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_m cv_l cv_i;
          let cv2 := cv_clos_annotate_shift_sing (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) cv_m cv_l cv_i;
          cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair cv0 (cv.Pair cv1 cv2)))
        else
          cv_if (cv_ispair cv_v)
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv_fst (cv_snd cv_v)) (cv_clos_annotate_get_var cv_m cv_l cv_i (cv_snd (cv_snd cv_v)))))
            (cv.Num 0)
  termination_by v _ _ _ => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_clos_annotate_shift_list : cv → cv → cv → cv → cv
  | cv_v, cv_m, cv_l, cv_i =>
    if h : c2b (cv_ispair cv_v) then
      let cv0 := cv_clos_annotate_shift_sing (cv_fst cv_v) cv_m cv_l cv_i;
      let cv1 := cv_clos_annotate_shift_list (cv_snd cv_v) cv_m cv_l cv_i;
      cv.Pair cv0 cv1
    else cv.Num 0
  termination_by v _ _ _ => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_clos_annotate_shift_letrec : cv → cv → cv → cv → cv
  | cv_fns_len, cv_k, cv_new_i, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        let cv0 :=
          cv_clos_annotate_shift_sing (cv_snd (cv_fst cv_v)) cv_k (cv_add (cv_fst (cv_fst cv_v)) cv_fns_len) cv_new_i;
        cv.Pair (cv.Pair (cv_fst (cv_fst cv_v)) cv0)
          (cv_clos_annotate_shift_letrec cv_fns_len cv_k cv_new_i (cv_snd cv_v))
      else cv.Num 0
    else cv.Num 0
  termination_by _ _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_arity cv_x.
    cv_clos_annotate_annotate_sing cv_arity cv_x =
    cv_clos_annotate_shift_sing (cv_fst (cv_clos_annotate_alt_free_sing cv_x)) (cv$Num 0) cv_arity (cv$Num 0) -/
def cv_clos_annotate_annotate_sing (cv_arity : cv) (cv_x : cv) : cv :=
  cv_clos_annotate_shift_sing (cv_fst (cv_clos_annotate_alt_free_sing cv_x)) (cv.Num 0) cv_arity (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam_pair_2 cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_x_v))))
                  (cv$Pair (cv_fst (cv_fst cv_x_v))
                     (cv$Pair (cv_fst (cv_snd (cv_fst cv_x_v)))
                        (cv$Pair
                           (cv_clos_annotate_annotate_sing (cv_fst (cv_snd (cv_fst cv_x_v)))
                              (cv_fst (cv_snd (cv_snd (cv_fst cv_x_v))))) (cv_snd (cv_snd (cv_snd (cv_fst cv_x_v)))))))
                  (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv_MAP_lam_pair_CASE_lam_lam_pair_2 (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam_pair_2 (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_x_v))))
            (cv.Pair (cv_fst (cv_fst cv_x_v))
              (cv.Pair (cv_fst (cv_snd (cv_fst cv_x_v)))
                (cv.Pair
                  (cv_clos_annotate_annotate_sing (cv_fst (cv_snd (cv_fst cv_x_v)))
                    (cv_fst (cv_snd (cv_snd (cv_fst cv_x_v)))))
                  (cv_snd (cv_snd (cv_snd (cv_fst cv_x_v)))))))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam_pair_2 (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam_pair_1 cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_x_v))))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst cv_x_v)))))
                     (cv$Pair (cv_fst (cv_fst cv_x_v))
                        (cv$Pair (cv_fst (cv_snd (cv_fst cv_x_v))) (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_x_v)))))))
                     (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
         (cv_MAP_lam_pair_CASE_lam_lam_pair_1 (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam_pair_1 (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_x_v))))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst cv_x_v)))))
              (cv.Pair (cv_fst (cv_fst cv_x_v))
                (cv.Pair (cv_fst (cv_snd (cv_fst cv_x_v))) (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_x_v)))))))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam_pair_1 (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam_pair_15 cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv$Pair (cv$Num 2) (cv_MAP_String (cv_fst (cv_fst cv_x_v))))
                     (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_fst cv_x_v))))
                        (cv$Pair
                           (cv$Pair (cv$Num 2) (cv_MAP_lam_pair_CASE_lam_lam_Tupl (cv_snd (cv_snd (cv_fst cv_x_v)))))
                           (cv$Num 0))))) (cv$Num 0)) (cv$Num 0)) (cv_MAP_lam_pair_CASE_lam_lam_pair_15 (cv_snd cv_x_v)))
      (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam_pair_15 (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv.Pair (cv.Num 2) (cv_MAP_String (cv_fst (cv_fst cv_x_v))))
              (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_fst cv_x_v))))
                (cv.Pair (cv.Pair (cv.Num 2) (cv_MAP_lam_pair_CASE_lam_lam_Tupl (cv_snd (cv_snd (cv_fst cv_x_v)))))
                  (cv.Num 0)))))
          (cv.Num 0))
        (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam_pair_15 (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_name. cv_presLang_empty_item cv_name = cv$Pair (cv$Num 1) cv_name -/
def cv_presLang_empty_item (cv_name : cv) : cv := cv.Pair (cv.Num 1) cv_name

/- HOL4: ∀cv_n.
    cv_jsonLang_num_to_hex_digit cv_n =
    cv_if (cv_lt cv_n (cv$Num 10)) (cv$Pair (cv_add (cv$Num 48) cv_n) (cv$Num 0))
      (cv_if (cv_lt cv_n (cv$Num 16)) (cv$Pair (cv_add (cv$Num 55) cv_n) (cv$Num 0)) (cv$Num 0)) -/
def cv_jsonLang_num_to_hex_digit (cv_n : cv) : cv :=
  cv_if (cv_lt cv_n (cv.Num 10)) (cv.Pair (cv_add (cv.Num 48) cv_n) (cv.Num 0))
    (cv_if (cv_lt cv_n (cv.Num 16)) (cv.Pair (cv_add (cv.Num 55) cv_n) (cv.Num 0)) (cv.Num 0))

/- HOL4: ∀cv_n.
    cv_presLang_num_to_hex cv_n =
    cv_APPEND (cv_if (cv_lt cv_n (cv$Num 16)) (cv$Num 0) (cv_presLang_num_to_hex (cv_div cv_n (cv$Num 16))))
      (cv_jsonLang_num_to_hex_digit (cv_mod cv_n (cv$Num 16))) -/
def cv_presLang_num_to_hex (cv_n : cv) : cv :=
  cv_APPEND (cv_if (cv_lt cv_n (cv.Num 16)) (cv.Num 0) (cv_presLang_num_to_hex (cv_div cv_n (cv.Num 16))))
    (cv_jsonLang_num_to_hex_digit (cv_mod cv_n (cv.Num 16)))

/- HOL4: ∀cv_n.
    cv_presLang_num_to_hex_mlstring cv_n =
    cv$Pair (cv$Num 0) (cv_APPEND (cv$Pair (cv$Num 48) (cv$Pair (cv$Num 120) (cv$Num 0))) (cv_presLang_num_to_hex cv_n)) -/
def cv_presLang_num_to_hex_mlstring (cv_n : cv) : cv :=
  cv.Pair (cv.Num 0) (cv_APPEND (cv.Pair (cv.Num 48) (cv.Pair (cv.Num 120) (cv.Num 0))) (cv_presLang_num_to_hex cv_n))

/- HOL4: ∀cv_n. cv_presLang_word_to_display cv_n = cv_presLang_empty_item (cv_presLang_num_to_hex_mlstring cv_n) -/
def cv_presLang_word_to_display (cv_n : cv) : cv :=
  cv_presLang_empty_item (cv_presLang_num_to_hex_mlstring cv_n)

/- HOL4: ∀cv_v.
    cv_presLang_lit_to_display cv_v =
    cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 0)
                  (cv$Pair
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 70)
                           (cv$Pair (cv$Num 108)
                              (cv$Pair (cv$Num 111)
                                 (cv$Pair (cv$Num 97)
                                    (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 54) (cv$Pair (cv$Num 52) (cv$Num 0)))))))))
                     (cv$Pair (cv_presLang_word_to_display (cv_snd cv_v)) (cv$Num 0)))))
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 0)
                  (cv$Pair
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 87)
                           (cv$Pair (cv$Num 111)
                              (cv$Pair (cv$Num 114)
                                 (cv$Pair (cv$Num 100) (cv$Pair (cv$Num 54) (cv$Pair (cv$Num 52) (cv$Num 0))))))))
                     (cv$Pair (cv_presLang_word_to_display (cv_snd cv_v)) (cv$Num 0))))))
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 0)
               (cv$Pair
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 87)
                        (cv$Pair (cv$Num 111)
                           (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 100) (cv$Pair (cv$Num 56) (cv$Num 0)))))))
                  (cv$Pair (cv_presLang_word_to_display (cv_snd cv_v)) (cv$Num 0))))))
      (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 0)
                  (cv$Pair
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 83)
                           (cv$Pair (cv$Num 116)
                              (cv$Pair (cv$Num 114)
                                 (cv$Pair (cv$Num 76) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 116) (cv$Num 0))))))))
                     (cv$Pair (cv_presLang_string_imp (cv_snd cv_v)) (cv$Num 0)))))
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 0)
                  (cv$Pair
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 67)
                           (cv$Pair (cv$Num 104) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 114) (cv$Num 0))))))
                     (cv$Pair
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv_APPEND
                                 (cv_APPEND (cv$Pair (cv$Num 35) (cv$Pair (cv$Num 34) (cv$Num 0)))
                                    (cv$Pair (cv_snd cv_v) (cv$Num 0))) (cv$Pair (cv$Num 34) (cv$Num 0))))) (cv$Num 0))))))
         (cv_if (cv_ispair cv_v)
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 0)
                  (cv$Pair
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 73)
                           (cv$Pair (cv$Num 110)
                              (cv$Pair (cv$Num 116)
                                 (cv$Pair (cv$Num 76) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 116) (cv$Num 0))))))))
                     (cv$Pair (cv_presLang_empty_item (cv_mlint_toString (cv_snd cv_v))) (cv$Num 0))))) (cv$Num 0))) -/
def cv_presLang_lit_to_display (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 70)
                  (cv.Pair (cv.Num 108)
                    (cv.Pair (cv.Num 111)
                      (cv.Pair (cv.Num 97)
                        (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 54) (cv.Pair (cv.Num 52) (cv.Num 0)))))))))
              (cv.Pair (cv_presLang_word_to_display (cv_snd cv_v)) (cv.Num 0)))))
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 87)
                  (cv.Pair (cv.Num 111)
                    (cv.Pair (cv.Num 114)
                      (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 54) (cv.Pair (cv.Num 52) (cv.Num 0))))))))
              (cv.Pair (cv_presLang_word_to_display (cv_snd cv_v)) (cv.Num 0))))))
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 0)
          (cv.Pair
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 87)
                (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 56) (cv.Num 0)))))))
            (cv.Pair (cv_presLang_word_to_display (cv_snd cv_v)) (cv.Num 0))))))
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 83)
                  (cv.Pair (cv.Num 116)
                    (cv.Pair (cv.Num 114)
                      (cv.Pair (cv.Num 76) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 116) (cv.Num 0))))))))
              (cv.Pair (cv_presLang_string_imp (cv_snd cv_v)) (cv.Num 0)))))
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 67) (cv.Pair (cv.Num 104) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 114) (cv.Num 0))))))
              (cv.Pair
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv_APPEND
                      (cv_APPEND (cv.Pair (cv.Num 35) (cv.Pair (cv.Num 34) (cv.Num 0)))
                        (cv.Pair (cv_snd cv_v) (cv.Num 0)))
                      (cv.Pair (cv.Num 34) (cv.Num 0)))))
                (cv.Num 0))))))
      (cv_if (cv_ispair cv_v)
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 73)
                  (cv.Pair (cv.Num 110)
                    (cv.Pair (cv.Num 116)
                      (cv.Pair (cv.Num 76) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 116) (cv.Num 0))))))))
              (cv.Pair (cv_presLang_empty_item (cv_mlint_toString (cv_snd cv_v))) (cv.Num 0)))))
        (cv.Num 0)))

/- HOL4: ∀cv_v.
    cv_presLang_lop_to_display cv_v =
    cv_if (cv_lt (cv$Num 0) cv_v)
      (cv_presLang_empty_item
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 79)
               (cv$Pair (cv$Num 114)
                  (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 101) (cv$Num 0)))))))))
      (cv_presLang_empty_item
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 65)
               (cv$Pair (cv$Num 110)
                  (cv$Pair (cv$Num 100)
                     (cv$Pair (cv$Num 97)
                        (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 111) (cv$Num 0)))))))))) -/
def cv_presLang_lop_to_display (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_v)
    (cv_presLang_empty_item
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 79)
          (cv.Pair (cv.Num 114)
            (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 101) (cv.Num 0)))))))))
    (cv_presLang_empty_item
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 65)
          (cv.Pair (cv.Num 110)
            (cv.Pair (cv.Num 100)
              (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 111) (cv.Num 0))))))))))

/- HOL4: ∀cv_v.
    cv_presLang_div_round_to_display cv_v =
    cv_if (cv_lt (cv$Num 0) cv_v)
      (cv_presLang_empty_item
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 82)
               (cv$Pair (cv$Num 111)
                  (cv$Pair (cv$Num 117)
                     (cv$Pair (cv$Num 110)
                        (cv$Pair (cv$Num 100)
                           (cv$Pair (cv$Num 68)
                              (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 119) (cv$Pair (cv$Num 110) (cv$Num 0))))))))))))
      (cv_presLang_empty_item
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 84)
               (cv$Pair (cv$Num 111)
                  (cv$Pair (cv$Num 119)
                     (cv$Pair (cv$Num 97)
                        (cv$Pair (cv$Num 114)
                           (cv$Pair (cv$Num 100)
                              (cv$Pair (cv$Num 115)
                                 (cv$Pair (cv$Num 90)
                                    (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 111) (cv$Num 0)))))))))))))) -/
def cv_presLang_div_round_to_display (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_v)
    (cv_presLang_empty_item
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 82)
          (cv.Pair (cv.Num 111)
            (cv.Pair (cv.Num 117)
              (cv.Pair (cv.Num 110)
                (cv.Pair (cv.Num 100)
                  (cv.Pair (cv.Num 68)
                    (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 119) (cv.Pair (cv.Num 110) (cv.Num 0))))))))))))
    (cv_presLang_empty_item
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 84)
          (cv.Pair (cv.Num 111)
            (cv.Pair (cv.Num 119)
              (cv.Pair (cv.Num 97)
                (cv.Pair (cv.Num 114)
                  (cv.Pair (cv.Num 100)
                    (cv.Pair (cv.Num 115)
                      (cv.Pair (cv.Num 90)
                        (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 111) (cv.Num 0))))))))))))))

/- HOL4: ∀cv_v.
    cv_presLang_shift_to_display cv_v =
    cv_if (cv_lt (cv$Num 1) cv_v)
      (cv_if (cv_lt (cv$Num 2) cv_v)
         (cv_presLang_empty_item
            (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 82) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 114) (cv$Num 0))))))
         (cv_presLang_empty_item
            (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 65) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 114) (cv$Num 0)))))))
      (cv_if (cv_lt (cv$Num 0) cv_v)
         (cv_presLang_empty_item
            (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 76) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 114) (cv$Num 0))))))
         (cv_presLang_empty_item
            (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 76) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 108) (cv$Num 0))))))) -/
def cv_presLang_shift_to_display (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) cv_v)
    (cv_if (cv_lt (cv.Num 2) cv_v)
      (cv_presLang_empty_item
        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 82) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 114) (cv.Num 0))))))
      (cv_presLang_empty_item
        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 65) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 114) (cv.Num 0)))))))
    (cv_if (cv_lt (cv.Num 0) cv_v)
      (cv_presLang_empty_item
        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 76) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 114) (cv.Num 0))))))
      (cv_presLang_empty_item
        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 76) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 108) (cv.Num 0)))))))

/- HOL4: ∀cv_v.
    cv_presLang_arith_to_display cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 0)
                  (cv$Pair
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 83)
                           (cv$Pair (cv$Num 104)
                              (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 102) (cv$Pair (cv$Num 116) (cv$Num 0)))))))
                     (cv$Pair (cv_presLang_shift_to_display (cv_snd cv_v)) (cv$Num 0)))))
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 0)
                  (cv$Pair
                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 77) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 100) (cv$Num 0)))))
                     (cv$Pair (cv_presLang_div_round_to_display (cv_snd cv_v)) (cv$Num 0))))))
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 0)
               (cv$Pair
                  (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 68) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 118) (cv$Num 0)))))
                  (cv$Pair (cv_presLang_div_round_to_display (cv_snd cv_v)) (cv$Num 0))))))
      (cv_if (cv_lt (cv$Num 6) cv_v)
         (cv_if (cv_lt (cv$Num 9) cv_v)
            (cv_if (cv_lt (cv$Num 10) cv_v)
               (cv_if (cv_lt (cv$Num 11) cv_v)
                  (cv_presLang_empty_item
                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 70) (cv$Pair (cv$Num 77) (cv$Pair (cv$Num 65) (cv$Num 0))))))
                  (cv_presLang_empty_item
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 83)
                           (cv$Pair (cv$Num 113) (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 116) (cv$Num 0))))))))
               (cv_presLang_empty_item
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 65)
                        (cv$Pair (cv$Num 98)
                           (cv$Pair (cv$Num 115)
                              (cv$Pair (cv$Num 111)
                                 (cv$Pair (cv$Num 108)
                                    (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 101) (cv$Num 0))))))))))))
            (cv_if (cv_lt (cv$Num 7) cv_v)
               (cv_if (cv_lt (cv$Num 8) cv_v)
                  (cv_presLang_empty_item
                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 78) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 116) (cv$Num 0))))))
                  (cv_presLang_empty_item (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 79) (cv$Pair (cv$Num 114) (cv$Num 0))))))
               (cv_presLang_empty_item
                  (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 88) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 114) (cv$Num 0))))))))
         (cv_if (cv_lt (cv$Num 1) cv_v)
            (cv_if (cv_lt (cv$Num 2) cv_v)
               (cv_if (cv_lt (cv$Num 5) cv_v)
                  (cv_presLang_empty_item
                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 65) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 100) (cv$Num 0))))))
                  (cv_presLang_empty_item
                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 78) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 103) (cv$Num 0)))))))
               (cv_presLang_empty_item
                  (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 77) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 108) (cv$Num 0)))))))
            (cv_if (cv_lt (cv$Num 0) cv_v)
               (cv_presLang_empty_item
                  (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 83) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 98) (cv$Num 0))))))
               (cv_presLang_empty_item
                  (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 65) (cv$Pair (cv$Num 100) (cv$Pair (cv$Num 100) (cv$Num 0))))))))) -/
def cv_presLang_arith_to_display (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 83)
                  (cv.Pair (cv.Num 104)
                    (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 102) (cv.Pair (cv.Num 116) (cv.Num 0)))))))
              (cv.Pair (cv_presLang_shift_to_display (cv_snd cv_v)) (cv.Num 0)))))
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 77) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 100) (cv.Num 0)))))
              (cv.Pair (cv_presLang_div_round_to_display (cv_snd cv_v)) (cv.Num 0))))))
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 68) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 118) (cv.Num 0)))))
            (cv.Pair (cv_presLang_div_round_to_display (cv_snd cv_v)) (cv.Num 0))))))
    (cv_if (cv_lt (cv.Num 6) cv_v)
      (cv_if (cv_lt (cv.Num 9) cv_v)
        (cv_if (cv_lt (cv.Num 10) cv_v)
          (cv_if (cv_lt (cv.Num 11) cv_v)
            (cv_presLang_empty_item
              (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 70) (cv.Pair (cv.Num 77) (cv.Pair (cv.Num 65) (cv.Num 0))))))
            (cv_presLang_empty_item
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 83) (cv.Pair (cv.Num 113) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 116) (cv.Num 0))))))))
          (cv_presLang_empty_item
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 65)
                (cv.Pair (cv.Num 98)
                  (cv.Pair (cv.Num 115)
                    (cv.Pair (cv.Num 111)
                      (cv.Pair (cv.Num 108)
                        (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))))
        (cv_if (cv_lt (cv.Num 7) cv_v)
          (cv_if (cv_lt (cv.Num 8) cv_v)
            (cv_presLang_empty_item
              (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 78) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 116) (cv.Num 0))))))
            (cv_presLang_empty_item (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 79) (cv.Pair (cv.Num 114) (cv.Num 0))))))
          (cv_presLang_empty_item
            (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 88) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 114) (cv.Num 0))))))))
      (cv_if (cv_lt (cv.Num 1) cv_v)
        (cv_if (cv_lt (cv.Num 2) cv_v)
          (cv_if (cv_lt (cv.Num 5) cv_v)
            (cv_presLang_empty_item
              (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 65) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 100) (cv.Num 0))))))
            (cv_presLang_empty_item
              (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 78) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 103) (cv.Num 0)))))))
          (cv_presLang_empty_item
            (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 77) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 108) (cv.Num 0)))))))
        (cv_if (cv_lt (cv.Num 0) cv_v)
          (cv_presLang_empty_item
            (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 83) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 98) (cv.Num 0))))))
          (cv_presLang_empty_item
            (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 65) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 100) (cv.Num 0)))))))))

/- HOL4: ∀cv_v.
    cv_presLang_prim_type_to_display cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 0) (cv_snd cv_v))
         (cv_presLang_empty_item
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 87)
                  (cv$Pair (cv$Num 111)
                     (cv$Pair (cv$Num 114)
                        (cv$Pair (cv$Num 100)
                           (cv$Pair (cv$Num 84)
                              (cv$Pair (cv$Num 95)
                                 (cv$Pair (cv$Num 87) (cv$Pair (cv$Num 54) (cv$Pair (cv$Num 52) (cv$Num 0))))))))))))
         (cv_presLang_empty_item
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 87)
                  (cv$Pair (cv$Num 111)
                     (cv$Pair (cv$Num 114)
                        (cv$Pair (cv$Num 100)
                           (cv$Pair (cv$Num 84)
                              (cv$Pair (cv$Num 95) (cv$Pair (cv$Num 87) (cv$Pair (cv$Num 56) (cv$Num 0))))))))))))
      (cv_if (cv_lt (cv$Num 1) cv_v)
         (cv_if (cv_lt (cv$Num 2) cv_v)
            (cv_if (cv_lt (cv$Num 3) cv_v)
               (cv_presLang_empty_item
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 70)
                        (cv$Pair (cv$Num 108)
                           (cv$Pair (cv$Num 111)
                              (cv$Pair (cv$Num 97)
                                 (cv$Pair (cv$Num 116)
                                    (cv$Pair (cv$Num 54) (cv$Pair (cv$Num 52) (cv$Pair (cv$Num 84) (cv$Num 0)))))))))))
               (cv_presLang_empty_item
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 83) (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 84) (cv$Num 0))))))))
            (cv_presLang_empty_item
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 67)
                     (cv$Pair (cv$Num 104) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 84) (cv$Num 0)))))))))
         (cv_if (cv_lt (cv$Num 0) cv_v)
            (cv_presLang_empty_item
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 73) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 84) (cv$Num 0)))))))
            (cv_presLang_empty_item
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 66)
                     (cv$Pair (cv$Num 111)
                        (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 84) (cv$Num 0)))))))))) -/
def cv_presLang_prim_type_to_display (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 0) (cv_snd cv_v))
      (cv_presLang_empty_item
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 87)
            (cv.Pair (cv.Num 111)
              (cv.Pair (cv.Num 114)
                (cv.Pair (cv.Num 100)
                  (cv.Pair (cv.Num 84)
                    (cv.Pair (cv.Num 95)
                      (cv.Pair (cv.Num 87) (cv.Pair (cv.Num 54) (cv.Pair (cv.Num 52) (cv.Num 0))))))))))))
      (cv_presLang_empty_item
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 87)
            (cv.Pair (cv.Num 111)
              (cv.Pair (cv.Num 114)
                (cv.Pair (cv.Num 100)
                  (cv.Pair (cv.Num 84)
                    (cv.Pair (cv.Num 95) (cv.Pair (cv.Num 87) (cv.Pair (cv.Num 56) (cv.Num 0))))))))))))
    (cv_if (cv_lt (cv.Num 1) cv_v)
      (cv_if (cv_lt (cv.Num 2) cv_v)
        (cv_if (cv_lt (cv.Num 3) cv_v)
          (cv_presLang_empty_item
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 70)
                (cv.Pair (cv.Num 108)
                  (cv.Pair (cv.Num 111)
                    (cv.Pair (cv.Num 97)
                      (cv.Pair (cv.Num 116)
                        (cv.Pair (cv.Num 54) (cv.Pair (cv.Num 52) (cv.Pair (cv.Num 84) (cv.Num 0)))))))))))
          (cv_presLang_empty_item
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 83) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 84) (cv.Num 0))))))))
        (cv_presLang_empty_item
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 67)
              (cv.Pair (cv.Num 104) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 84) (cv.Num 0)))))))))
      (cv_if (cv_lt (cv.Num 0) cv_v)
        (cv_presLang_empty_item
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 73) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 84) (cv.Num 0)))))))
        (cv_presLang_empty_item
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 66)
              (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 84) (cv.Num 0))))))))))

/- HOL4: ∀cv_v.
    cv_presLang_opb_to_display cv_v =
    cv_if (cv_lt (cv$Num 1) cv_v)
      (cv_if (cv_lt (cv$Num 2) cv_v)
         (cv_presLang_empty_item
            (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 71) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 113) (cv$Num 0))))))
         (cv_presLang_empty_item
            (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 76) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 113) (cv$Num 0)))))))
      (cv_if (cv_lt (cv$Num 0) cv_v)
         (cv_presLang_empty_item (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 71) (cv$Pair (cv$Num 116) (cv$Num 0)))))
         (cv_presLang_empty_item (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 76) (cv$Pair (cv$Num 116) (cv$Num 0)))))) -/
def cv_presLang_opb_to_display (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) cv_v)
    (cv_if (cv_lt (cv.Num 2) cv_v)
      (cv_presLang_empty_item
        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 71) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 113) (cv.Num 0))))))
      (cv_presLang_empty_item
        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 76) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 113) (cv.Num 0)))))))
    (cv_if (cv_lt (cv.Num 0) cv_v)
      (cv_presLang_empty_item (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 71) (cv.Pair (cv.Num 116) (cv.Num 0)))))
      (cv_presLang_empty_item (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 76) (cv.Pair (cv.Num 116) (cv.Num 0))))))

/- HOL4: ∀cv_v.
    cv_presLang_test_to_display cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 0)
               (cv$Pair
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 65)
                        (cv$Pair (cv$Num 108)
                           (cv$Pair (cv$Num 116)
                              (cv$Pair (cv$Num 67)
                                 (cv$Pair (cv$Num 111)
                                    (cv$Pair (cv$Num 109)
                                       (cv$Pair (cv$Num 112)
                                          (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 101) (cv$Num 0))))))))))))
                  (cv$Pair (cv_presLang_opb_to_display (cv_snd cv_v)) (cv$Num 0)))))
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 0)
               (cv$Pair
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 67)
                        (cv$Pair (cv$Num 111)
                           (cv$Pair (cv$Num 109)
                              (cv$Pair (cv$Num 112)
                                 (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 101) (cv$Num 0)))))))))
                  (cv$Pair (cv_presLang_opb_to_display (cv_snd cv_v)) (cv$Num 0))))))
      (cv_presLang_empty_item
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 69)
               (cv$Pair (cv$Num 113) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Num 0)))))))) -/
def cv_presLang_test_to_display (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 0)
          (cv.Pair
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 65)
                (cv.Pair (cv.Num 108)
                  (cv.Pair (cv.Num 116)
                    (cv.Pair (cv.Num 67)
                      (cv.Pair (cv.Num 111)
                        (cv.Pair (cv.Num 109)
                          (cv.Pair (cv.Num 112)
                            (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))))
            (cv.Pair (cv_presLang_opb_to_display (cv_snd cv_v)) (cv.Num 0)))))
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 0)
          (cv.Pair
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 67)
                (cv.Pair (cv.Num 111)
                  (cv.Pair (cv.Num 109)
                    (cv.Pair (cv.Num 112)
                      (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 101) (cv.Num 0)))))))))
            (cv.Pair (cv_presLang_opb_to_display (cv_snd cv_v)) (cv.Num 0))))))
    (cv_presLang_empty_item
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 69)
          (cv.Pair (cv.Num 113) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Num 0))))))))

/- HOL4: ∀cv_v.
    cv_presLang_thunk_mode_to_display cv_v =
    cv_if (cv_lt (cv$Num 0) cv_v)
      (cv_presLang_empty_item
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 78)
               (cv$Pair (cv$Num 111)
                  (cv$Pair (cv$Num 116)
                     (cv$Pair (cv$Num 69)
                        (cv$Pair (cv$Num 118)
                           (cv$Pair (cv$Num 97)
                              (cv$Pair (cv$Num 108)
                                 (cv$Pair (cv$Num 117)
                                    (cv$Pair (cv$Num 97)
                                       (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 100) (cv$Num 0)))))))))))))))
      (cv_presLang_empty_item
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 69)
               (cv$Pair (cv$Num 118)
                  (cv$Pair (cv$Num 97)
                     (cv$Pair (cv$Num 108)
                        (cv$Pair (cv$Num 117)
                           (cv$Pair (cv$Num 97)
                              (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 100) (cv$Num 0)))))))))))) -/
def cv_presLang_thunk_mode_to_display (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_v)
    (cv_presLang_empty_item
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 78)
          (cv.Pair (cv.Num 111)
            (cv.Pair (cv.Num 116)
              (cv.Pair (cv.Num 69)
                (cv.Pair (cv.Num 118)
                  (cv.Pair (cv.Num 97)
                    (cv.Pair (cv.Num 108)
                      (cv.Pair (cv.Num 117)
                        (cv.Pair (cv.Num 97)
                          (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 100) (cv.Num 0)))))))))))))))
    (cv_presLang_empty_item
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 69)
          (cv.Pair (cv.Num 118)
            (cv.Pair (cv.Num 97)
              (cv.Pair (cv.Num 108)
                (cv.Pair (cv.Num 117)
                  (cv.Pair (cv.Num 97)
                    (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 100) (cv.Num 0))))))))))))

/- HOL4: ∀cv_v.
    cv_presLang_thunk_op_to_display cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 0)
               (cv$Pair
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 85)
                        (cv$Pair (cv$Num 112)
                           (cv$Pair (cv$Num 100)
                              (cv$Pair (cv$Num 97)
                                 (cv$Pair (cv$Num 116)
                                    (cv$Pair (cv$Num 101)
                                       (cv$Pair (cv$Num 84)
                                          (cv$Pair (cv$Num 104)
                                             (cv$Pair (cv$Num 117)
                                                (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 107) (cv$Num 0)))))))))))))
                  (cv$Pair (cv_presLang_thunk_mode_to_display (cv_snd cv_v)) (cv$Num 0)))))
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 0)
               (cv$Pair
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 65)
                        (cv$Pair (cv$Num 108)
                           (cv$Pair (cv$Num 108)
                              (cv$Pair (cv$Num 111)
                                 (cv$Pair (cv$Num 99)
                                    (cv$Pair (cv$Num 84)
                                       (cv$Pair (cv$Num 104)
                                          (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 107) (cv$Num 0))))))))))))
                  (cv$Pair (cv_presLang_thunk_mode_to_display (cv_snd cv_v)) (cv$Num 0))))))
      (cv_presLang_empty_item
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 70)
               (cv$Pair (cv$Num 111)
                  (cv$Pair (cv$Num 114)
                     (cv$Pair (cv$Num 99)
                        (cv$Pair (cv$Num 101)
                           (cv$Pair (cv$Num 84)
                              (cv$Pair (cv$Num 104)
                                 (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 107) (cv$Num 0))))))))))))) -/
def cv_presLang_thunk_op_to_display (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 0)
          (cv.Pair
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 85)
                (cv.Pair (cv.Num 112)
                  (cv.Pair (cv.Num 100)
                    (cv.Pair (cv.Num 97)
                      (cv.Pair (cv.Num 116)
                        (cv.Pair (cv.Num 101)
                          (cv.Pair (cv.Num 84)
                            (cv.Pair (cv.Num 104)
                              (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 107) (cv.Num 0)))))))))))))
            (cv.Pair (cv_presLang_thunk_mode_to_display (cv_snd cv_v)) (cv.Num 0)))))
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 0)
          (cv.Pair
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 65)
                (cv.Pair (cv.Num 108)
                  (cv.Pair (cv.Num 108)
                    (cv.Pair (cv.Num 111)
                      (cv.Pair (cv.Num 99)
                        (cv.Pair (cv.Num 84)
                          (cv.Pair (cv.Num 104)
                            (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 107) (cv.Num 0))))))))))))
            (cv.Pair (cv_presLang_thunk_mode_to_display (cv_snd cv_v)) (cv.Num 0))))))
    (cv_presLang_empty_item
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 70)
          (cv.Pair (cv.Num 111)
            (cv.Pair (cv.Num 114)
              (cv.Pair (cv.Num 99)
                (cv.Pair (cv.Num 101)
                  (cv.Pair (cv.Num 84)
                    (cv.Pair (cv.Num 104)
                      (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 107) (cv.Num 0)))))))))))))

/- HOL4: ∀cv_p.
    cv_presLang_op_to_display cv_p =
    cv_if (cv_ispair cv_p)
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_p))
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_p))
            (cv_if (cv_lt (cv$Num 53) (cv_fst cv_p))
               (cv_presLang_empty_item
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 70)
                        (cv$Pair (cv$Num 70)
                           (cv$Pair (cv$Num 73)
                              (cv$Pair (cv$Num 32)
                                 (cv$Pair (cv$Num 118) (cv$Pair (cv$Num 51) (cv$Pair (cv$Num 53) (cv$Num 0))))))))))
               (cv_presLang_thunk_op_to_display (cv_snd cv_p)))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_p))
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 0)
                     (cv$Pair
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 84)
                              (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 116) (cv$Num 0))))))
                        (cv$Pair (cv_presLang_test_to_display (cv_fst (cv_snd cv_p)))
                           (cv$Pair (cv_presLang_prim_type_to_display (cv_snd (cv_snd cv_p))) (cv$Num 0))))))
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 0)
                     (cv$Pair
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 70)
                              (cv$Pair (cv$Num 114)
                                 (cv$Pair (cv$Num 111)
                                    (cv$Pair (cv$Num 109) (cv$Pair (cv$Num 84) (cv$Pair (cv$Num 111) (cv$Num 0))))))))
                        (cv$Pair (cv_presLang_prim_type_to_display (cv_fst (cv_snd cv_p)))
                           (cv$Pair (cv_presLang_prim_type_to_display (cv_snd (cv_snd cv_p))) (cv$Num 0))))))))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_p))
            (cv_if (cv_lt (cv$Num 1) (cv_fst cv_p))
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 0)
                     (cv$Pair
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 85)
                              (cv$Pair (cv$Num 110)
                                 (cv$Pair (cv$Num 115)
                                    (cv$Pair (cv$Num 97)
                                       (cv$Pair (cv$Num 102)
                                          (cv$Pair (cv$Num 101)
                                             (cv$Pair (cv$Num 73)
                                                (cv$Pair (cv$Num 110)
                                                   (cv$Pair (cv$Num 100)
                                                      (cv$Pair (cv$Num 101)
                                                         (cv$Pair (cv$Num 120)
                                                            (cv$Pair (cv$Num 84)
                                                               (cv$Pair (cv$Num 101)
                                                                  (cv$Pair (cv$Num 115)
                                                                     (cv$Pair (cv$Num 116) (cv$Num 0)))))))))))))))))
                        (cv$Pair (cv_presLang_test_to_display (cv_snd cv_p)) (cv$Num 0)))))
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 0)
                     (cv$Pair
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 85)
                              (cv$Pair (cv$Num 110)
                                 (cv$Pair (cv$Num 115)
                                    (cv$Pair (cv$Num 97)
                                       (cv$Pair (cv$Num 102)
                                          (cv$Pair (cv$Num 101)
                                             (cv$Pair (cv$Num 73)
                                                (cv$Pair (cv$Num 110)
                                                   (cv$Pair (cv$Num 100)
                                                      (cv$Pair (cv$Num 101)
                                                         (cv$Pair (cv$Num 120)
                                                            (cv$Pair (cv$Num 65)
                                                               (cv$Pair (cv$Num 114)
                                                                  (cv$Pair (cv$Num 105)
                                                                     (cv$Pair (cv$Num 116)
                                                                        (cv$Pair (cv$Num 104) (cv$Num 0))))))))))))))))))
                        (cv$Pair (cv_presLang_arith_to_display (cv_snd cv_p)) (cv$Num 0))))))
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 0)
                  (cv$Pair
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 65)
                           (cv$Pair (cv$Num 114)
                              (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 104) (cv$Num 0)))))))
                     (cv$Pair (cv_presLang_arith_to_display (cv_fst (cv_snd cv_p)))
                        (cv$Pair (cv_presLang_prim_type_to_display (cv_snd (cv_snd cv_p))) (cv$Num 0))))))))
      (cv_if (cv_lt (cv$Num 30) cv_p)
         (cv_if (cv_lt (cv$Num 43) cv_p)
            (cv_if (cv_lt (cv$Num 49) cv_p)
               (cv_if (cv_lt (cv$Num 52) cv_p)
                  (cv_if (cv_lt (cv$Num 55) cv_p)
                     (cv_if (cv_lt (cv$Num 57) cv_p)
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 69)
                                 (cv$Pair (cv$Num 110)
                                    (cv$Pair (cv$Num 118)
                                       (cv$Pair (cv$Num 95) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 100) (cv$Num 0)))))))))
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 69)
                                 (cv$Pair (cv$Num 118) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Num 0))))))))
                     (cv_if (cv_lt (cv$Num 54) cv_p)
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 67)
                                 (cv$Pair (cv$Num 111)
                                    (cv$Pair (cv$Num 110)
                                       (cv$Pair (cv$Num 102)
                                          (cv$Pair (cv$Num 105)
                                             (cv$Pair (cv$Num 103)
                                                (cv$Pair (cv$Num 71) (cv$Pair (cv$Num 67) (cv$Num 0)))))))))))
                        (cv_presLang_empty_item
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
                  (cv_if (cv_lt (cv$Num 50) cv_p)
                     (cv_if (cv_lt (cv$Num 51) cv_p)
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 65)
                                 (cv$Pair (cv$Num 119)
                                    (cv$Pair (cv$Num 56)
                                       (cv$Pair (cv$Num 117)
                                          (cv$Pair (cv$Num 112)
                                             (cv$Pair (cv$Num 100)
                                                (cv$Pair (cv$Num 97)
                                                   (cv$Pair (cv$Num 116)
                                                      (cv$Pair (cv$Num 101)
                                                         (cv$Pair (cv$Num 66)
                                                            (cv$Pair (cv$Num 105)
                                                               (cv$Pair (cv$Num 116)
                                                                  (cv$Pair (cv$Num 95)
                                                                     (cv$Pair (cv$Num 117)
                                                                        (cv$Pair (cv$Num 110)
                                                                           (cv$Pair (cv$Num 115)
                                                                              (cv$Pair (cv$Num 97)
                                                                                 (cv$Pair (cv$Num 102)
                                                                                    (cv$Pair (cv$Num 101) (cv$Num 0))))))))))))))))))))))
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 65)
                                 (cv$Pair (cv$Num 119)
                                    (cv$Pair (cv$Num 56)
                                       (cv$Pair (cv$Num 115)
                                          (cv$Pair (cv$Num 117)
                                             (cv$Pair (cv$Num 98)
                                                (cv$Pair (cv$Num 66)
                                                   (cv$Pair (cv$Num 105)
                                                      (cv$Pair (cv$Num 116)
                                                         (cv$Pair (cv$Num 95)
                                                            (cv$Pair (cv$Num 117)
                                                               (cv$Pair (cv$Num 110)
                                                                  (cv$Pair (cv$Num 115)
                                                                     (cv$Pair (cv$Num 97)
                                                                        (cv$Pair (cv$Num 102)
                                                                           (cv$Pair (cv$Num 101) (cv$Num 0))))))))))))))))))))
                     (cv_presLang_empty_item
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 65)
                              (cv$Pair (cv$Num 119)
                                 (cv$Pair (cv$Num 56)
                                    (cv$Pair (cv$Num 117)
                                       (cv$Pair (cv$Num 112)
                                          (cv$Pair (cv$Num 100)
                                             (cv$Pair (cv$Num 97)
                                                (cv$Pair (cv$Num 116)
                                                   (cv$Pair (cv$Num 101)
                                                      (cv$Pair (cv$Num 95)
                                                         (cv$Pair (cv$Num 117)
                                                            (cv$Pair (cv$Num 110)
                                                               (cv$Pair (cv$Num 115)
                                                                  (cv$Pair (cv$Num 97)
                                                                     (cv$Pair (cv$Num 102)
                                                                        (cv$Pair (cv$Num 101) (cv$Num 0)))))))))))))))))))))
               (cv_if (cv_lt (cv$Num 46) cv_p)
                  (cv_if (cv_lt (cv$Num 47) cv_p)
                     (cv_if (cv_lt (cv$Num 48) cv_p)
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 65)
                                 (cv$Pair (cv$Num 119)
                                    (cv$Pair (cv$Num 56)
                                       (cv$Pair (cv$Num 115)
                                          (cv$Pair (cv$Num 117)
                                             (cv$Pair (cv$Num 98)
                                                (cv$Pair (cv$Num 95)
                                                   (cv$Pair (cv$Num 117)
                                                      (cv$Pair (cv$Num 110)
                                                         (cv$Pair (cv$Num 115)
                                                            (cv$Pair (cv$Num 97)
                                                               (cv$Pair (cv$Num 102) (cv$Pair (cv$Num 101) (cv$Num 0))))))))))))))))
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 65)
                                 (cv$Pair (cv$Num 117)
                                    (cv$Pair (cv$Num 112)
                                       (cv$Pair (cv$Num 100)
                                          (cv$Pair (cv$Num 97)
                                             (cv$Pair (cv$Num 116)
                                                (cv$Pair (cv$Num 101)
                                                   (cv$Pair (cv$Num 95)
                                                      (cv$Pair (cv$Num 117)
                                                         (cv$Pair (cv$Num 110)
                                                            (cv$Pair (cv$Num 115)
                                                               (cv$Pair (cv$Num 97)
                                                                  (cv$Pair (cv$Num 102)
                                                                     (cv$Pair (cv$Num 101) (cv$Num 0))))))))))))))))))
                     (cv_presLang_empty_item
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 65)
                              (cv$Pair (cv$Num 115)
                                 (cv$Pair (cv$Num 117)
                                    (cv$Pair (cv$Num 98)
                                       (cv$Pair (cv$Num 95)
                                          (cv$Pair (cv$Num 117)
                                             (cv$Pair (cv$Num 110)
                                                (cv$Pair (cv$Num 115)
                                                   (cv$Pair (cv$Num 97)
                                                      (cv$Pair (cv$Num 102) (cv$Pair (cv$Num 101) (cv$Num 0)))))))))))))))
                  (cv_if (cv_lt (cv$Num 44) cv_p)
                     (cv_if (cv_lt (cv$Num 45) cv_p)
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 86)
                                 (cv$Pair (cv$Num 115)
                                    (cv$Pair (cv$Num 117)
                                       (cv$Pair (cv$Num 98)
                                          (cv$Pair (cv$Num 95)
                                             (cv$Pair (cv$Num 117)
                                                (cv$Pair (cv$Num 110)
                                                   (cv$Pair (cv$Num 115)
                                                      (cv$Pair (cv$Num 97)
                                                         (cv$Pair (cv$Num 102) (cv$Pair (cv$Num 101) (cv$Num 0))))))))))))))
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 83)
                                 (cv$Pair (cv$Num 116)
                                    (cv$Pair (cv$Num 114)
                                       (cv$Pair (cv$Num 115)
                                          (cv$Pair (cv$Num 117)
                                             (cv$Pair (cv$Num 98)
                                                (cv$Pair (cv$Num 95)
                                                   (cv$Pair (cv$Num 117)
                                                      (cv$Pair (cv$Num 110)
                                                         (cv$Pair (cv$Num 115)
                                                            (cv$Pair (cv$Num 97)
                                                               (cv$Pair (cv$Num 102) (cv$Pair (cv$Num 101) (cv$Num 0)))))))))))))))))
                     (cv_presLang_empty_item
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 65)
                              (cv$Pair (cv$Num 117)
                                 (cv$Pair (cv$Num 112)
                                    (cv$Pair (cv$Num 100)
                                       (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 101) (cv$Num 0)))))))))))))
            (cv_if (cv_lt (cv$Num 36) cv_p)
               (cv_if (cv_lt (cv$Num 39) cv_p)
                  (cv_if (cv_lt (cv$Num 41) cv_p)
                     (cv_if (cv_lt (cv$Num 42) cv_p)
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 65)
                                 (cv$Pair (cv$Num 108)
                                    (cv$Pair (cv$Num 101)
                                       (cv$Pair (cv$Num 110)
                                          (cv$Pair (cv$Num 103) (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 104) (cv$Num 0))))))))))
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 65)
                                 (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 98) (cv$Num 0))))))))
                     (cv_if (cv_lt (cv$Num 40) cv_p)
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 65)
                                 (cv$Pair (cv$Num 97)
                                    (cv$Pair (cv$Num 108)
                                       (cv$Pair (cv$Num 108)
                                          (cv$Pair (cv$Num 111)
                                             (cv$Pair (cv$Num 99)
                                                (cv$Pair (cv$Num 70)
                                                   (cv$Pair (cv$Num 105)
                                                      (cv$Pair (cv$Num 120)
                                                         (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 100) (cv$Num 0))))))))))))))
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 65)
                                 (cv$Pair (cv$Num 97)
                                    (cv$Pair (cv$Num 108)
                                       (cv$Pair (cv$Num 108)
                                          (cv$Pair (cv$Num 111)
                                             (cv$Pair (cv$Num 99)
                                                (cv$Pair (cv$Num 69)
                                                   (cv$Pair (cv$Num 109)
                                                      (cv$Pair (cv$Num 112)
                                                         (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 121) (cv$Num 0))))))))))))))))
                  (cv_if (cv_lt (cv$Num 37) cv_p)
                     (cv_if (cv_lt (cv$Num 38) cv_p)
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 65)
                                 (cv$Pair (cv$Num 97)
                                    (cv$Pair (cv$Num 108)
                                       (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 99) (cv$Num 0)))))))))
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 86)
                                 (cv$Pair (cv$Num 108)
                                    (cv$Pair (cv$Num 101)
                                       (cv$Pair (cv$Num 110)
                                          (cv$Pair (cv$Num 103) (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 104) (cv$Num 0)))))))))))
                     (cv_presLang_empty_item
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 86)
                              (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 98) (cv$Num 0)))))))))
               (cv_if (cv_lt (cv$Num 33) cv_p)
                  (cv_if (cv_lt (cv$Num 34) cv_p)
                     (cv_if (cv_lt (cv$Num 35) cv_p)
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 86)
                                 (cv$Pair (cv$Num 102)
                                    (cv$Pair (cv$Num 114)
                                       (cv$Pair (cv$Num 111)
                                          (cv$Pair (cv$Num 109)
                                             (cv$Pair (cv$Num 76)
                                                (cv$Pair (cv$Num 105)
                                                   (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 116) (cv$Num 0))))))))))))
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 83)
                                 (cv$Pair (cv$Num 116)
                                    (cv$Pair (cv$Num 114)
                                       (cv$Pair (cv$Num 99) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 116) (cv$Num 0))))))))))
                     (cv_presLang_empty_item
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 83)
                              (cv$Pair (cv$Num 116)
                                 (cv$Pair (cv$Num 114)
                                    (cv$Pair (cv$Num 83)
                                       (cv$Pair (cv$Num 99)
                                          (cv$Pair (cv$Num 97)
                                             (cv$Pair (cv$Num 110)
                                                (cv$Pair (cv$Num 78)
                                                   (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 113) (cv$Num 0))))))))))))))
                  (cv_if (cv_lt (cv$Num 31) cv_p)
                     (cv_if (cv_lt (cv$Num 32) cv_p)
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 83)
                                 (cv$Pair (cv$Num 116)
                                    (cv$Pair (cv$Num 114)
                                       (cv$Pair (cv$Num 83)
                                          (cv$Pair (cv$Num 99)
                                             (cv$Pair (cv$Num 97)
                                                (cv$Pair (cv$Num 110)
                                                   (cv$Pair (cv$Num 69) (cv$Pair (cv$Num 113) (cv$Num 0))))))))))))
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 83)
                                 (cv$Pair (cv$Num 116)
                                    (cv$Pair (cv$Num 114)
                                       (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 110) (cv$Num 0))))))))))
                     (cv_presLang_empty_item
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 83)
                              (cv$Pair (cv$Num 116)
                                 (cv$Pair (cv$Num 114)
                                    (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 98) (cv$Num 0)))))))))))))
         (cv_if (cv_lt (cv$Num 17) cv_p)
            (cv_if (cv_lt (cv$Num 23) cv_p)
               (cv_if (cv_lt (cv$Num 26) cv_p)
                  (cv_if (cv_lt (cv$Num 28) cv_p)
                     (cv_if (cv_lt (cv$Num 29) cv_p)
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 69)
                                 (cv$Pair (cv$Num 120)
                                    (cv$Pair (cv$Num 112)
                                       (cv$Pair (cv$Num 108)
                                          (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 100) (cv$Pair (cv$Num 101) (cv$Num 0))))))))))
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 73)
                                 (cv$Pair (cv$Num 109)
                                    (cv$Pair (cv$Num 112)
                                       (cv$Pair (cv$Num 108)
                                          (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 100) (cv$Pair (cv$Num 101) (cv$Num 0)))))))))))
                     (cv_if (cv_lt (cv$Num 27) cv_p)
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 88)
                                 (cv$Pair (cv$Num 111)
                                    (cv$Pair (cv$Num 114)
                                       (cv$Pair (cv$Num 65)
                                          (cv$Pair (cv$Num 119)
                                             (cv$Pair (cv$Num 56)
                                                (cv$Pair (cv$Num 83)
                                                   (cv$Pair (cv$Num 116)
                                                      (cv$Pair (cv$Num 114)
                                                         (cv$Pair (cv$Num 95)
                                                            (cv$Pair (cv$Num 117)
                                                               (cv$Pair (cv$Num 110)
                                                                  (cv$Pair (cv$Num 115)
                                                                     (cv$Pair (cv$Num 97)
                                                                        (cv$Pair (cv$Num 102)
                                                                           (cv$Pair (cv$Num 101) (cv$Num 0)))))))))))))))))))
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 67)
                                 (cv$Pair (cv$Num 111)
                                    (cv$Pair (cv$Num 112)
                                       (cv$Pair (cv$Num 121)
                                          (cv$Pair (cv$Num 65)
                                             (cv$Pair (cv$Num 114)
                                                (cv$Pair (cv$Num 114)
                                                   (cv$Pair (cv$Num 65)
                                                      (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 114) (cv$Num 0)))))))))))))))
                  (cv_if (cv_lt (cv$Num 24) cv_p)
                     (cv_if (cv_lt (cv$Num 25) cv_p)
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 67)
                                 (cv$Pair (cv$Num 111)
                                    (cv$Pair (cv$Num 112)
                                       (cv$Pair (cv$Num 121)
                                          (cv$Pair (cv$Num 65)
                                             (cv$Pair (cv$Num 114)
                                                (cv$Pair (cv$Num 114)
                                                   (cv$Pair (cv$Num 86)
                                                      (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 99) (cv$Num 0)))))))))))))
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 67)
                                 (cv$Pair (cv$Num 111)
                                    (cv$Pair (cv$Num 112)
                                       (cv$Pair (cv$Num 121)
                                          (cv$Pair (cv$Num 86)
                                             (cv$Pair (cv$Num 101)
                                                (cv$Pair (cv$Num 99)
                                                   (cv$Pair (cv$Num 65)
                                                      (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 114) (cv$Num 0))))))))))))))
                     (cv_presLang_empty_item
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 67)
                              (cv$Pair (cv$Num 111)
                                 (cv$Pair (cv$Num 112)
                                    (cv$Pair (cv$Num 121)
                                       (cv$Pair (cv$Num 86)
                                          (cv$Pair (cv$Num 101)
                                             (cv$Pair (cv$Num 99)
                                                (cv$Pair (cv$Num 86)
                                                   (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 99) (cv$Num 0)))))))))))))))
               (cv_if (cv_lt (cv$Num 20) cv_p)
                  (cv_if (cv_lt (cv$Num 21) cv_p)
                     (cv_if (cv_lt (cv$Num 22) cv_p)
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 67)
                                 (cv$Pair (cv$Num 111)
                                    (cv$Pair (cv$Num 112)
                                       (cv$Pair (cv$Num 121)
                                          (cv$Pair (cv$Num 65)
                                             (cv$Pair (cv$Num 119)
                                                (cv$Pair (cv$Num 56)
                                                   (cv$Pair (cv$Num 65)
                                                      (cv$Pair (cv$Num 119) (cv$Pair (cv$Num 56) (cv$Num 0)))))))))))))
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 67)
                                 (cv$Pair (cv$Num 111)
                                    (cv$Pair (cv$Num 112)
                                       (cv$Pair (cv$Num 121)
                                          (cv$Pair (cv$Num 65)
                                             (cv$Pair (cv$Num 119)
                                                (cv$Pair (cv$Num 56)
                                                   (cv$Pair (cv$Num 83)
                                                      (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 114) (cv$Num 0))))))))))))))
                     (cv_presLang_empty_item
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 67)
                              (cv$Pair (cv$Num 111)
                                 (cv$Pair (cv$Num 112)
                                    (cv$Pair (cv$Num 121)
                                       (cv$Pair (cv$Num 83)
                                          (cv$Pair (cv$Num 116)
                                             (cv$Pair (cv$Num 114)
                                                (cv$Pair (cv$Num 65)
                                                   (cv$Pair (cv$Num 119) (cv$Pair (cv$Num 56) (cv$Num 0))))))))))))))
                  (cv_if (cv_lt (cv$Num 18) cv_p)
                     (cv_if (cv_lt (cv$Num 19) cv_p)
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 67)
                                 (cv$Pair (cv$Num 111)
                                    (cv$Pair (cv$Num 112)
                                       (cv$Pair (cv$Num 121)
                                          (cv$Pair (cv$Num 83)
                                             (cv$Pair (cv$Num 116)
                                                (cv$Pair (cv$Num 114)
                                                   (cv$Pair (cv$Num 83)
                                                      (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 114) (cv$Num 0)))))))))))))
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 65)
                                 (cv$Pair (cv$Num 119)
                                    (cv$Pair (cv$Num 56)
                                       (cv$Pair (cv$Num 117)
                                          (cv$Pair (cv$Num 112)
                                             (cv$Pair (cv$Num 100)
                                                (cv$Pair (cv$Num 97)
                                                   (cv$Pair (cv$Num 116)
                                                      (cv$Pair (cv$Num 101)
                                                         (cv$Pair (cv$Num 66)
                                                            (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 116) (cv$Num 0))))))))))))))))
                     (cv_presLang_empty_item
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 65)
                              (cv$Pair (cv$Num 119)
                                 (cv$Pair (cv$Num 56)
                                    (cv$Pair (cv$Num 115)
                                       (cv$Pair (cv$Num 117)
                                          (cv$Pair (cv$Num 98)
                                             (cv$Pair (cv$Num 66)
                                                (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 116) (cv$Num 0)))))))))))))))
            (cv_if (cv_lt (cv$Num 10) cv_p)
               (cv_if (cv_lt (cv$Num 13) cv_p)
                  (cv_if (cv_lt (cv$Num 15) cv_p)
                     (cv_if (cv_lt (cv$Num 16) cv_p)
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 65)
                                 (cv$Pair (cv$Num 119)
                                    (cv$Pair (cv$Num 56)
                                       (cv$Pair (cv$Num 117)
                                          (cv$Pair (cv$Num 112)
                                             (cv$Pair (cv$Num 100)
                                                (cv$Pair (cv$Num 97)
                                                   (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 101) (cv$Num 0))))))))))))
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 65)
                                 (cv$Pair (cv$Num 119)
                                    (cv$Pair (cv$Num 56)
                                       (cv$Pair (cv$Num 83)
                                          (cv$Pair (cv$Num 99)
                                             (cv$Pair (cv$Num 97)
                                                (cv$Pair (cv$Num 110)
                                                   (cv$Pair (cv$Num 78)
                                                      (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 113) (cv$Num 0))))))))))))))
                     (cv_if (cv_lt (cv$Num 14) cv_p)
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 65)
                                 (cv$Pair (cv$Num 119)
                                    (cv$Pair (cv$Num 56)
                                       (cv$Pair (cv$Num 83)
                                          (cv$Pair (cv$Num 99)
                                             (cv$Pair (cv$Num 97)
                                                (cv$Pair (cv$Num 110)
                                                   (cv$Pair (cv$Num 69) (cv$Pair (cv$Num 113) (cv$Num 0))))))))))))
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 65)
                                 (cv$Pair (cv$Num 119)
                                    (cv$Pair (cv$Num 56)
                                       (cv$Pair (cv$Num 108)
                                          (cv$Pair (cv$Num 101)
                                             (cv$Pair (cv$Num 110)
                                                (cv$Pair (cv$Num 103)
                                                   (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 104) (cv$Num 0))))))))))))))
                  (cv_if (cv_lt (cv$Num 11) cv_p)
                     (cv_if (cv_lt (cv$Num 12) cv_p)
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 65)
                                 (cv$Pair (cv$Num 119)
                                    (cv$Pair (cv$Num 56)
                                       (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 98) (cv$Num 0)))))))))
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 65)
                                 (cv$Pair (cv$Num 119)
                                    (cv$Pair (cv$Num 56)
                                       (cv$Pair (cv$Num 97)
                                          (cv$Pair (cv$Num 108)
                                             (cv$Pair (cv$Num 108)
                                                (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 99) (cv$Num 0))))))))))))
                     (cv_presLang_empty_item
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 79)
                              (cv$Pair (cv$Num 112)
                                 (cv$Pair (cv$Num 100)
                                    (cv$Pair (cv$Num 101)
                                       (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 102) (cv$Num 0))))))))))))
               (cv_if (cv_lt (cv$Num 6) cv_p)
                  (cv_if (cv_lt (cv$Num 8) cv_p)
                     (cv_if (cv_lt (cv$Num 9) cv_p)
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 79)
                                 (cv$Pair (cv$Num 112)
                                    (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 102) (cv$Num 0))))))))
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 79)
                                 (cv$Pair (cv$Num 112)
                                    (cv$Pair (cv$Num 97)
                                       (cv$Pair (cv$Num 115)
                                          (cv$Pair (cv$Num 115)
                                             (cv$Pair (cv$Num 105)
                                                (cv$Pair (cv$Num 103) (cv$Pair (cv$Num 110) (cv$Num 0))))))))))))
                     (cv_presLang_empty_item
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 79)
                              (cv$Pair (cv$Num 112)
                                 (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 112) (cv$Pair (cv$Num 112) (cv$Num 0)))))))))
                  (cv_if (cv_lt (cv$Num 4) cv_p)
                     (cv_if (cv_lt (cv$Num 5) cv_p)
                        (cv_presLang_empty_item
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 80)
                                 (cv$Pair (cv$Num 116)
                                    (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 69) (cv$Pair (cv$Num 113) (cv$Num 0))))))))
                        (cv_presLang_empty_item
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
                     (cv_presLang_empty_item
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 69)
                              (cv$Pair (cv$Num 113)
                                 (cv$Pair (cv$Num 117)
                                    (cv$Pair (cv$Num 97)
                                       (cv$Pair (cv$Num 108)
                                          (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 121) (cv$Num 0)))))))))))))))) -/
def cv_presLang_op_to_display (cv_p : cv) : cv :=
  cv_if (cv_ispair cv_p)
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_p))
      (cv_if (cv_lt (cv.Num 7) (cv_fst cv_p))
        (cv_if (cv_lt (cv.Num 53) (cv_fst cv_p))
          (cv_presLang_empty_item
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 70)
                (cv.Pair (cv.Num 70)
                  (cv.Pair (cv.Num 73)
                    (cv.Pair (cv.Num 32)
                      (cv.Pair (cv.Num 118) (cv.Pair (cv.Num 51) (cv.Pair (cv.Num 53) (cv.Num 0))))))))))
          (cv_presLang_thunk_op_to_display (cv_snd cv_p)))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_p))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 84) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 116) (cv.Num 0))))))
                (cv.Pair (cv_presLang_test_to_display (cv_fst (cv_snd cv_p)))
                  (cv.Pair (cv_presLang_prim_type_to_display (cv_snd (cv_snd cv_p))) (cv.Num 0))))))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 70)
                    (cv.Pair (cv.Num 114)
                      (cv.Pair (cv.Num 111)
                        (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 84) (cv.Pair (cv.Num 111) (cv.Num 0))))))))
                (cv.Pair (cv_presLang_prim_type_to_display (cv_fst (cv_snd cv_p)))
                  (cv.Pair (cv_presLang_prim_type_to_display (cv_snd (cv_snd cv_p))) (cv.Num 0))))))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_p))
        (cv_if (cv_lt (cv.Num 1) (cv_fst cv_p))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 85)
                    (cv.Pair (cv.Num 110)
                      (cv.Pair (cv.Num 115)
                        (cv.Pair (cv.Num 97)
                          (cv.Pair (cv.Num 102)
                            (cv.Pair (cv.Num 101)
                              (cv.Pair (cv.Num 73)
                                (cv.Pair (cv.Num 110)
                                  (cv.Pair (cv.Num 100)
                                    (cv.Pair (cv.Num 101)
                                      (cv.Pair (cv.Num 120)
                                        (cv.Pair (cv.Num 84)
                                          (cv.Pair (cv.Num 101)
                                            (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 116) (cv.Num 0)))))))))))))))))
                (cv.Pair (cv_presLang_test_to_display (cv_snd cv_p)) (cv.Num 0)))))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 85)
                    (cv.Pair (cv.Num 110)
                      (cv.Pair (cv.Num 115)
                        (cv.Pair (cv.Num 97)
                          (cv.Pair (cv.Num 102)
                            (cv.Pair (cv.Num 101)
                              (cv.Pair (cv.Num 73)
                                (cv.Pair (cv.Num 110)
                                  (cv.Pair (cv.Num 100)
                                    (cv.Pair (cv.Num 101)
                                      (cv.Pair (cv.Num 120)
                                        (cv.Pair (cv.Num 65)
                                          (cv.Pair (cv.Num 114)
                                            (cv.Pair (cv.Num 105)
                                              (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 104) (cv.Num 0))))))))))))))))))
                (cv.Pair (cv_presLang_arith_to_display (cv_snd cv_p)) (cv.Num 0))))))
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 65)
                  (cv.Pair (cv.Num 114)
                    (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 104) (cv.Num 0)))))))
              (cv.Pair (cv_presLang_arith_to_display (cv_fst (cv_snd cv_p)))
                (cv.Pair (cv_presLang_prim_type_to_display (cv_snd (cv_snd cv_p))) (cv.Num 0))))))))
    (cv_if (cv_lt (cv.Num 30) cv_p)
      (cv_if (cv_lt (cv.Num 43) cv_p)
        (cv_if (cv_lt (cv.Num 49) cv_p)
          (cv_if (cv_lt (cv.Num 52) cv_p)
            (cv_if (cv_lt (cv.Num 55) cv_p)
              (cv_if (cv_lt (cv.Num 57) cv_p)
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 69)
                      (cv.Pair (cv.Num 110)
                        (cv.Pair (cv.Num 118)
                          (cv.Pair (cv.Num 95) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 100) (cv.Num 0)))))))))
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 69)
                      (cv.Pair (cv.Num 118) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Num 0))))))))
              (cv_if (cv_lt (cv.Num 54) cv_p)
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 67)
                      (cv.Pair (cv.Num 111)
                        (cv.Pair (cv.Num 110)
                          (cv.Pair (cv.Num 102)
                            (cv.Pair (cv.Num 105)
                              (cv.Pair (cv.Num 103) (cv.Pair (cv.Num 71) (cv.Pair (cv.Num 67) (cv.Num 0)))))))))))
                (cv_presLang_empty_item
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
            (cv_if (cv_lt (cv.Num 50) cv_p)
              (cv_if (cv_lt (cv.Num 51) cv_p)
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 65)
                      (cv.Pair (cv.Num 119)
                        (cv.Pair (cv.Num 56)
                          (cv.Pair (cv.Num 117)
                            (cv.Pair (cv.Num 112)
                              (cv.Pair (cv.Num 100)
                                (cv.Pair (cv.Num 97)
                                  (cv.Pair (cv.Num 116)
                                    (cv.Pair (cv.Num 101)
                                      (cv.Pair (cv.Num 66)
                                        (cv.Pair (cv.Num 105)
                                          (cv.Pair (cv.Num 116)
                                            (cv.Pair (cv.Num 95)
                                              (cv.Pair (cv.Num 117)
                                                (cv.Pair (cv.Num 110)
                                                  (cv.Pair (cv.Num 115)
                                                    (cv.Pair (cv.Num 97)
                                                      (cv.Pair (cv.Num 102)
                                                        (cv.Pair (cv.Num 101) (cv.Num 0))))))))))))))))))))))
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 65)
                      (cv.Pair (cv.Num 119)
                        (cv.Pair (cv.Num 56)
                          (cv.Pair (cv.Num 115)
                            (cv.Pair (cv.Num 117)
                              (cv.Pair (cv.Num 98)
                                (cv.Pair (cv.Num 66)
                                  (cv.Pair (cv.Num 105)
                                    (cv.Pair (cv.Num 116)
                                      (cv.Pair (cv.Num 95)
                                        (cv.Pair (cv.Num 117)
                                          (cv.Pair (cv.Num 110)
                                            (cv.Pair (cv.Num 115)
                                              (cv.Pair (cv.Num 97)
                                                (cv.Pair (cv.Num 102)
                                                  (cv.Pair (cv.Num 101) (cv.Num 0))))))))))))))))))))
              (cv_presLang_empty_item
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 65)
                    (cv.Pair (cv.Num 119)
                      (cv.Pair (cv.Num 56)
                        (cv.Pair (cv.Num 117)
                          (cv.Pair (cv.Num 112)
                            (cv.Pair (cv.Num 100)
                              (cv.Pair (cv.Num 97)
                                (cv.Pair (cv.Num 116)
                                  (cv.Pair (cv.Num 101)
                                    (cv.Pair (cv.Num 95)
                                      (cv.Pair (cv.Num 117)
                                        (cv.Pair (cv.Num 110)
                                          (cv.Pair (cv.Num 115)
                                            (cv.Pair (cv.Num 97)
                                              (cv.Pair (cv.Num 102) (cv.Pair (cv.Num 101) (cv.Num 0)))))))))))))))))))))
          (cv_if (cv_lt (cv.Num 46) cv_p)
            (cv_if (cv_lt (cv.Num 47) cv_p)
              (cv_if (cv_lt (cv.Num 48) cv_p)
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 65)
                      (cv.Pair (cv.Num 119)
                        (cv.Pair (cv.Num 56)
                          (cv.Pair (cv.Num 115)
                            (cv.Pair (cv.Num 117)
                              (cv.Pair (cv.Num 98)
                                (cv.Pair (cv.Num 95)
                                  (cv.Pair (cv.Num 117)
                                    (cv.Pair (cv.Num 110)
                                      (cv.Pair (cv.Num 115)
                                        (cv.Pair (cv.Num 97)
                                          (cv.Pair (cv.Num 102) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))))))))
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 65)
                      (cv.Pair (cv.Num 117)
                        (cv.Pair (cv.Num 112)
                          (cv.Pair (cv.Num 100)
                            (cv.Pair (cv.Num 97)
                              (cv.Pair (cv.Num 116)
                                (cv.Pair (cv.Num 101)
                                  (cv.Pair (cv.Num 95)
                                    (cv.Pair (cv.Num 117)
                                      (cv.Pair (cv.Num 110)
                                        (cv.Pair (cv.Num 115)
                                          (cv.Pair (cv.Num 97)
                                            (cv.Pair (cv.Num 102) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))))))))))
              (cv_presLang_empty_item
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 65)
                    (cv.Pair (cv.Num 115)
                      (cv.Pair (cv.Num 117)
                        (cv.Pair (cv.Num 98)
                          (cv.Pair (cv.Num 95)
                            (cv.Pair (cv.Num 117)
                              (cv.Pair (cv.Num 110)
                                (cv.Pair (cv.Num 115)
                                  (cv.Pair (cv.Num 97)
                                    (cv.Pair (cv.Num 102) (cv.Pair (cv.Num 101) (cv.Num 0)))))))))))))))
            (cv_if (cv_lt (cv.Num 44) cv_p)
              (cv_if (cv_lt (cv.Num 45) cv_p)
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 86)
                      (cv.Pair (cv.Num 115)
                        (cv.Pair (cv.Num 117)
                          (cv.Pair (cv.Num 98)
                            (cv.Pair (cv.Num 95)
                              (cv.Pair (cv.Num 117)
                                (cv.Pair (cv.Num 110)
                                  (cv.Pair (cv.Num 115)
                                    (cv.Pair (cv.Num 97)
                                      (cv.Pair (cv.Num 102) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))))))
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 83)
                      (cv.Pair (cv.Num 116)
                        (cv.Pair (cv.Num 114)
                          (cv.Pair (cv.Num 115)
                            (cv.Pair (cv.Num 117)
                              (cv.Pair (cv.Num 98)
                                (cv.Pair (cv.Num 95)
                                  (cv.Pair (cv.Num 117)
                                    (cv.Pair (cv.Num 110)
                                      (cv.Pair (cv.Num 115)
                                        (cv.Pair (cv.Num 97)
                                          (cv.Pair (cv.Num 102) (cv.Pair (cv.Num 101) (cv.Num 0)))))))))))))))))
              (cv_presLang_empty_item
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 65)
                    (cv.Pair (cv.Num 117)
                      (cv.Pair (cv.Num 112)
                        (cv.Pair (cv.Num 100)
                          (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 101) (cv.Num 0)))))))))))))
        (cv_if (cv_lt (cv.Num 36) cv_p)
          (cv_if (cv_lt (cv.Num 39) cv_p)
            (cv_if (cv_lt (cv.Num 41) cv_p)
              (cv_if (cv_lt (cv.Num 42) cv_p)
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 65)
                      (cv.Pair (cv.Num 108)
                        (cv.Pair (cv.Num 101)
                          (cv.Pair (cv.Num 110)
                            (cv.Pair (cv.Num 103) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 104) (cv.Num 0))))))))))
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 65)
                      (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 98) (cv.Num 0))))))))
              (cv_if (cv_lt (cv.Num 40) cv_p)
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 65)
                      (cv.Pair (cv.Num 97)
                        (cv.Pair (cv.Num 108)
                          (cv.Pair (cv.Num 108)
                            (cv.Pair (cv.Num 111)
                              (cv.Pair (cv.Num 99)
                                (cv.Pair (cv.Num 70)
                                  (cv.Pair (cv.Num 105)
                                    (cv.Pair (cv.Num 120)
                                      (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 100) (cv.Num 0))))))))))))))
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 65)
                      (cv.Pair (cv.Num 97)
                        (cv.Pair (cv.Num 108)
                          (cv.Pair (cv.Num 108)
                            (cv.Pair (cv.Num 111)
                              (cv.Pair (cv.Num 99)
                                (cv.Pair (cv.Num 69)
                                  (cv.Pair (cv.Num 109)
                                    (cv.Pair (cv.Num 112)
                                      (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 121) (cv.Num 0))))))))))))))))
            (cv_if (cv_lt (cv.Num 37) cv_p)
              (cv_if (cv_lt (cv.Num 38) cv_p)
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 65)
                      (cv.Pair (cv.Num 97)
                        (cv.Pair (cv.Num 108)
                          (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 99) (cv.Num 0)))))))))
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 86)
                      (cv.Pair (cv.Num 108)
                        (cv.Pair (cv.Num 101)
                          (cv.Pair (cv.Num 110)
                            (cv.Pair (cv.Num 103) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 104) (cv.Num 0)))))))))))
              (cv_presLang_empty_item
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 86)
                    (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 98) (cv.Num 0)))))))))
          (cv_if (cv_lt (cv.Num 33) cv_p)
            (cv_if (cv_lt (cv.Num 34) cv_p)
              (cv_if (cv_lt (cv.Num 35) cv_p)
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 86)
                      (cv.Pair (cv.Num 102)
                        (cv.Pair (cv.Num 114)
                          (cv.Pair (cv.Num 111)
                            (cv.Pair (cv.Num 109)
                              (cv.Pair (cv.Num 76)
                                (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 116) (cv.Num 0))))))))))))
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 83)
                      (cv.Pair (cv.Num 116)
                        (cv.Pair (cv.Num 114)
                          (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 116) (cv.Num 0))))))))))
              (cv_presLang_empty_item
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 83)
                    (cv.Pair (cv.Num 116)
                      (cv.Pair (cv.Num 114)
                        (cv.Pair (cv.Num 83)
                          (cv.Pair (cv.Num 99)
                            (cv.Pair (cv.Num 97)
                              (cv.Pair (cv.Num 110)
                                (cv.Pair (cv.Num 78) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 113) (cv.Num 0))))))))))))))
            (cv_if (cv_lt (cv.Num 31) cv_p)
              (cv_if (cv_lt (cv.Num 32) cv_p)
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 83)
                      (cv.Pair (cv.Num 116)
                        (cv.Pair (cv.Num 114)
                          (cv.Pair (cv.Num 83)
                            (cv.Pair (cv.Num 99)
                              (cv.Pair (cv.Num 97)
                                (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 69) (cv.Pair (cv.Num 113) (cv.Num 0))))))))))))
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 83)
                      (cv.Pair (cv.Num 116)
                        (cv.Pair (cv.Num 114)
                          (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 110) (cv.Num 0))))))))))
              (cv_presLang_empty_item
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 83)
                    (cv.Pair (cv.Num 116)
                      (cv.Pair (cv.Num 114)
                        (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 98) (cv.Num 0)))))))))))))
      (cv_if (cv_lt (cv.Num 17) cv_p)
        (cv_if (cv_lt (cv.Num 23) cv_p)
          (cv_if (cv_lt (cv.Num 26) cv_p)
            (cv_if (cv_lt (cv.Num 28) cv_p)
              (cv_if (cv_lt (cv.Num 29) cv_p)
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 69)
                      (cv.Pair (cv.Num 120)
                        (cv.Pair (cv.Num 112)
                          (cv.Pair (cv.Num 108)
                            (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 73)
                      (cv.Pair (cv.Num 109)
                        (cv.Pair (cv.Num 112)
                          (cv.Pair (cv.Num 108)
                            (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 101) (cv.Num 0)))))))))))
              (cv_if (cv_lt (cv.Num 27) cv_p)
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 88)
                      (cv.Pair (cv.Num 111)
                        (cv.Pair (cv.Num 114)
                          (cv.Pair (cv.Num 65)
                            (cv.Pair (cv.Num 119)
                              (cv.Pair (cv.Num 56)
                                (cv.Pair (cv.Num 83)
                                  (cv.Pair (cv.Num 116)
                                    (cv.Pair (cv.Num 114)
                                      (cv.Pair (cv.Num 95)
                                        (cv.Pair (cv.Num 117)
                                          (cv.Pair (cv.Num 110)
                                            (cv.Pair (cv.Num 115)
                                              (cv.Pair (cv.Num 97)
                                                (cv.Pair (cv.Num 102) (cv.Pair (cv.Num 101) (cv.Num 0)))))))))))))))))))
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 67)
                      (cv.Pair (cv.Num 111)
                        (cv.Pair (cv.Num 112)
                          (cv.Pair (cv.Num 121)
                            (cv.Pair (cv.Num 65)
                              (cv.Pair (cv.Num 114)
                                (cv.Pair (cv.Num 114)
                                  (cv.Pair (cv.Num 65)
                                    (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 114) (cv.Num 0)))))))))))))))
            (cv_if (cv_lt (cv.Num 24) cv_p)
              (cv_if (cv_lt (cv.Num 25) cv_p)
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 67)
                      (cv.Pair (cv.Num 111)
                        (cv.Pair (cv.Num 112)
                          (cv.Pair (cv.Num 121)
                            (cv.Pair (cv.Num 65)
                              (cv.Pair (cv.Num 114)
                                (cv.Pair (cv.Num 114)
                                  (cv.Pair (cv.Num 86) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 99) (cv.Num 0)))))))))))))
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 67)
                      (cv.Pair (cv.Num 111)
                        (cv.Pair (cv.Num 112)
                          (cv.Pair (cv.Num 121)
                            (cv.Pair (cv.Num 86)
                              (cv.Pair (cv.Num 101)
                                (cv.Pair (cv.Num 99)
                                  (cv.Pair (cv.Num 65)
                                    (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 114) (cv.Num 0))))))))))))))
              (cv_presLang_empty_item
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 67)
                    (cv.Pair (cv.Num 111)
                      (cv.Pair (cv.Num 112)
                        (cv.Pair (cv.Num 121)
                          (cv.Pair (cv.Num 86)
                            (cv.Pair (cv.Num 101)
                              (cv.Pair (cv.Num 99)
                                (cv.Pair (cv.Num 86) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 99) (cv.Num 0)))))))))))))))
          (cv_if (cv_lt (cv.Num 20) cv_p)
            (cv_if (cv_lt (cv.Num 21) cv_p)
              (cv_if (cv_lt (cv.Num 22) cv_p)
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 67)
                      (cv.Pair (cv.Num 111)
                        (cv.Pair (cv.Num 112)
                          (cv.Pair (cv.Num 121)
                            (cv.Pair (cv.Num 65)
                              (cv.Pair (cv.Num 119)
                                (cv.Pair (cv.Num 56)
                                  (cv.Pair (cv.Num 65) (cv.Pair (cv.Num 119) (cv.Pair (cv.Num 56) (cv.Num 0)))))))))))))
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 67)
                      (cv.Pair (cv.Num 111)
                        (cv.Pair (cv.Num 112)
                          (cv.Pair (cv.Num 121)
                            (cv.Pair (cv.Num 65)
                              (cv.Pair (cv.Num 119)
                                (cv.Pair (cv.Num 56)
                                  (cv.Pair (cv.Num 83)
                                    (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 114) (cv.Num 0))))))))))))))
              (cv_presLang_empty_item
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 67)
                    (cv.Pair (cv.Num 111)
                      (cv.Pair (cv.Num 112)
                        (cv.Pair (cv.Num 121)
                          (cv.Pair (cv.Num 83)
                            (cv.Pair (cv.Num 116)
                              (cv.Pair (cv.Num 114)
                                (cv.Pair (cv.Num 65) (cv.Pair (cv.Num 119) (cv.Pair (cv.Num 56) (cv.Num 0))))))))))))))
            (cv_if (cv_lt (cv.Num 18) cv_p)
              (cv_if (cv_lt (cv.Num 19) cv_p)
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 67)
                      (cv.Pair (cv.Num 111)
                        (cv.Pair (cv.Num 112)
                          (cv.Pair (cv.Num 121)
                            (cv.Pair (cv.Num 83)
                              (cv.Pair (cv.Num 116)
                                (cv.Pair (cv.Num 114)
                                  (cv.Pair (cv.Num 83)
                                    (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 114) (cv.Num 0)))))))))))))
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 65)
                      (cv.Pair (cv.Num 119)
                        (cv.Pair (cv.Num 56)
                          (cv.Pair (cv.Num 117)
                            (cv.Pair (cv.Num 112)
                              (cv.Pair (cv.Num 100)
                                (cv.Pair (cv.Num 97)
                                  (cv.Pair (cv.Num 116)
                                    (cv.Pair (cv.Num 101)
                                      (cv.Pair (cv.Num 66)
                                        (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 116) (cv.Num 0))))))))))))))))
              (cv_presLang_empty_item
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 65)
                    (cv.Pair (cv.Num 119)
                      (cv.Pair (cv.Num 56)
                        (cv.Pair (cv.Num 115)
                          (cv.Pair (cv.Num 117)
                            (cv.Pair (cv.Num 98)
                              (cv.Pair (cv.Num 66) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 116) (cv.Num 0)))))))))))))))
        (cv_if (cv_lt (cv.Num 10) cv_p)
          (cv_if (cv_lt (cv.Num 13) cv_p)
            (cv_if (cv_lt (cv.Num 15) cv_p)
              (cv_if (cv_lt (cv.Num 16) cv_p)
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 65)
                      (cv.Pair (cv.Num 119)
                        (cv.Pair (cv.Num 56)
                          (cv.Pair (cv.Num 117)
                            (cv.Pair (cv.Num 112)
                              (cv.Pair (cv.Num 100)
                                (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))))
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 65)
                      (cv.Pair (cv.Num 119)
                        (cv.Pair (cv.Num 56)
                          (cv.Pair (cv.Num 83)
                            (cv.Pair (cv.Num 99)
                              (cv.Pair (cv.Num 97)
                                (cv.Pair (cv.Num 110)
                                  (cv.Pair (cv.Num 78)
                                    (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 113) (cv.Num 0))))))))))))))
              (cv_if (cv_lt (cv.Num 14) cv_p)
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 65)
                      (cv.Pair (cv.Num 119)
                        (cv.Pair (cv.Num 56)
                          (cv.Pair (cv.Num 83)
                            (cv.Pair (cv.Num 99)
                              (cv.Pair (cv.Num 97)
                                (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 69) (cv.Pair (cv.Num 113) (cv.Num 0))))))))))))
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 65)
                      (cv.Pair (cv.Num 119)
                        (cv.Pair (cv.Num 56)
                          (cv.Pair (cv.Num 108)
                            (cv.Pair (cv.Num 101)
                              (cv.Pair (cv.Num 110)
                                (cv.Pair (cv.Num 103)
                                  (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 104) (cv.Num 0))))))))))))))
            (cv_if (cv_lt (cv.Num 11) cv_p)
              (cv_if (cv_lt (cv.Num 12) cv_p)
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 65)
                      (cv.Pair (cv.Num 119)
                        (cv.Pair (cv.Num 56)
                          (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 98) (cv.Num 0)))))))))
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 65)
                      (cv.Pair (cv.Num 119)
                        (cv.Pair (cv.Num 56)
                          (cv.Pair (cv.Num 97)
                            (cv.Pair (cv.Num 108)
                              (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 99) (cv.Num 0))))))))))))
              (cv_presLang_empty_item
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 79)
                    (cv.Pair (cv.Num 112)
                      (cv.Pair (cv.Num 100)
                        (cv.Pair (cv.Num 101)
                          (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 102) (cv.Num 0))))))))))))
          (cv_if (cv_lt (cv.Num 6) cv_p)
            (cv_if (cv_lt (cv.Num 8) cv_p)
              (cv_if (cv_lt (cv.Num 9) cv_p)
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 79)
                      (cv.Pair (cv.Num 112)
                        (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 102) (cv.Num 0))))))))
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 79)
                      (cv.Pair (cv.Num 112)
                        (cv.Pair (cv.Num 97)
                          (cv.Pair (cv.Num 115)
                            (cv.Pair (cv.Num 115)
                              (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 103) (cv.Pair (cv.Num 110) (cv.Num 0))))))))))))
              (cv_presLang_empty_item
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 79)
                    (cv.Pair (cv.Num 112)
                      (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 112) (cv.Pair (cv.Num 112) (cv.Num 0)))))))))
            (cv_if (cv_lt (cv.Num 4) cv_p)
              (cv_if (cv_lt (cv.Num 5) cv_p)
                (cv_presLang_empty_item
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 80)
                      (cv.Pair (cv.Num 116)
                        (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 69) (cv.Pair (cv.Num 113) (cv.Num 0))))))))
                (cv_presLang_empty_item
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
              (cv_presLang_empty_item
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 69)
                    (cv.Pair (cv.Num 113)
                      (cv.Pair (cv.Num 117)
                        (cv.Pair (cv.Num 97)
                          (cv.Pair (cv.Num 108)
                            (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 121) (cv.Num 0))))))))))))))))

/- HOL4: (∀cv_c.
     cv_presLang_pat_to_display cv_c =
     cv_if (cv_ispair cv_c)
       (cv_if (cv_lt (cv$Num 3) (cv_fst cv_c))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_c))
             (cv_if (cv_lt (cv$Num 5) (cv_fst cv_c))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 80)
                               (cv$Pair (cv$Num 116)
                                  (cv$Pair (cv$Num 97)
                                     (cv$Pair (cv$Num 110)
                                        (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 116) (cv$Num 0)))))))))
                         (cv$Pair (cv_presLang_pat_to_display (cv_fst (cv_snd cv_c)))
                            (cv$Pair (cv_presLang_ast_t_to_display (cv_snd (cv_snd cv_c))) (cv$Num 0))))))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 80) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 115) (cv$Num 0)))))
                         (cv$Pair (cv_presLang_pat_to_display (cv_fst (cv_snd cv_c)))
                            (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_snd cv_c))) (cv$Num 0)))))))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Num 0)
                   (cv$Pair
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv$Num 80)
                            (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 102) (cv$Num 0))))))
                      (cv$Pair (cv_presLang_pat_to_display (cv_snd cv_c)) (cv$Num 0))))))
          (cv_if (cv_lt (cv$Num 1) (cv_fst cv_c))
             (cv_if (cv_lt (cv$Num 2) (cv_fst cv_c))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 80)
                               (cv$Pair (cv$Num 99) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 110) (cv$Num 0))))))
                         (cv$Pair
                            (cv_if (cv_ispair (cv_fst (cv_snd cv_c)))
                               (cv$Pair (cv$Num 0)
                                  (cv$Pair (cv$Num 0)
                                     (cv$Pair
                                        (cv$Pair (cv$Num 0)
                                           (cv$Pair (cv$Num 115)
                                              (cv$Pair (cv$Num 111)
                                                 (cv$Pair (cv$Num 109) (cv$Pair (cv$Num 101) (cv$Num 0))))))
                                        (cv$Pair (cv_presLang_id_to_display (cv_snd (cv_fst (cv_snd cv_c)))) (cv$Num 0)))))
                               (cv_presLang_empty_item
                                  (cv$Pair (cv$Num 0)
                                     (cv$Pair (cv$Num 110)
                                        (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 101) (cv$Num 0))))))))
                            (cv$Pair (cv$Pair (cv$Num 2) (cv_presLang_pat_to_display_list (cv_snd (cv_snd cv_c))))
                               (cv$Num 0))))))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 80)
                               (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 116) (cv$Num 0))))))
                         (cv$Pair (cv_presLang_lit_to_display (cv_snd cv_c)) (cv$Num 0))))))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv$Num 0)
                   (cv$Pair
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv$Num 80)
                            (cv$Pair (cv$Num 118) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 114) (cv$Num 0))))))
                      (cv$Pair (cv$Pair (cv$Num 1) (cv_snd cv_c)) (cv$Num 0)))))))
       (cv$Pair (cv$Num 0)
          (cv$Pair (cv$Num 0)
             (cv$Pair
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 80) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 121) (cv$Num 0))))))
                (cv$Num 0))))) ∧
  ∀cv_v.
    cv_presLang_pat_to_display_list cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair (cv_presLang_pat_to_display (cv_fst cv_v)) (cv_presLang_pat_to_display_list (cv_snd cv_v))) (cv$Num 0) -/
mutual
def cv_presLang_pat_to_display (cv_c : cv) : cv :=
  cv_if (cv_ispair cv_c)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_c))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_c))
        (cv_if (cv_lt (cv.Num 5) (cv_fst cv_c))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 80)
                    (cv.Pair (cv.Num 116)
                      (cv.Pair (cv.Num 97)
                        (cv.Pair (cv.Num 110)
                          (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 116) (cv.Num 0)))))))))
                (cv.Pair (cv_presLang_pat_to_display (cv_fst (cv_snd cv_c)))
                  (cv.Pair (cv_presLang_ast_t_to_display (cv_snd (cv_snd cv_c))) (cv.Num 0))))))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 80) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 115) (cv.Num 0)))))
                (cv.Pair (cv_presLang_pat_to_display (cv_fst (cv_snd cv_c)))
                  (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_snd cv_c))) (cv.Num 0)))))))
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 80) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 102) (cv.Num 0))))))
              (cv.Pair (cv_presLang_pat_to_display (cv_snd cv_c)) (cv.Num 0))))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_c))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_c))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 80) (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 110) (cv.Num 0))))))
                (cv.Pair
                  (cv_if (cv_ispair (cv_fst (cv_snd cv_c)))
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 115)
                              (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 101) (cv.Num 0))))))
                          (cv.Pair (cv_presLang_id_to_display (cv_snd (cv_fst (cv_snd cv_c)))) (cv.Num 0)))))
                    (cv_presLang_empty_item
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 110)
                          (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 101) (cv.Num 0))))))))
                  (cv.Pair (cv.Pair (cv.Num 2) (cv_presLang_pat_to_display_list (cv_snd (cv_snd cv_c)))) (cv.Num 0))))))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 80) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 116) (cv.Num 0))))))
                (cv.Pair (cv_presLang_lit_to_display (cv_snd cv_c)) (cv.Num 0))))))
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 80) (cv.Pair (cv.Num 118) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 114) (cv.Num 0))))))
              (cv.Pair (cv.Pair (cv.Num 1) (cv_snd cv_c)) (cv.Num 0)))))))
    (cv.Pair (cv.Num 0)
      (cv.Pair (cv.Num 0)
        (cv.Pair
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 80) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 121) (cv.Num 0))))))
          (cv.Num 0))))
def cv_presLang_pat_to_display_list (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv.Pair (cv_presLang_pat_to_display (cv_fst cv_v)) (cv_presLang_pat_to_display_list (cv_snd cv_v))) (cv.Num 0)
end

/- HOL4: (∀cv_c.
     cv_presLang_exp_to_display cv_c =
     cv_if (cv_lt (cv$Num 7) (cv_fst cv_c))
       (cv_if (cv_lt (cv$Num 11) (cv_fst cv_c))
          (cv_if (cv_lt (cv$Num 13) (cv_fst cv_c))
             (cv_if (cv_lt (cv$Num 14) (cv_fst cv_c))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 65)
                               (cv$Pair (cv$Num 115)
                                  (cv$Pair (cv$Num 115)
                                     (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 116) (cv$Num 0))))))))
                         (cv$Pair (cv_presLang_exp_to_display (cv_fst (cv_snd cv_c))) (cv$Num 0)))))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 79)
                               (cv$Pair (cv$Num 112) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 110) (cv$Num 0))))))
                         (cv$Pair (cv$Pair (cv$Num 2) (cv_MAP_String (cv_fst (cv_snd cv_c))))
                            (cv$Pair (cv_presLang_exp_to_display (cv_snd (cv_snd cv_c))) (cv$Num 0)))))))
             (cv_if (cv_lt (cv$Num 12) (cv_fst cv_c))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 76)
                               (cv$Pair (cv$Num 97)
                                  (cv$Pair (cv$Num 110)
                                     (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 116) (cv$Num 0))))))))
                         (cv$Pair (cv_presLang_exp_to_display (cv_fst (cv_snd cv_c))) (cv$Num 0)))))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 84)
                               (cv$Pair (cv$Num 97)
                                  (cv$Pair (cv$Num 110)
                                     (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 116) (cv$Num 0))))))))
                         (cv$Pair (cv_presLang_exp_to_display (cv_fst (cv_snd cv_c))) (cv$Num 0)))))))
          (cv_if (cv_lt (cv$Num 9) (cv_fst cv_c))
             (cv_if (cv_lt (cv$Num 10) (cv_fst cv_c))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 76)
                               (cv$Pair (cv$Num 101)
                                  (cv$Pair (cv$Num 116)
                                     (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 99) (cv$Num 0))))))))
                         (cv$Pair (cv$Pair (cv$Num 2) (cv_presLang_fun_to_display_list (cv_fst (cv_snd cv_c))))
                            (cv$Pair (cv_presLang_exp_to_display (cv_snd (cv_snd cv_c))) (cv$Num 0))))))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 76) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 116) (cv$Num 0)))))
                         (cv$Pair
                            (cv_if (cv_ispair (cv_fst (cv_snd cv_c)))
                               (cv$Pair (cv$Num 0)
                                  (cv$Pair (cv$Num 0)
                                     (cv$Pair
                                        (cv$Pair (cv$Num 0)
                                           (cv$Pair (cv$Num 115)
                                              (cv$Pair (cv$Num 111)
                                                 (cv$Pair (cv$Num 109) (cv$Pair (cv$Num 101) (cv$Num 0))))))
                                        (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_snd cv_c)))) (cv$Num 0)))))
                               (cv_presLang_empty_item
                                  (cv$Pair (cv$Num 0)
                                     (cv$Pair (cv$Num 110)
                                        (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 101) (cv$Num 0))))))))
                            (cv$Pair (cv_presLang_exp_to_display (cv_fst (cv_snd (cv_snd cv_c))))
                               (cv$Pair (cv_presLang_exp_to_display (cv_snd (cv_snd (cv_snd cv_c)))) (cv$Num 0))))))))
             (cv_if (cv_lt (cv$Num 8) (cv_fst cv_c))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 77) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 116) (cv$Num 0)))))
                         (cv$Pair (cv_presLang_exp_to_display (cv_fst (cv_snd cv_c)))
                            (cv$Pair (cv$Pair (cv$Num 2) (cv_presLang_pat_exp_to_display_list (cv_snd (cv_snd cv_c))))
                               (cv$Num 0))))))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 73) (cv$Pair (cv$Num 102) (cv$Num 0))))
                         (cv$Pair (cv_presLang_exp_to_display (cv_fst (cv_snd cv_c)))
                            (cv$Pair (cv_presLang_exp_to_display (cv_fst (cv_snd (cv_snd cv_c))))
                               (cv$Pair (cv_presLang_exp_to_display (cv_snd (cv_snd (cv_snd cv_c)))) (cv$Num 0))))))))))
       (cv_if (cv_lt (cv$Num 3) (cv_fst cv_c))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_c))
             (cv_if (cv_lt (cv$Num 6) (cv_fst cv_c))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 76) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 103) (cv$Num 0)))))
                         (cv$Pair (cv_presLang_lop_to_display (cv_fst (cv_snd cv_c)))
                            (cv$Pair (cv_presLang_exp_to_display (cv_fst (cv_snd (cv_snd cv_c))))
                               (cv$Pair (cv_presLang_exp_to_display (cv_snd (cv_snd (cv_snd cv_c)))) (cv$Num 0)))))))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 65) (cv$Pair (cv$Num 112) (cv$Pair (cv$Num 112) (cv$Num 0)))))
                         (cv$Pair (cv_presLang_op_to_display (cv_fst (cv_snd cv_c)))
                            (cv_presLang_exp_to_display_list (cv_snd (cv_snd cv_c))))))))
             (cv_if (cv_lt (cv$Num 4) (cv_fst cv_c))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 70) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 110) (cv$Num 0)))))
                         (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_c)))
                            (cv$Pair (cv_presLang_exp_to_display (cv_snd (cv_snd cv_c))) (cv$Num 0))))))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 73)
                               (cv$Pair (cv$Num 100)
                                  (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 116) (cv$Num 0)))))))
                         (cv$Pair (cv_presLang_id_to_display (cv_snd cv_c)) (cv$Num 0)))))))
          (cv_if (cv_lt (cv$Num 1) (cv_fst cv_c))
             (cv_if (cv_lt (cv$Num 2) (cv_fst cv_c))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 67) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 110) (cv$Num 0)))))
                         (cv$Pair
                            (cv_if (cv_ispair (cv_fst (cv_snd cv_c)))
                               (cv$Pair (cv$Num 0)
                                  (cv$Pair (cv$Num 0)
                                     (cv$Pair
                                        (cv$Pair (cv$Num 0)
                                           (cv$Pair (cv$Num 115)
                                              (cv$Pair (cv$Num 111)
                                                 (cv$Pair (cv$Num 109) (cv$Pair (cv$Num 101) (cv$Num 0))))))
                                        (cv$Pair (cv_presLang_id_to_display (cv_snd (cv_fst (cv_snd cv_c)))) (cv$Num 0)))))
                               (cv_presLang_empty_item
                                  (cv$Pair (cv$Num 0)
                                     (cv$Pair (cv$Num 110)
                                        (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 101) (cv$Num 0))))))))
                            (cv$Pair (cv$Pair (cv$Num 2) (cv_presLang_exp_to_display_list (cv_snd (cv_snd cv_c))))
                               (cv$Num 0))))))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 76) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 116) (cv$Num 0)))))
                         (cv$Pair (cv_presLang_lit_to_display (cv_snd cv_c)) (cv$Num 0))))))
             (cv_if (cv_lt (cv$Num 0) (cv_fst cv_c))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair
                         (cv$Pair (cv$Num 0)
                            (cv$Pair (cv$Num 72)
                               (cv$Pair (cv$Num 97)
                                  (cv$Pair (cv$Num 110)
                                     (cv$Pair (cv$Num 100) (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 101) (cv$Num 0))))))))
                         (cv$Pair (cv_presLang_exp_to_display (cv_fst (cv_snd cv_c)))
                            (cv$Pair (cv$Pair (cv$Num 2) (cv_presLang_pat_exp_to_display_list (cv_snd (cv_snd cv_c))))
                               (cv$Num 0))))))
                (cv_if (cv_ispair cv_c)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair (cv$Num 0)
                         (cv$Pair
                            (cv$Pair (cv$Num 0)
                               (cv$Pair (cv$Num 82)
                                  (cv$Pair (cv$Num 97)
                                     (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 101) (cv$Num 0)))))))
                            (cv$Pair (cv_presLang_exp_to_display (cv_snd cv_c)) (cv$Num 0))))) (cv$Num 0)))))) ∧
  (∀cv_v.
     cv_presLang_exp_to_display_list cv_v =
     cv_if (cv_ispair cv_v)
       (cv$Pair (cv_presLang_exp_to_display (cv_fst cv_v)) (cv_presLang_exp_to_display_list (cv_snd cv_v))) (cv$Num 0)) ∧
  (∀cv_v.
     cv_presLang_pat_exp_to_display_list cv_v =
     cv_if (cv_ispair cv_v)
       (cv_if (cv_ispair (cv_fst cv_v))
          (cv$Pair
             (cv$Pair (cv$Num 2)
                (cv$Pair (cv_presLang_pat_to_display (cv_fst (cv_fst cv_v)))
                   (cv$Pair (cv_presLang_exp_to_display (cv_snd (cv_fst cv_v))) (cv$Num 0))))
             (cv_presLang_pat_exp_to_display_list (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0)) ∧
  ∀cv_v.
    cv_presLang_fun_to_display_list cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_ispair (cv_snd (cv_fst cv_v)))
            (cv$Pair
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_fst cv_v)))
                     (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_fst cv_v))))
                        (cv$Pair (cv_presLang_exp_to_display (cv_snd (cv_snd (cv_fst cv_v)))) (cv$Num 0)))))
               (cv_presLang_fun_to_display_list (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
mutual
def cv_presLang_exp_to_display (cv_c : cv) : cv :=
  cv_if (cv_lt (cv.Num 7) (cv_fst cv_c))
    (cv_if (cv_lt (cv.Num 11) (cv_fst cv_c))
      (cv_if (cv_lt (cv.Num 13) (cv_fst cv_c))
        (cv_if (cv_lt (cv.Num 14) (cv_fst cv_c))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 65)
                    (cv.Pair (cv.Num 115)
                      (cv.Pair (cv.Num 115)
                        (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 116) (cv.Num 0))))))))
                (cv.Pair (cv_presLang_exp_to_display (cv_fst (cv_snd cv_c))) (cv.Num 0)))))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 79) (cv.Pair (cv.Num 112) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 110) (cv.Num 0))))))
                (cv.Pair (cv.Pair (cv.Num 2) (cv_MAP_String (cv_fst (cv_snd cv_c))))
                  (cv.Pair (cv_presLang_exp_to_display (cv_snd (cv_snd cv_c))) (cv.Num 0)))))))
        (cv_if (cv_lt (cv.Num 12) (cv_fst cv_c))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 76)
                    (cv.Pair (cv.Num 97)
                      (cv.Pair (cv.Num 110)
                        (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 116) (cv.Num 0))))))))
                (cv.Pair (cv_presLang_exp_to_display (cv_fst (cv_snd cv_c))) (cv.Num 0)))))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 84)
                    (cv.Pair (cv.Num 97)
                      (cv.Pair (cv.Num 110)
                        (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 116) (cv.Num 0))))))))
                (cv.Pair (cv_presLang_exp_to_display (cv_fst (cv_snd cv_c))) (cv.Num 0)))))))
      (cv_if (cv_lt (cv.Num 9) (cv_fst cv_c))
        (cv_if (cv_lt (cv.Num 10) (cv_fst cv_c))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 76)
                    (cv.Pair (cv.Num 101)
                      (cv.Pair (cv.Num 116)
                        (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 99) (cv.Num 0))))))))
                (cv.Pair (cv.Pair (cv.Num 2) (cv_presLang_fun_to_display_list (cv_fst (cv_snd cv_c))))
                  (cv.Pair (cv_presLang_exp_to_display (cv_snd (cv_snd cv_c))) (cv.Num 0))))))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 76) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 116) (cv.Num 0)))))
                (cv.Pair
                  (cv_if (cv_ispair (cv_fst (cv_snd cv_c)))
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 115)
                              (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 101) (cv.Num 0))))))
                          (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd cv_c)))) (cv.Num 0)))))
                    (cv_presLang_empty_item
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 110)
                          (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 101) (cv.Num 0))))))))
                  (cv.Pair (cv_presLang_exp_to_display (cv_fst (cv_snd (cv_snd cv_c))))
                    (cv.Pair (cv_presLang_exp_to_display (cv_snd (cv_snd (cv_snd cv_c)))) (cv.Num 0))))))))
        (cv_if (cv_lt (cv.Num 8) (cv_fst cv_c))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 77) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 116) (cv.Num 0)))))
                (cv.Pair (cv_presLang_exp_to_display (cv_fst (cv_snd cv_c)))
                  (cv.Pair (cv.Pair (cv.Num 2) (cv_presLang_pat_exp_to_display_list (cv_snd (cv_snd cv_c))))
                    (cv.Num 0))))))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 73) (cv.Pair (cv.Num 102) (cv.Num 0))))
                (cv.Pair (cv_presLang_exp_to_display (cv_fst (cv_snd cv_c)))
                  (cv.Pair (cv_presLang_exp_to_display (cv_fst (cv_snd (cv_snd cv_c))))
                    (cv.Pair (cv_presLang_exp_to_display (cv_snd (cv_snd (cv_snd cv_c)))) (cv.Num 0))))))))))
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_c))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_c))
        (cv_if (cv_lt (cv.Num 6) (cv_fst cv_c))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 76) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 103) (cv.Num 0)))))
                (cv.Pair (cv_presLang_lop_to_display (cv_fst (cv_snd cv_c)))
                  (cv.Pair (cv_presLang_exp_to_display (cv_fst (cv_snd (cv_snd cv_c))))
                    (cv.Pair (cv_presLang_exp_to_display (cv_snd (cv_snd (cv_snd cv_c)))) (cv.Num 0)))))))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 65) (cv.Pair (cv.Num 112) (cv.Pair (cv.Num 112) (cv.Num 0)))))
                (cv.Pair (cv_presLang_op_to_display (cv_fst (cv_snd cv_c)))
                  (cv_presLang_exp_to_display_list (cv_snd (cv_snd cv_c))))))))
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_c))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 70) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 110) (cv.Num 0)))))
                (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_c)))
                  (cv.Pair (cv_presLang_exp_to_display (cv_snd (cv_snd cv_c))) (cv.Num 0))))))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 73)
                    (cv.Pair (cv.Num 100)
                      (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 116) (cv.Num 0)))))))
                (cv.Pair (cv_presLang_id_to_display (cv_snd cv_c)) (cv.Num 0)))))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_c))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_c))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 67) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 110) (cv.Num 0)))))
                (cv.Pair
                  (cv_if (cv_ispair (cv_fst (cv_snd cv_c)))
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 115)
                              (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 101) (cv.Num 0))))))
                          (cv.Pair (cv_presLang_id_to_display (cv_snd (cv_fst (cv_snd cv_c)))) (cv.Num 0)))))
                    (cv_presLang_empty_item
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 110)
                          (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 101) (cv.Num 0))))))))
                  (cv.Pair (cv.Pair (cv.Num 2) (cv_presLang_exp_to_display_list (cv_snd (cv_snd cv_c)))) (cv.Num 0))))))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 76) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 116) (cv.Num 0)))))
                (cv.Pair (cv_presLang_lit_to_display (cv_snd cv_c)) (cv.Num 0))))))
        (cv_if (cv_lt (cv.Num 0) (cv_fst cv_c))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 72)
                    (cv.Pair (cv.Num 97)
                      (cv.Pair (cv.Num 110)
                        (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 101) (cv.Num 0))))))))
                (cv.Pair (cv_presLang_exp_to_display (cv_fst (cv_snd cv_c)))
                  (cv.Pair (cv.Pair (cv.Num 2) (cv_presLang_pat_exp_to_display_list (cv_snd (cv_snd cv_c))))
                    (cv.Num 0))))))
          (cv_if (cv_ispair cv_c)
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 0)
                (cv.Pair
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 82)
                      (cv.Pair (cv.Num 97)
                        (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 101) (cv.Num 0)))))))
                  (cv.Pair (cv_presLang_exp_to_display (cv_snd cv_c)) (cv.Num 0)))))
            (cv.Num 0)))))
def cv_presLang_exp_to_display_list (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv.Pair (cv_presLang_exp_to_display (cv_fst cv_v)) (cv_presLang_exp_to_display_list (cv_snd cv_v))) (cv.Num 0)
def cv_presLang_pat_exp_to_display_list (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv.Pair
        (cv.Pair (cv.Num 2)
          (cv.Pair (cv_presLang_pat_to_display (cv_fst (cv_fst cv_v)))
            (cv.Pair (cv_presLang_exp_to_display (cv_snd (cv_fst cv_v))) (cv.Num 0))))
        (cv_presLang_pat_exp_to_display_list (cv_snd cv_v)))
      (cv.Num 0))
    (cv.Num 0)
def cv_presLang_fun_to_display_list (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv_if (cv_ispair (cv_snd (cv_fst cv_v)))
        (cv.Pair
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_fst cv_v)))
              (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_fst cv_v))))
                (cv.Pair (cv_presLang_exp_to_display (cv_snd (cv_snd (cv_fst cv_v)))) (cv.Num 0)))))
          (cv_presLang_fun_to_display_list (cv_snd cv_v)))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)
end

/- HOL4: ∀cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam_pair_14 cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_fst cv_x_v)))
                     (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_fst cv_x_v))))
                        (cv$Pair (cv_presLang_exp_to_display (cv_snd (cv_snd (cv_fst cv_x_v)))) (cv$Num 0)))))
               (cv$Num 0)) (cv$Num 0)) (cv_MAP_lam_pair_CASE_lam_lam_pair_14 (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam_pair_14 (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_fst cv_x_v)))
              (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_fst cv_x_v))))
                (cv.Pair (cv_presLang_exp_to_display (cv_snd (cv_snd (cv_fst cv_x_v)))) (cv.Num 0)))))
          (cv.Num 0))
        (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam_pair_14 (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_data_space_pMakeSpace cv_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
            (cv$Pair (cv$Num 4)
               (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v)))))
                  (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)) (cv$Num 0))
      (cv_if (cv_ispair cv_v) (cv_snd cv_v) (cv$Num 0)) -/
def cv_data_space_pMakeSpace (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
        (cv.Pair (cv.Num 4)
          (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v)))))
            (cv_snd (cv_snd (cv_snd cv_v)))))
        (cv.Num 0))
      (cv.Num 0))
    (cv_if (cv_ispair cv_v) (cv_snd cv_v) (cv.Num 0))

/- HOL4: ∀cv_v cv_l.
    cv_data_space_op_space_req cv_v cv_l =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v))) (cv$Num 0) (cv_add cv_l (cv$Num 1))) (cv$Num 0))
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 13) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 19) (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_lt (cv$Num 23) (cv_fst (cv_snd cv_v))) (cv_add cv_l (cv$Num 1)) (cv$Num 0))
                        (cv$Num 0)) (cv$Num 0))
                  (cv_if (cv_lt (cv$Num 11) (cv_snd cv_v)) (cv$Num 0)
                     (cv_if (cv_lt (cv$Num 4) (cv_snd cv_v)) (cv$Num 0)
                        (cv_if (cv_lt (cv$Num 1) (cv_snd cv_v)) (cv$Num 0)
                           (cv_if (cv_lt (cv$Num 0) (cv_snd cv_v)) (cv$Num 0) (cv_add cv_l (cv$Num 1))))))))
            (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv$Num 0)
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 10) (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_snd cv_v)))
                           (cv_if (cv_lt (cv$Num 16) (cv_fst (cv_snd cv_v)))
                              (cv_SUM (cv_MAP_part_space_req (cv_snd (cv_snd cv_v)))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                     (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                        (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                           (cv_if
                              (cv_if (cv_eq cv_l (cv$Num 0))
                                 (cv_sub (cv$Num 1) (cv_backend_common_is_exn_tag (cv_snd (cv_snd cv_v)))) (cv$Num 0))
                              (cv$Num 0) (cv_add cv_l (cv$Num 1)))))) (cv$Num 0))))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_v))) (cv$Num 3)
                        (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                           (cv_if (cv_snd (cv_snd cv_v)) (cv$Num 0) (cv$Num 3))))
                     (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                           (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 3) (cv$Num 0)))
                        (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 3) (cv$Num 0)))) (cv$Num 3))
               (cv$Num 0)) (cv$Num 0))) (cv$Num 0) -/
def cv_data_space_op_space_req (cv_v : cv) (cv_l : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v))) (cv.Num 0) (cv_add cv_l (cv.Num 1))) (cv.Num 0))
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 13) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 19) (cv_fst (cv_snd cv_v)))
                (cv_if (cv_lt (cv.Num 23) (cv_fst (cv_snd cv_v))) (cv_add cv_l (cv.Num 1)) (cv.Num 0)) (cv.Num 0))
              (cv.Num 0))
            (cv_if (cv_lt (cv.Num 11) (cv_snd cv_v)) (cv.Num 0)
              (cv_if (cv_lt (cv.Num 4) (cv_snd cv_v)) (cv.Num 0)
                (cv_if (cv_lt (cv.Num 1) (cv_snd cv_v)) (cv.Num 0)
                  (cv_if (cv_lt (cv.Num 0) (cv_snd cv_v)) (cv.Num 0) (cv_add cv_l (cv.Num 1))))))))
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv.Num 0)
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 10) (cv_fst (cv_snd cv_v)))
                (cv_if (cv_lt (cv.Num 12) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv.Num 16) (cv_fst (cv_snd cv_v)))
                    (cv_SUM (cv_MAP_part_space_req (cv_snd (cv_snd cv_v)))) (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0))
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v))) (cv.Num 0)
                (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v))) (cv.Num 0)
                  (cv_if
                    (cv_if (cv_eq cv_l (cv.Num 0))
                      (cv_sub (cv.Num 1) (cv_backend_common_is_exn_tag (cv_snd (cv_snd cv_v)))) (cv.Num 0))
                    (cv.Num 0) (cv_add cv_l (cv.Num 1))))))
            (cv.Num 0))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_v))) (cv.Num 3)
                (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_v))) (cv.Num 0)
                  (cv_if (cv_snd (cv_snd cv_v)) (cv.Num 0) (cv.Num 3))))
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
                (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v))) (cv.Num 0)
                  (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 3) (cv.Num 0)))
                (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 3) (cv.Num 0))))
            (cv.Num 3))
          (cv.Num 0))
        (cv.Num 0)))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_data_space_space cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 10)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                  (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 8) (cv_snd cv_v))))
               (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 7) (cv_snd cv_v))))
            (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
               (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_snd (cv_snd cv_v)) (cv$Num 0))))
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 5)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_data_space_pMakeSpace (cv_data_space_space (cv_fst (cv_snd (cv_snd cv_v)))))
                           (cv_data_space_pMakeSpace (cv_data_space_space (cv_snd (cv_snd (cv_snd cv_v)))))))))))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
               (let
                  cv0 = cv_data_space_pMakeSpace (cv_data_space_space (cv_fst (cv_snd cv_v)));
                  cv1 = cv_data_space_space (cv_snd (cv_snd cv_v))
                in
                  cv_if (cv_lt (cv$Num 0) (cv_fst cv1))
                    (cv_if (cv_ispair (cv_snd cv1))
                       (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
                          (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                             (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_fst (cv_snd cv_v))))
                                (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_fst (cv_snd cv_v))))
                                   (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 4) (cv$Pair cv0 (cv_data_space_pMakeSpace cv1))))
                                   (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_fst (cv_snd cv_v))))
                                      (cv$Pair (cv$Num 1)
                                         (cv$Pair (cv_fst (cv_snd cv1))
                                            (cv$Pair
                                               (cv_inter (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))
                                                  (cv_fst (cv_snd (cv_snd cv1)))) (cv_snd (cv_snd (cv_snd cv1))))))
                                      (cv$Pair (cv$Num 0)
                                         (cv$Pair (cv$Num 4) (cv$Pair cv0 (cv_data_space_pMakeSpace cv1))))))
                                (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_snd cv_v))))
                                   (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst (cv_snd cv_v))))
                                      (cv$Pair (cv$Num 0)
                                         (cv$Pair (cv$Num 4) (cv$Pair cv0 (cv_data_space_pMakeSpace cv1))))
                                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                         (cv$Pair (cv$Num 0)
                                            (cv$Pair (cv$Num 4) (cv$Pair cv0 (cv_data_space_pMakeSpace cv1))))
                                         (cv$Pair (cv$Num 1)
                                            (cv$Pair
                                               (cv_add
                                                  (cv_data_space_op_space_req
                                                     (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                                     (cv_LENGTH
                                                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))))
                                                  (cv_fst (cv_snd cv1)))
                                               (cv$Pair
                                                  (cv_list_insert
                                                     (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                                     (cv_delete (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                                        (cv_fst (cv_snd (cv_snd cv1)))))
                                                  (cv$Pair (cv$Num 4)
                                                     (cv$Pair
                                                        (cv$Pair (cv$Num 3)
                                                           (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                                                 (cv$Pair
                                                                    (cv_fst
                                                                       (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                                                    (cv$Num 0))))) (cv_snd (cv_snd (cv_snd cv1))))))))))
                                   (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_snd cv_v))))
                                      (cv$Pair (cv$Num 0)
                                         (cv$Pair (cv$Num 4) (cv$Pair cv0 (cv_data_space_pMakeSpace cv1))))
                                      (cv$Pair (cv$Num 1)
                                         (cv$Pair (cv_fst (cv_snd cv1))
                                            (cv$Pair
                                               (cv_insert (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))) (cv$Num 0)
                                                  (cv_delete (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                                     (cv_fst (cv_snd (cv_snd cv1)))))
                                               (cv$Pair (cv$Num 4)
                                                  (cv$Pair
                                                     (cv$Pair (cv$Num 1)
                                                        (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                                           (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                                     (cv_snd (cv_snd (cv_snd cv1)))))))))))
                             (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                                (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 4) (cv$Pair cv0 (cv_data_space_pMakeSpace cv1))))
                                (cv$Pair (cv$Num 1)
                                   (cv$Pair (cv_fst (cv_snd cv1))
                                      (cv$Pair (cv_fst (cv_snd (cv_snd cv1))) (cv_snd (cv_snd (cv_snd cv1))))))))
                          (cv$Num 0)) (cv$Num 0))
                    (cv_if (cv_ispair cv1)
                       (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                          (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_fst (cv_snd cv_v))))
                             (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_fst (cv_snd cv_v))))
                                (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 4) (cv$Pair cv0 (cv_snd cv1))))
                                (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_fst (cv_snd cv_v))))
                                   (cv$Pair (cv$Num 1)
                                      (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                         (cv$Pair (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd cv1))))
                                   (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 4) (cv$Pair cv0 (cv_snd cv1))))))
                             (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 4) (cv$Pair cv0 (cv_snd cv1)))))
                          (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                             (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 4) (cv$Pair cv0 (cv_snd cv1))))
                             (cv$Pair (cv$Num 0) (cv_snd cv1)))) (cv$Num 0)))
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
            (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 2)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
               (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))))
      (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Pair (cv$Num 0) (cv$Num 9)) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
def cv_data_space_space : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
          cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 8) (cv_fst cv_v))
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 10)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
              (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 8) (cv_snd cv_v))))
            (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 7) (cv_snd cv_v)))
        else
          if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
            cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_snd (cv_snd cv_v)) (cv.Num 0)))
          else
            cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 5)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_data_space_pMakeSpace (cv_data_space_space (cv_fst (cv_snd (cv_snd cv_v)))))
                    (cv_data_space_pMakeSpace (cv_data_space_space (cv_snd (cv_snd (cv_snd cv_v))))))))
      else
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
            let cv0 := cv_data_space_pMakeSpace (cv_data_space_space (cv_fst (cv_snd cv_v)));
            let cv1 := cv_data_space_space (cv_snd (cv_snd cv_v));
            cv_if (cv_lt (cv.Num 0) (cv_fst cv1))
              (cv_if (cv_ispair (cv_snd cv1))
                (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
                  (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                    (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_fst (cv_snd cv_v))))
                      (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_fst (cv_snd cv_v))))
                        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 4) (cv.Pair cv0 (cv_data_space_pMakeSpace cv1))))
                        (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_fst (cv_snd cv_v))))
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv_fst (cv_snd cv1))
                              (cv.Pair (cv_inter (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd cv1))))
                                (cv_snd (cv_snd (cv_snd cv1))))))
                          (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 4) (cv.Pair cv0 (cv_data_space_pMakeSpace cv1))))))
                      (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_snd cv_v))))
                        (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_snd cv_v))))
                          (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 4) (cv.Pair cv0 (cv_data_space_pMakeSpace cv1))))
                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                            (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 4) (cv.Pair cv0 (cv_data_space_pMakeSpace cv1))))
                            (cv.Pair (cv.Num 1)
                              (cv.Pair
                                (cv_add
                                  (cv_data_space_op_space_req (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                    (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))))
                                  (cv_fst (cv_snd cv1)))
                                (cv.Pair
                                  (cv_list_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                    (cv_delete (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd cv1)))))
                                  (cv.Pair (cv.Num 4)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 3)
                                        (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                              (cv.Num 0)))))
                                      (cv_snd (cv_snd (cv_snd cv1))))))))))
                        (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_snd cv_v))))
                          (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 4) (cv.Pair cv0 (cv_data_space_pMakeSpace cv1))))
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv_fst (cv_snd cv1))
                              (cv.Pair
                                (cv_insert (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))) (cv.Num 0)
                                  (cv_delete (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd cv1)))))
                                (cv.Pair (cv.Num 4)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 1)
                                      (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                        (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                    (cv_snd (cv_snd (cv_snd cv1)))))))))))
                    (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v)))
                      (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 4) (cv.Pair cv0 (cv_data_space_pMakeSpace cv1))))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv_fst (cv_snd cv1))
                          (cv.Pair (cv_fst (cv_snd (cv_snd cv1))) (cv_snd (cv_snd (cv_snd cv1))))))))
                  (cv.Num 0))
                (cv.Num 0))
              (cv_if (cv_ispair cv1)
                (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_fst (cv_snd cv_v))))
                    (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_fst (cv_snd cv_v))))
                      (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 4) (cv.Pair cv0 (cv_snd cv1))))
                      (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_fst (cv_snd cv_v))))
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                            (cv.Pair (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd cv1))))
                        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 4) (cv.Pair cv0 (cv_snd cv1))))))
                    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 4) (cv.Pair cv0 (cv_snd cv1)))))
                  (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v)))
                    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 4) (cv.Pair cv0 (cv_snd cv1))))
                    (cv.Pair (cv.Num 0) (cv_snd cv1))))
                (cv.Num 0))
          else
            cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
        else
          cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
            (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
    else cv_if (cv_lt (cv.Num 0) cv_v) (cv.Pair (cv.Num 0) (cv.Num 9)) (cv.Pair (cv.Num 0) (cv.Num 0))
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_c. cv_data_space_compile cv_c = cv_data_space_pMakeSpace (cv_data_space_space cv_c) -/
def cv_data_space_compile (cv_c : cv) : cv := cv_data_space_pMakeSpace (cv_data_space_space cv_c)

/- HOL4: ∀cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam_pair_13 cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_x_v))))
                  (cv$Pair (cv_fst (cv_fst cv_x_v))
                     (cv$Pair (cv_fst (cv_snd (cv_fst cv_x_v)))
                        (cv$Pair (cv_data_space_compile (cv_fst (cv_snd (cv_snd (cv_fst cv_x_v)))))
                           (cv_snd (cv_snd (cv_snd (cv_fst cv_x_v))))))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
         (cv_MAP_lam_pair_CASE_lam_lam_pair_13 (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam_pair_13 (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_x_v))))
            (cv.Pair (cv_fst (cv_fst cv_x_v))
              (cv.Pair (cv_fst (cv_snd (cv_fst cv_x_v)))
                (cv.Pair (cv_data_space_compile (cv_fst (cv_snd (cv_snd (cv_fst cv_x_v)))))
                  (cv_snd (cv_snd (cv_snd (cv_fst cv_x_v)))))))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam_pair_13 (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: from_dataLang_dataLang_prog Skip = cv$Num 0 ∧
  from_dataLang_dataLang_prog (Move v0 v1) = cv$Pair (cv$Num 1) (cv$Pair (cv$Num v0) (cv$Num v1)) ∧
  from_dataLang_dataLang_prog (Call v0 v1 v2 v3) =
  cv$Pair (cv$Num 2)
    (cv$Pair (from_option (from_pair (from_list cv$Num) (from_sptree_sptree_spt from_unit)) v0)
       (cv$Pair (from_option cv$Num v1)
          (cv$Pair (from_list cv$Num v2) (from_option (from_pair cv$Num from_dataLang_dataLang_prog) v3)))) ∧
  from_dataLang_dataLang_prog (Assign v0 v1 v2 v3) =
  cv$Pair (cv$Num 3)
    (cv$Pair (cv$Num v0)
       (cv$Pair (from_closLang_closLang_op v1)
          (cv$Pair (from_list cv$Num v2) (from_option (from_sptree_sptree_spt from_unit) v3)))) ∧
  from_dataLang_dataLang_prog (Seq v0 v1) =
  cv$Pair (cv$Num 4) (cv$Pair (from_dataLang_dataLang_prog v0) (from_dataLang_dataLang_prog v1)) ∧
  from_dataLang_dataLang_prog (If v0 v1 v2) =
  cv$Pair (cv$Num 5) (cv$Pair (cv$Num v0) (cv$Pair (from_dataLang_dataLang_prog v1) (from_dataLang_dataLang_prog v2))) ∧
  from_dataLang_dataLang_prog (MakeSpace v0 v1) =
  cv$Pair (cv$Num 6) (cv$Pair (cv$Num v0) (from_sptree_sptree_spt from_unit v1)) ∧
  from_dataLang_dataLang_prog (Raise v0) = cv$Pair (cv$Num 7) (cv$Num v0) ∧
  from_dataLang_dataLang_prog (Return v0) = cv$Pair (cv$Num 8) (from_list cv$Num v0) ∧
  from_dataLang_dataLang_prog Tick = cv$Num 9 ∧
  from_dataLang_dataLang_prog (Force v0 v1 v2) =
  cv$Pair (cv$Num 10)
    (cv$Pair (from_option (from_pair cv$Num (from_sptree_sptree_spt from_unit)) v0) (cv$Pair (cv$Num v1) (cv$Num v2))) -/
def from_dataLang_dataLang_prog : dataLang.prog → cv
  | dataLang.Skip => cv.Num 0
  | dataLang.Move v0 v1 => cv.Pair (cv.Num 1) (cv.Pair (cv.Num v0) (cv.Num v1))
  | dataLang.Call v0 v1 v2 v3 =>
    cv.Pair (cv.Num 2)
      (cv.Pair (from_option (from_pair (from_list cv.Num) (from_sptree_sptree_spt from_unit)) v0)
        (cv.Pair (from_option cv.Num v1)
          (cv.Pair (from_list cv.Num v2) (from_option (from_pair cv.Num from_dataLang_dataLang_prog) v3))))
  | dataLang.Assign v0 v1 v2 v3 =>
    cv.Pair (cv.Num 3)
      (cv.Pair (cv.Num v0)
        (cv.Pair (from_closLang_closLang_op v1)
          (cv.Pair (from_list cv.Num v2) (from_option (from_sptree_sptree_spt from_unit) v3))))
  | dataLang.Seq v0 v1 =>
    cv.Pair (cv.Num 4) (cv.Pair (from_dataLang_dataLang_prog v0) (from_dataLang_dataLang_prog v1))
  | dataLang.If v0 v1 v2 =>
    cv.Pair (cv.Num 5) (cv.Pair (cv.Num v0) (cv.Pair (from_dataLang_dataLang_prog v1) (from_dataLang_dataLang_prog v2)))
  | MakeSpace v0 v1 => cv.Pair (cv.Num 6) (cv.Pair (cv.Num v0) (from_sptree_sptree_spt from_unit v1))
  | dataLang.Raise v0 => cv.Pair (cv.Num 7) (cv.Num v0)
  | dataLang.Return v0 => cv.Pair (cv.Num 8) (from_list cv.Num v0)
  | dataLang.Tick => cv.Num 9
  | dataLang.Force v0 v1 v2 =>
    cv.Pair (cv.Num 10)
      (cv.Pair (from_option (from_pair cv.Num (from_sptree_sptree_spt from_unit)) v0) (cv.Pair (cv.Num v1) (cv.Num v2)))

/- HOL4: ∀cv_c1 cv_c2.
    cv_data_simp_pSeq cv_c1 cv_c2 = cv_if (cv_eq cv_c2 (cv$Num 0)) cv_c1 (cv$Pair (cv$Num 4) (cv$Pair cv_c1 cv_c2)) -/
def cv_data_simp_pSeq (cv_c1 : cv) (cv_c2 : cv) : cv :=
  cv_if (cv_eq cv_c2 (cv.Num 0)) cv_c1 (cv.Pair (cv.Num 4) (cv.Pair cv_c1 cv_c2))

/- HOL4: ∀cv_v cv_c.
    cv_data_simp_simp cv_v cv_c =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                  (cv_data_simp_pSeq
                     (cv$Pair (cv$Num 10)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))) cv_c)
                  (cv$Pair (cv$Num 8) (cv_snd cv_v))) (cv$Pair (cv$Num 7) (cv_snd cv_v)))
            (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
               (cv_data_simp_pSeq (cv$Pair (cv$Num 6) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) cv_c)
               (cv_data_simp_pSeq
                  (cv$Pair (cv$Num 5)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_data_simp_simp (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0))
                           (cv_data_simp_simp (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 0))))) cv_c)))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
               (cv_data_simp_simp (cv_fst (cv_snd cv_v)) (cv_data_simp_simp (cv_snd (cv_snd cv_v)) cv_c))
               (cv_data_simp_pSeq
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                  cv_c))
            (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                     (cv_data_simp_pSeq
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                          (cv_data_simp_simp (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                             (cv$Num 0)))))))) cv_c) (cv$Num 0))
                  (cv_data_simp_pSeq
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))))) cv_c))
               (cv_data_simp_pSeq (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) cv_c))))
      (cv_if (cv_lt (cv$Num 0) cv_v) (cv_data_simp_pSeq (cv$Num 9) cv_c) cv_c) -/
def cv_data_simp_simp : cv → cv → cv
  | cv_v, cv_c =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
          cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 8) (cv_fst cv_v))
              (cv_data_simp_pSeq
                (cv.Pair (cv.Num 10)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                cv_c)
              (cv.Pair (cv.Num 8) (cv_snd cv_v)))
            (cv.Pair (cv.Num 7) (cv_snd cv_v))
        else
          if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
            cv_data_simp_pSeq (cv.Pair (cv.Num 6) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) cv_c
          else
            cv_data_simp_pSeq
              (cv.Pair (cv.Num 5)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_data_simp_simp (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0))
                    (cv_data_simp_simp (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 0)))))
              cv_c
      else
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
            cv_data_simp_simp (cv_fst (cv_snd cv_v)) (cv_data_simp_simp (cv_snd (cv_snd cv_v)) cv_c)
          else
            cv_data_simp_pSeq
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
              cv_c
        else
          if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
            if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
              if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) then
                cv_data_simp_pSeq
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                              (cv_data_simp_simp (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                (cv.Num 0))))))))
                  cv_c
              else cv.Num 0
            else
              cv_data_simp_pSeq
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)))))
                cv_c
          else cv_data_simp_pSeq (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) cv_c
    else cv_if (cv_lt (cv.Num 0) cv_v) (cv_data_simp_pSeq (cv.Num 9) cv_c) cv_c
  termination_by v _ => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam_pair_12 cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_x_v))))
                  (cv$Pair (cv_fst (cv_fst cv_x_v))
                     (cv$Pair (cv_fst (cv_snd (cv_fst cv_x_v)))
                        (cv$Pair (cv_data_simp_simp (cv_fst (cv_snd (cv_snd (cv_fst cv_x_v)))) (cv$Num 0))
                           (cv_snd (cv_snd (cv_snd (cv_fst cv_x_v))))))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
         (cv_MAP_lam_pair_CASE_lam_lam_pair_12 (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam_pair_12 (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_x_v))))
            (cv.Pair (cv_fst (cv_fst cv_x_v))
              (cv.Pair (cv_fst (cv_snd (cv_fst cv_x_v)))
                (cv.Pair (cv_data_simp_simp (cv_fst (cv_snd (cv_snd (cv_fst cv_x_v)))) (cv.Num 0))
                  (cv_snd (cv_snd (cv_snd (cv_fst cv_x_v)))))))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam_pair_12 (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_s.
    cv_backend_common_list_delete cv_v cv_s =
    cv_if (cv_ispair cv_v) (cv_backend_common_list_delete (cv_snd cv_v) (cv_delete (cv_fst cv_v) cv_s)) cv_s -/
def cv_backend_common_list_delete (cv_v : cv) (cv_s : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_backend_common_list_delete (cv_snd cv_v) (cv_delete (cv_fst cv_v) cv_s)) cv_s

/- HOL4: ∀cv_v.
    cv_data_live_is_pure cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v)) (cv$Num 0)
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 13) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 19) (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_lt (cv$Num 23) (cv_fst (cv_snd cv_v))) (cv$Num 0) (cv$Num 1))
                        (cv_if (cv_lt (cv$Num 14) (cv_fst (cv_snd cv_v))) (cv$Num 1) (cv$Num 0)))
                     (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_v))) (cv$Num 0) (cv$Num 1)) (cv$Num 0)))
                  (cv_if (cv_lt (cv$Num 11) (cv_snd cv_v))
                     (cv_if (cv_lt (cv$Num 18) (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 22) (cv_snd cv_v)) (cv$Num 0)
                           (cv_if (cv_lt (cv$Num 20) (cv_snd cv_v)) (cv$Num 1) (cv$Num 0)))
                        (cv_if (cv_lt (cv$Num 15) (cv_snd cv_v)) (cv$Num 1)
                           (cv_if (cv_lt (cv$Num 12) (cv_snd cv_v)) (cv$Num 0) (cv$Num 1))))
                     (cv_if (cv_lt (cv$Num 4) (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 8) (cv_snd cv_v))
                           (cv_if (cv_lt (cv$Num 9) (cv_snd cv_v))
                              (cv_if (cv_lt (cv$Num 10) (cv_snd cv_v)) (cv$Num 0) (cv$Num 1)) (cv$Num 0))
                           (cv_if (cv_lt (cv$Num 6) (cv_snd cv_v)) (cv$Num 1) (cv$Num 0)))
                        (cv_if (cv_lt (cv$Num 1) (cv_snd cv_v)) (cv$Num 1) (cv$Num 0))))))
            (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
               (cv_if (cv_ispair (cv_snd cv_v)) (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v))) (cv$Num 0) (cv$Num 1))
                  (cv_if (cv_lt (cv$Num 2) (cv_snd cv_v)) (cv_if (cv_lt (cv$Num 3) (cv_snd cv_v)) (cv$Num 0) (cv$Num 1))
                     (cv$Num 1)))
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 10) (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_snd cv_v)))
                           (cv_if (cv_lt (cv$Num 16) (cv_fst (cv_snd cv_v))) (cv$Num 0) (cv$Num 1)) (cv$Num 1))
                        (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_v))) (cv$Num 0) (cv$Num 1)))
                     (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v))) (cv$Num 1)
                        (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v))) (cv$Num 1) (cv$Num 0))))
                  (cv_if (cv_lt (cv$Num 8) (cv_snd cv_v)) (cv$Num 0) (cv$Num 1)))))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                        (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_v))) (cv$Num 1) (cv$Num 0)))
                     (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v))) (cv$Num 1)
                           (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0) (cv$Num 1)))
                        (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0) (cv$Num 1)))) (cv$Num 0))
               (cv_if (cv_ispair (cv_snd cv_v)) (cv$Num 1)
                  (cv_if (cv_lt (cv$Num 4) (cv_snd cv_v))
                     (cv_if (cv_lt (cv$Num 6) (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 7) (cv_snd cv_v)) (cv$Num 1) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))))
            (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Num 0) (cv$Num 1)))) (cv$Num 0) -/
def cv_data_live_is_pure (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v)) (cv.Num 0)
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 13) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 19) (cv_fst (cv_snd cv_v)))
                (cv_if (cv_lt (cv.Num 23) (cv_fst (cv_snd cv_v))) (cv.Num 0) (cv.Num 1))
                (cv_if (cv_lt (cv.Num 14) (cv_fst (cv_snd cv_v))) (cv.Num 1) (cv.Num 0)))
              (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_v)))
                (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_v))) (cv.Num 0) (cv.Num 1)) (cv.Num 0)))
            (cv_if (cv_lt (cv.Num 11) (cv_snd cv_v))
              (cv_if (cv_lt (cv.Num 18) (cv_snd cv_v))
                (cv_if (cv_lt (cv.Num 22) (cv_snd cv_v)) (cv.Num 0)
                  (cv_if (cv_lt (cv.Num 20) (cv_snd cv_v)) (cv.Num 1) (cv.Num 0)))
                (cv_if (cv_lt (cv.Num 15) (cv_snd cv_v)) (cv.Num 1)
                  (cv_if (cv_lt (cv.Num 12) (cv_snd cv_v)) (cv.Num 0) (cv.Num 1))))
              (cv_if (cv_lt (cv.Num 4) (cv_snd cv_v))
                (cv_if (cv_lt (cv.Num 8) (cv_snd cv_v))
                  (cv_if (cv_lt (cv.Num 9) (cv_snd cv_v))
                    (cv_if (cv_lt (cv.Num 10) (cv_snd cv_v)) (cv.Num 0) (cv.Num 1)) (cv.Num 0))
                  (cv_if (cv_lt (cv.Num 6) (cv_snd cv_v)) (cv.Num 1) (cv.Num 0)))
                (cv_if (cv_lt (cv.Num 1) (cv_snd cv_v)) (cv.Num 1) (cv.Num 0))))))
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
          (cv_if (cv_ispair (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v))) (cv.Num 0) (cv.Num 1))
            (cv_if (cv_lt (cv.Num 2) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 3) (cv_snd cv_v)) (cv.Num 0) (cv.Num 1))
              (cv.Num 1)))
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 10) (cv_fst (cv_snd cv_v)))
                (cv_if (cv_lt (cv.Num 12) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv.Num 16) (cv_fst (cv_snd cv_v))) (cv.Num 0) (cv.Num 1)) (cv.Num 1))
                (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_v))) (cv.Num 0) (cv.Num 1)))
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v))) (cv.Num 1)
                (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v))) (cv.Num 1) (cv.Num 0))))
            (cv_if (cv_lt (cv.Num 8) (cv_snd cv_v)) (cv.Num 0) (cv.Num 1)))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_v))) (cv.Num 0)
                (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_v))) (cv.Num 1) (cv.Num 0)))
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
                (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v))) (cv.Num 1)
                  (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 0) (cv.Num 1)))
                (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 0) (cv.Num 1))))
            (cv.Num 0))
          (cv_if (cv_ispair (cv_snd cv_v)) (cv.Num 1)
            (cv_if (cv_lt (cv.Num 4) (cv_snd cv_v))
              (cv_if (cv_lt (cv.Num 6) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 7) (cv_snd cv_v)) (cv.Num 1) (cv.Num 0))
                (cv.Num 0))
              (cv.Num 0))))
        (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Num 0) (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_live.
    cv_data_live_compile cv_v cv_live =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                  (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
                        (let
                           cv0 =
                             cv_inter (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))
                               (cv_delete (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) cv_live);
                           cv1 = cv_insert (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 0) cv0
                         in
                           cv$Pair
                             (cv$Pair (cv$Num 10)
                                (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) cv0))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))) cv1)
                        (cv$Num 0))
                     (cv$Pair
                        (cv$Pair (cv$Num 10)
                           (cv$Pair (cv$Num 0) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv_insert (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 0) (cv$Num 0))))
                  (cv$Pair (cv$Pair (cv$Num 8) (cv_snd cv_v)) (cv_list_insert (cv_snd cv_v) (cv$Num 0))))
               (cv$Pair (cv$Pair (cv$Num 7) (cv_snd cv_v)) (cv_insert (cv_snd cv_v) (cv$Num 0) (cv$Num 0))))
            (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
               (let
                  cv0 = cv_inter (cv_snd (cv_snd cv_v)) cv_live
                in
                  cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv_fst (cv_snd cv_v)) cv0)) cv0)
               (let
                  cv0 = cv_data_live_compile (cv_snd (cv_snd (cv_snd cv_v))) cv_live
                in
                  cv_if (cv_ispair cv0)
                    (let
                       cv1 = cv_data_live_compile (cv_fst (cv_snd (cv_snd cv_v))) cv_live
                     in
                       cv_if (cv_ispair cv1)
                         (cv$Pair
                            (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst cv1) (cv_fst cv0))))
                            (cv_insert (cv_fst (cv_snd cv_v)) (cv$Num 0) (cv_union (cv_snd cv1) (cv_snd cv0))))
                         (cv$Num 0)) (cv$Num 0))))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
               (let
                  cv0 = cv_data_live_compile (cv_snd (cv_snd cv_v)) cv_live
                in
                  cv_if (cv_ispair cv0)
                    (let
                       cv1 = cv_data_live_compile (cv_fst (cv_snd cv_v)) (cv_snd cv0)
                     in
                       cv_if (cv_ispair cv1)
                         (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv_fst cv1) (cv_fst cv0))) (cv_snd cv1)) (cv$Num 0))
                    (cv$Num 0))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                  (let
                     cv0 =
                       cv_inter (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                         (cv_delete (cv_fst (cv_snd cv_v)) cv_live)
                   in
                     cv$Pair
                       (cv$Pair (cv$Num 3)
                          (cv$Pair (cv_fst (cv_snd cv_v))
                             (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Pair (cv$Num 1) cv0)))))
                       (cv_list_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv0))
                  (cv_if
                     (cv_if (cv_sub (cv$Num 1) (cv_ispair (cv_lookup (cv_fst (cv_snd cv_v)) cv_live)))
                        (cv_data_live_is_pure (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0)) (cv$Pair (cv$Num 0) cv_live)
                     (let
                        cv0 =
                          cv_list_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv_delete (cv_fst (cv_snd cv_v)) cv_live)
                      in
                        cv$Pair
                          (cv$Pair (cv$Num 3)
                             (cv$Pair (cv_fst (cv_snd cv_v))
                                (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))))) cv0))))
            (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
               (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                           (let
                              cv0 =
                                cv_data_live_compile (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) cv_live
                            in
                              cv_if (cv_ispair cv0)
                                (let
                                   cv1 =
                                     cv_union
                                       (cv_backend_common_list_delete (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) cv_live)
                                       (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                          (cv_snd cv0));
                                   cv2 = cv_inter (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))) cv1;
                                   cv3 = cv_list_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv2
                                 in
                                   cv$Pair
                                     (cv$Pair (cv$Num 2)
                                        (cv$Pair
                                           (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) cv2))
                                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                 (cv$Pair (cv$Num 1)
                                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                       (cv_fst cv0))))))) cv3) (cv$Num 0)) (cv$Num 0))
                        (let
                           cv0 =
                             cv_inter (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))
                               (cv_backend_common_list_delete (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) cv_live);
                           cv1 = cv_list_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv0
                         in
                           cv$Pair
                             (cv$Pair (cv$Num 2)
                                (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) cv0))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))))) cv1)) (cv$Num 0))
                  (cv$Pair
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                     (cv_list_to_num_set (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))
               (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                  (cv_insert (cv_snd (cv_snd cv_v)) (cv$Num 0) (cv_delete (cv_fst (cv_snd cv_v)) cv_live))))))
      (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Pair (cv$Num 9) cv_live) (cv$Pair (cv$Num 0) cv_live)) -/
def cv_data_live_compile : cv → cv → cv
  | cv_v, cv_live =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
          cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 8) (cv_fst cv_v))
              (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
                  (let cv0 :=
                    cv_inter (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))
                      (cv_delete (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) cv_live);
                  let cv1 := cv_insert (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 0) cv0;
                  cv.Pair
                    (cv.Pair (cv.Num 10)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) cv0))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                    cv1)
                  (cv.Num 0))
                (cv.Pair
                  (cv.Pair (cv.Num 10)
                    (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                  (cv_insert (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 0) (cv.Num 0))))
              (cv.Pair (cv.Pair (cv.Num 8) (cv_snd cv_v)) (cv_list_insert (cv_snd cv_v) (cv.Num 0))))
            (cv.Pair (cv.Pair (cv.Num 7) (cv_snd cv_v)) (cv_insert (cv_snd cv_v) (cv.Num 0) (cv.Num 0)))
        else
          if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
            let cv0 := cv_inter (cv_snd (cv_snd cv_v)) cv_live;
            cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv_fst (cv_snd cv_v)) cv0)) cv0
          else
            let cv0 := cv_data_live_compile (cv_snd (cv_snd (cv_snd cv_v))) cv_live;
            if h : c2b (cv_ispair cv0) then
              let cv1 := cv_data_live_compile (cv_fst (cv_snd (cv_snd cv_v))) cv_live;
              cv_if (cv_ispair cv1)
                (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst cv1) (cv_fst cv0))))
                  (cv_insert (cv_fst (cv_snd cv_v)) (cv.Num 0) (cv_union (cv_snd cv1) (cv_snd cv0))))
                (cv.Num 0)
            else cv.Num 0
      else
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
            let cv0 := cv_data_live_compile (cv_snd (cv_snd cv_v)) cv_live;
            if h : c2b (cv_ispair cv0) then
              let cv1 := cv_data_live_compile (cv_fst (cv_snd cv_v)) (cv_snd cv0);
              cv_if (cv_ispair cv1) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv_fst cv1) (cv_fst cv0))) (cv_snd cv1))
                (cv.Num 0)
            else cv.Num 0
          else
            cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
              (let cv0 :=
                cv_inter (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_delete (cv_fst (cv_snd cv_v)) cv_live);
              cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Pair (cv.Num 1) cv0)))))
                (cv_list_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv0))
              (cv_if
                (cv_if (cv_sub (cv.Num 1) (cv_ispair (cv_lookup (cv_fst (cv_snd cv_v)) cv_live)))
                  (cv_data_live_is_pure (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 0))
                (cv.Pair (cv.Num 0) cv_live)
                (let cv0 :=
                  cv_list_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_delete (cv_fst (cv_snd cv_v)) cv_live);
                cv.Pair
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)))))
                  cv0))
        else
          if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
            if h : c2b (cv_ispair (cv_fst (cv_snd cv_v))) then
              if h : c2b (cv_ispair (cv_snd (cv_fst (cv_snd cv_v)))) then
                if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
                  if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) then
                    let cv0 := cv_data_live_compile (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) cv_live;
                    cv_if (cv_ispair cv0)
                      (let cv1 :=
                        cv_union (cv_backend_common_list_delete (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) cv_live)
                          (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv_snd cv0));
                      let cv2 := cv_inter (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))) cv1;
                      let cv3 := cv_list_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv2;
                      cv.Pair
                        (cv.Pair (cv.Num 2)
                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) cv2))
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv_fst cv0)))))))
                        cv3)
                      (cv.Num 0)
                  else cv.Num 0
                else
                  let cv0 :=
                    cv_inter (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))
                      (cv_backend_common_list_delete (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) cv_live);
                  let cv1 := cv_list_insert (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv0;
                  cv.Pair
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) cv0))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)))))
                    cv1
              else cv.Num 0
            else
              cv.Pair
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                (cv_list_to_num_set (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
          else
            cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
              (cv_insert (cv_snd (cv_snd cv_v)) (cv.Num 0) (cv_delete (cv_fst (cv_snd cv_v)) cv_live))
    else cv_if (cv_lt (cv.Num 0) cv_v) (cv.Pair (cv.Num 9) cv_live) (cv.Pair (cv.Num 0) cv_live)
  termination_by v _ => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam_pair_11 cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_x_v))))
                  (cv$Pair (cv_fst (cv_fst cv_x_v))
                     (cv$Pair (cv_fst (cv_snd (cv_fst cv_x_v)))
                        (cv$Pair (cv_fst (cv_data_live_compile (cv_fst (cv_snd (cv_snd (cv_fst cv_x_v)))) (cv$Num 0)))
                           (cv_snd (cv_snd (cv_snd (cv_fst cv_x_v))))))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
         (cv_MAP_lam_pair_CASE_lam_lam_pair_11 (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam_pair_11 (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_x_v))))
            (cv.Pair (cv_fst (cv_fst cv_x_v))
              (cv.Pair (cv_fst (cv_snd (cv_fst cv_x_v)))
                (cv.Pair (cv_fst (cv_data_live_compile (cv_fst (cv_snd (cv_snd (cv_fst cv_x_v)))) (cv.Num 0)))
                  (cv_snd (cv_snd (cv_snd (cv_fst cv_x_v)))))))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam_pair_11 (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_dataLang_op_space_reset cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v)) (cv$Num 0)
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 13) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 19) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                        (cv_if (cv_lt (cv$Num 14) (cv_fst (cv_snd cv_v))) (cv$Num 0) (cv_snd (cv_snd cv_v))))
                     (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v)) (cv$Num 0)) (cv$Num 1)))
                  (cv_if (cv_lt (cv$Num 11) (cv_snd cv_v))
                     (cv_if (cv_lt (cv$Num 18) (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 22) (cv_snd cv_v))
                           (cv_if (cv_lt (cv$Num 25) (cv_snd cv_v))
                              (cv_if (cv_lt (cv$Num 26) (cv_snd cv_v)) (cv$Num 1) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                        (cv$Num 0))
                     (cv_if (cv_lt (cv$Num 4) (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 8) (cv_snd cv_v)) (cv$Num 0)
                           (cv_if (cv_lt (cv$Num 6) (cv_snd cv_v)) (cv$Num 0) (cv$Num 1))) (cv$Num 0)))))
            (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv$Num 0)
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 10) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                        (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_v))) (cv$Num 1) (cv$Num 0))) (cv$Num 0))
                  (cv_if (cv_lt (cv$Num 8) (cv_snd cv_v))
                     (cv_if (cv_lt (cv$Num 13) (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 14) (cv_snd cv_v)) (cv$Num 0) (cv$Num 1)) (cv$Num 1)) (cv$Num 0)))))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Num 0) (cv_if (cv_ispair (cv_snd cv_v)) (cv$Num 0) (cv$Num 1)))
            (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Num 1) (cv$Num 0)))) (cv$Num 0) -/
def cv_dataLang_op_space_reset (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v)) (cv.Num 0)
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 13) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 19) (cv_fst (cv_snd cv_v))) (cv.Num 0)
                (cv_if (cv_lt (cv.Num 14) (cv_fst (cv_snd cv_v))) (cv.Num 0) (cv_snd (cv_snd cv_v))))
              (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_v)))
                (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v)) (cv.Num 0)) (cv.Num 1)))
            (cv_if (cv_lt (cv.Num 11) (cv_snd cv_v))
              (cv_if (cv_lt (cv.Num 18) (cv_snd cv_v))
                (cv_if (cv_lt (cv.Num 22) (cv_snd cv_v))
                  (cv_if (cv_lt (cv.Num 25) (cv_snd cv_v))
                    (cv_if (cv_lt (cv.Num 26) (cv_snd cv_v)) (cv.Num 1) (cv.Num 0)) (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0))
              (cv_if (cv_lt (cv.Num 4) (cv_snd cv_v))
                (cv_if (cv_lt (cv.Num 8) (cv_snd cv_v)) (cv.Num 0)
                  (cv_if (cv_lt (cv.Num 6) (cv_snd cv_v)) (cv.Num 0) (cv.Num 1)))
                (cv.Num 0)))))
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv.Num 0)
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 10) (cv_fst (cv_snd cv_v))) (cv.Num 0)
                (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_v))) (cv.Num 1) (cv.Num 0)))
              (cv.Num 0))
            (cv_if (cv_lt (cv.Num 8) (cv_snd cv_v))
              (cv_if (cv_lt (cv.Num 13) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 14) (cv_snd cv_v)) (cv.Num 0) (cv.Num 1))
                (cv.Num 1))
              (cv.Num 0)))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Num 0) (cv_if (cv_ispair (cv_snd cv_v)) (cv.Num 0) (cv.Num 1)))
        (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Num 1) (cv.Num 0))))
    (cv.Num 0)

/- HOL4: ∀cv_op.
    cv_dataLang_op_requires_names cv_op =
    cv_if (cv_dataLang_op_space_reset cv_op) (cv$Num 1)
      (cv_if (cv_ispair cv_op)
         (cv_if (cv_lt (cv$Num 3) (cv_fst cv_op))
            (cv_if (cv_lt (cv$Num 5) (cv_fst cv_op))
               (cv_if (cv_lt (cv$Num 6) (cv_fst cv_op)) (cv$Num 0)
                  (cv_if (cv_ispair (cv_snd cv_op))
                     (cv_if (cv_lt (cv$Num 13) (cv_fst (cv_snd cv_op)))
                        (cv_if (cv_lt (cv$Num 19) (cv_fst (cv_snd cv_op))) (cv$Num 0) (cv$Num 1))
                        (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_op))) (cv$Num 1) (cv$Num 0)))
                     (cv_if (cv_lt (cv$Num 11) (cv_snd cv_op))
                        (cv_if (cv_lt (cv$Num 18) (cv_snd cv_op))
                           (cv_if (cv_lt (cv$Num 22) (cv_snd cv_op)) (cv$Num 0)
                              (cv_if (cv_lt (cv$Num 20) (cv_snd cv_op)) (cv$Num 0) (cv$Num 1))) (cv$Num 0)) (cv$Num 0))))
               (cv$Num 0))
            (cv_if (cv_lt (cv$Num 1) (cv_fst cv_op))
               (cv_if (cv_lt (cv$Num 2) (cv_fst cv_op)) (cv$Num 0)
                  (cv_if (cv_ispair (cv_snd cv_op))
                     (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_op)))
                        (cv_if (cv_lt (cv$Num 10) (cv_fst (cv_snd cv_op)))
                           (cv_if (cv_lt (cv$Num 4) (cv_snd (cv_snd cv_op))) (cv$Num 0)
                              (cv_if (cv_lt (cv$Num 1) (cv_snd (cv_snd cv_op)))
                                 (cv_if (cv_lt (cv$Num 2) (cv_snd (cv_snd cv_op))) (cv$Num 1) (cv$Num 0)) (cv$Num 0)))
                           (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
               (cv_if (cv_lt (cv$Num 0) (cv_fst cv_op)) (cv$Num 1) (cv$Num 0)))) (cv$Num 1)) -/
def cv_dataLang_op_requires_names (cv_op : cv) : cv :=
  cv_if (cv_dataLang_op_space_reset cv_op) (cv.Num 1)
    (cv_if (cv_ispair cv_op)
      (cv_if (cv_lt (cv.Num 3) (cv_fst cv_op))
        (cv_if (cv_lt (cv.Num 5) (cv_fst cv_op))
          (cv_if (cv_lt (cv.Num 6) (cv_fst cv_op)) (cv.Num 0)
            (cv_if (cv_ispair (cv_snd cv_op))
              (cv_if (cv_lt (cv.Num 13) (cv_fst (cv_snd cv_op)))
                (cv_if (cv_lt (cv.Num 19) (cv_fst (cv_snd cv_op))) (cv.Num 0) (cv.Num 1))
                (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_op))) (cv.Num 1) (cv.Num 0)))
              (cv_if (cv_lt (cv.Num 11) (cv_snd cv_op))
                (cv_if (cv_lt (cv.Num 18) (cv_snd cv_op))
                  (cv_if (cv_lt (cv.Num 22) (cv_snd cv_op)) (cv.Num 0)
                    (cv_if (cv_lt (cv.Num 20) (cv_snd cv_op)) (cv.Num 0) (cv.Num 1)))
                  (cv.Num 0))
                (cv.Num 0))))
          (cv.Num 0))
        (cv_if (cv_lt (cv.Num 1) (cv_fst cv_op))
          (cv_if (cv_lt (cv.Num 2) (cv_fst cv_op)) (cv.Num 0)
            (cv_if (cv_ispair (cv_snd cv_op))
              (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_op)))
                (cv_if (cv_lt (cv.Num 10) (cv_fst (cv_snd cv_op)))
                  (cv_if (cv_lt (cv.Num 4) (cv_snd (cv_snd cv_op))) (cv.Num 0)
                    (cv_if (cv_lt (cv.Num 1) (cv_snd (cv_snd cv_op)))
                      (cv_if (cv_lt (cv.Num 2) (cv_snd (cv_snd cv_op))) (cv.Num 1) (cv.Num 0)) (cv.Num 0)))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Num 0)))
          (cv_if (cv_lt (cv.Num 0) (cv_fst cv_op)) (cv.Num 1) (cv.Num 0))))
      (cv.Num 1))

/- HOL4: ∀cv_n1 cv_op cv_vs cv_live cv_env.
    cv_bvi_to_data_iAssign cv_n1 cv_op cv_vs cv_live cv_env =
    cv_if (cv_dataLang_op_requires_names cv_op)
      (let
         cv0 = cv$Pair (cv$Num 1) (cv_list_to_num_set (cv_APPEND (cv_APPEND cv_vs cv_live) cv_env))
       in
         cv_if (cv_eq cv_op (cv$Pair (cv$Num 2) (cv$Num 8)))
           (cv$Pair (cv$Num 3)
              (cv$Pair cv_n1 (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6)) (cv$Pair (cv_REVERSE cv_vs) cv0))))
           (cv_if (cv_eq cv_op (cv$Pair (cv$Num 2) (cv$Num 9)))
              (cv$Pair (cv$Num 3)
                 (cv$Pair cv_n1 (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 7)) (cv$Pair (cv_REVERSE cv_vs) cv0))))
              (cv$Pair (cv$Num 3) (cv$Pair cv_n1 (cv$Pair cv_op (cv$Pair cv_vs cv0))))))
      (let
         cv0 = cv_data_space_op_space_req cv_op (cv_LENGTH cv_vs)
       in
         cv_if (cv_lt (cv$Num 0) cv0)
           (cv$Pair (cv$Num 4)
              (cv$Pair
                 (cv$Pair (cv$Num 6) (cv$Pair cv0 (cv_list_to_num_set (cv_APPEND (cv_APPEND cv_vs cv_live) cv_env))))
                 (cv$Pair (cv$Num 3) (cv$Pair cv_n1 (cv$Pair cv_op (cv$Pair cv_vs (cv$Num 0)))))))
           (cv_if
              (cv_eq cv_op
                 (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 1))))))
              (cv$Pair (cv$Num 3)
                 (cv$Pair cv_n1
                    (cv$Pair
                       (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 0)))))
                       (cv$Pair (cv_REVERSE cv_vs) (cv$Num 0)))))
              (cv_if
                 (cv_eq cv_op
                    (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 3))))))
                 (cv$Pair (cv$Num 3)
                    (cv$Pair cv_n1
                       (cv$Pair
                          (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 2)))))
                          (cv$Pair (cv_REVERSE cv_vs) (cv$Num 0)))))
                 (cv$Pair (cv$Num 3) (cv$Pair cv_n1 (cv$Pair cv_op (cv$Pair cv_vs (cv$Num 0)))))))) -/
def cv_bvi_to_data_iAssign (cv_n1 : cv) (cv_op : cv) (cv_vs : cv) (cv_live : cv) (cv_env : cv) : cv :=
  cv_if (cv_dataLang_op_requires_names cv_op)
    (let cv0 := cv.Pair (cv.Num 1) (cv_list_to_num_set (cv_APPEND (cv_APPEND cv_vs cv_live) cv_env));
    cv_if (cv_eq cv_op (cv.Pair (cv.Num 2) (cv.Num 8)))
      (cv.Pair (cv.Num 3) (cv.Pair cv_n1 (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 6)) (cv.Pair (cv_REVERSE cv_vs) cv0))))
      (cv_if (cv_eq cv_op (cv.Pair (cv.Num 2) (cv.Num 9)))
        (cv.Pair (cv.Num 3) (cv.Pair cv_n1 (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 7)) (cv.Pair (cv_REVERSE cv_vs) cv0))))
        (cv.Pair (cv.Num 3) (cv.Pair cv_n1 (cv.Pair cv_op (cv.Pair cv_vs cv0))))))
    (let cv0 := cv_data_space_op_space_req cv_op (cv_LENGTH cv_vs);
    cv_if (cv_lt (cv.Num 0) cv0)
      (cv.Pair (cv.Num 4)
        (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair cv0 (cv_list_to_num_set (cv_APPEND (cv_APPEND cv_vs cv_live) cv_env))))
          (cv.Pair (cv.Num 3) (cv.Pair cv_n1 (cv.Pair cv_op (cv.Pair cv_vs (cv.Num 0)))))))
      (cv_if
        (cv_eq cv_op (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 1))))))
        (cv.Pair (cv.Num 3)
          (cv.Pair cv_n1
            (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0)))))
              (cv.Pair (cv_REVERSE cv_vs) (cv.Num 0)))))
        (cv_if
          (cv_eq cv_op (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 3))))))
          (cv.Pair (cv.Num 3)
            (cv.Pair cv_n1
              (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 2)))))
                (cv.Pair (cv_REVERSE cv_vs) (cv.Num 0)))))
          (cv.Pair (cv.Num 3) (cv.Pair cv_n1 (cv.Pair cv_op (cv.Pair cv_vs (cv.Num 0))))))))

/- HOL4: ∀cv_x_x cv_x_v.
    cv_FUNPOW_Seq_Tick cv_x_x cv_x_v =
    cv_if (cv_lt (cv$Num 0) cv_x_v)
      (let cv0 = cv_sub cv_x_v (cv$Num 1) in cv_FUNPOW_Seq_Tick (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 9) cv_x_x)) cv0)
      cv_x_x -/
def cv_FUNPOW_Seq_Tick (cv_x_x : cv) (cv_x_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_x_v)
    (let cv0 := cv_sub cv_x_v (cv.Num 1);
    cv_FUNPOW_Seq_Tick (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 9) cv_x_x)) cv0)
    cv_x_x

/- HOL4: ∀cv_n cv_e. cv_dataLang_mk_ticks cv_n cv_e = cv_FUNPOW_Seq_Tick cv_e cv_n -/
def cv_dataLang_mk_ticks (cv_n : cv) (cv_e : cv) : cv := cv_FUNPOW_Seq_Tick cv_e cv_n

/- HOL4: ∀cv_x_v cv_x_i.
    cv_genlist_0_Var cv_x_v cv_x_i =
    cv_if (cv_lt (cv$Num 0) cv_x_v)
      (let
         cv0 = cv_sub cv_x_v (cv$Num 1)
       in
         cv$Pair (cv$Pair (cv$Num 0) cv_x_i) (cv_genlist_0_Var cv0 (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_genlist_0_Var (cv_x_v : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_x_v)
    (let cv0 := cv_sub cv_x_v (cv.Num 1);
    cv.Pair (cv.Pair (cv.Num 0) cv_x_i) (cv_genlist_0_Var cv0 (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_y_v1 cv_x_v cv_x_i.
    cv_genlist_0_lam__ cv_x_v cv_y_v1 cv_x_i =
    cv_if (cv_lt (cv$Num 0) cv_x_v)
      (let
         cv0 = cv_sub cv_x_v (cv$Num 1)
       in
         cv$Pair (cv_add cv_y_v1 cv_x_i) (cv_genlist_0_lam__ cv0 cv_y_v1 (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_genlist_0_lam__ (cv_x_v : cv) (cv_y_v1 : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_x_v)
    (let cv0 := cv_sub cv_x_v (cv.Num 1);
    cv.Pair (cv_add cv_y_v1 cv_x_i) (cv_genlist_0_lam__ cv0 cv_y_v1 (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_n cv_v cv_d.
    cv_misc_any_el cv_n cv_v cv_d =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 0) cv_n) (cv_misc_any_el (cv_sub cv_n (cv$Num 1)) (cv_snd cv_v) cv_d) (cv_fst cv_v)) cv_d -/
def cv_misc_any_el (cv_n : cv) (cv_v : cv) (cv_d : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 0) cv_n) (cv_misc_any_el (cv_sub cv_n (cv.Num 1)) (cv_snd cv_v) cv_d) (cv_fst cv_v)) cv_d

/- HOL4: (∀cv_v cv_tail cv_n cv_live cv_env.
     cv_bvi_to_data_compile_sing cv_n cv_env cv_tail cv_live cv_v =
     cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                (let
                   cv0 = cv_bvi_to_data_compile_list cv_n cv_env cv_live (cv_snd cv_v)
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv_fst cv0) (cv$Pair (cv$Num 8) (cv_fst (cv_snd cv0)))))
                           (cv$Pair (cv_snd (cv_snd cv0)) (cv_add (cv_snd (cv_snd cv0)) (cv$Num 1)))) (cv$Num 0))
                     (cv$Num 0))
                (let
                   cv0 =
                     cv_bvi_to_data_compile_list cv_n cv_env cv_live (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (cv_if
                           (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv$Pair (cv$Num 9) (cv_genlist_0_Var (cv_fst (cv_snd cv_v)) (cv$Num 0))))
                           (cv$Pair
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv_fst cv0)
                                    (cv_dataLang_mk_ticks (cv_fst (cv_snd (cv_snd cv_v)))
                                       (cv$Pair (cv$Num 2)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                                (cv$Pair (cv_fst (cv_snd cv0)) (cv$Num 0))))))))
                              (cv$Pair (cv_snd (cv_snd cv0)) (cv_add (cv_snd (cv_snd cv0)) (cv$Num 1))))
                           (let
                              cv1 = cv_genlist_0_lam__ (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv0)) (cv$Num 0);
                              cv2 =
                                cv_bvi_to_data_compile_sing (cv_add (cv_snd (cv_snd cv0)) (cv_fst (cv_snd cv_v)))
                                  (cv_APPEND cv1 cv_env) cv_tail cv_live
                                  (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                            in
                              cv_if (cv_ispair cv2)
                                (cv_if (cv_ispair (cv_snd cv2))
                                   (let
                                      cv3 =
                                        cv$Pair (cv$Num 1) (cv$Pair cv1 (cv_list_to_num_set (cv_APPEND cv_live cv_env)))
                                    in
                                      cv$Pair
                                        (cv$Pair (cv$Num 4)
                                           (cv$Pair
                                              (cv$Pair (cv$Num 4)
                                                 (cv$Pair (cv_fst cv0)
                                                    (cv_dataLang_mk_ticks (cv_fst (cv_snd (cv_snd cv_v)))
                                                       (cv$Pair (cv$Num 2)
                                                          (cv$Pair cv3
                                                             (cv$Pair
                                                                (cv$Pair (cv$Num 1)
                                                                   (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                                                (cv$Pair (cv_fst (cv_snd cv0)) (cv$Num 0))))))))
                                              (cv_fst cv2))) (cv$Pair (cv_fst (cv_snd cv2)) (cv_snd (cv_snd cv2))))
                                   (cv$Num 0)) (cv$Num 0))) (cv$Num 0)) (cv$Num 0)))
             (let
                cv0 = cv_bvi_to_data_compile_list cv_n cv_env cv_live (cv_snd (cv_snd cv_v))
              in
                cv_if (cv_ispair cv0)
                  (cv_if (cv_ispair (cv_snd cv0))
                     (let
                        cv1 =
                          cv$Pair (cv$Num 4)
                            (cv$Pair (cv_fst cv0)
                               (cv_bvi_to_data_iAssign (cv_snd (cv_snd cv0)) (cv_fst (cv_snd cv_v))
                                  (cv_REVERSE (cv_fst (cv_snd cv0))) cv_live cv_env))
                      in
                        cv$Pair
                          (cv_if cv_tail
                             (cv$Pair (cv$Num 4)
                                (cv$Pair cv1 (cv$Pair (cv$Num 8) (cv$Pair (cv_snd (cv_snd cv0)) (cv$Num 0))))) cv1)
                          (cv$Pair (cv_snd (cv_snd cv0)) (cv_add (cv_snd (cv_snd cv0)) (cv$Num 1)))) (cv$Num 0))
                  (cv$Num 0)))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (let
                cv0 = cv_misc_any_el (cv_snd (cv_snd cv_v)) cv_env (cv$Num 0);
                cv1 =
                  cv_if cv_tail (cv$Num 0)
                    (cv$Pair (cv$Num 1) (cv$Pair cv_n (cv_list_to_num_set (cv_APPEND cv_live cv_env))))
              in
                cv$Pair (cv$Pair (cv$Num 10) (cv$Pair cv1 (cv$Pair (cv_fst (cv_snd cv_v)) cv0)))
                  (cv$Pair cv_n (cv_max (cv_add cv_n (cv$Num 1)) (cv_add cv0 (cv$Num 1)))))
             (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                (let
                   cv0 = cv_bvi_to_data_compile_list cv_n cv_env cv_live (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (let
                           cv1 =
                             cv_bvi_to_data_compile_sing (cv_add (cv_snd (cv_snd cv0)) (cv$Num 1))
                               (cv$Pair (cv_snd (cv_snd cv0)) cv_env) (cv$Num 0) cv_live
                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                         in
                           cv_if (cv_ispair cv1)
                             (cv_if (cv_ispair (cv_snd cv1))
                                (let
                                   cv2 =
                                     cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Pair (cv_snd (cv_snd cv1)) (cv$Num 0))
                                          (cv_list_to_num_set (cv_APPEND cv_live cv_env)));
                                   cv3 =
                                     cv_if cv_tail (cv$Pair (cv$Num 8) (cv$Pair (cv_snd (cv_snd cv1)) (cv$Num 0)))
                                       (cv$Num 0)
                                 in
                                   cv$Pair
                                     (cv$Pair (cv$Num 4)
                                        (cv$Pair (cv_fst cv0)
                                           (cv_dataLang_mk_ticks (cv_fst (cv_snd cv_v))
                                              (cv$Pair (cv$Num 4)
                                                 (cv$Pair
                                                    (cv$Pair (cv$Num 2)
                                                       (cv$Pair cv2
                                                          (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                                             (cv$Pair (cv_fst (cv_snd cv0))
                                                                (cv$Pair (cv$Num 1)
                                                                   (cv$Pair (cv_snd (cv_snd cv0))
                                                                      (cv$Pair (cv$Num 4)
                                                                         (cv$Pair (cv_fst cv1)
                                                                            (cv$Pair (cv$Num 1)
                                                                               (cv$Pair (cv_snd (cv_snd cv1))
                                                                                  (cv_fst (cv_snd cv1)))))))))))) cv3)))))
                                     (cv$Pair (cv_snd (cv_snd cv1)) (cv_add (cv_snd (cv_snd cv1)) (cv$Num 1))))
                                (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                (let
                   cv0 = cv_bvi_to_data_compile_list cv_n cv_env cv_live (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (let
                           cv1 =
                             cv_if cv_tail (cv$Num 0)
                               (cv$Pair (cv$Num 1)
                                  (cv$Pair (cv$Pair (cv_snd (cv_snd cv0)) (cv$Num 0))
                                     (cv_list_to_num_set (cv_APPEND cv_live cv_env))))
                         in
                           cv$Pair
                             (cv$Pair (cv$Num 4)
                                (cv$Pair (cv_fst cv0)
                                   (cv_dataLang_mk_ticks (cv_fst (cv_snd cv_v))
                                      (cv$Pair (cv$Num 2)
                                         (cv$Pair cv1
                                            (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                               (cv$Pair (cv_fst (cv_snd cv0)) (cv$Num 0))))))))
                             (cv$Pair (cv_snd (cv_snd cv0)) (cv_add (cv_snd (cv_snd cv0)) (cv$Num 1)))) (cv$Num 0))
                     (cv$Num 0)))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
                (let
                   cv0 = cv_bvi_to_data_compile_sing cv_n cv_env cv_tail cv_live (cv_snd cv_v)
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 9) (cv_fst cv0)))
                           (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))) (cv$Num 0)) (cv$Num 0))
                (let
                   cv0 = cv_bvi_to_data_compile_sing cv_n cv_env (cv$Num 0) cv_live (cv_snd cv_v)
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv_fst cv0) (cv$Pair (cv$Num 7) (cv_fst (cv_snd cv0)))))
                           (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))) (cv$Num 0)) (cv$Num 0)))
             (let
                cv0 = cv_bvi_to_data_compile_list cv_n cv_env cv_live (cv_fst (cv_snd cv_v))
              in
                cv_if (cv_ispair cv0)
                  (cv_if (cv_ispair (cv_snd cv0))
                     (let
                        cv1 =
                          cv_bvi_to_data_compile_sing (cv_snd (cv_snd cv0)) (cv_APPEND (cv_fst (cv_snd cv0)) cv_env)
                            cv_tail cv_live (cv_snd (cv_snd cv_v))
                      in
                        cv_if (cv_ispair cv1)
                          (cv_if (cv_ispair (cv_snd cv1))
                             (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv_fst cv0) (cv_fst cv1)))
                                (cv$Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1)))) (cv$Num 0)) (cv$Num 0))
                     (cv$Num 0)) (cv$Num 0)))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (let
                cv0 = cv_bvi_to_data_compile_sing cv_n cv_env (cv$Num 0) cv_live (cv_fst (cv_snd cv_v))
              in
                cv_if (cv_ispair cv0)
                  (cv_if (cv_ispair (cv_snd cv0))
                     (let
                        cv1 =
                          cv_bvi_to_data_compile_sing (cv_snd (cv_snd cv0)) cv_env cv_tail cv_live
                            (cv_fst (cv_snd (cv_snd cv_v)))
                      in
                        cv_if (cv_ispair cv1)
                          (cv_if (cv_ispair (cv_snd cv1))
                             (let
                                cv2 =
                                  cv_bvi_to_data_compile_sing (cv_snd (cv_snd cv1)) cv_env cv_tail cv_live
                                    (cv_snd (cv_snd (cv_snd cv_v)))
                              in
                                cv_if (cv_ispair cv2)
                                  (cv_if (cv_ispair (cv_snd cv2))
                                     (cv_if cv_tail
                                        (cv$Pair
                                           (cv$Pair (cv$Num 4)
                                              (cv$Pair (cv_fst cv0)
                                                 (cv$Pair (cv$Num 5)
                                                    (cv$Pair (cv_fst (cv_snd cv0)) (cv$Pair (cv_fst cv1) (cv_fst cv2))))))
                                           (cv$Pair (cv_snd (cv_snd cv2)) (cv_add (cv_snd (cv_snd cv2)) (cv$Num 1))))
                                        (cv$Pair
                                           (cv$Pair (cv$Num 4)
                                              (cv$Pair (cv_fst cv0)
                                                 (cv$Pair (cv$Num 5)
                                                    (cv$Pair (cv_fst (cv_snd cv0))
                                                       (cv$Pair
                                                          (cv$Pair (cv$Num 4)
                                                             (cv$Pair (cv_fst cv1)
                                                                (cv$Pair (cv$Num 1)
                                                                   (cv$Pair (cv_snd (cv_snd cv2)) (cv_fst (cv_snd cv1))))))
                                                          (cv$Pair (cv$Num 4)
                                                             (cv$Pair (cv_fst cv2)
                                                                (cv$Pair (cv$Num 1)
                                                                   (cv$Pair (cv_snd (cv_snd cv2)) (cv_fst (cv_snd cv2)))))))))))
                                           (cv$Pair (cv_snd (cv_snd cv2)) (cv_add (cv_snd (cv_snd cv2)) (cv$Num 1)))))
                                     (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
             (cv_if (cv_ispair cv_v)
                (let
                   cv0 = cv_misc_any_el (cv_snd cv_v) cv_env (cv$Num 0)
                 in
                   cv_if cv_tail
                     (cv$Pair (cv$Pair (cv$Num 8) (cv$Pair cv0 (cv$Num 0))) (cv$Pair cv_n (cv_add cv_n (cv$Num 1))))
                     (cv$Pair (cv$Num 0) (cv$Pair cv0 (cv_max cv_n (cv_add cv0 (cv$Num 1)))))) (cv$Num 0))))) ∧
  ∀cv_v cv_n cv_live cv_env.
    cv_bvi_to_data_compile_list cv_n cv_env cv_live cv_v =
    cv_if (cv_ispair cv_v)
      (let
         cv0 = cv_bvi_to_data_compile_sing cv_n cv_env (cv$Num 0) cv_live (cv_fst cv_v)
       in
         cv_if (cv_ispair cv0)
           (cv_if (cv_ispair (cv_snd cv0))
              (cv_if (cv_NULL (cv_snd cv_v))
                 (cv$Pair (cv_fst cv0) (cv$Pair (cv$Pair (cv_fst (cv_snd cv0)) (cv$Num 0)) (cv_snd (cv_snd cv0))))
                 (let
                    cv1 =
                      cv_bvi_to_data_compile_list (cv_snd (cv_snd cv0)) cv_env (cv$Pair (cv_fst (cv_snd cv0)) cv_live)
                        (cv_snd cv_v)
                  in
                    cv_if (cv_ispair cv1)
                      (cv_if (cv_ispair (cv_snd cv1))
                         (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv_fst cv0) (cv_fst cv1)))
                            (cv$Pair (cv$Pair (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1))) (cv_snd (cv_snd cv1))))
                         (cv$Num 0)) (cv$Num 0))) (cv$Num 0)) (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) cv_n)) -/
mutual
def cv_bvi_to_data_compile_sing : cv → cv → cv → cv → cv → cv
  | cv_n, cv_env, cv_tail, cv_live, cv_v =>
    if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
            let cv0 := cv_bvi_to_data_compile_list cv_n cv_env cv_live (cv_snd cv_v);
            cv_if (cv_ispair cv0)
              (cv_if (cv_ispair (cv_snd cv0))
                (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv_fst cv0) (cv.Pair (cv.Num 8) (cv_fst (cv_snd cv0)))))
                  (cv.Pair (cv_snd (cv_snd cv0)) (cv_add (cv_snd (cv_snd cv0)) (cv.Num 1))))
                (cv.Num 0))
              (cv.Num 0)
          else
            let cv0 := cv_bvi_to_data_compile_list cv_n cv_env cv_live (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
            if h : c2b (cv_ispair cv0) then
              if h : c2b (cv_ispair (cv_snd cv0)) then
                if h :
                    c2b
                      (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv.Pair (cv.Num 9) (cv_genlist_0_Var (cv_fst (cv_snd cv_v)) (cv.Num 0)))) then
                  cv.Pair
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv_fst cv0)
                        (cv_dataLang_mk_ticks (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv.Num 2)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                (cv.Pair (cv_fst (cv_snd cv0)) (cv.Num 0))))))))
                    (cv.Pair (cv_snd (cv_snd cv0)) (cv_add (cv_snd (cv_snd cv0)) (cv.Num 1)))
                else
                  let cv1 := cv_genlist_0_lam__ (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv0)) (cv.Num 0);
                  let cv2 :=
                    cv_bvi_to_data_compile_sing (cv_add (cv_snd (cv_snd cv0)) (cv_fst (cv_snd cv_v)))
                      (cv_APPEND cv1 cv_env) cv_tail cv_live (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                  cv_if (cv_ispair cv2)
                    (cv_if (cv_ispair (cv_snd cv2))
                      (let cv3 := cv.Pair (cv.Num 1) (cv.Pair cv1 (cv_list_to_num_set (cv_APPEND cv_live cv_env)));
                      cv.Pair
                        (cv.Pair (cv.Num 4)
                          (cv.Pair
                            (cv.Pair (cv.Num 4)
                              (cv.Pair (cv_fst cv0)
                                (cv_dataLang_mk_ticks (cv_fst (cv_snd (cv_snd cv_v)))
                                  (cv.Pair (cv.Num 2)
                                    (cv.Pair cv3
                                      (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                        (cv.Pair (cv_fst (cv_snd cv0)) (cv.Num 0))))))))
                            (cv_fst cv2)))
                        (cv.Pair (cv_fst (cv_snd cv2)) (cv_snd (cv_snd cv2))))
                      (cv.Num 0))
                    (cv.Num 0)
              else cv.Num 0
            else cv.Num 0
        else
          let cv0 := cv_bvi_to_data_compile_list cv_n cv_env cv_live (cv_snd (cv_snd cv_v));
          cv_if (cv_ispair cv0)
            (cv_if (cv_ispair (cv_snd cv0))
              (let cv1 :=
                cv.Pair (cv.Num 4)
                  (cv.Pair (cv_fst cv0)
                    (cv_bvi_to_data_iAssign (cv_snd (cv_snd cv0)) (cv_fst (cv_snd cv_v))
                      (cv_REVERSE (cv_fst (cv_snd cv0))) cv_live cv_env));
              cv.Pair
                (cv_if cv_tail
                  (cv.Pair (cv.Num 4) (cv.Pair cv1 (cv.Pair (cv.Num 8) (cv.Pair (cv_snd (cv_snd cv0)) (cv.Num 0))))) cv1)
                (cv.Pair (cv_snd (cv_snd cv0)) (cv_add (cv_snd (cv_snd cv0)) (cv.Num 1))))
              (cv.Num 0))
            (cv.Num 0)
      else
        if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
          let cv0 := cv_misc_any_el (cv_snd (cv_snd cv_v)) cv_env (cv.Num 0);
          let cv1 :=
            cv_if cv_tail (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Pair cv_n (cv_list_to_num_set (cv_APPEND cv_live cv_env))));
          cv.Pair (cv.Pair (cv.Num 10) (cv.Pair cv1 (cv.Pair (cv_fst (cv_snd cv_v)) cv0)))
            (cv.Pair cv_n (cv_max (cv_add cv_n (cv.Num 1)) (cv_add cv0 (cv.Num 1))))
        else
          if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
            let cv0 := cv_bvi_to_data_compile_list cv_n cv_env cv_live (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
            if h : c2b (cv_ispair cv0) then
              if h : c2b (cv_ispair (cv_snd cv0)) then
                let cv1 :=
                  cv_bvi_to_data_compile_sing (cv_add (cv_snd (cv_snd cv0)) (cv.Num 1))
                    (cv.Pair (cv_snd (cv_snd cv0)) cv_env) (cv.Num 0) cv_live
                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                cv_if (cv_ispair cv1)
                  (cv_if (cv_ispair (cv_snd cv1))
                    (let cv2 :=
                      cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Pair (cv_snd (cv_snd cv1)) (cv.Num 0))
                          (cv_list_to_num_set (cv_APPEND cv_live cv_env)));
                    let cv3 := cv_if cv_tail (cv.Pair (cv.Num 8) (cv.Pair (cv_snd (cv_snd cv1)) (cv.Num 0))) (cv.Num 0);
                    cv.Pair
                      (cv.Pair (cv.Num 4)
                        (cv.Pair (cv_fst cv0)
                          (cv_dataLang_mk_ticks (cv_fst (cv_snd cv_v))
                            (cv.Pair (cv.Num 4)
                              (cv.Pair
                                (cv.Pair (cv.Num 2)
                                  (cv.Pair cv2
                                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                      (cv.Pair (cv_fst (cv_snd cv0))
                                        (cv.Pair (cv.Num 1)
                                          (cv.Pair (cv_snd (cv_snd cv0))
                                            (cv.Pair (cv.Num 4)
                                              (cv.Pair (cv_fst cv1)
                                                (cv.Pair (cv.Num 1)
                                                  (cv.Pair (cv_snd (cv_snd cv1)) (cv_fst (cv_snd cv1))))))))))))
                                cv3)))))
                      (cv.Pair (cv_snd (cv_snd cv1)) (cv_add (cv_snd (cv_snd cv1)) (cv.Num 1))))
                    (cv.Num 0))
                  (cv.Num 0)
              else cv.Num 0
            else cv.Num 0
          else
            let cv0 := cv_bvi_to_data_compile_list cv_n cv_env cv_live (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
            cv_if (cv_ispair cv0)
              (cv_if (cv_ispair (cv_snd cv0))
                (let cv1 :=
                  cv_if cv_tail (cv.Num 0)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Pair (cv_snd (cv_snd cv0)) (cv.Num 0))
                        (cv_list_to_num_set (cv_APPEND cv_live cv_env))));
                cv.Pair
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv_fst cv0)
                      (cv_dataLang_mk_ticks (cv_fst (cv_snd cv_v))
                        (cv.Pair (cv.Num 2)
                          (cv.Pair cv1
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv_fst (cv_snd cv0)) (cv.Num 0))))))))
                  (cv.Pair (cv_snd (cv_snd cv0)) (cv_add (cv_snd (cv_snd cv0)) (cv.Num 1))))
                (cv.Num 0))
              (cv.Num 0)
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
            let cv0 := cv_bvi_to_data_compile_sing cv_n cv_env cv_tail cv_live (cv_snd cv_v);
            cv_if (cv_ispair cv0)
              (cv_if (cv_ispair (cv_snd cv0))
                (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 9) (cv_fst cv0)))
                  (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
                (cv.Num 0))
              (cv.Num 0)
          else
            let cv0 := cv_bvi_to_data_compile_sing cv_n cv_env (cv.Num 0) cv_live (cv_snd cv_v);
            cv_if (cv_ispair cv0)
              (cv_if (cv_ispair (cv_snd cv0))
                (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv_fst cv0) (cv.Pair (cv.Num 7) (cv_fst (cv_snd cv0)))))
                  (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
                (cv.Num 0))
              (cv.Num 0)
        else
          let cv0 := cv_bvi_to_data_compile_list cv_n cv_env cv_live (cv_fst (cv_snd cv_v));
          if h : c2b (cv_ispair cv0) then
            if h : c2b (cv_ispair (cv_snd cv0)) then
              let cv1 :=
                cv_bvi_to_data_compile_sing (cv_snd (cv_snd cv0)) (cv_APPEND (cv_fst (cv_snd cv0)) cv_env) cv_tail cv_live
                  (cv_snd (cv_snd cv_v));
              cv_if (cv_ispair cv1)
                (cv_if (cv_ispair (cv_snd cv1))
                  (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv_fst cv0) (cv_fst cv1)))
                    (cv.Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1))))
                  (cv.Num 0))
                (cv.Num 0)
            else cv.Num 0
          else cv.Num 0
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          let cv0 := cv_bvi_to_data_compile_sing cv_n cv_env (cv.Num 0) cv_live (cv_fst (cv_snd cv_v));
          if h : c2b (cv_ispair cv0) then
            if h : c2b (cv_ispair (cv_snd cv0)) then
              let cv1 :=
                cv_bvi_to_data_compile_sing (cv_snd (cv_snd cv0)) cv_env cv_tail cv_live (cv_fst (cv_snd (cv_snd cv_v)));
              if h : c2b (cv_ispair cv1) then
                if h : c2b (cv_ispair (cv_snd cv1)) then
                  let cv2 :=
                    cv_bvi_to_data_compile_sing (cv_snd (cv_snd cv1)) cv_env cv_tail cv_live
                      (cv_snd (cv_snd (cv_snd cv_v)));
                  cv_if (cv_ispair cv2)
                    (cv_if (cv_ispair (cv_snd cv2))
                      (cv_if cv_tail
                        (cv.Pair
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv_fst cv0)
                              (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv0)) (cv.Pair (cv_fst cv1) (cv_fst cv2))))))
                          (cv.Pair (cv_snd (cv_snd cv2)) (cv_add (cv_snd (cv_snd cv2)) (cv.Num 1))))
                        (cv.Pair
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv_fst cv0)
                              (cv.Pair (cv.Num 5)
                                (cv.Pair (cv_fst (cv_snd cv0))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 4)
                                      (cv.Pair (cv_fst cv1)
                                        (cv.Pair (cv.Num 1) (cv.Pair (cv_snd (cv_snd cv2)) (cv_fst (cv_snd cv1))))))
                                    (cv.Pair (cv.Num 4)
                                      (cv.Pair (cv_fst cv2)
                                        (cv.Pair (cv.Num 1) (cv.Pair (cv_snd (cv_snd cv2)) (cv_fst (cv_snd cv2)))))))))))
                          (cv.Pair (cv_snd (cv_snd cv2)) (cv_add (cv_snd (cv_snd cv2)) (cv.Num 1)))))
                      (cv.Num 0))
                    (cv.Num 0)
                else cv.Num 0
              else cv.Num 0
            else cv.Num 0
          else cv.Num 0
        else
          cv_if (cv_ispair cv_v)
            (let cv0 := cv_misc_any_el (cv_snd cv_v) cv_env (cv.Num 0);
            cv_if cv_tail (cv.Pair (cv.Pair (cv.Num 8) (cv.Pair cv0 (cv.Num 0))) (cv.Pair cv_n (cv_add cv_n (cv.Num 1))))
              (cv.Pair (cv.Num 0) (cv.Pair cv0 (cv_max cv_n (cv_add cv0 (cv.Num 1))))))
            (cv.Num 0)
  termination_by _ _ _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_bvi_to_data_compile_list : cv → cv → cv → cv → cv
  | cv_n, cv_env, cv_live, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      let cv0 := cv_bvi_to_data_compile_sing cv_n cv_env (cv.Num 0) cv_live (cv_fst cv_v);
      if h : c2b (cv_ispair cv0) then
        if h : c2b (cv_ispair (cv_snd cv0)) then
          if h : c2b (cv_NULL (cv_snd cv_v)) then
            cv.Pair (cv_fst cv0) (cv.Pair (cv.Pair (cv_fst (cv_snd cv0)) (cv.Num 0)) (cv_snd (cv_snd cv0)))
          else
            let cv1 :=
              cv_bvi_to_data_compile_list (cv_snd (cv_snd cv0)) cv_env (cv.Pair (cv_fst (cv_snd cv0)) cv_live)
                (cv_snd cv_v);
            cv_if (cv_ispair cv1)
              (cv_if (cv_ispair (cv_snd cv1))
                (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv_fst cv0) (cv_fst cv1)))
                  (cv.Pair (cv.Pair (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1))) (cv_snd (cv_snd cv1))))
                (cv.Num 0))
              (cv.Num 0)
        else cv.Num 0
      else cv.Num 0
    else cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) cv_n)
  termination_by _ _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam_pair_10 cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_x_v))))
                  (cv$Pair (cv_fst (cv_fst cv_x_v))
                     (cv$Pair (cv_fst (cv_snd (cv_fst cv_x_v)))
                        (cv$Pair
                           (cv_fst
                              (cv_bvi_to_data_compile_sing (cv_fst (cv_snd (cv_fst cv_x_v)))
                                 (cv_count_loop (cv_fst (cv_snd (cv_fst cv_x_v))) (cv$Num 0)) (cv$Num 1) (cv$Num 0)
                                 (cv_fst (cv_snd (cv_snd (cv_fst cv_x_v)))))) (cv_snd (cv_snd (cv_snd (cv_fst cv_x_v)))))))
                  (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv_MAP_lam_pair_CASE_lam_lam_pair_10 (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam_pair_10 (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_x_v))))
            (cv.Pair (cv_fst (cv_fst cv_x_v))
              (cv.Pair (cv_fst (cv_snd (cv_fst cv_x_v)))
                (cv.Pair
                  (cv_fst
                    (cv_bvi_to_data_compile_sing (cv_fst (cv_snd (cv_fst cv_x_v)))
                      (cv_count_loop (cv_fst (cv_snd (cv_fst cv_x_v))) (cv.Num 0)) (cv.Num 1) (cv.Num 0)
                      (cv_fst (cv_snd (cv_snd (cv_fst cv_x_v))))))
                  (cv_snd (cv_snd (cv_snd (cv_fst cv_x_v)))))))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam_pair_10 (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_tag.
    cv_backend_common_runtime_ctor_tag cv_tag =
    cv_if (cv_lt cv_tag (cv$Num 10)) cv_tag (cv_add (cv_mul (cv$Num 2) (cv_sub cv_tag (cv$Num 10))) (cv$Num 11)) -/
def cv_backend_common_runtime_ctor_tag (cv_tag : cv) : cv :=
  cv_if (cv_lt cv_tag (cv.Num 10)) cv_tag (cv_add (cv_mul (cv.Num 2) (cv_sub cv_tag (cv.Num 10))) (cv.Num 11))

/- HOL4: ∀cv_tag. cv_backend_common_runtime_exn_tag cv_tag = cv_add (cv_mul (cv$Num 2) cv_tag) (cv$Num 10) -/
def cv_backend_common_runtime_exn_tag (cv_tag : cv) : cv := cv_add (cv_mul (cv.Num 2) cv_tag) (cv.Num 10)

/- HOL4: ∀cv_tag cv_ty.
    cv_flatLang_encode_ctor_tag cv_tag cv_ty =
    cv_if (cv_ispair cv_ty) (cv_backend_common_runtime_ctor_tag cv_tag) (cv_backend_common_runtime_exn_tag cv_tag) -/
def cv_flatLang_encode_ctor_tag (cv_tag : cv) (cv_ty : cv) : cv :=
  cv_if (cv_ispair cv_ty) (cv_backend_common_runtime_ctor_tag cv_tag) (cv_backend_common_runtime_exn_tag cv_tag)

/- HOL4: ∀cv_y_v0 cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam___en cv_x_v cv_y_v0 =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv$Pair (cv_flatLang_encode_ctor_tag (cv_fst (cv_fst cv_x_v)) (cv$Pair (cv$Num 1) cv_y_v0))
               (cv_snd (cv_fst cv_x_v))) (cv$Num 0)) (cv_MAP_lam_pair_CASE_lam_lam___en (cv_snd cv_x_v) cv_y_v0))
      (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam___en (cv_x_v : cv) (cv_y_v0 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv.Pair (cv_flatLang_encode_ctor_tag (cv_fst (cv_fst cv_x_v)) (cv.Pair (cv.Num 1) cv_y_v0))
          (cv_snd (cv_fst cv_x_v)))
        (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam___en (cv_snd cv_x_v) cv_y_v0))
    (cv.Num 0)

/- HOL4: ∀cv_y_data cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam____ cv_x_v cv_y_data =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv$Pair (cv_fst (cv_fst cv_x_v)) (cv$Pair (cv_snd (cv_fst cv_x_v)) cv_y_data)) (cv$Num 0))
         (cv_MAP_lam_pair_CASE_lam_lam____ (cv_snd cv_x_v) cv_y_data)) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam____ (cv_x_v : cv) (cv_y_data : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v)) (cv.Pair (cv_fst (cv_fst cv_x_v)) (cv.Pair (cv_snd (cv_fst cv_x_v)) cv_y_data))
        (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam____ (cv_snd cv_x_v) cv_y_data))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_clos_op_dest_Cons cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv$Num 0)
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                     (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                        (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                           (cv$Pair (cv$Num 1) (cv_snd (cv_snd cv_v)))))) (cv$Num 0)))) (cv$Num 0)) (cv$Num 0) -/
def cv_clos_op_dest_Cons (cv_v : cv) : cv :=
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

/- HOL4: ∀cv_x_v.
    cv_dest_Op_dest_Cons cv_x_v =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_x_v))
      (cv_if (cv_lt (cv$Num 7) (cv_fst cv_x_v))
         (cv_if (cv_lt (cv$Num 8) (cv_fst cv_x_v))
            (cv_if (cv_lt (cv$Num 9) (cv_fst cv_x_v))
               (let
                  cv0 = cv_clos_op_dest_Cons (cv_fst (cv_snd (cv_snd cv_x_v)))
                in
                  cv_if (cv_ispair cv0) (cv$Pair (cv$Num 1) (cv$Pair (cv_snd cv0) (cv_snd (cv_snd (cv_snd cv_x_v)))))
                    (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_dest_Op_dest_Cons (cv_x_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_x_v))
    (cv_if (cv_lt (cv.Num 7) (cv_fst cv_x_v))
      (cv_if (cv_lt (cv.Num 8) (cv_fst cv_x_v))
        (cv_if (cv_lt (cv.Num 9) (cv_fst cv_x_v))
          (let cv0 := cv_clos_op_dest_Cons (cv_fst (cv_snd (cv_snd cv_x_v)));
          cv_if (cv_ispair cv0) (cv.Pair (cv.Num 1) (cv.Pair (cv_snd cv0) (cv_snd (cv_snd (cv_snd cv_x_v)))))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)
theorem cv_dest_Op_dest_Cons_le (v : cv) : cvp (cv_dest_Op_dest_Cons v) = 1 → sizeOf (cv_snd (cv_snd (cv_dest_Op_dest_Cons v))) < sizeOf v := by cv_le [cv_dest_Op_dest_Cons]

/- HOL4: (∀cv_x.
     cv_cons_measure_alt cv_x =
     (let
        cv0 = cv_dest_Op_dest_Cons cv_x
      in
        cv_if (cv_ispair cv0)
          (cv_if (cv_ispair (cv_snd cv0))
             (cv_add (cv_add (cv_cons_measures_alt (cv_snd (cv_snd cv0))) (cv_LENGTH (cv_snd (cv_snd cv0)))) (cv$Num 1))
             (cv$Num 0)) (cv$Num 0))) ∧
  ∀cv_v.
    cv_cons_measures_alt cv_v =
    cv_if (cv_ispair cv_v) (cv_add (cv_cons_measure_alt (cv_fst cv_v)) (cv_cons_measures_alt (cv_snd cv_v))) (cv$Num 0) -/
mutual
def cv_cons_measure_alt (cv_x : cv) : cv :=
  let cv0 := cv_dest_Op_dest_Cons cv_x;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_snd cv0))
      (cv_add (cv_add (cv_cons_measures_alt (cv_snd (cv_snd cv0))) (cv_LENGTH (cv_snd (cv_snd cv0)))) (cv.Num 1))
      (cv.Num 0))
    (cv.Num 0)
def cv_cons_measures_alt (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_add (cv_cons_measure_alt (cv_fst cv_v)) (cv_cons_measures_alt (cv_snd cv_v))) (cv.Num 0)
end

/- HOL4: ∀cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam_____ cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_add
               (cv_add (cv_add (cv$Num 1) (cv_cons_measure_alt (cv_fst (cv_fst cv_x_v))))
                  (cv_cons_measure_alt (cv_snd (cv_fst cv_x_v))))
               (cv_if
                  (cv_lt (cv_cons_measure_alt (cv_fst (cv_fst cv_x_v))) (cv_cons_measure_alt (cv_snd (cv_fst cv_x_v))))
                  (cv$Num 1) (cv$Num 0))) (cv$Num 0)) (cv_MAP_lam_pair_CASE_lam_lam_____ (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam_____ (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_add
          (cv_add (cv_add (cv.Num 1) (cv_cons_measure_alt (cv_fst (cv_fst cv_x_v))))
            (cv_cons_measure_alt (cv_snd (cv_fst cv_x_v))))
          (cv_if (cv_lt (cv_cons_measure_alt (cv_fst (cv_fst cv_x_v))) (cv_cons_measure_alt (cv_snd (cv_fst cv_x_v))))
            (cv.Num 1) (cv.Num 0)))
        (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam_____ (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_i cv_xs.
    cv_flat_pattern_enc_num_to_name_aux cv_i cv_xs =
    cv_if (cv_lt cv_i (cv$Num 90)) (cv$Pair (cv$Num 46) (cv$Pair (cv$Num 46) (cv$Pair (cv_add cv_i (cv$Num 35)) cv_xs)))
      (cv_flat_pattern_enc_num_to_name_aux (cv_sub cv_i (cv$Num 90)) (cv$Pair (cv$Num 125) cv_xs)) -/
def cv_flat_pattern_enc_num_to_name_aux (cv_i : cv) (cv_xs : cv) : cv :=
  cv_if (cv_lt cv_i (cv.Num 90)) (cv.Pair (cv.Num 46) (cv.Pair (cv.Num 46) (cv.Pair (cv_add cv_i (cv.Num 35)) cv_xs)))
    (cv_flat_pattern_enc_num_to_name_aux (cv_sub cv_i (cv.Num 90)) (cv.Pair (cv.Num 125) cv_xs))

/- HOL4: ∀cv_i. cv_flat_pattern_enc_num_to_name cv_i = cv$Pair (cv$Num 0) (cv_flat_pattern_enc_num_to_name_aux cv_i (cv$Num 0)) -/
def cv_flat_pattern_enc_num_to_name (cv_i : cv) : cv :=
  cv.Pair (cv.Num 0) (cv_flat_pattern_enc_num_to_name_aux cv_i (cv.Num 0))

/- HOL4: ∀cv_y_v2 cv_y_v1 cv_x_v.
    cv_MAP_lam_LET_lam_LET_lam_____FS cv_x_v cv_y_v2 cv_y_v1 =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (let
            cv0 = cv_add (cv_add cv_y_v2 (cv$Num 1)) (cv_fst (cv_fst cv_x_v));
            cv1 = cv_flat_pattern_enc_num_to_name cv0
          in
            cv$Pair (cv$Pair (cv_fst (cv_fst cv_x_v)) cv1)
              (cv$Pair (cv_snd (cv_fst cv_x_v)) (cv$Pair cv0 (cv$Pair (cv$Num 4) (cv$Pair cv_y_v1 cv1)))))
         (cv_MAP_lam_LET_lam_LET_lam_____FS (cv_snd cv_x_v) cv_y_v2 cv_y_v1)) (cv$Num 0) -/
def cv_MAP_lam_LET_lam_LET_lam_____FS (cv_x_v : cv) (cv_y_v2 : cv) (cv_y_v1 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (let cv0 := cv_add (cv_add cv_y_v2 (cv.Num 1)) (cv_fst (cv_fst cv_x_v));
      let cv1 := cv_flat_pattern_enc_num_to_name cv0;
      cv.Pair (cv.Pair (cv_fst (cv_fst cv_x_v)) cv1)
        (cv.Pair (cv_snd (cv_fst cv_x_v)) (cv.Pair cv0 (cv.Pair (cv.Num 4) (cv.Pair cv_y_v1 cv1)))))
      (cv_MAP_lam_LET_lam_LET_lam_____FS (cv_snd cv_x_v) cv_y_v2 cv_y_v1))
    (cv.Num 0)

/- HOL4: ∀cv_x cv_y.
    cv_flat_to_clos_join_strings cv_x cv_y =
    cv_if (cv_lt (cv$Num 0) (cv_mlstring_strlen cv_x))
      (cv_mlstring_concat
         (cv$Pair cv_x (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 95) (cv$Num 0))) (cv$Pair cv_y (cv$Num 0))))) cv_y -/
def cv_flat_to_clos_join_strings (cv_x : cv) (cv_y : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_mlstring_strlen cv_x))
    (cv_mlstring_concat
      (cv.Pair cv_x (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 95) (cv.Num 0))) (cv.Pair cv_y (cv.Num 0)))))
    cv_y

/- HOL4: ∀cv_y_v0 cv_x_v.
    cv_MAP_lam_join_strings_FST cv_x_v cv_y_v0 =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_flat_to_clos_join_strings cv_y_v0 (cv_fst (cv_fst cv_x_v)))
         (cv_MAP_lam_join_strings_FST (cv_snd cv_x_v) cv_y_v0)) (cv$Num 0) -/
def cv_MAP_lam_join_strings_FST (cv_x_v : cv) (cv_y_v0 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv_flat_to_clos_join_strings cv_y_v0 (cv_fst (cv_fst cv_x_v)))
      (cv_MAP_lam_join_strings_FST (cv_snd cv_x_v) cv_y_v0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_lam___Local_None cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Pair (cv_fst cv_x_v) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv_fst cv_x_v))))
         (cv_MAP_lam___Local_None (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_lam___Local_None (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Pair (cv_fst cv_x_v) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv_fst cv_x_v))))
      (cv_MAP_lam___Local_None (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: from_source_to_flat_source_to_flat_glob_info NoInfo = cv$Num 0 ∧
  (∀v0. from_source_to_flat_source_to_flat_glob_info (InfoLit v0) = cv$Pair (cv$Num 1) (from_ast_ast_lit v0)) ∧
  ∀v0 v1.
    from_source_to_flat_source_to_flat_glob_info (InfoPrim v0 v1) =
    cv$Pair (cv$Num 2) (cv$Pair (cv$Num v0) (from_ast_ast_op v1)) -/
def from_source_to_flat_source_to_flat_glob_info : glob_info → cv
  | NoInfo => cv.Num 0
  | InfoLit v0 => cv.Pair (cv.Num 1) (from_ast_ast_lit v0)
  | InfoPrim v0 v1 => cv.Pair (cv.Num 2) (cv.Pair (cv.Num v0) (from_ast_ast_op v1))

/- HOL4: (∀v0 v1 v2.
     from_source_to_flat_source_to_flat_var_name (Glob v0 v1 v2) =
     cv$Pair (cv$Num 0)
       (cv$Pair (from_backend_common_backend_common_tra v0)
          (cv$Pair (cv$Num v1) (from_source_to_flat_source_to_flat_glob_info v2)))) ∧
  ∀v0 v1.
    from_source_to_flat_source_to_flat_var_name (Local v0 v1) =
    cv$Pair (cv$Num 1) (cv$Pair (from_backend_common_backend_common_tra v0) (from_mlstring_mlstring_mlstring v1)) -/
def from_source_to_flat_source_to_flat_var_name : var_name → cv
  | Glob v0 v1 v2 =>
    cv.Pair (cv.Num 0)
      (cv.Pair (from_backend_common_backend_common_tra v0)
        (cv.Pair (cv.Num v1) (from_source_to_flat_source_to_flat_glob_info v2)))
  | Local v0 v1 =>
    cv.Pair (cv.Num 1) (cv.Pair (from_backend_common_backend_common_tra v0) (from_mlstring_mlstring_mlstring v1))

/- HOL4: ∀cv_n.
    cv_clos_to_bvl_mk_const cv_n =
    cv$Pair (cv$Num 8) (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) cv_n)) (cv$Num 0)) -/
def cv_clos_to_bvl_mk_const (cv_n : cv) : cv :=
  cv.Pair (cv.Num 8) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) cv_n)) (cv.Num 0))

/- HOL4: ∀cv_x_v.
    cv_MAP_K_mk_const_0 cv_x_v =
    cv_if (cv_ispair cv_x_v) (cv$Pair (cv_clos_to_bvl_mk_const (cv$Num 0)) (cv_MAP_K_mk_const_0 (cv_snd cv_x_v)))
      (cv$Num 0) -/
def cv_MAP_K_mk_const_0 (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv.Pair (cv_clos_to_bvl_mk_const (cv.Num 0)) (cv_MAP_K_mk_const_0 (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_GrabLine_display_to_str_tr cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Pair (cv$Num 2) (cv_fst cv_x_v)) (cv_MAP_GrabLine_display_to_str_tr (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_GrabLine_display_to_str_tr (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Pair (cv.Num 2) (cv_fst cv_x_v)) (cv_MAP_GrabLine_display_to_str_tr (cv_snd cv_x_v))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_bvi_let_delete_var cv_v =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v)) (cv$Pair (cv$Num 9) (cv_snd cv_v))
               (cv$Pair (cv$Num 8)
                  (cv$Pair (cv_fst (cv_snd cv_v))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
            (cv$Pair (cv$Num 7) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
            (cv$Pair (cv$Num 6) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
            (cv$Pair (cv$Num 5)
               (cv$Pair (cv_fst (cv_snd cv_v))
                  (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                     (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) (cv$Pair (cv$Num 4) (cv_snd cv_v))
               (cv$Pair (cv$Num 3) (cv_snd cv_v)))
            (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
            (cv_if (cv_ispair cv_v)
               (cv$Pair (cv$Num 7) (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0))) (cv$Num 0)))) -/
def cv_bvi_let_delete_var (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 8) (cv_fst cv_v)) (cv.Pair (cv.Num 9) (cv_snd cv_v))
          (cv.Pair (cv.Num 8)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
        (cv.Pair (cv.Num 7) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
        (cv.Pair (cv.Num 6) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
        (cv.Pair (cv.Num 5)
          (cv.Pair (cv_fst (cv_snd cv_v))
            (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v)) (cv.Pair (cv.Num 4) (cv_snd cv_v)) (cv.Pair (cv.Num 3) (cv_snd cv_v)))
        (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
        (cv_if (cv_ispair cv_v)
          (cv.Pair (cv.Num 7) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0))) (cv.Num 0))))

/- HOL4: ∀cv_x_v.
    cv_MAP_delete_var_1 cv_x_v =
    cv_if (cv_ispair cv_x_v) (cv$Pair (cv_bvi_let_delete_var (cv_fst cv_x_v)) (cv_MAP_delete_var_1 (cv_snd cv_x_v)))
      (cv$Num 0) -/
def cv_MAP_delete_var_1 (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv.Pair (cv_bvi_let_delete_var (cv_fst cv_x_v)) (cv_MAP_delete_var_1 (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_i. cv_presLang_int_to_display cv_i = cv$Pair (cv$Num 1) (cv_mlint_toString cv_i) -/
def cv_presLang_int_to_display (cv_i : cv) : cv := cv.Pair (cv.Num 1) (cv_mlint_toString cv_i)

/- HOL4: ∀cv_v.
    cv_presLang_const_part_to_display cv_v =
    cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 0)
               (cv$Pair
                  (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 87) (cv$Pair (cv$Num 54) (cv$Pair (cv$Num 52) (cv$Num 0)))))
                  (cv$Pair (cv_presLang_word_to_display (cv_snd cv_v)) (cv$Num 0)))))
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 0)
               (cv$Pair
                  (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 83) (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 114) (cv$Num 0)))))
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
                  (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 73) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 116) (cv$Num 0)))))
                  (cv$Pair (cv_presLang_int_to_display (cv_snd cv_v)) (cv$Num 0)))))
         (cv_if (cv_ispair cv_v)
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 0)
                  (cv$Pair
                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 67) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 110) (cv$Num 0)))))
                     (cv$Pair (cv_presLang_num_to_display (cv_fst (cv_snd cv_v)))
                        (cv$Pair (cv$Pair (cv$Num 2) (cv_MAP_num_to_display (cv_snd (cv_snd cv_v)))) (cv$Num 0))))))
            (cv$Num 0))) -/
def cv_presLang_const_part_to_display (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 87) (cv.Pair (cv.Num 54) (cv.Pair (cv.Num 52) (cv.Num 0)))))
            (cv.Pair (cv_presLang_word_to_display (cv_snd cv_v)) (cv.Num 0)))))
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 83) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 114) (cv.Num 0)))))
            (cv.Pair
              (cv.Pair (cv.Num 1)
                (cv_mlstring_concat
                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 34) (cv.Num 0)))
                    (cv.Pair (cv_snd cv_v)
                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 34) (cv.Num 0))) (cv.Num 0))))))
              (cv.Num 0))))))
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 73) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 116) (cv.Num 0)))))
            (cv.Pair (cv_presLang_int_to_display (cv_snd cv_v)) (cv.Num 0)))))
      (cv_if (cv_ispair cv_v)
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 67) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 110) (cv.Num 0)))))
              (cv.Pair (cv_presLang_num_to_display (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv.Pair (cv.Num 2) (cv_MAP_num_to_display (cv_snd (cv_snd cv_v)))) (cv.Num 0))))))
        (cv.Num 0)))

/- HOL4: ∀cv_x_v.
    cv_MAP_const_part_to_display cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_presLang_const_part_to_display (cv_fst cv_x_v)) (cv_MAP_const_part_to_display (cv_snd cv_x_v)))
      (cv$Num 0) -/
def cv_MAP_const_part_to_display (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv_presLang_const_part_to_display (cv_fst cv_x_v)) (cv_MAP_const_part_to_display (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_y_v cv_x_v.
    cv_FILTER_lam_IS_SOME_lookup_FST_ cv_x_v cv_y_v =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_ispair (cv_lookup (cv_fst (cv_snd (cv_snd (cv_fst cv_x_v)))) (cv_fst cv_y_v)))
         (cv$Pair (cv_fst cv_x_v) (cv_FILTER_lam_IS_SOME_lookup_FST_ (cv_snd cv_x_v) cv_y_v))
         (cv_FILTER_lam_IS_SOME_lookup_FST_ (cv_snd cv_x_v) cv_y_v)) (cv$Num 0) -/
def cv_FILTER_lam_IS_SOME_lookup_FST_ (cv_x_v : cv) (cv_y_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_ispair (cv_lookup (cv_fst (cv_snd (cv_snd (cv_fst cv_x_v)))) (cv_fst cv_y_v)))
      (cv.Pair (cv_fst cv_x_v) (cv_FILTER_lam_IS_SOME_lookup_FST_ (cv_snd cv_x_v) cv_y_v))
      (cv_FILTER_lam_IS_SOME_lookup_FST_ (cv_snd cv_x_v) cv_y_v))
    (cv.Num 0)

/- HOL4: ∀cv_y_v2 cv_y_v1 cv_x_v cv_x_e.
    cv_FOLDR_lam_lam_Let_SOME_SND_FST cv_x_v cv_x_e cv_y_v2 cv_y_v1 =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 9)
         (cv$Pair cv_y_v1
            (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_fst cv_x_v))))
               (cv$Pair
                  (cv$Pair (cv$Num 6)
                     (cv$Pair cv_y_v1
                        (cv$Pair (cv$Pair (cv$Num 6) (cv_fst (cv_fst (cv_fst cv_x_v)))) (cv$Pair cv_y_v2 (cv$Num 0)))))
                  (cv_FOLDR_lam_lam_Let_SOME_SND_FST (cv_snd cv_x_v) cv_x_e cv_y_v2 cv_y_v1))))) cv_x_e -/
def cv_FOLDR_lam_lam_Let_SOME_SND_FST (cv_x_v : cv) (cv_x_e : cv) (cv_y_v2 : cv) (cv_y_v1 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 9)
      (cv.Pair cv_y_v1
        (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_fst cv_x_v))))
          (cv.Pair
            (cv.Pair (cv.Num 6)
              (cv.Pair cv_y_v1
                (cv.Pair (cv.Pair (cv.Num 6) (cv_fst (cv_fst (cv_fst cv_x_v)))) (cv.Pair cv_y_v2 (cv.Num 0)))))
            (cv_FOLDR_lam_lam_Let_SOME_SND_FST (cv_snd cv_x_v) cv_x_e cv_y_v2 cv_y_v1)))))
    cv_x_e

/- HOL4: ∀cv_v cv_n.
    cv_misc_enumerate cv_n cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair (cv$Pair cv_n (cv_fst cv_v)) (cv_misc_enumerate (cv_add cv_n (cv$Num 1)) (cv_snd cv_v))) (cv$Num 0) -/
def cv_misc_enumerate (cv_n : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv.Pair (cv.Pair cv_n (cv_fst cv_v)) (cv_misc_enumerate (cv_add cv_n (cv.Num 1)) (cv_snd cv_v))) (cv.Num 0)

/- HOL4: ∀cv_v2 cv_v1 cv_v0 cv_v cv_exp.
    cv_compile_pat_bindings_clocked cv_v0 cv_v1 cv_v2 cv_v cv_exp =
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
                    (cv_if (cv_ispair (cv_fst (cv_fst (cv_snd cv0))))
                       (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_fst (cv_snd cv0)))))
                          (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst (cv_fst (cv_snd cv0)))))
                             (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_fst (cv_fst (cv_snd cv0)))))
                                (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv0))))
                                   (let
                                      cv2 = cv_flat_pattern_enc_num_to_name (cv_add cv_v2 (cv$Num 1));
                                      cv3 =
                                        cv_compile_pat_bindings_clocked cv1 cv_v1 (cv_add cv_v2 (cv$Num 2))
                                          (cv$Pair
                                             (cv$Pair (cv_snd (cv_fst (cv_fst (cv_snd cv0))))
                                                (cv$Pair (cv_add cv_v2 (cv$Num 1))
                                                   (cv$Pair (cv$Num 4) (cv$Pair cv_v1 cv2)))) (cv_snd (cv_snd cv0)))
                                          cv_exp
                                    in
                                      cv$Pair
                                        (cv_insert (cv_fst (cv_snd (cv_fst (cv_snd cv0)))) (cv$Num 0) (cv_fst cv3))
                                        (cv$Pair (cv$Num 9)
                                           (cv$Pair cv_v1
                                              (cv$Pair (cv$Pair (cv$Num 1) cv2)
                                                 (cv$Pair
                                                    (cv$Pair (cv$Num 6)
                                                       (cv$Pair cv_v1
                                                          (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 0))
                                                             (cv$Pair (cv_snd (cv_snd (cv_fst (cv_snd cv0)))) (cv$Num 0)))))
                                                    (cv_snd cv3)))))) (cv$Num 0))
                                (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv0))))
                                   (let
                                      cv2 = cv_flat_pattern_enc_num_to_name (cv_add cv_v2 (cv$Num 1));
                                      cv3 =
                                        cv_compile_pat_bindings_clocked cv1 cv_v1 (cv_add cv_v2 (cv$Num 2))
                                          (cv$Pair
                                             (cv$Pair (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd cv0)))))
                                                (cv$Pair (cv_add cv_v2 (cv$Num 1))
                                                   (cv$Pair (cv$Num 4) (cv$Pair cv_v1 cv2)))) (cv_snd (cv_snd cv0)))
                                          cv_exp
                                    in
                                      cv$Pair
                                        (cv_insert (cv_fst (cv_snd (cv_fst (cv_snd cv0)))) (cv$Num 0) (cv_fst cv3))
                                        (cv$Pair (cv$Num 9)
                                           (cv$Pair cv_v1
                                              (cv$Pair
                                                 (cv$Pair (cv$Num 1) (cv_snd (cv_snd (cv_fst (cv_fst (cv_snd cv0))))))
                                                 (cv$Pair (cv_snd (cv_snd (cv_fst (cv_snd cv0))))
                                                    (cv$Pair (cv$Num 9)
                                                       (cv$Pair cv_v1
                                                          (cv$Pair (cv$Pair (cv$Num 1) cv2)
                                                             (cv$Pair
                                                                (cv$Pair (cv$Num 4)
                                                                   (cv$Pair cv_v1
                                                                      (cv_snd (cv_snd (cv_fst (cv_fst (cv_snd cv0)))))))
                                                                (cv_snd cv3)))))))))) (cv$Num 0)))
                             (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv0))))
                                (let
                                   cv2 =
                                     cv_MAP_lam_LET_lam_LET_lam_____FS
                                       (cv_misc_enumerate (cv$Num 0) (cv_snd (cv_snd (cv_fst (cv_fst (cv_snd cv0))))))
                                       cv_v2 cv_v1;
                                   cv3 =
                                     cv_compile_pat_bindings_clocked cv1 cv_v1
                                       (cv_add (cv_add cv_v2 (cv$Num 2))
                                          (cv_LENGTH (cv_snd (cv_snd (cv_fst (cv_fst (cv_snd cv0)))))))
                                       (cv_APPEND (cv_map_snd cv2) (cv_snd (cv_snd cv0))) cv_exp;
                                   cv4 = cv_FILTER_lam_IS_SOME_lookup_FST_ cv2 cv3;
                                   cv5 =
                                     cv_FOLDR_lam_lam_Let_SOME_SND_FST cv4 (cv_snd cv3)
                                       (cv_snd (cv_snd (cv_fst (cv_snd cv0)))) cv_v1;
                                   cv6 =
                                     cv_if (cv_NULL cv4) (cv_fst cv3)
                                       (cv_insert (cv_fst (cv_snd (cv_fst (cv_snd cv0)))) (cv$Num 0) (cv_fst cv3))
                                 in
                                   cv$Pair cv6 cv5) (cv$Num 0)))
                          (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_fst (cv_snd cv0)))))
                             (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv0))))
                                (cv_compile_pat_bindings_clocked cv1 cv_v1 cv_v2 (cv_snd (cv_snd cv0)) cv_exp)
                                (cv$Num 0))
                             (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv0))))
                                (let
                                   cv2 = cv_compile_pat_bindings_clocked cv1 cv_v1 cv_v2 (cv_snd (cv_snd cv0)) cv_exp
                                 in
                                   cv$Pair (cv_insert (cv_fst (cv_snd (cv_fst (cv_snd cv0)))) (cv$Num 0) (cv_fst cv2))
                                     (cv$Pair (cv$Num 9)
                                        (cv$Pair cv_v1
                                           (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_fst (cv_snd cv0)))))
                                              (cv$Pair (cv_snd (cv_snd (cv_fst (cv_snd cv0)))) (cv_snd cv2))))))
                                (cv$Num 0))))
                       (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv0))))
                          (cv_compile_pat_bindings_clocked cv1 cv_v1 cv_v2 (cv_snd (cv_snd cv0)) cv_exp) (cv$Num 0)))
                    (cv$Num 0)) (cv$Pair (cv$Num 0) cv_exp)) (cv$Pair (cv$Num 0) cv_exp)) (cv$Num 0)) -/
def cv_compile_pat_bindings_clocked (cv_v0 : cv) (cv_v1 : cv) (cv_v2 : cv) (cv_v : cv) (cv_exp : cv) : cv :=
  let cv0 := cv.Pair cv_v0 cv_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv0))
      (let cv1 := cv_sub (cv_fst cv0) (cv.Num 1);
      cv_if (cv_ispair (cv_snd cv0))
        (cv_if (cv_ispair (cv_fst (cv_snd cv0)))
          (cv_if (cv_ispair (cv_fst (cv_fst (cv_snd cv0))))
            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_fst (cv_snd cv0)))))
              (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_fst (cv_snd cv0)))))
                (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_fst (cv_fst (cv_snd cv0)))))
                  (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv0))))
                    (let cv2 := cv_flat_pattern_enc_num_to_name (cv_add cv_v2 (cv.Num 1));
                    let cv3 :=
                      cv_compile_pat_bindings_clocked cv1 cv_v1 (cv_add cv_v2 (cv.Num 2))
                        (cv.Pair
                          (cv.Pair (cv_snd (cv_fst (cv_fst (cv_snd cv0))))
                            (cv.Pair (cv_add cv_v2 (cv.Num 1)) (cv.Pair (cv.Num 4) (cv.Pair cv_v1 cv2))))
                          (cv_snd (cv_snd cv0)))
                        cv_exp;
                    cv.Pair (cv_insert (cv_fst (cv_snd (cv_fst (cv_snd cv0)))) (cv.Num 0) (cv_fst cv3))
                      (cv.Pair (cv.Num 9)
                        (cv.Pair cv_v1
                          (cv.Pair (cv.Pair (cv.Num 1) cv2)
                            (cv.Pair
                              (cv.Pair (cv.Num 6)
                                (cv.Pair cv_v1
                                  (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 0))
                                    (cv.Pair (cv_snd (cv_snd (cv_fst (cv_snd cv0)))) (cv.Num 0)))))
                              (cv_snd cv3))))))
                    (cv.Num 0))
                  (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv0))))
                    (let cv2 := cv_flat_pattern_enc_num_to_name (cv_add cv_v2 (cv.Num 1));
                    let cv3 :=
                      cv_compile_pat_bindings_clocked cv1 cv_v1 (cv_add cv_v2 (cv.Num 2))
                        (cv.Pair
                          (cv.Pair (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd cv0)))))
                            (cv.Pair (cv_add cv_v2 (cv.Num 1)) (cv.Pair (cv.Num 4) (cv.Pair cv_v1 cv2))))
                          (cv_snd (cv_snd cv0)))
                        cv_exp;
                    cv.Pair (cv_insert (cv_fst (cv_snd (cv_fst (cv_snd cv0)))) (cv.Num 0) (cv_fst cv3))
                      (cv.Pair (cv.Num 9)
                        (cv.Pair cv_v1
                          (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_snd (cv_fst (cv_fst (cv_snd cv0))))))
                            (cv.Pair (cv_snd (cv_snd (cv_fst (cv_snd cv0))))
                              (cv.Pair (cv.Num 9)
                                (cv.Pair cv_v1
                                  (cv.Pair (cv.Pair (cv.Num 1) cv2)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 4)
                                        (cv.Pair cv_v1 (cv_snd (cv_snd (cv_fst (cv_fst (cv_snd cv0)))))))
                                      (cv_snd cv3))))))))))
                    (cv.Num 0)))
                (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv0))))
                  (let cv2 :=
                    cv_MAP_lam_LET_lam_LET_lam_____FS
                      (cv_misc_enumerate (cv.Num 0) (cv_snd (cv_snd (cv_fst (cv_fst (cv_snd cv0)))))) cv_v2 cv_v1;
                  let cv3 :=
                    cv_compile_pat_bindings_clocked cv1 cv_v1
                      (cv_add (cv_add cv_v2 (cv.Num 2)) (cv_LENGTH (cv_snd (cv_snd (cv_fst (cv_fst (cv_snd cv0)))))))
                      (cv_APPEND (cv_map_snd cv2) (cv_snd (cv_snd cv0))) cv_exp;
                  let cv4 := cv_FILTER_lam_IS_SOME_lookup_FST_ cv2 cv3;
                  let cv5 :=
                    cv_FOLDR_lam_lam_Let_SOME_SND_FST cv4 (cv_snd cv3) (cv_snd (cv_snd (cv_fst (cv_snd cv0)))) cv_v1;
                  let cv6 :=
                    cv_if (cv_NULL cv4) (cv_fst cv3)
                      (cv_insert (cv_fst (cv_snd (cv_fst (cv_snd cv0)))) (cv.Num 0) (cv_fst cv3));
                  cv.Pair cv6 cv5)
                  (cv.Num 0)))
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_fst (cv_snd cv0)))))
                (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv0))))
                  (cv_compile_pat_bindings_clocked cv1 cv_v1 cv_v2 (cv_snd (cv_snd cv0)) cv_exp) (cv.Num 0))
                (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv0))))
                  (let cv2 := cv_compile_pat_bindings_clocked cv1 cv_v1 cv_v2 (cv_snd (cv_snd cv0)) cv_exp;
                  cv.Pair (cv_insert (cv_fst (cv_snd (cv_fst (cv_snd cv0)))) (cv.Num 0) (cv_fst cv2))
                    (cv.Pair (cv.Num 9)
                      (cv.Pair cv_v1
                        (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_fst (cv_snd cv0)))))
                          (cv.Pair (cv_snd (cv_snd (cv_fst (cv_snd cv0)))) (cv_snd cv2))))))
                  (cv.Num 0))))
            (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv0))))
              (cv_compile_pat_bindings_clocked cv1 cv_v1 cv_v2 (cv_snd (cv_snd cv0)) cv_exp) (cv.Num 0)))
          (cv.Num 0))
        (cv.Pair (cv.Num 0) cv_exp))
      (cv.Pair (cv.Num 0) cv_exp))
    (cv.Num 0)

/- HOL4: ∀cv_t cv_i cv_m cv_exp.
    cv_flat_pattern_compile_pat_bindings cv_t cv_i cv_m cv_exp =
    cv_compile_pat_bindings_clocked (cv_add (cv_SUM (cv_MAP_o_pat_size_FST cv_m)) (cv_LENGTH cv_m)) cv_t cv_i cv_m
      cv_exp -/
def cv_flat_pattern_compile_pat_bindings (cv_t : cv) (cv_i : cv) (cv_m : cv) (cv_exp : cv) : cv :=
  cv_compile_pat_bindings_clocked (cv_add (cv_SUM (cv_MAP_o_pat_size_FST cv_m)) (cv_LENGTH cv_m)) cv_t cv_i cv_m cv_exp

/- HOL4: ∀cv_t cv_i cv_v cv_v0.
    cv_flat_pattern_compile_pat_rhs cv_t cv_i cv_v cv_v0 =
    cv_if (cv_ispair cv_v0)
      (cv_snd
         (cv_flat_pattern_compile_pat_bindings cv_t (cv_add cv_i (cv$Num 1))
            (cv$Pair (cv$Pair (cv_fst cv_v0) (cv$Pair cv_i cv_v)) (cv$Num 0)) (cv_snd cv_v0))) (cv$Num 0) -/
def cv_flat_pattern_compile_pat_rhs (cv_t : cv) (cv_i : cv) (cv_v : cv) (cv_v0 : cv) : cv :=
  cv_if (cv_ispair cv_v0)
    (cv_snd
      (cv_flat_pattern_compile_pat_bindings cv_t (cv_add cv_i (cv.Num 1))
        (cv.Pair (cv.Pair (cv_fst cv_v0) (cv.Pair cv_i cv_v)) (cv.Num 0)) (cv_snd cv_v0)))
    (cv.Num 0)

/- HOL4: ∀cv_y_v cv_y_t cv_y_i cv_x_v.
    cv_MAP_compile_pat_rhs cv_x_v cv_y_v cv_y_i cv_y_t =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_flat_pattern_compile_pat_rhs cv_y_t cv_y_i cv_y_v (cv_fst cv_x_v))
         (cv_MAP_compile_pat_rhs (cv_snd cv_x_v) cv_y_v cv_y_i cv_y_t)) (cv$Num 0) -/
def cv_MAP_compile_pat_rhs (cv_x_v : cv) (cv_y_v : cv) (cv_y_i : cv) (cv_y_t : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv_flat_pattern_compile_pat_rhs cv_y_t cv_y_i cv_y_v (cv_fst cv_x_v))
      (cv_MAP_compile_pat_rhs (cv_snd cv_x_v) cv_y_v cv_y_i cv_y_t))
    (cv.Num 0)

/- HOL4: ∀cv_prog.
    cv_bvi_to_data_optimise cv_prog =
    cv_data_space_compile (cv_data_simp_simp (cv_fst (cv_data_live_compile cv_prog (cv$Num 0))) (cv$Num 0)) -/
def cv_bvi_to_data_optimise (cv_prog : cv) : cv :=
  cv_data_space_compile (cv_data_simp_simp (cv_fst (cv_data_live_compile cv_prog (cv.Num 0))) (cv.Num 0))

/- HOL4: ∀cv_arg_count cv_exp.
    cv_bvi_to_data_compile_exp cv_arg_count cv_exp =
    cv_bvi_to_data_optimise
      (cv_fst
         (cv_bvi_to_data_compile_sing cv_arg_count (cv_count_loop cv_arg_count (cv$Num 0)) (cv$Num 1) (cv$Num 0) cv_exp)) -/
def cv_bvi_to_data_compile_exp (cv_arg_count : cv) (cv_exp : cv) : cv :=
  cv_bvi_to_data_optimise
    (cv_fst
      (cv_bvi_to_data_compile_sing cv_arg_count (cv_count_loop cv_arg_count (cv.Num 0)) (cv.Num 1) (cv.Num 0) cv_exp))

/- HOL4: ∀cv_v.
    cv_bvi_to_data_compile_part cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
            (cv$Pair (cv_fst cv_v)
               (cv$Pair (cv_fst (cv_snd cv_v))
                  (cv$Pair (cv_bvi_to_data_compile_exp (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v))))
                     (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_bvi_to_data_compile_part (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
        (cv.Pair (cv_fst cv_v)
          (cv.Pair (cv_fst (cv_snd cv_v))
            (cv.Pair (cv_bvi_to_data_compile_exp (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v))))
              (cv_snd (cv_snd (cv_snd cv_v))))))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_compile_part cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_bvi_to_data_compile_part (cv_fst cv_x_v)) (cv_MAP_compile_part (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_compile_part (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv.Pair (cv_bvi_to_data_compile_part (cv_fst cv_x_v)) (cv_MAP_compile_part (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_EXISTS_lam_pair_CASE_lam_lam_p cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv_if
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_x_v))))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst cv_x_v)))))
                     (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv_x_v))))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
         (cv$Num 1) (cv_EXISTS_lam_pair_CASE_lam_lam_p (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_EXISTS_lam_pair_CASE_lam_lam_p (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_x_v))))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst cv_x_v)))))
              (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv_x_v))))) (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 1) (cv_EXISTS_lam_pair_CASE_lam_lam_p (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_t cv_e cv_p cv_q.
    cv_flatLang_SmartIf cv_t cv_e cv_p cv_q =
    cv_if (cv_lt (cv$Num 5) (cv_fst cv_e)) (cv$Pair (cv$Num 7) (cv$Pair cv_t (cv$Pair cv_e (cv$Pair cv_p cv_q))))
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_e))
         (cv_if (cv_lt (cv$Num 3) (cv_fst cv_e)) (cv$Pair (cv$Num 7) (cv$Pair cv_t (cv$Pair cv_e (cv$Pair cv_p cv_q))))
            (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_e))))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_e))))
                  (cv$Pair (cv$Num 7) (cv$Pair cv_t (cv$Pair cv_e (cv$Pair cv_p cv_q))))
                  (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd (cv_snd cv_e)))))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_e))))))
                        (cv_if (cv_eq (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_e)))))) (cv$Num 0))
                           (cv_if (cv_eq (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_e))))) (cv$Num 1)) cv_p
                              (cv_if (cv_eq (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_e))))) (cv$Num 0)) cv_q
                                 (cv$Pair (cv$Num 7) (cv$Pair cv_t (cv$Pair cv_e (cv$Pair cv_p cv_q))))))
                           (cv$Pair (cv$Num 7) (cv$Pair cv_t (cv$Pair cv_e (cv$Pair cv_p cv_q)))))
                        (cv$Pair (cv$Num 7) (cv$Pair cv_t (cv$Pair cv_e (cv$Pair cv_p cv_q))))) (cv$Num 0)))
               (cv$Pair (cv$Num 7) (cv$Pair cv_t (cv$Pair cv_e (cv$Pair cv_p cv_q))))))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_e)) (cv$Pair (cv$Num 7) (cv$Pair cv_t (cv$Pair cv_e (cv$Pair cv_p cv_q))))
            (cv_if (cv_ispair cv_e) (cv$Pair (cv$Num 7) (cv$Pair cv_t (cv$Pair cv_e (cv$Pair cv_p cv_q)))) (cv$Num 0)))) -/
def cv_flatLang_SmartIf (cv_t : cv) (cv_e : cv) (cv_p : cv) (cv_q : cv) : cv :=
  cv_if (cv_lt (cv.Num 5) (cv_fst cv_e)) (cv.Pair (cv.Num 7) (cv.Pair cv_t (cv.Pair cv_e (cv.Pair cv_p cv_q))))
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_e))
      (cv_if (cv_lt (cv.Num 3) (cv_fst cv_e)) (cv.Pair (cv.Num 7) (cv.Pair cv_t (cv.Pair cv_e (cv.Pair cv_p cv_q))))
        (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_e))))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_e))))
            (cv.Pair (cv.Num 7) (cv.Pair cv_t (cv.Pair cv_e (cv.Pair cv_p cv_q))))
            (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd (cv_snd cv_e)))))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_e))))))
                (cv_if (cv_eq (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_e)))))) (cv.Num 0))
                  (cv_if (cv_eq (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_e))))) (cv.Num 1)) cv_p
                    (cv_if (cv_eq (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_e))))) (cv.Num 0)) cv_q
                      (cv.Pair (cv.Num 7) (cv.Pair cv_t (cv.Pair cv_e (cv.Pair cv_p cv_q))))))
                  (cv.Pair (cv.Num 7) (cv.Pair cv_t (cv.Pair cv_e (cv.Pair cv_p cv_q)))))
                (cv.Pair (cv.Num 7) (cv.Pair cv_t (cv.Pair cv_e (cv.Pair cv_p cv_q)))))
              (cv.Num 0)))
          (cv.Pair (cv.Num 7) (cv.Pair cv_t (cv.Pair cv_e (cv.Pair cv_p cv_q))))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_e)) (cv.Pair (cv.Num 7) (cv.Pair cv_t (cv.Pair cv_e (cv.Pair cv_p cv_q))))
        (cv_if (cv_ispair cv_e) (cv.Pair (cv.Num 7) (cv.Pair cv_t (cv.Pair cv_e (cv.Pair cv_p cv_q)))) (cv.Num 0))))

/- HOL4: (∀cv_v.
     cv_flatLang_pat_bindings cv_v =
     cv_if (cv_ispair cv_v)
       (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv_flatLang_pat_bindings (cv_snd cv_v))
                (cv_APPEND (cv_flatLang_pat_bindings (cv_fst (cv_snd cv_v))) (cv$Pair (cv_snd (cv_snd cv_v)) (cv$Num 0))))
             (cv_flatLang_pats_bindings (cv_snd (cv_snd cv_v))))
          (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv$Num 0) (cv$Pair (cv_snd cv_v) (cv$Num 0)))) (cv$Num 0)) ∧
  ∀cv_v.
    cv_flatLang_pats_bindings cv_v =
    cv_if (cv_ispair cv_v)
      (cv_APPEND (cv_flatLang_pats_bindings (cv_snd cv_v)) (cv_flatLang_pat_bindings (cv_fst cv_v))) (cv$Num 0) -/
mutual
def cv_flatLang_pat_bindings (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv_flatLang_pat_bindings (cv_snd cv_v))
          (cv_APPEND (cv_flatLang_pat_bindings (cv_fst (cv_snd cv_v))) (cv.Pair (cv_snd (cv_snd cv_v)) (cv.Num 0))))
        (cv_flatLang_pats_bindings (cv_snd (cv_snd cv_v))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv.Num 0) (cv.Pair (cv_snd cv_v) (cv.Num 0))))
    (cv.Num 0)
def cv_flatLang_pats_bindings (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_APPEND (cv_flatLang_pats_bindings (cv_snd cv_v)) (cv_flatLang_pat_bindings (cv_fst cv_v)))
    (cv.Num 0)
end

/- HOL4: ∀cv_t cv_b.
    cv_flatLang_Bool cv_t cv_b =
    cv$Pair (cv$Num 3)
      (cv$Pair cv_t
         (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv_backend_common_bool_to_tag cv_b) (cv$Pair (cv$Num 1) (cv$Num 0))))
            (cv$Num 0))) -/
def cv_flatLang_Bool (cv_t : cv) (cv_b : cv) : cv :=
  cv.Pair (cv.Num 3)
    (cv.Pair cv_t
      (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv_backend_common_bool_to_tag cv_b) (cv.Pair (cv.Num 1) (cv.Num 0))))
        (cv.Num 0)))

/- HOL4: ∀cv_t cv_v cv_v0.
    cv_flat_pattern_decode_pos cv_t cv_v cv_v0 =
    cv_if (cv_ispair cv_v0)
      (cv_flat_pattern_decode_pos cv_t
         (cv$Pair (cv$Num 6) (cv$Pair cv_t (cv$Pair (cv$Pair (cv$Num 6) (cv_fst cv_v0)) (cv$Pair cv_v (cv$Num 0)))))
         (cv_snd cv_v0)) cv_v -/
def cv_flat_pattern_decode_pos (cv_t : cv) (cv_v : cv) (cv_v0 : cv) : cv :=
  cv_if (cv_ispair cv_v0)
    (cv_flat_pattern_decode_pos cv_t
      (cv.Pair (cv.Num 6) (cv.Pair cv_t (cv.Pair (cv.Pair (cv.Num 6) (cv_fst cv_v0)) (cv.Pair cv_v (cv.Num 0)))))
      (cv_snd cv_v0))
    cv_v

/- HOL4: ∀cv_t cv_v0 cv_v.
    cv_flat_pattern_decode_test cv_t cv_v0 cv_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_v0))
      (cv$Pair (cv$Num 6)
         (cv$Pair cv_t
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 4))
               (cv$Pair cv_v (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair cv_t (cv_snd cv_v0))) (cv$Num 0))))))
      (cv_if (cv_ispair cv_v0)
         (cv$Pair (cv$Num 6)
            (cv$Pair cv_t
               (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv_fst (cv_snd cv_v0)) (cv_snd (cv_snd cv_v0))))
                  (cv$Pair cv_v (cv$Num 0))))) (cv$Num 0)) -/
def cv_flat_pattern_decode_test (cv_t : cv) (cv_v0 : cv) (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_v0))
    (cv.Pair (cv.Num 6)
      (cv.Pair cv_t
        (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 4))
          (cv.Pair cv_v (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair cv_t (cv_snd cv_v0))) (cv.Num 0))))))
    (cv_if (cv_ispair cv_v0)
      (cv.Pair (cv.Num 6)
        (cv.Pair cv_t
          (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd cv_v0)) (cv_snd (cv_snd cv_v0))))
            (cv.Pair cv_v (cv.Num 0)))))
      (cv.Num 0))

/- HOL4: ∀cv_v0 cv_v cv_t.
    cv_flat_pattern_decode_guard cv_t cv_v cv_v0 =
    cv_if (cv_ispair cv_v0)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v0))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v0))
            (cv_flatLang_SmartIf cv_t (cv_flat_pattern_decode_guard cv_t cv_v (cv_fst (cv_snd cv_v0)))
               (cv_flatLang_Bool cv_t (cv$Num 1)) (cv_flat_pattern_decode_guard cv_t cv_v (cv_snd (cv_snd cv_v0))))
            (cv_flatLang_SmartIf cv_t (cv_flat_pattern_decode_guard cv_t cv_v (cv_fst (cv_snd cv_v0)))
               (cv_flat_pattern_decode_guard cv_t cv_v (cv_snd (cv_snd cv_v0))) (cv_flatLang_Bool cv_t (cv$Num 0))))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v0))
            (cv$Pair (cv$Num 6)
               (cv$Pair cv_t
                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 4))
                     (cv$Pair (cv_flat_pattern_decode_guard cv_t cv_v (cv_snd cv_v0))
                        (cv$Pair (cv_flatLang_Bool cv_t (cv$Num 0)) (cv$Num 0))))))
            (cv_flat_pattern_decode_test cv_t (cv_snd (cv_snd cv_v0))
               (cv_flat_pattern_decode_pos cv_t cv_v (cv_fst (cv_snd cv_v0)))))) (cv_flatLang_Bool cv_t (cv$Num 1)) -/
def cv_flat_pattern_decode_guard (cv_t : cv) (cv_v : cv) (cv_v0 : cv) : cv :=
  cv_if (cv_ispair cv_v0)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v0))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v0))
        (cv_flatLang_SmartIf cv_t (cv_flat_pattern_decode_guard cv_t cv_v (cv_fst (cv_snd cv_v0)))
          (cv_flatLang_Bool cv_t (cv.Num 1)) (cv_flat_pattern_decode_guard cv_t cv_v (cv_snd (cv_snd cv_v0))))
        (cv_flatLang_SmartIf cv_t (cv_flat_pattern_decode_guard cv_t cv_v (cv_fst (cv_snd cv_v0)))
          (cv_flat_pattern_decode_guard cv_t cv_v (cv_snd (cv_snd cv_v0))) (cv_flatLang_Bool cv_t (cv.Num 0))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v0))
        (cv.Pair (cv.Num 6)
          (cv.Pair cv_t
            (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 4))
              (cv.Pair (cv_flat_pattern_decode_guard cv_t cv_v (cv_snd cv_v0))
                (cv.Pair (cv_flatLang_Bool cv_t (cv.Num 0)) (cv.Num 0))))))
        (cv_flat_pattern_decode_test cv_t (cv_snd (cv_snd cv_v0))
          (cv_flat_pattern_decode_pos cv_t cv_v (cv_fst (cv_snd cv_v0))))))
    (cv_flatLang_Bool cv_t (cv.Num 1))

/- HOL4: ∀cv_v.
    cv_flat_pattern_simp_guard cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (let
               cv0 = cv_flat_pattern_simp_guard (cv_fst (cv_snd cv_v));
               cv1 = cv_flat_pattern_simp_guard (cv_snd (cv_snd cv_v))
             in
               cv_if (cv_if (cv_eq cv0 (cv$Num 4)) (cv$Num 1) (cv_eq cv1 (cv$Num 4))) (cv$Num 4)
                 (cv_if (cv_eq cv0 (cv$Pair (cv$Num 1) (cv$Num 4))) cv1
                    (cv_if (cv_eq cv1 (cv$Pair (cv$Num 1) (cv$Num 4))) cv0 (cv$Pair (cv$Num 3) (cv$Pair cv0 cv1)))))
            (let
               cv0 = cv_flat_pattern_simp_guard (cv_fst (cv_snd cv_v));
               cv1 = cv_flat_pattern_simp_guard (cv_snd (cv_snd cv_v))
             in
               cv_if
                 (cv_if (cv_eq cv0 (cv$Pair (cv$Num 1) (cv$Num 4))) (cv$Num 1)
                    (cv_eq cv1 (cv$Pair (cv$Num 1) (cv$Num 4)))) (cv$Pair (cv$Num 1) (cv$Num 4))
                 (cv_if (cv_eq cv0 (cv$Num 4)) cv1
                    (cv_if (cv_eq cv1 (cv$Num 4)) cv0 (cv$Pair (cv$Num 2) (cv$Pair cv0 cv1))))))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
            (let
               cv0 = cv_flat_pattern_simp_guard (cv_snd cv_v)
             in
               cv_if (cv_ispair cv0)
                 (cv_if (cv_lt (cv$Num 1) (cv_fst cv0)) (cv$Pair (cv$Num 1) cv0)
                    (cv_if (cv_lt (cv$Num 0) (cv_fst cv0))
                       (cv_if (cv_ispair (cv_snd cv0))
                          (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv0)))
                             (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv0)))
                                (cv$Pair (cv$Num 3)
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0)))))
                                (cv$Pair (cv$Num 2)
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0))))))
                             (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv0))) (cv$Pair (cv$Num 1) (cv_snd (cv_snd cv0)))
                                (cv$Pair (cv$Num 0)
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0))))))) (cv$Num 4))
                       (cv$Pair (cv$Num 1) cv0))) (cv$Pair (cv$Num 1) cv0))
            (cv$Pair (cv$Num 0) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))) (cv$Num 4) -/
def cv_flat_pattern_simp_guard (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (let cv0 := cv_flat_pattern_simp_guard (cv_fst (cv_snd cv_v));
        let cv1 := cv_flat_pattern_simp_guard (cv_snd (cv_snd cv_v));
        cv_if (cv_if (cv_eq cv0 (cv.Num 4)) (cv.Num 1) (cv_eq cv1 (cv.Num 4))) (cv.Num 4)
          (cv_if (cv_eq cv0 (cv.Pair (cv.Num 1) (cv.Num 4))) cv1
            (cv_if (cv_eq cv1 (cv.Pair (cv.Num 1) (cv.Num 4))) cv0 (cv.Pair (cv.Num 3) (cv.Pair cv0 cv1)))))
        (let cv0 := cv_flat_pattern_simp_guard (cv_fst (cv_snd cv_v));
        let cv1 := cv_flat_pattern_simp_guard (cv_snd (cv_snd cv_v));
        cv_if (cv_if (cv_eq cv0 (cv.Pair (cv.Num 1) (cv.Num 4))) (cv.Num 1) (cv_eq cv1 (cv.Pair (cv.Num 1) (cv.Num 4))))
          (cv.Pair (cv.Num 1) (cv.Num 4))
          (cv_if (cv_eq cv0 (cv.Num 4)) cv1 (cv_if (cv_eq cv1 (cv.Num 4)) cv0 (cv.Pair (cv.Num 2) (cv.Pair cv0 cv1))))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (let cv0 := cv_flat_pattern_simp_guard (cv_snd cv_v);
        cv_if (cv_ispair cv0)
          (cv_if (cv_lt (cv.Num 1) (cv_fst cv0)) (cv.Pair (cv.Num 1) cv0)
            (cv_if (cv_lt (cv.Num 0) (cv_fst cv0))
              (cv_if (cv_ispair (cv_snd cv0))
                (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv0)))
                  (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv0)))
                    (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0)))))
                    (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0))))))
                  (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv0))) (cv.Pair (cv.Num 1) (cv_snd (cv_snd cv0)))
                    (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0)))))))
                (cv.Num 4))
              (cv.Pair (cv.Num 1) cv0)))
          (cv.Pair (cv.Num 1) cv0))
        (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
    (cv.Num 4)

/- HOL4: ∀cv_v0 cv_v cv_t cv_df cv_br_spt.
    cv_flat_pattern_decode_dtree cv_t cv_br_spt cv_v cv_df cv_v0 =
    cv_if (cv_ispair cv_v0)
      (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v0))
         (let
            cv0 = cv_flat_pattern_simp_guard (cv_fst (cv_snd cv_v0));
            cv1 = cv_flat_pattern_decode_dtree cv_t cv_br_spt cv_v cv_df (cv_fst (cv_snd (cv_snd cv_v0)));
            cv2 = cv_flat_pattern_decode_dtree cv_t cv_br_spt cv_v cv_df (cv_snd (cv_snd (cv_snd cv_v0)))
          in
            cv_if (cv_eq cv0 (cv$Num 4)) cv1
              (cv_if (cv_eq cv0 (cv$Pair (cv$Num 1) (cv$Num 4))) cv2
                 (cv_flatLang_SmartIf cv_t (cv_flat_pattern_decode_guard cv_t cv_v cv0) cv1 cv2)))
         (let cv0 = cv_lookup (cv_snd cv_v0) cv_br_spt in cv_if (cv_ispair cv0) (cv_snd cv0) cv_df))
      (cv_if (cv_lt (cv$Num 1) cv_v0)
         (cv$Pair (cv$Num 4)
            (cv$Pair cv_t
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 105)
                     (cv$Pair (cv$Num 109)
                        (cv$Pair (cv$Num 112)
                           (cv$Pair (cv$Num 111)
                              (cv$Pair (cv$Num 115)
                                 (cv$Pair (cv$Num 115)
                                    (cv$Pair (cv$Num 105)
                                       (cv$Pair (cv$Num 98)
                                          (cv$Pair (cv$Num 108)
                                             (cv$Pair (cv$Num 101)
                                                (cv$Pair (cv$Num 45)
                                                   (cv$Pair (cv$Num 99)
                                                      (cv$Pair (cv$Num 97)
                                                         (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 101) (cv$Num 0)))))))))))))))))))
         cv_df) -/
def cv_flat_pattern_decode_dtree (cv_t : cv) (cv_br_spt : cv) (cv_v : cv) (cv_df : cv) (cv_v0 : cv) : cv :=
  cv_if (cv_ispair cv_v0)
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v0))
      (let cv0 := cv_flat_pattern_simp_guard (cv_fst (cv_snd cv_v0));
      let cv1 := cv_flat_pattern_decode_dtree cv_t cv_br_spt cv_v cv_df (cv_fst (cv_snd (cv_snd cv_v0)));
      let cv2 := cv_flat_pattern_decode_dtree cv_t cv_br_spt cv_v cv_df (cv_snd (cv_snd (cv_snd cv_v0)));
      cv_if (cv_eq cv0 (cv.Num 4)) cv1
        (cv_if (cv_eq cv0 (cv.Pair (cv.Num 1) (cv.Num 4))) cv2
          (cv_flatLang_SmartIf cv_t (cv_flat_pattern_decode_guard cv_t cv_v cv0) cv1 cv2)))
      (let cv0 := cv_lookup (cv_snd cv_v0) cv_br_spt;
      cv_if (cv_ispair cv0) (cv_snd cv0) cv_df))
    (cv_if (cv_lt (cv.Num 1) cv_v0)
      (cv.Pair (cv.Num 4)
        (cv.Pair cv_t
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 105)
              (cv.Pair (cv.Num 109)
                (cv.Pair (cv.Num 112)
                  (cv.Pair (cv.Num 111)
                    (cv.Pair (cv.Num 115)
                      (cv.Pair (cv.Num 115)
                        (cv.Pair (cv.Num 105)
                          (cv.Pair (cv.Num 98)
                            (cv.Pair (cv.Num 108)
                              (cv.Pair (cv.Num 101)
                                (cv.Pair (cv.Num 45)
                                  (cv.Pair (cv.Num 99)
                                    (cv.Pair (cv.Num 97)
                                      (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 101) (cv.Num 0)))))))))))))))))))
      cv_df)

/- HOL4: ∀cv_y_v1 cv_y_t cv_x_v cv_x_i.
    cv_list_mapi_0_lam_lam___App_El_C cv_x_v cv_y_v1 cv_y_t cv_x_i =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv$Pair (cv_fst cv_x_v)
            (cv$Pair (cv$Num 6) (cv$Pair cv_y_t (cv$Pair (cv$Pair (cv$Num 6) cv_x_i) (cv$Pair cv_y_v1 (cv$Num 0))))))
         (cv_list_mapi_0_lam_lam___App_El_C (cv_snd cv_x_v) cv_y_v1 cv_y_t (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_list_mapi_0_lam_lam___App_El_C (cv_x_v : cv) (cv_y_v1 : cv) (cv_y_t : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv.Pair (cv_fst cv_x_v)
        (cv.Pair (cv.Num 6) (cv.Pair cv_y_t (cv.Pair (cv.Pair (cv.Num 6) cv_x_i) (cv.Pair cv_y_v1 (cv.Num 0))))))
      (cv_list_mapi_0_lam_lam___App_El_C (cv_snd cv_x_v) cv_y_v1 cv_y_t (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_v0 cv_v cv_t.
    cv_naive_pattern_match_clocked cv_v0 cv_t cv_v =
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
                    (cv_if (cv_ispair (cv_fst (cv_fst (cv_snd cv0))))
                       (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_fst (cv_snd cv0)))))
                          (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst (cv_fst (cv_snd cv0)))))
                             (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_fst (cv_fst (cv_snd cv0)))))
                                (cv_naive_pattern_match_clocked cv1 cv_t
                                   (cv$Pair
                                      (cv$Pair (cv_snd (cv_fst (cv_fst (cv_snd cv0))))
                                         (cv$Pair (cv$Num 6)
                                            (cv$Pair cv_t
                                               (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 0))
                                                  (cv$Pair (cv_snd (cv_fst (cv_snd cv0))) (cv$Num 0))))))
                                      (cv_snd (cv_snd cv0))))
                                (cv_naive_pattern_match_clocked cv1 cv_t
                                   (cv$Pair
                                      (cv$Pair (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd cv0)))))
                                         (cv_snd (cv_fst (cv_snd cv0)))) (cv_snd (cv_snd cv0)))))
                             (cv_if (cv_ispair (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd cv0))))))
                                (cv_flatLang_SmartIf cv_t
                                   (cv$Pair (cv$Num 6)
                                      (cv$Pair cv_t
                                         (cv$Pair
                                            (cv$Pair (cv$Num 4)
                                               (cv$Pair
                                                  (cv_flatLang_encode_ctor_tag
                                                     (cv_fst (cv_snd (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd cv0)))))))
                                                     (cv_OPTION_MAP_FST_SND
                                                        (cv_snd
                                                           (cv_snd (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd cv0)))))))))
                                                  (cv_LENGTH (cv_snd (cv_snd (cv_fst (cv_fst (cv_snd cv0))))))))
                                            (cv$Pair (cv_snd (cv_fst (cv_snd cv0))) (cv$Num 0)))))
                                   (cv_naive_pattern_match_clocked cv1 cv_t
                                      (cv_APPEND
                                         (cv_list_mapi_0_lam_lam___App_El_C
                                            (cv_snd (cv_snd (cv_fst (cv_fst (cv_snd cv0)))))
                                            (cv_snd (cv_fst (cv_snd cv0))) cv_t (cv$Num 0)) (cv_snd (cv_snd cv0))))
                                   (cv_flatLang_Bool cv_t (cv$Num 0)))
                                (cv_naive_pattern_match_clocked cv1 cv_t
                                   (cv_APPEND
                                      (cv_list_mapi_0_lam_lam___App_El_C
                                         (cv_snd (cv_snd (cv_fst (cv_fst (cv_snd cv0))))) (cv_snd (cv_fst (cv_snd cv0)))
                                         cv_t (cv$Num 0)) (cv_snd (cv_snd cv0))))))
                          (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_fst (cv_snd cv0)))))
                             (cv_flatLang_SmartIf cv_t
                                (cv$Pair (cv$Num 6)
                                   (cv$Pair cv_t
                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 4))
                                         (cv$Pair (cv_snd (cv_fst (cv_snd cv0)))
                                            (cv$Pair
                                               (cv$Pair (cv$Num 2)
                                                  (cv$Pair cv_t (cv_snd (cv_fst (cv_fst (cv_snd cv0)))))) (cv$Num 0))))))
                                (cv_naive_pattern_match_clocked cv1 cv_t (cv_snd (cv_snd cv0)))
                                (cv_flatLang_Bool cv_t (cv$Num 0)))
                             (cv_naive_pattern_match_clocked cv1 cv_t (cv_snd (cv_snd cv0)))))
                       (cv_naive_pattern_match_clocked cv1 cv_t (cv_snd (cv_snd cv0)))) (cv$Num 0))
                 (cv_flatLang_Bool cv_t (cv$Num 1))) (cv_flatLang_Bool cv_t (cv$Num 1))) (cv$Num 0)) -/
def cv_naive_pattern_match_clocked (cv_v0 : cv) (cv_t : cv) (cv_v : cv) : cv :=
  let cv0 := cv.Pair cv_v0 cv_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv0))
      (let cv1 := cv_sub (cv_fst cv0) (cv.Num 1);
      cv_if (cv_ispair (cv_snd cv0))
        (cv_if (cv_ispair (cv_fst (cv_snd cv0)))
          (cv_if (cv_ispair (cv_fst (cv_fst (cv_snd cv0))))
            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_fst (cv_snd cv0)))))
              (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_fst (cv_snd cv0)))))
                (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_fst (cv_fst (cv_snd cv0)))))
                  (cv_naive_pattern_match_clocked cv1 cv_t
                    (cv.Pair
                      (cv.Pair (cv_snd (cv_fst (cv_fst (cv_snd cv0))))
                        (cv.Pair (cv.Num 6)
                          (cv.Pair cv_t
                            (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 0))
                              (cv.Pair (cv_snd (cv_fst (cv_snd cv0))) (cv.Num 0))))))
                      (cv_snd (cv_snd cv0))))
                  (cv_naive_pattern_match_clocked cv1 cv_t
                    (cv.Pair (cv.Pair (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd cv0))))) (cv_snd (cv_fst (cv_snd cv0))))
                      (cv_snd (cv_snd cv0)))))
                (cv_if (cv_ispair (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd cv0))))))
                  (cv_flatLang_SmartIf cv_t
                    (cv.Pair (cv.Num 6)
                      (cv.Pair cv_t
                        (cv.Pair
                          (cv.Pair (cv.Num 4)
                            (cv.Pair
                              (cv_flatLang_encode_ctor_tag
                                (cv_fst (cv_snd (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd cv0)))))))
                                (cv_OPTION_MAP_FST_SND
                                  (cv_snd (cv_snd (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd cv0)))))))))
                              (cv_LENGTH (cv_snd (cv_snd (cv_fst (cv_fst (cv_snd cv0))))))))
                          (cv.Pair (cv_snd (cv_fst (cv_snd cv0))) (cv.Num 0)))))
                    (cv_naive_pattern_match_clocked cv1 cv_t
                      (cv_APPEND
                        (cv_list_mapi_0_lam_lam___App_El_C (cv_snd (cv_snd (cv_fst (cv_fst (cv_snd cv0)))))
                          (cv_snd (cv_fst (cv_snd cv0))) cv_t (cv.Num 0))
                        (cv_snd (cv_snd cv0))))
                    (cv_flatLang_Bool cv_t (cv.Num 0)))
                  (cv_naive_pattern_match_clocked cv1 cv_t
                    (cv_APPEND
                      (cv_list_mapi_0_lam_lam___App_El_C (cv_snd (cv_snd (cv_fst (cv_fst (cv_snd cv0)))))
                        (cv_snd (cv_fst (cv_snd cv0))) cv_t (cv.Num 0))
                      (cv_snd (cv_snd cv0))))))
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_fst (cv_snd cv0)))))
                (cv_flatLang_SmartIf cv_t
                  (cv.Pair (cv.Num 6)
                    (cv.Pair cv_t
                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 4))
                        (cv.Pair (cv_snd (cv_fst (cv_snd cv0)))
                          (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair cv_t (cv_snd (cv_fst (cv_fst (cv_snd cv0))))))
                            (cv.Num 0))))))
                  (cv_naive_pattern_match_clocked cv1 cv_t (cv_snd (cv_snd cv0))) (cv_flatLang_Bool cv_t (cv.Num 0)))
                (cv_naive_pattern_match_clocked cv1 cv_t (cv_snd (cv_snd cv0)))))
            (cv_naive_pattern_match_clocked cv1 cv_t (cv_snd (cv_snd cv0))))
          (cv.Num 0))
        (cv_flatLang_Bool cv_t (cv.Num 1)))
      (cv_flatLang_Bool cv_t (cv.Num 1)))
    (cv.Num 0)

/- HOL4: ∀cv_t cv_xs.
    cv_flat_pattern_naive_pattern_match cv_t cv_xs =
    cv_naive_pattern_match_clocked (cv_add (cv_SUM (cv_MAP_o_pat_size_FST_1 cv_xs)) (cv_LENGTH cv_xs)) cv_t cv_xs -/
def cv_flat_pattern_naive_pattern_match (cv_t : cv) (cv_xs : cv) : cv :=
  cv_naive_pattern_match_clocked (cv_add (cv_SUM (cv_MAP_o_pat_size_FST_1 cv_xs)) (cv_LENGTH cv_xs)) cv_t cv_xs

/- HOL4: ∀cv_v0 cv_v cv_t cv_dflt_x.
    cv_flat_pattern_naive_pattern_matches cv_t cv_v cv_v0 cv_dflt_x =
    cv_if (cv_ispair cv_v0)
      (cv_if (cv_ispair (cv_fst cv_v0))
         (cv_flatLang_SmartIf cv_t
            (cv_flat_pattern_naive_pattern_match cv_t (cv$Pair (cv$Pair (cv_fst (cv_fst cv_v0)) cv_v) (cv$Num 0)))
            (cv_snd (cv_fst cv_v0)) (cv_flat_pattern_naive_pattern_matches cv_t cv_v (cv_snd cv_v0) cv_dflt_x))
         (cv$Num 0)) cv_dflt_x -/
def cv_flat_pattern_naive_pattern_matches (cv_t : cv) (cv_v : cv) (cv_v0 : cv) (cv_dflt_x : cv) : cv :=
  cv_if (cv_ispair cv_v0)
    (cv_if (cv_ispair (cv_fst cv_v0))
      (cv_flatLang_SmartIf cv_t
        (cv_flat_pattern_naive_pattern_match cv_t (cv.Pair (cv.Pair (cv_fst (cv_fst cv_v0)) cv_v) (cv.Num 0)))
        (cv_snd (cv_fst cv_v0)) (cv_flat_pattern_naive_pattern_matches cv_t cv_v (cv_snd cv_v0) cv_dflt_x))
      (cv.Num 0))
    cv_dflt_x

/- HOL4: (∀cv_v.
     cv_encode_pat_alt cv_v =
     cv_if (cv_ispair cv_v)
       (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv$Pair (cv$Num 4) (cv_encode_pat_alt (cv_snd cv_v)))
                (cv_encode_pat_alt (cv_fst (cv_snd cv_v))))
             (cv$Pair (cv$Num 1)
                (cv$Pair
                   (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                      (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
                         (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                               (cv$Pair (cv$Num 1)
                                  (cv$Pair
                                     (cv_flatLang_encode_ctor_tag (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                        (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))))
                                     (cv$Pair (cv$Num 1)
                                        (cv_MAP_lam_pair_CASE_lam_lam___en
                                           (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                           (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))))) (cv$Num 0))
                            (cv$Pair (cv$Num 1)
                               (cv$Pair
                                  (cv_flatLang_encode_ctor_tag (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) (cv$Num 0))
                                  (cv$Num 0)))) (cv$Num 0)) (cv$Num 0)) (cv_encode_pats_alt (cv_snd (cv_snd cv_v))))))
          (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv$Pair (cv$Num 3) (cv_snd cv_v)) (cv$Num 0))) (cv$Num 0)) ∧
  ∀cv_v.
    cv_encode_pats_alt cv_v =
    cv_if (cv_ispair cv_v) (cv$Pair (cv_encode_pat_alt (cv_fst cv_v)) (cv_encode_pats_alt (cv_snd cv_v))) (cv$Num 0) -/
mutual
def cv_encode_pat_alt (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv.Pair (cv.Num 4) (cv_encode_pat_alt (cv_snd cv_v)))
          (cv_encode_pat_alt (cv_fst (cv_snd cv_v))))
        (cv.Pair (cv.Num 1)
          (cv.Pair
            (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
              (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
                (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                    (cv.Pair (cv.Num 1)
                      (cv.Pair
                        (cv_flatLang_encode_ctor_tag (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                          (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))))
                        (cv.Pair (cv.Num 1)
                          (cv_MAP_lam_pair_CASE_lam_lam___en (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))))))
                    (cv.Num 0))
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv_flatLang_encode_ctor_tag (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) (cv.Num 0))
                      (cv.Num 0))))
                (cv.Num 0))
              (cv.Num 0))
            (cv_encode_pats_alt (cv_snd (cv_snd cv_v))))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv.Pair (cv.Num 3) (cv_snd cv_v)) (cv.Num 0)))
    (cv.Num 0)
def cv_encode_pats_alt (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv.Pair (cv_encode_pat_alt (cv_fst cv_v)) (cv_encode_pats_alt (cv_snd cv_v))) (cv.Num 0)
end

/- HOL4: ∀cv_p. cv_flat_pattern_encode_pat cv_p = cv_encode_pat_alt cv_p -/
def cv_flat_pattern_encode_pat (cv_p : cv) : cv := cv_encode_pat_alt cv_p

/- HOL4: ∀cv_x_v cv_x_i.
    cv_list_mapi_0_lam_lam_pair_CASE__1 cv_x_v cv_x_i =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v)) (cv$Pair (cv_flat_pattern_encode_pat (cv_fst (cv_fst cv_x_v))) cv_x_i)
            (cv$Num 0)) (cv_list_mapi_0_lam_lam_pair_CASE__1 (cv_snd cv_x_v) (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_list_mapi_0_lam_lam_pair_CASE__1 (cv_x_v : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v)) (cv.Pair (cv_flat_pattern_encode_pat (cv_fst (cv_fst cv_x_v))) cv_x_i)
        (cv.Num 0))
      (cv_list_mapi_0_lam_lam_pair_CASE__1 (cv_snd cv_x_v) (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_pattern_comp_insert_Any cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_ispair (cv_snd cv_v))
            (cv$Pair (cv$Pair (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v)))
               (cv_pattern_comp_insert_Any (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
            (cv$Pair (cv$Pair (cv$Num 0) (cv_snd (cv_fst cv_v))) (cv$Num 0))) (cv$Num 0)) (cv$Num 0) -/
def cv_pattern_comp_insert_Any (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv_if (cv_ispair (cv_snd cv_v))
        (cv.Pair (cv.Pair (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v)))
          (cv_pattern_comp_insert_Any (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
        (cv.Pair (cv.Pair (cv.Num 0) (cv_snd (cv_fst cv_v))) (cv.Num 0)))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_pattern_comp_is_Or_row cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst cv_v))) (cv$Num 0)
            (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst cv_v))) (cv$Num 1) (cv$Num 0))) (cv$Num 0)) (cv$Num 0) -/
def cv_pattern_comp_is_Or_row (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst cv_v))) (cv.Num 0)
        (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst cv_v))) (cv.Num 1) (cv.Num 0)))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_EXISTS_is_Or_row cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_pattern_comp_is_Or_row (cv_fst cv_x_v)) (cv$Num 1) (cv_EXISTS_is_Or_row (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_EXISTS_is_Or_row (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_pattern_comp_is_Or_row (cv_fst cv_x_v)) (cv.Num 1) (cv_EXISTS_is_Or_row (cv_snd cv_x_v))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_pattern_comp_is_const_row cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst cv_v))) (cv$Num 0)
            (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst cv_v))) (cv$Num 0) (cv_NULL (cv_snd (cv_snd (cv_fst cv_v))))))
         (cv$Num 0)) (cv$Num 0) -/
def cv_pattern_comp_is_const_row (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst cv_v))) (cv.Num 0)
        (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst cv_v))) (cv.Num 0) (cv_NULL (cv_snd (cv_snd (cv_fst cv_v))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_FILTER_is_const_row cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_pattern_comp_is_const_row (cv_fst cv_x_v))
         (cv$Pair (cv_fst cv_x_v) (cv_FILTER_is_const_row (cv_snd cv_x_v))) (cv_FILTER_is_const_row (cv_snd cv_x_v)))
      (cv$Num 0) -/
def cv_FILTER_is_const_row (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_pattern_comp_is_const_row (cv_fst cv_x_v))
      (cv.Pair (cv_fst cv_x_v) (cv_FILTER_is_const_row (cv_snd cv_x_v))) (cv_FILTER_is_const_row (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_FILTER_lam___is_const_row cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_sub (cv$Num 1) (cv_pattern_comp_is_const_row (cv_fst cv_x_v)))
         (cv$Pair (cv_fst cv_x_v) (cv_FILTER_lam___is_const_row (cv_snd cv_x_v)))
         (cv_FILTER_lam___is_const_row (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_FILTER_lam___is_const_row (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_sub (cv.Num 1) (cv_pattern_comp_is_const_row (cv_fst cv_x_v)))
      (cv.Pair (cv_fst cv_x_v) (cv_FILTER_lam___is_const_row (cv_snd cv_x_v)))
      (cv_FILTER_lam___is_const_row (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_pattern_comp_is_Any cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv_if (cv_pattern_comp_is_Any (cv_fst (cv_snd cv_v))) (cv$Num 1)
               (cv_pattern_comp_is_Any (cv_snd (cv_snd cv_v)))) (cv$Num 0))) (cv$Num 1) -/
def cv_pattern_comp_is_Any (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_pattern_comp_is_Any (cv_fst (cv_snd cv_v))) (cv.Num 1)
          (cv_pattern_comp_is_Any (cv_snd (cv_snd cv_v))))
        (cv.Num 0)))
    (cv.Num 1)

/- HOL4: ∀cv_v.
    cv_pattern_comp_take_until_Any cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_pattern_comp_is_Any (cv_fst (cv_fst cv_v)))
            (cv$Pair (cv$Pair (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v))) (cv$Num 0))
            (cv$Pair (cv$Pair (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v)))
               (cv_pattern_comp_take_until_Any (cv_snd cv_v)))) (cv$Num 0)) (cv$Num 0) -/
def cv_pattern_comp_take_until_Any (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv_if (cv_pattern_comp_is_Any (cv_fst (cv_fst cv_v)))
        (cv.Pair (cv.Pair (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v))) (cv.Num 0))
        (cv.Pair (cv.Pair (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v)))
          (cv_pattern_comp_take_until_Any (cv_snd cv_v))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_rows.
    cv_pattern_comp_move_const_up cv_rows =
    (let
       cv0 = cv_pattern_comp_take_until_Any cv_rows
     in
       cv_if (cv_if (cv_sub (cv$Num 1) (cv_lt (cv_LENGTH cv0) (cv$Num 5))) (cv$Num 1) (cv_EXISTS_is_Or_row cv0)) cv0
         (cv_APPEND (cv_FILTER_is_const_row cv0) (cv_FILTER_lam___is_const_row cv0))) -/
def cv_pattern_comp_move_const_up (cv_rows : cv) : cv :=
  let cv0 := cv_pattern_comp_take_until_Any cv_rows;
  cv_if (cv_if (cv_sub (cv.Num 1) (cv_lt (cv_LENGTH cv0) (cv.Num 5))) (cv.Num 1) (cv_EXISTS_is_Or_row cv0)) cv0
    (cv_APPEND (cv_FILTER_is_const_row cv0) (cv_FILTER_lam___is_const_row cv0))

/- HOL4: ∀cv_v. cv_pattern_comp_is_True cv_v = cv_if (cv_ispair cv_v) (cv$Num 0) (cv$Num 1) -/
def cv_pattern_comp_is_True (cv_v : cv) : cv := cv_if (cv_ispair cv_v) (cv.Num 0) (cv.Num 1)

/- HOL4: ∀cv_g cv_p cv_q.
    cv_pattern_comp_mk_If cv_g cv_p cv_q =
    cv_if (cv_pattern_comp_is_True cv_g) cv_p (cv$Pair (cv$Num 3) (cv$Pair cv_g (cv$Pair cv_p cv_q))) -/
def cv_pattern_comp_mk_If (cv_g : cv) (cv_p : cv) (cv_q : cv) : cv :=
  cv_if (cv_pattern_comp_is_True cv_g) cv_p (cv.Pair (cv.Num 3) (cv.Pair cv_g (cv.Pair cv_p cv_q)))

/- HOL4: ∀cv_v.
    cv_pattern_comp_get_pos cv_v =
    cv_if (cv_ispair cv_v) (cv$Pair (cv_fst cv_v) (cv_pattern_comp_get_pos (cv_snd cv_v))) (cv$Num 0) -/
def cv_pattern_comp_get_pos (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv.Pair (cv_fst cv_v) (cv_pattern_comp_get_pos (cv_snd cv_v))) (cv.Num 0)

/- HOL4: ∀cv_p cv_q.
    cv_pattern_comp_mk_Conj cv_p cv_q =
    cv_if (cv_pattern_comp_is_True cv_p) cv_q
      (cv_if (cv_pattern_comp_is_True cv_q) cv_p (cv$Pair (cv$Num 2) (cv$Pair cv_p cv_q))) -/
def cv_pattern_comp_mk_Conj (cv_p : cv) (cv_q : cv) : cv :=
  cv_if (cv_pattern_comp_is_True cv_p) cv_q
    (cv_if (cv_pattern_comp_is_True cv_q) cv_p (cv.Pair (cv.Num 2) (cv.Pair cv_p cv_q)))

/- HOL4: ∀cv_p cv_q.
    cv_pattern_comp_mk_Disj cv_p cv_q =
    cv_if (cv_if (cv_pattern_comp_is_True cv_p) (cv$Num 1) (cv_pattern_comp_is_True cv_q)) (cv$Num 4)
      (cv$Pair (cv$Num 3) (cv$Pair cv_p cv_q)) -/
def cv_pattern_comp_mk_Disj (cv_p : cv) (cv_q : cv) : cv :=
  cv_if (cv_if (cv_pattern_comp_is_True cv_p) (cv.Num 1) (cv_pattern_comp_is_True cv_q)) (cv.Num 4)
    (cv.Pair (cv.Num 3) (cv.Pair cv_p cv_q))

/- HOL4: (∀cv_v cv_l.
     cv_pattern_comp_pat_to_guard cv_l cv_v =
     cv_if (cv_ispair cv_v)
       (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) (cv_pattern_comp_pat_to_guard (cv$Pair (cv$Num 0) cv_l) (cv_snd cv_v))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv_pattern_comp_get_pos (cv_REVERSE cv_l)) (cv$Pair (cv$Num 1) (cv_snd cv_v)))))
          (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
             (cv_pattern_comp_mk_Disj (cv_pattern_comp_pat_to_guard cv_l (cv_fst (cv_snd cv_v)))
                (cv_pattern_comp_pat_to_guard cv_l (cv_snd (cv_snd cv_v))))
             (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
                   (cv_pattern_comp_mk_Conj
                      (cv$Pair (cv$Num 0)
                         (cv$Pair (cv_pattern_comp_get_pos (cv_REVERSE cv_l))
                            (cv$Pair (cv$Num 0)
                               (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) (cv_LENGTH (cv_snd (cv_snd cv_v)))))))
                      (cv_pattern_comp_pats_to_guard cv_l (cv$Num 0) (cv_snd (cv_snd cv_v)))) (cv$Num 0))
                (cv_pattern_comp_pats_to_guard cv_l (cv$Num 0) (cv_snd (cv_snd cv_v)))))) (cv$Num 4)) ∧
  ∀cv_v cv_l cv_k.
    cv_pattern_comp_pats_to_guard cv_l cv_k cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv_pattern_comp_mk_Conj (cv_pattern_comp_pat_to_guard (cv$Pair cv_k cv_l) (cv_fst cv_v))
            (cv_pattern_comp_pats_to_guard cv_l (cv_add cv_k (cv$Num 1))
               (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
         (cv_pattern_comp_pat_to_guard (cv$Pair cv_k cv_l) (cv_fst cv_v))) (cv$Num 4) -/
mutual
def cv_pattern_comp_pat_to_guard (cv_l : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v)) (cv_pattern_comp_pat_to_guard (cv.Pair (cv.Num 0) cv_l) (cv_snd cv_v))
        (cv.Pair (cv.Num 0) (cv.Pair (cv_pattern_comp_get_pos (cv_REVERSE cv_l)) (cv.Pair (cv.Num 1) (cv_snd cv_v)))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_pattern_comp_mk_Disj (cv_pattern_comp_pat_to_guard cv_l (cv_fst (cv_snd cv_v)))
          (cv_pattern_comp_pat_to_guard cv_l (cv_snd (cv_snd cv_v))))
        (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
          (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
            (cv_pattern_comp_mk_Conj
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv_pattern_comp_get_pos (cv_REVERSE cv_l))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) (cv_LENGTH (cv_snd (cv_snd cv_v)))))))
              (cv_pattern_comp_pats_to_guard cv_l (cv.Num 0) (cv_snd (cv_snd cv_v))))
            (cv.Num 0))
          (cv_pattern_comp_pats_to_guard cv_l (cv.Num 0) (cv_snd (cv_snd cv_v))))))
    (cv.Num 4)
def cv_pattern_comp_pats_to_guard (cv_l : cv) (cv_k : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv_pattern_comp_mk_Conj (cv_pattern_comp_pat_to_guard (cv.Pair cv_k cv_l) (cv_fst cv_v))
        (cv_pattern_comp_pats_to_guard cv_l (cv_add cv_k (cv.Num 1))
          (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
      (cv_pattern_comp_pat_to_guard (cv.Pair cv_k cv_l) (cv_fst cv_v)))
    (cv.Num 4)
end

/- HOL4: ∀cv_v.
    cv_pattern_comp_pats_to_code cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_pattern_comp_mk_If (cv_pattern_comp_pat_to_guard (cv$Num 0) (cv_fst (cv_fst cv_v)))
            (cv$Pair (cv$Num 0) (cv_snd (cv_fst cv_v))) (cv_pattern_comp_pats_to_code (cv_snd cv_v))) (cv$Num 0))
      (cv$Num 1) -/
def cv_pattern_comp_pats_to_code (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv_pattern_comp_mk_If (cv_pattern_comp_pat_to_guard (cv.Num 0) (cv_fst (cv_fst cv_v)))
        (cv.Pair (cv.Num 0) (cv_snd (cv_fst cv_v))) (cv_pattern_comp_pats_to_code (cv_snd cv_v)))
      (cv.Num 0))
    (cv.Num 1)

/- HOL4: ∀cv_ys cv_v.
    cv_pattern_exh_ctor_keep cv_v cv_ys =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_list_mem (cv_fst cv_v) cv_ys) (cv$Pair (cv_fst cv_v) (cv_pattern_exh_ctor_keep (cv_snd cv_v) cv_ys))
         (cv_pattern_exh_ctor_keep (cv_snd cv_v) cv_ys)) (cv$Num 0) -/
def cv_pattern_exh_ctor_keep (cv_v : cv) (cv_ys : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_list_mem (cv_fst cv_v) cv_ys) (cv.Pair (cv_fst cv_v) (cv_pattern_exh_ctor_keep (cv_snd cv_v) cv_ys))
      (cv_pattern_exh_ctor_keep (cv_snd cv_v) cv_ys))
    (cv.Num 0)

/- HOL4: ∀cv_v0 cv_v.
    cv_pattern_exh_ctor_inter cv_v0 cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_ispair (cv_snd cv0))
               (cv$Pair (cv$Num 1) (cv_pattern_exh_ctor_keep (cv_snd (cv_fst cv0)) (cv_snd (cv_snd cv0))))
               (cv$Pair (cv$Num 1) (cv_snd (cv_fst cv0)))) (cv_snd cv0)) (cv$Num 0)) -/
def cv_pattern_exh_ctor_inter (cv_v0 : cv) (cv_v : cv) : cv :=
  let cv0 := cv.Pair cv_v0 cv_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_fst cv0))
      (cv_if (cv_ispair (cv_snd cv0))
        (cv.Pair (cv.Num 1) (cv_pattern_exh_ctor_keep (cv_snd (cv_fst cv0)) (cv_snd (cv_snd cv0))))
        (cv.Pair (cv.Num 1) (cv_snd (cv_fst cv0))))
      (cv_snd cv0))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_pattern_exh_ctor_nub cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_list_mem (cv_fst cv_v) (cv_snd cv_v)) (cv_pattern_exh_ctor_nub (cv_snd cv_v))
         (cv$Pair (cv_fst cv_v) (cv_pattern_exh_ctor_nub (cv_snd cv_v)))) (cv$Num 0) -/
def cv_pattern_exh_ctor_nub (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_list_mem (cv_fst cv_v) (cv_snd cv_v)) (cv_pattern_exh_ctor_nub (cv_snd cv_v))
      (cv.Pair (cv_fst cv_v) (cv_pattern_exh_ctor_nub (cv_snd cv_v))))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_pattern_exh_tag_ctors cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v))))
            (cv_pattern_exh_tag_ctors (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0) -/
def cv_pattern_exh_tag_ctors (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v))))
        (cv_pattern_exh_tag_ctors (cv_snd cv_v)))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_pattern_exh_ctors_of cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 2) (cv$Num 0))) (cv$Num 0))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
               (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                     (cv$Pair (cv$Num 1)
                        (cv_pattern_exh_ctor_nub
                           (cv$Pair
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) (cv_LENGTH (cv_snd (cv_snd cv_v)))))
                              (cv_pattern_exh_tag_ctors (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))))) (cv$Num 0))
                  (cv$Num 0))
               (cv$Pair (cv$Num 1) (cv$Pair (cv$Pair (cv$Num 1) (cv_LENGTH (cv_snd (cv_snd cv_v)))) (cv$Num 0))))))
      (cv$Num 0) -/
def cv_pattern_exh_ctors_of (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 2) (cv.Num 0))) (cv.Num 0))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv.Num 0)
        (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
          (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
              (cv.Pair (cv.Num 1)
                (cv_pattern_exh_ctor_nub
                  (cv.Pair
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) (cv_LENGTH (cv_snd (cv_snd cv_v)))))
                    (cv_pattern_exh_tag_ctors (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 1) (cv_LENGTH (cv_snd (cv_snd cv_v)))) (cv.Num 0))))))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_pattern_exh_col_ctors cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_pattern_exh_ctor_inter (cv_pattern_exh_ctors_of (cv_fst (cv_fst cv_v)))
            (cv_pattern_exh_col_ctors (cv_snd cv_v))) (cv_pattern_exh_col_ctors (cv_snd cv_v))) (cv$Num 0) -/
def cv_pattern_exh_col_ctors (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv_pattern_exh_ctor_inter (cv_pattern_exh_ctors_of (cv_fst (cv_fst cv_v)))
        (cv_pattern_exh_col_ctors (cv_snd cv_v)))
      (cv_pattern_exh_col_ctors (cv_snd cv_v)))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_pattern_exh_default_row cv_v =
    cv_if (cv_ispair cv_v) (cv_if (cv_ispair (cv_fst cv_v)) (cv$Num 0) (cv$Pair (cv_snd cv_v) (cv$Num 0))) (cv$Num 0) -/
def cv_pattern_exh_default_row (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_if (cv_ispair (cv_fst cv_v)) (cv.Num 0) (cv.Pair (cv_snd cv_v) (cv.Num 0))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_pattern_exh_default_mat cv_v =
    cv_if (cv_ispair cv_v)
      (cv_APPEND (cv_pattern_exh_default_row (cv_fst cv_v)) (cv_pattern_exh_default_mat (cv_snd cv_v))) (cv$Num 0) -/
def cv_pattern_exh_default_mat (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_APPEND (cv_pattern_exh_default_row (cv_fst cv_v)) (cv_pattern_exh_default_mat (cv_snd cv_v))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_pattern_exh_anys cv_v =
    cv_if (cv_lt (cv$Num 0) cv_v) (let cv0 = cv_sub cv_v (cv$Num 1) in cv$Pair (cv$Num 0) (cv_pattern_exh_anys cv0))
      (cv$Num 0) -/
def cv_pattern_exh_anys (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_v)
    (let cv0 := cv_sub cv_v (cv.Num 1);
    cv.Pair (cv.Num 0) (cv_pattern_exh_anys cv0))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_pattern_exh_ctor_arity cv_v =
    cv_if (cv_ispair cv_v) (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv_snd cv_v) (cv_snd (cv_snd cv_v))) (cv$Num 1) -/
def cv_pattern_exh_ctor_arity (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv_snd cv_v) (cv_snd (cv_snd cv_v))) (cv.Num 1)

/- HOL4: ∀cv_c cv_v.
    cv_pattern_exh_spec_row cv_c cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst cv_v)))
            (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst cv_v)))
               (cv_if (cv_eq cv_c (cv$Num 2)) (cv$Pair (cv$Pair (cv_snd (cv_fst cv_v)) (cv_snd cv_v)) (cv$Num 0))
                  (cv$Num 0)) (cv$Num 0))
            (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst cv_v))) (cv$Num 0)
               (cv_if (cv_ispair (cv_fst (cv_snd (cv_fst cv_v))))
                  (cv_if
                     (cv_eq cv_c
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))))
                              (cv_LENGTH (cv_snd (cv_snd (cv_fst cv_v)))))))
                     (cv$Pair (cv_APPEND (cv_snd (cv_snd (cv_fst cv_v))) (cv_snd cv_v)) (cv$Num 0)) (cv$Num 0))
                  (cv_if (cv_eq cv_c (cv$Pair (cv$Num 1) (cv_LENGTH (cv_snd (cv_snd (cv_fst cv_v))))))
                     (cv$Pair (cv_APPEND (cv_snd (cv_snd (cv_fst cv_v))) (cv_snd cv_v)) (cv$Num 0)) (cv$Num 0)))))
         (cv$Pair (cv_APPEND (cv_pattern_exh_anys (cv_pattern_exh_ctor_arity cv_c)) (cv_snd cv_v)) (cv$Num 0)))
      (cv$Num 0) -/
def cv_pattern_exh_spec_row (cv_c : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst cv_v)))
        (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst cv_v)))
          (cv_if (cv_eq cv_c (cv.Num 2)) (cv.Pair (cv.Pair (cv_snd (cv_fst cv_v)) (cv_snd cv_v)) (cv.Num 0)) (cv.Num 0))
          (cv.Num 0))
        (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst cv_v))) (cv.Num 0)
          (cv_if (cv_ispair (cv_fst (cv_snd (cv_fst cv_v))))
            (cv_if
              (cv_eq cv_c
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))))
                    (cv_LENGTH (cv_snd (cv_snd (cv_fst cv_v)))))))
              (cv.Pair (cv_APPEND (cv_snd (cv_snd (cv_fst cv_v))) (cv_snd cv_v)) (cv.Num 0)) (cv.Num 0))
            (cv_if (cv_eq cv_c (cv.Pair (cv.Num 1) (cv_LENGTH (cv_snd (cv_snd (cv_fst cv_v))))))
              (cv.Pair (cv_APPEND (cv_snd (cv_snd (cv_fst cv_v))) (cv_snd cv_v)) (cv.Num 0)) (cv.Num 0)))))
      (cv.Pair (cv_APPEND (cv_pattern_exh_anys (cv_pattern_exh_ctor_arity cv_c)) (cv_snd cv_v)) (cv.Num 0)))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_c.
    cv_pattern_exh_spec_mat cv_c cv_v =
    cv_if (cv_ispair cv_v)
      (cv_APPEND (cv_pattern_exh_spec_row cv_c (cv_fst cv_v)) (cv_pattern_exh_spec_mat cv_c (cv_snd cv_v))) (cv$Num 0) -/
def cv_pattern_exh_spec_mat (cv_c : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_APPEND (cv_pattern_exh_spec_row cv_c (cv_fst cv_v)) (cv_pattern_exh_spec_mat cv_c (cv_snd cv_v))) (cv.Num 0)

/- HOL4: ∀cv_v cv_rows.
    cv_pattern_exh_spec_mats cv_v cv_rows =
    cv_if (cv_ispair cv_v)
      (cv$Pair (cv_pattern_exh_spec_mat (cv_fst cv_v) cv_rows) (cv_pattern_exh_spec_mats (cv_snd cv_v) cv_rows))
      (cv$Num 0) -/
def cv_pattern_exh_spec_mats (cv_v : cv) (cv_rows : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv.Pair (cv_pattern_exh_spec_mat (cv_fst cv_v) cv_rows) (cv_pattern_exh_spec_mats (cv_snd cv_v) cv_rows))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_pattern_exh_exh_all cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_NULL (cv_fst (cv_fst cv_v))) (cv_pattern_exh_exh_all (cv_snd cv_v))
            (let
               cv0 = cv_pattern_exh_col_ctors (cv$Pair (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v)))
             in
               cv_if (cv_ispair cv0)
                 (cv_pattern_exh_exh_all
                    (cv_APPEND
                       (cv_pattern_exh_spec_mats (cv_snd cv0) (cv$Pair (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v))))
                       (cv_snd cv_v)))
                 (cv_pattern_exh_exh_all
                    (cv$Pair (cv_pattern_exh_default_mat (cv$Pair (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v))))
                       (cv_snd cv_v))))) (cv$Num 0)) (cv$Num 1) -/
/-- the loop of `cv_pattern_exh_exh_all`: the next arguments, or the result -/
def run_cv_pattern_exh_exh_all : cv → cv ⊕ cv
  | cv_v =>
    if c2b (cv_ispair cv_v) then
      if c2b (cv_ispair (cv_fst cv_v)) then
        if c2b (cv_NULL (cv_fst (cv_fst cv_v))) then
          .inl (cv_snd cv_v)
        else
          let cv0 := cv_pattern_exh_col_ctors (cv.Pair (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v)))
          if c2b (cv_ispair cv0) then
            .inl (cv_APPEND (cv_pattern_exh_spec_mats (cv_snd cv0) (cv.Pair (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v))))
  (cv_snd cv_v))
          else
            .inl (cv.Pair (cv_pattern_exh_default_mat (cv.Pair (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v)))) (cv_snd cv_v))
      else
        .inr (cv.Num 0)
    else
      .inr (cv.Num 1)
def cv_pattern_exh_exh_all (cv_v : cv) : cv := TAILREC run_cv_pattern_exh_exh_all cv_v

/- HOL4: ∀cv_v cv_t.
    cv_pattern_exh_mk_conses cv_t cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair cv_t (cv_fst cv_v))) (cv_pattern_exh_mk_conses cv_t (cv_snd cv_v)))
      (cv$Num 0) -/
def cv_pattern_exh_mk_conses (cv_t : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair cv_t (cv_fst cv_v))) (cv_pattern_exh_mk_conses cv_t (cv_snd cv_v))) (cv.Num 0)

/- HOL4: ∀cv_x cv_v.
    cv_pattern_exh_add_head cv_x cv_v =
    cv_if (cv_ispair cv_v) (cv$Pair (cv$Pair cv_x (cv_fst cv_v)) (cv_pattern_exh_add_head cv_x (cv_snd cv_v)))
      (cv$Num 0) -/
def cv_pattern_exh_add_head (cv_x : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv.Pair (cv.Pair cv_x (cv_fst cv_v)) (cv_pattern_exh_add_head cv_x (cv_snd cv_v))) (cv.Num 0)

/- HOL4: ∀cv_ys cv_v.
    cv_pattern_exh_mk_prods cv_v cv_ys =
    cv_if (cv_ispair cv_v)
      (cv_APPEND (cv_pattern_exh_add_head (cv_fst cv_v) cv_ys) (cv_pattern_exh_mk_prods (cv_snd cv_v) cv_ys)) (cv$Num 0) -/
def cv_pattern_exh_mk_prods (cv_v : cv) (cv_ys : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_APPEND (cv_pattern_exh_add_head (cv_fst cv_v) cv_ys) (cv_pattern_exh_mk_prods (cv_snd cv_v) cv_ys)) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_pattern_exh_mk_refs cv_v =
    cv_if (cv_ispair cv_v) (cv$Pair (cv$Pair (cv$Num 4) (cv_fst cv_v)) (cv_pattern_exh_mk_refs (cv_snd cv_v)))
      (cv$Num 0) -/
def cv_pattern_exh_mk_refs (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv.Pair (cv.Pair (cv.Num 4) (cv_fst cv_v)) (cv_pattern_exh_mk_refs (cv_snd cv_v))) (cv.Num 0)

/- HOL4: (∀cv_v.
     cv_pattern_exh_expand cv_v =
     cv_if (cv_ispair cv_v)
       (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) (cv_pattern_exh_mk_refs (cv_pattern_exh_expand (cv_snd cv_v)))
             (cv$Pair (cv$Pair (cv$Num 3) (cv_snd cv_v)) (cv$Num 0)))
          (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
             (cv_APPEND (cv_pattern_exh_expand (cv_fst (cv_snd cv_v))) (cv_pattern_exh_expand (cv_snd (cv_snd cv_v))))
             (cv_pattern_exh_mk_conses (cv_fst (cv_snd cv_v)) (cv_pattern_exh_expand_list (cv_snd (cv_snd cv_v))))))
       (cv$Pair (cv$Num 0) (cv$Num 0))) ∧
  ∀cv_v.
    cv_pattern_exh_expand_list cv_v =
    cv_if (cv_ispair cv_v)
      (cv_pattern_exh_mk_prods (cv_pattern_exh_expand (cv_fst cv_v)) (cv_pattern_exh_expand_list (cv_snd cv_v)))
      (cv$Pair (cv$Num 0) (cv$Num 0)) -/
mutual
def cv_pattern_exh_expand (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v)) (cv_pattern_exh_mk_refs (cv_pattern_exh_expand (cv_snd cv_v)))
        (cv.Pair (cv.Pair (cv.Num 3) (cv_snd cv_v)) (cv.Num 0)))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_APPEND (cv_pattern_exh_expand (cv_fst (cv_snd cv_v))) (cv_pattern_exh_expand (cv_snd (cv_snd cv_v))))
        (cv_pattern_exh_mk_conses (cv_fst (cv_snd cv_v)) (cv_pattern_exh_expand_list (cv_snd (cv_snd cv_v))))))
    (cv.Pair (cv.Num 0) (cv.Num 0))
def cv_pattern_exh_expand_list (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_pattern_exh_mk_prods (cv_pattern_exh_expand (cv_fst cv_v)) (cv_pattern_exh_expand_list (cv_snd cv_v)))
    (cv.Pair (cv.Num 0) (cv.Num 0))
end

/- HOL4: ∀cv_v.
    cv_pattern_exh_mk_rows cv_v =
    cv_if (cv_ispair cv_v) (cv$Pair (cv$Pair (cv_fst cv_v) (cv$Num 0)) (cv_pattern_exh_mk_rows (cv_snd cv_v)))
      (cv$Num 0) -/
def cv_pattern_exh_mk_rows (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv.Pair (cv.Pair (cv_fst cv_v) (cv.Num 0)) (cv_pattern_exh_mk_rows (cv_snd cv_v))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_pattern_exh_or_rows cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_APPEND (cv_pattern_exh_mk_rows (cv_pattern_exh_expand (cv_fst (cv_fst cv_v))))
            (cv_pattern_exh_or_rows (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0) -/
def cv_pattern_exh_or_rows (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv_APPEND (cv_pattern_exh_mk_rows (cv_pattern_exh_expand (cv_fst (cv_fst cv_v))))
        (cv_pattern_exh_or_rows (cv_snd cv_v)))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_rows.
    cv_pattern_exh_exh_rows cv_rows = cv_pattern_exh_exh_all (cv$Pair (cv_pattern_exh_or_rows cv_rows) (cv$Num 0)) -/
def cv_pattern_exh_exh_rows (cv_rows : cv) : cv :=
  cv_pattern_exh_exh_all (cv.Pair (cv_pattern_exh_or_rows cv_rows) (cv.Num 0))

/- HOL4: ∀cv_rows.
    cv_pattern_comp_comp cv_rows =
    (let
       cv0 = cv_pattern_comp_move_const_up cv_rows;
       cv1 = cv_if (cv_pattern_exh_exh_rows cv0) (cv_pattern_comp_insert_Any cv0) cv0
     in
       cv_pattern_comp_pats_to_code cv1) -/
def cv_pattern_comp_comp (cv_rows : cv) : cv :=
  let cv0 := cv_pattern_comp_move_const_up cv_rows;
  let cv1 := cv_if (cv_pattern_exh_exh_rows cv0) (cv_pattern_comp_insert_Any cv0) cv0;
  cv_pattern_comp_pats_to_code cv1

/- HOL4: ∀cv_cfg cv_naive cv_t cv_i cv_v cv_default_x cv_ps.
    cv_flat_pattern_compile_pats cv_cfg cv_naive cv_t cv_i cv_v cv_default_x cv_ps =
    (let
       cv0 = cv_MAP_compile_pat_rhs cv_ps cv_v cv_i cv_t
     in
       cv_if cv_naive
         (cv_flat_pattern_naive_pattern_matches cv_t cv_v (cv_ZIP (cv$Pair (cv_map_fst cv_ps) cv0)) cv_default_x)
         (let
            cv1 = cv_list_mapi_0_lam_lam_pair_CASE__1 cv_ps (cv$Num 0);
            cv2 = cv_pattern_comp_comp cv1
          in
            cv_flat_pattern_decode_dtree cv_t (cv_fromList cv0) cv_v cv_default_x cv2)) -/
def cv_flat_pattern_compile_pats (cv_cfg : cv) (cv_naive : cv) (cv_t : cv) (cv_i : cv) (cv_v : cv) (cv_default_x : cv) (cv_ps : cv) : cv :=
  let cv0 := cv_MAP_compile_pat_rhs cv_ps cv_v cv_i cv_t;
  cv_if cv_naive
    (cv_flat_pattern_naive_pattern_matches cv_t cv_v (cv_ZIP (cv.Pair (cv_map_fst cv_ps) cv0)) cv_default_x)
    (let cv1 := cv_list_mapi_0_lam_lam_pair_CASE__1 cv_ps (cv.Num 0);
    let cv2 := cv_pattern_comp_comp cv1;
    cv_flat_pattern_decode_dtree cv_t (cv_fromList cv0) cv_v cv_default_x cv2)

/- HOL4: ∀cv_str cv_i.
    cv_flat_pattern_sum_string_ords cv_i cv_str =
    cv_if (cv_lt cv_i (cv_mlstring_strlen cv_str))
      (cv_add (cv_sub (cv_mlstring_strsub cv_str cv_i) (cv$Num 35))
         (cv_flat_pattern_sum_string_ords (cv_add cv_i (cv$Num 1)) cv_str)) (cv$Num 0) -/
def cv_flat_pattern_sum_string_ords : cv → cv → cv
  | cv_i, cv_str =>
    if h : c2b (cv_lt cv_i (cv_mlstring_strlen cv_str)) then
      cv_add (cv_sub (cv_mlstring_strsub cv_str cv_i) (cv.Num 35))
        (cv_flat_pattern_sum_string_ords (cv_add cv_i (cv.Num 1)) cv_str)
    else cv.Num 0
  termination_by i s => c2n (cv_mlstring_strlen s) - c2n i
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_name.
    cv_flat_pattern_dec_name_to_num cv_name =
    cv_if (cv_lt (cv_mlstring_strlen cv_name) (cv$Num 2)) (cv$Num 0)
      (cv_if
         (cv_if (cv_eq (cv_mlstring_strsub cv_name (cv$Num 0)) (cv$Num 46))
            (cv_eq (cv_mlstring_strsub cv_name (cv$Num 1)) (cv$Num 46)) (cv$Num 0))
         (cv_flat_pattern_sum_string_ords (cv$Num 2) cv_name) (cv$Num 0)) -/
def cv_flat_pattern_dec_name_to_num (cv_name : cv) : cv :=
  cv_if (cv_lt (cv_mlstring_strlen cv_name) (cv.Num 2)) (cv.Num 0)
    (cv_if
      (cv_if (cv_eq (cv_mlstring_strsub cv_name (cv.Num 0)) (cv.Num 46))
        (cv_eq (cv_mlstring_strsub cv_name (cv.Num 1)) (cv.Num 46)) (cv.Num 0))
      (cv_flat_pattern_sum_string_ords (cv.Num 2) cv_name) (cv.Num 0))

/- HOL4: ∀cv_v.
    cv_flat_pattern_max_dec_name cv_v =
    cv_if (cv_ispair cv_v)
      (cv_max (cv_flat_pattern_dec_name_to_num (cv_fst cv_v)) (cv_flat_pattern_max_dec_name (cv_snd cv_v))) (cv$Num 0) -/
def cv_flat_pattern_max_dec_name (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_max (cv_flat_pattern_dec_name_to_num (cv_fst cv_v)) (cv_flat_pattern_max_dec_name (cv_snd cv_v))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_flat_pattern_op_sets_globals cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv$Num 1) (cv$Num 0))
            (cv$Num 0))) (cv$Num 0) -/
def cv_flat_pattern_op_sets_globals (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv.Num 1) (cv.Num 0))
        (cv.Num 0)))
    (cv.Num 0)

/- HOL4: (∀cv_v cv_cfg.
     cv_compile_exp_alt cv_cfg cv_v =
     cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
                (let
                   cv0 = cv_compile_exp_alt cv_cfg (cv_snd (cv_snd cv_v))
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (cv$Pair (cv_fst cv0)
                           (cv$Pair (cv_fst (cv_snd cv0))
                              (cv$Pair (cv$Num 11) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv0)))))) (cv$Num 0))
                     (cv$Num 0))
                (let
                   cv0 = cv_compile_letexps_alt cv_cfg (cv_fst (cv_snd (cv_snd cv_v)));
                   cv1 = cv_compile_exp_alt cv_cfg (cv_snd (cv_snd (cv_snd cv_v)))
                 in
                   cv_if (cv_ispair cv1)
                     (cv_if (cv_ispair (cv_snd cv1))
                        (let
                           cv2 = cv_rich_list_MAX_LIST (cv_MAP_lam_pair_CASE_lam_lam_pair cv0);
                           cv3 = cv_EXISTS_lam_pair_CASE_lam_lam_p cv0;
                           cv4 = cv_MAP_lam_pair_CASE_lam_lam_pair_1 cv0
                         in
                           cv$Pair (cv_max (cv_fst cv1) cv2)
                             (cv$Pair (cv_if cv3 (cv$Num 1) (cv_fst (cv_snd cv1)))
                                (cv$Pair (cv$Num 10)
                                   (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair cv4 (cv_snd (cv_snd cv1))))))) (cv$Num 0))
                     (cv$Num 0)))
             (let
                cv0 = cv_compile_exp_alt cv_cfg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
              in
                cv_if (cv_ispair cv0)
                  (cv_if (cv_ispair (cv_snd cv0))
                     (let
                        cv1 = cv_compile_exp_alt cv_cfg (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                      in
                        cv_if (cv_ispair cv1)
                          (cv_if (cv_ispair (cv_snd cv1))
                             (let
                                cv2 =
                                  cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                                    (cv_flat_pattern_dec_name_to_num (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))
                                    (cv$Num 0)
                              in
                                cv$Pair (cv_max (cv_fst cv0) (cv_max (cv_fst cv1) cv2))
                                  (cv$Pair (cv_if (cv_fst (cv_snd cv0)) (cv$Num 1) (cv_fst (cv_snd cv1)))
                                     (cv$Pair (cv$Num 9)
                                        (cv$Pair (cv_fst (cv_snd cv_v))
                                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                              (cv$Pair (cv_snd (cv_snd cv0)) (cv_snd (cv_snd cv1)))))))) (cv$Num 0))
                          (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
          (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                (let
                   cv0 = cv_compile_exp_alt cv_cfg (cv_fst (cv_snd (cv_snd cv_v)))
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (let
                           cv1 = cv_compile_match_alt cv_cfg (cv_snd (cv_snd (cv_snd cv_v)))
                         in
                           cv_if (cv_ispair cv1)
                             (cv_if (cv_ispair (cv_snd cv1))
                                (let
                                   cv2 = cv_add (cv_max (cv_fst cv0) (cv_fst cv1)) (cv$Num 2);
                                   cv3 = cv_flat_pattern_enc_num_to_name cv2;
                                   cv4 = cv$Pair (cv$Num 4) (cv$Pair (cv_fst (cv_snd cv_v)) cv3);
                                   cv5 =
                                     cv$Pair (cv$Num 0)
                                       (cv$Pair (cv_fst (cv_snd cv_v))
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv_fst (cv_snd cv_v))
                                                (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))));
                                   cv6 =
                                     cv_flat_pattern_compile_pats cv_cfg (cv_fst (cv_snd cv1)) (cv_fst (cv_snd cv_v))
                                       cv2 cv4 cv5 (cv_snd (cv_snd cv1))
                                 in
                                   cv$Pair cv2
                                     (cv$Pair (cv_if (cv_fst (cv_snd cv0)) (cv$Num 1) (cv_fst (cv_snd cv1)))
                                        (cv$Pair (cv$Num 9)
                                           (cv$Pair (cv_fst (cv_snd cv_v))
                                              (cv$Pair (cv$Pair (cv$Num 1) cv3) (cv$Pair (cv_snd (cv_snd cv0)) cv6))))))
                                (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                (let
                   cv0 = cv_compile_exp_alt cv_cfg (cv_fst (cv_snd (cv_snd cv_v)))
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (let
                           cv1 = cv_compile_exp_alt cv_cfg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                         in
                           cv_if (cv_ispair cv1)
                             (cv_if (cv_ispair (cv_snd cv1))
                                (let
                                   cv2 = cv_compile_exp_alt cv_cfg (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                                 in
                                   cv_if (cv_ispair cv2)
                                     (cv_if (cv_ispair (cv_snd cv2))
                                        (cv$Pair (cv_max (cv_fst cv0) (cv_max (cv_fst cv1) (cv_fst cv2)))
                                           (cv$Pair
                                              (cv_if (cv_fst (cv_snd cv0)) (cv$Num 1)
                                                 (cv_if (cv_fst (cv_snd cv1)) (cv$Num 1) (cv_fst (cv_snd cv2))))
                                              (cv_flatLang_SmartIf (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv0))
                                                 (cv_snd (cv_snd cv1)) (cv_snd (cv_snd cv2))))) (cv$Num 0)) (cv$Num 0))
                                (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
             (let
                cv0 = cv_compile_exp_alts_alt cv_cfg (cv_REVERSE (cv_snd (cv_snd (cv_snd cv_v))))
              in
                cv_if (cv_ispair cv0)
                  (cv_if (cv_ispair (cv_snd cv0))
                     (cv$Pair (cv_fst cv0)
                        (cv$Pair
                           (cv_if (cv_fst (cv_snd cv0)) (cv$Num 1)
                              (cv_flat_pattern_op_sets_globals (cv_fst (cv_snd (cv_snd cv_v)))))
                           (cv$Pair (cv$Num 6)
                              (cv$Pair (cv_fst (cv_snd cv_v))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_REVERSE (cv_snd (cv_snd cv0))))))))
                     (cv$Num 0)) (cv$Num 0))))
       (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
                (let
                   cv0 = cv_compile_exp_alt cv_cfg (cv_snd (cv_snd (cv_snd cv_v)))
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (cv$Pair (cv_fst cv0)
                           (cv$Pair (cv_fst (cv_snd cv0))
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair (cv_fst (cv_snd cv_v))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd cv0))))))) (cv$Num 0))
                     (cv$Num 0))
                (cv$Pair (cv_flat_pattern_dec_name_to_num (cv_snd (cv_snd cv_v)))
                   (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 4) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))))
             (let
                cv0 = cv_compile_exp_alts_alt cv_cfg (cv_REVERSE (cv_snd (cv_snd (cv_snd cv_v))))
              in
                cv_if (cv_ispair cv0)
                  (cv_if (cv_ispair (cv_snd cv0))
                     (cv$Pair (cv_fst cv0)
                        (cv$Pair (cv_fst (cv_snd cv0))
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv_fst (cv_snd cv_v))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_REVERSE (cv_snd (cv_snd cv0))))))))
                     (cv$Num 0)) (cv$Num 0)))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
                (let
                   cv0 = cv_compile_exp_alt cv_cfg (cv_fst (cv_snd (cv_snd cv_v)))
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (let
                           cv1 = cv_compile_match_alt cv_cfg (cv_snd (cv_snd (cv_snd cv_v)))
                         in
                           cv_if (cv_ispair cv1)
                             (cv_if (cv_ispair (cv_snd cv1))
                                (let
                                   cv2 = cv_add (cv_max (cv_fst cv0) (cv_fst cv1)) (cv$Num 2);
                                   cv3 = cv_flat_pattern_enc_num_to_name cv2;
                                   cv4 = cv$Pair (cv$Num 4) (cv$Pair (cv_fst (cv_snd cv_v)) cv3);
                                   cv5 = cv$Pair (cv$Num 0) (cv$Pair (cv_fst (cv_snd cv_v)) cv4);
                                   cv6 =
                                     cv_flat_pattern_compile_pats cv_cfg (cv_fst (cv_snd cv1)) (cv_fst (cv_snd cv_v))
                                       cv2 cv4 cv5 (cv_snd (cv_snd cv1))
                                 in
                                   cv$Pair cv2
                                     (cv$Pair (cv_if (cv_fst (cv_snd cv0)) (cv$Num 1) (cv_fst (cv_snd cv1)))
                                        (cv$Pair (cv$Num 1)
                                           (cv$Pair (cv_fst (cv_snd cv_v))
                                              (cv$Pair (cv_snd (cv_snd cv0))
                                                 (cv$Pair (cv$Pair (cv$Pair (cv$Num 1) cv3) cv6) (cv$Num 0)))))))
                                (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
             (cv_if (cv_ispair cv_v)
                (let
                   cv0 = cv_compile_exp_alt cv_cfg (cv_snd (cv_snd cv_v))
                 in
                   cv_if (cv_ispair cv0)
                     (cv_if (cv_ispair (cv_snd cv0))
                        (cv$Pair (cv_fst cv0)
                           (cv$Pair (cv_fst (cv_snd cv0))
                              (cv$Pair (cv$Num 0) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv0)))))) (cv$Num 0))
                     (cv$Num 0)) (cv$Num 0))))) ∧
  (∀cv_v cv_cfg.
     cv_compile_exp_alts_alt cv_cfg cv_v =
     cv_if (cv_ispair cv_v)
       (let
          cv0 = cv_compile_exp_alt cv_cfg (cv_fst cv_v)
        in
          cv_if (cv_ispair cv0)
            (cv_if (cv_ispair (cv_snd cv0))
               (let
                  cv1 = cv_compile_exp_alts_alt cv_cfg (cv_snd cv_v)
                in
                  cv_if (cv_ispair cv1)
                    (cv_if (cv_ispair (cv_snd cv1))
                       (cv$Pair (cv_max (cv_fst cv0) (cv_fst cv1))
                          (cv$Pair (cv_if (cv_fst (cv_snd cv0)) (cv$Num 1) (cv_fst (cv_snd cv1)))
                             (cv$Pair (cv_snd (cv_snd cv0)) (cv_snd (cv_snd cv1))))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
            (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)))) ∧
  (∀cv_v cv_cfg.
     cv_compile_letexps_alt cv_cfg cv_v =
     cv_if (cv_ispair cv_v)
       (cv_if (cv_ispair (cv_fst cv_v))
          (cv_if (cv_ispair (cv_snd (cv_fst cv_v)))
             (cv$Pair
                (cv$Pair (cv_fst (cv_fst cv_v))
                   (cv$Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_compile_exp_alt cv_cfg (cv_snd (cv_snd (cv_fst cv_v))))))
                (cv_compile_letexps_alt cv_cfg (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) ∧
  ∀cv_v cv_cfg.
    cv_compile_match_alt cv_cfg cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (let
            cv0 = cv_compile_exp_alt cv_cfg (cv_snd (cv_fst cv_v))
          in
            cv_if (cv_ispair cv0)
              (cv_if (cv_ispair (cv_snd cv0))
                 (let
                    cv1 = cv_flat_pattern_max_dec_name (cv_flatLang_pat_bindings (cv_fst (cv_fst cv_v)));
                    cv2 = cv_compile_match_alt cv_cfg (cv_snd cv_v)
                  in
                    cv_if (cv_ispair cv2)
                      (cv_if (cv_ispair (cv_snd cv2))
                         (cv$Pair (cv_max (cv_fst cv0) (cv_max cv1 (cv_fst cv2)))
                            (cv$Pair (cv_if (cv_fst (cv_snd cv0)) (cv$Num 1) (cv_fst (cv_snd cv2)))
                               (cv$Pair (cv$Pair (cv_fst (cv_fst cv_v)) (cv_snd (cv_snd cv0))) (cv_snd (cv_snd cv2)))))
                         (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
      (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
mutual
def cv_compile_exp_alt : cv → cv → cv
  | cv_cfg, cv_v =>
    if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 10) (cv_fst cv_v)) then
            let cv0 := cv_compile_exp_alt cv_cfg (cv_snd (cv_snd cv_v));
            cv_if (cv_ispair cv0)
              (cv_if (cv_ispair (cv_snd cv0))
                (cv.Pair (cv_fst cv0)
                  (cv.Pair (cv_fst (cv_snd cv0))
                    (cv.Pair (cv.Num 11) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv0))))))
                (cv.Num 0))
              (cv.Num 0)
          else
            let cv0 := cv_compile_letexps_alt cv_cfg (cv_fst (cv_snd (cv_snd cv_v)));
            let cv1 := cv_compile_exp_alt cv_cfg (cv_snd (cv_snd (cv_snd cv_v)));
            cv_if (cv_ispair cv1)
              (cv_if (cv_ispair (cv_snd cv1))
                (let cv2 := cv_rich_list_MAX_LIST (cv_MAP_lam_pair_CASE_lam_lam_pair cv0);
                let cv3 := cv_EXISTS_lam_pair_CASE_lam_lam_p cv0;
                let cv4 := cv_MAP_lam_pair_CASE_lam_lam_pair_1 cv0;
                cv.Pair (cv_max (cv_fst cv1) cv2)
                  (cv.Pair (cv_if cv3 (cv.Num 1) (cv_fst (cv_snd cv1)))
                    (cv.Pair (cv.Num 10) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair cv4 (cv_snd (cv_snd cv1)))))))
                (cv.Num 0))
              (cv.Num 0)
        else
          let cv0 := cv_compile_exp_alt cv_cfg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
          if h : c2b (cv_ispair cv0) then
            if h : c2b (cv_ispair (cv_snd cv0)) then
              let cv1 := cv_compile_exp_alt cv_cfg (cv_snd (cv_snd (cv_snd (cv_snd cv_v))));
              cv_if (cv_ispair cv1)
                (cv_if (cv_ispair (cv_snd cv1))
                  (let cv2 :=
                    cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv_flat_pattern_dec_name_to_num (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))) (cv.Num 0);
                  cv.Pair (cv_max (cv_fst cv0) (cv_max (cv_fst cv1) cv2))
                    (cv.Pair (cv_if (cv_fst (cv_snd cv0)) (cv.Num 1) (cv_fst (cv_snd cv1)))
                      (cv.Pair (cv.Num 9)
                        (cv.Pair (cv_fst (cv_snd cv_v))
                          (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                            (cv.Pair (cv_snd (cv_snd cv0)) (cv_snd (cv_snd cv1))))))))
                  (cv.Num 0))
                (cv.Num 0)
            else cv.Num 0
          else cv.Num 0
      else
        if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
            let cv0 := cv_compile_exp_alt cv_cfg (cv_fst (cv_snd (cv_snd cv_v)));
            if h : c2b (cv_ispair cv0) then
              if h : c2b (cv_ispair (cv_snd cv0)) then
                let cv1 := cv_compile_match_alt cv_cfg (cv_snd (cv_snd (cv_snd cv_v)));
                cv_if (cv_ispair cv1)
                  (cv_if (cv_ispair (cv_snd cv1))
                    (let cv2 := cv_add (cv_max (cv_fst cv0) (cv_fst cv1)) (cv.Num 2);
                    let cv3 := cv_flat_pattern_enc_num_to_name cv2;
                    let cv4 := cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd cv_v)) cv3);
                    let cv5 :=
                      cv.Pair (cv.Num 0)
                        (cv.Pair (cv_fst (cv_snd cv_v))
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv_fst (cv_snd cv_v))
                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0)))));
                    let cv6 :=
                      cv_flat_pattern_compile_pats cv_cfg (cv_fst (cv_snd cv1)) (cv_fst (cv_snd cv_v)) cv2 cv4 cv5
                        (cv_snd (cv_snd cv1));
                    cv.Pair cv2
                      (cv.Pair (cv_if (cv_fst (cv_snd cv0)) (cv.Num 1) (cv_fst (cv_snd cv1)))
                        (cv.Pair (cv.Num 9)
                          (cv.Pair (cv_fst (cv_snd cv_v))
                            (cv.Pair (cv.Pair (cv.Num 1) cv3) (cv.Pair (cv_snd (cv_snd cv0)) cv6))))))
                    (cv.Num 0))
                  (cv.Num 0)
              else cv.Num 0
            else cv.Num 0
          else
            let cv0 := cv_compile_exp_alt cv_cfg (cv_fst (cv_snd (cv_snd cv_v)));
            if h : c2b (cv_ispair cv0) then
              if h : c2b (cv_ispair (cv_snd cv0)) then
                let cv1 := cv_compile_exp_alt cv_cfg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                if h : c2b (cv_ispair cv1) then
                  if h : c2b (cv_ispair (cv_snd cv1)) then
                    let cv2 := cv_compile_exp_alt cv_cfg (cv_snd (cv_snd (cv_snd (cv_snd cv_v))));
                    cv_if (cv_ispair cv2)
                      (cv_if (cv_ispair (cv_snd cv2))
                        (cv.Pair (cv_max (cv_fst cv0) (cv_max (cv_fst cv1) (cv_fst cv2)))
                          (cv.Pair
                            (cv_if (cv_fst (cv_snd cv0)) (cv.Num 1)
                              (cv_if (cv_fst (cv_snd cv1)) (cv.Num 1) (cv_fst (cv_snd cv2))))
                            (cv_flatLang_SmartIf (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv0)) (cv_snd (cv_snd cv1))
                              (cv_snd (cv_snd cv2)))))
                        (cv.Num 0))
                      (cv.Num 0)
                  else cv.Num 0
                else cv.Num 0
              else cv.Num 0
            else cv.Num 0
        else
          let cv0 := cv_compile_exp_alts_alt cv_cfg (cv_REVERSE (cv_snd (cv_snd (cv_snd cv_v))));
          cv_if (cv_ispair cv0)
            (cv_if (cv_ispair (cv_snd cv0))
              (cv.Pair (cv_fst cv0)
                (cv.Pair
                  (cv_if (cv_fst (cv_snd cv0)) (cv.Num 1)
                    (cv_flat_pattern_op_sets_globals (cv_fst (cv_snd (cv_snd cv_v)))))
                  (cv.Pair (cv.Num 6)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_REVERSE (cv_snd (cv_snd cv0))))))))
              (cv.Num 0))
            (cv.Num 0)
    else
      if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
            let cv0 := cv_compile_exp_alt cv_cfg (cv_snd (cv_snd (cv_snd cv_v)));
            cv_if (cv_ispair cv0)
              (cv_if (cv_ispair (cv_snd cv0))
                (cv.Pair (cv_fst cv0)
                  (cv.Pair (cv_fst (cv_snd cv0))
                    (cv.Pair (cv.Num 5)
                      (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd cv0)))))))
                (cv.Num 0))
              (cv.Num 0)
          else
            cv.Pair (cv_flat_pattern_dec_name_to_num (cv_snd (cv_snd cv_v)))
              (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
        else
          let cv0 := cv_compile_exp_alts_alt cv_cfg (cv_REVERSE (cv_snd (cv_snd (cv_snd cv_v))));
          cv_if (cv_ispair cv0)
            (cv_if (cv_ispair (cv_snd cv0))
              (cv.Pair (cv_fst cv0)
                (cv.Pair (cv_fst (cv_snd cv0))
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_REVERSE (cv_snd (cv_snd cv0))))))))
              (cv.Num 0))
            (cv.Num 0)
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
            cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
          else
            let cv0 := cv_compile_exp_alt cv_cfg (cv_fst (cv_snd (cv_snd cv_v)));
            if h : c2b (cv_ispair cv0) then
              if h : c2b (cv_ispair (cv_snd cv0)) then
                let cv1 := cv_compile_match_alt cv_cfg (cv_snd (cv_snd (cv_snd cv_v)));
                cv_if (cv_ispair cv1)
                  (cv_if (cv_ispair (cv_snd cv1))
                    (let cv2 := cv_add (cv_max (cv_fst cv0) (cv_fst cv1)) (cv.Num 2);
                    let cv3 := cv_flat_pattern_enc_num_to_name cv2;
                    let cv4 := cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd cv_v)) cv3);
                    let cv5 := cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd cv_v)) cv4);
                    let cv6 :=
                      cv_flat_pattern_compile_pats cv_cfg (cv_fst (cv_snd cv1)) (cv_fst (cv_snd cv_v)) cv2 cv4 cv5
                        (cv_snd (cv_snd cv1));
                    cv.Pair cv2
                      (cv.Pair (cv_if (cv_fst (cv_snd cv0)) (cv.Num 1) (cv_fst (cv_snd cv1)))
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv_fst (cv_snd cv_v))
                            (cv.Pair (cv_snd (cv_snd cv0))
                              (cv.Pair (cv.Pair (cv.Pair (cv.Num 1) cv3) cv6) (cv.Num 0)))))))
                    (cv.Num 0))
                  (cv.Num 0)
              else cv.Num 0
            else cv.Num 0
        else
          if h : c2b (cv_ispair cv_v) then
            let cv0 := cv_compile_exp_alt cv_cfg (cv_snd (cv_snd cv_v));
            cv_if (cv_ispair cv0)
              (cv_if (cv_ispair (cv_snd cv0))
                (cv.Pair (cv_fst cv0)
                  (cv.Pair (cv_fst (cv_snd cv0))
                    (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv0))))))
                (cv.Num 0))
              (cv.Num 0)
          else cv.Num 0
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_compile_exp_alts_alt : cv → cv → cv
  | cv_cfg, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      let cv0 := cv_compile_exp_alt cv_cfg (cv_fst cv_v);
      if h : c2b (cv_ispair cv0) then
        if h : c2b (cv_ispair (cv_snd cv0)) then
          let cv1 := cv_compile_exp_alts_alt cv_cfg (cv_snd cv_v);
          cv_if (cv_ispair cv1)
            (cv_if (cv_ispair (cv_snd cv1))
              (cv.Pair (cv_max (cv_fst cv0) (cv_fst cv1))
                (cv.Pair (cv_if (cv_fst (cv_snd cv0)) (cv.Num 1) (cv_fst (cv_snd cv1)))
                  (cv.Pair (cv_snd (cv_snd cv0)) (cv_snd (cv_snd cv1)))))
              (cv.Num 0))
            (cv.Num 0)
        else cv.Num 0
      else cv.Num 0
    else cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0))
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_compile_letexps_alt : cv → cv → cv
  | cv_cfg, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        if h : c2b (cv_ispair (cv_snd (cv_fst cv_v))) then
          cv.Pair
            (cv.Pair (cv_fst (cv_fst cv_v))
              (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_compile_exp_alt cv_cfg (cv_snd (cv_snd (cv_fst cv_v))))))
            (cv_compile_letexps_alt cv_cfg (cv_snd cv_v))
        else cv.Num 0
      else cv.Num 0
    else cv.Num 0
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_compile_match_alt : cv → cv → cv
  | cv_cfg, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        let cv0 := cv_compile_exp_alt cv_cfg (cv_snd (cv_fst cv_v));
        if h : c2b (cv_ispair cv0) then
          if h : c2b (cv_ispair (cv_snd cv0)) then
            let cv1 := cv_flat_pattern_max_dec_name (cv_flatLang_pat_bindings (cv_fst (cv_fst cv_v)));
            let cv2 := cv_compile_match_alt cv_cfg (cv_snd cv_v);
            cv_if (cv_ispair cv2)
              (cv_if (cv_ispair (cv_snd cv2))
                (cv.Pair (cv_max (cv_fst cv0) (cv_max cv1 (cv_fst cv2)))
                  (cv.Pair (cv_if (cv_fst (cv_snd cv0)) (cv.Num 1) (cv_fst (cv_snd cv2)))
                    (cv.Pair (cv.Pair (cv_fst (cv_fst cv_v)) (cv_snd (cv_snd cv0))) (cv_snd (cv_snd cv2)))))
                (cv.Num 0))
              (cv.Num 0)
          else cv.Num 0
        else cv.Num 0
      else cv.Num 0
    else cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0))
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_cfg cv_exp. cv_flat_pattern_compile_exp cv_cfg cv_exp = cv_compile_exp_alt cv_cfg cv_exp -/
def cv_flat_pattern_compile_exp (cv_cfg : cv) (cv_exp : cv) : cv := cv_compile_exp_alt cv_cfg cv_exp

/- HOL4: ∀cv_cfg cv_exp.
    cv_flat_pattern_compile_dec cv_cfg cv_exp = cv_snd (cv_snd (cv_flat_pattern_compile_exp cv_cfg cv_exp)) -/
def cv_flat_pattern_compile_dec (cv_cfg : cv) (cv_exp : cv) : cv :=
  cv_snd (cv_snd (cv_flat_pattern_compile_exp cv_cfg cv_exp))

/- HOL4: ∀cv_y_pcfg cv_x_v.
    cv_MAP_compile_dec_remove_ticks_d cv_x_v cv_y_pcfg =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_flat_pattern_compile_dec cv_y_pcfg (cv_fst cv_x_v))
         (cv_MAP_compile_dec_remove_ticks_d (cv_snd cv_x_v) cv_y_pcfg)) (cv$Num 0) -/
def cv_MAP_compile_dec_remove_ticks_d (cv_x_v : cv) (cv_y_pcfg : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv_flat_pattern_compile_dec cv_y_pcfg (cv_fst cv_x_v))
      (cv_MAP_compile_dec_remove_ticks_d (cv_snd cv_x_v) cv_y_pcfg))
    (cv.Num 0)

/- HOL4: ∀v0. from_flat_pattern_flat_pattern_config (config v0) = cv$Pair (cv$Num 0) (cv$Num v0) -/
def from_flat_pattern_flat_pattern_config : flat_pattern.config → cv
  | { pat_heuristic := v0 } => cv.Pair (cv.Num 0) (cv.Num v0)

/- HOL4: ∀cv_y_v cv_x_v.
    cv_MAP__ cv_x_v cv_y_v =
    cv_if (cv_ispair cv_x_v) (cv$Pair (cv_add cv_y_v (cv_fst cv_x_v)) (cv_MAP__ (cv_snd cv_x_v) cv_y_v)) (cv$Num 0) -/
def cv_MAP__ (cv_x_v : cv) (cv_y_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv.Pair (cv_add cv_y_v (cv_fst cv_x_v)) (cv_MAP__ (cv_snd cv_x_v) cv_y_v)) (cv.Num 0)

/- HOL4: ∀cv_y_v cv_y_max_app cv_x_v0 cv_x_v.
    cv_MAP2_lam_lam_pair_CASE_lam_lam cv_x_v cv_x_v0 cv_y_v cv_y_max_app =
    (let
       cv0 = cv$Pair cv_x_v0 cv_x_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_ispair (cv_snd cv0))
               (cv$Pair
                  (cv_if (cv_ispair (cv_fst (cv_fst cv0)))
                     (cv_if (cv_ispair (cv_snd (cv_fst (cv_fst cv0))))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_fst cv0)))))
                           (cv$Pair (cv_add (cv_fst (cv_fst (cv_fst cv0))) (cv_clos_to_bvl_num_stubs cv_y_max_app))
                              (cv$Pair (cv_fst (cv_snd (cv_fst (cv_fst cv0))))
                                 (cv$Pair (cv_fst (cv_snd cv0))
                                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_fst cv0))))))
                                       (cv$Pair
                                          (cv_if
                                             (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_fst cv0))))))
                                                (cv$Pair (cv$Num 0) (cv$Num 0)))
                                             (cv_misc_lookup_any (cv_fst (cv_fst (cv_fst cv0))) cv_y_v
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 117)
                                                      (cv$Pair (cv$Num 110)
                                                         (cv$Pair (cv$Num 107)
                                                            (cv$Pair (cv$Num 110)
                                                               (cv$Pair (cv$Num 111)
                                                                  (cv$Pair (cv$Num 119)
                                                                     (cv$Pair (cv$Num 110)
                                                                        (cv$Pair (cv$Num 95)
                                                                           (cv$Pair (cv$Num 99)
                                                                              (cv$Pair (cv$Num 108)
                                                                                 (cv$Pair (cv$Num 111)
                                                                                    (cv$Pair (cv$Num 115)
                                                                                       (cv$Pair (cv$Num 95)
                                                                                          (cv$Pair (cv$Num 102)
                                                                                             (cv$Pair (cv$Num 117)
                                                                                                (cv$Pair (cv$Num 110)
                                                                                                   (cv$Num 0)))))))))))))))))))
                                             (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_fst cv0)))))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_fst cv0))))))) (cv$Num 0)))))
                           (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                  (cv_MAP2_lam_lam_pair_CASE_lam_lam (cv_snd (cv_snd cv0)) (cv_snd (cv_fst cv0)) cv_y_v cv_y_max_app))
               (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) -/
def cv_MAP2_lam_lam_pair_CASE_lam_lam (cv_x_v : cv) (cv_x_v0 : cv) (cv_y_v : cv) (cv_y_max_app : cv) : cv :=
  let cv0 := cv.Pair cv_x_v0 cv_x_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_fst cv0))
      (cv_if (cv_ispair (cv_snd cv0))
        (cv.Pair
          (cv_if (cv_ispair (cv_fst (cv_fst cv0)))
            (cv_if (cv_ispair (cv_snd (cv_fst (cv_fst cv0))))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_fst cv0)))))
                (cv.Pair (cv_add (cv_fst (cv_fst (cv_fst cv0))) (cv_clos_to_bvl_num_stubs cv_y_max_app))
                  (cv.Pair (cv_fst (cv_snd (cv_fst (cv_fst cv0))))
                    (cv.Pair (cv_fst (cv_snd cv0))
                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_fst cv0))))))
                        (cv.Pair
                          (cv_if
                            (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_fst cv0))))))
                              (cv.Pair (cv.Num 0) (cv.Num 0)))
                            (cv_misc_lookup_any (cv_fst (cv_fst (cv_fst cv0))) cv_y_v
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 117)
                                  (cv.Pair (cv.Num 110)
                                    (cv.Pair (cv.Num 107)
                                      (cv.Pair (cv.Num 110)
                                        (cv.Pair (cv.Num 111)
                                          (cv.Pair (cv.Num 119)
                                            (cv.Pair (cv.Num 110)
                                              (cv.Pair (cv.Num 95)
                                                (cv.Pair (cv.Num 99)
                                                  (cv.Pair (cv.Num 108)
                                                    (cv.Pair (cv.Num 111)
                                                      (cv.Pair (cv.Num 115)
                                                        (cv.Pair (cv.Num 95)
                                                          (cv.Pair (cv.Num 102)
                                                            (cv.Pair (cv.Num 117)
                                                              (cv.Pair (cv.Num 110) (cv.Num 0)))))))))))))))))))
                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_fst cv0)))))))
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_fst cv0)))))))
                        (cv.Num 0)))))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0))
          (cv_MAP2_lam_lam_pair_CASE_lam_lam (cv_snd (cv_snd cv0)) (cv_snd (cv_fst cv0)) cv_y_v cv_y_max_app))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v0 cv_v.
    cv_bvi_tailrec_decide_ty cv_v0 cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv0))
            (cv_if (cv_lt (cv$Num 1) (cv_fst cv0)) (cv$Num 2)
               (cv_if (cv_lt (cv$Num 0) (cv_snd cv0)) (cv_if (cv_lt (cv$Num 1) (cv_snd cv0)) (cv$Num 2) (cv$Num 1))
                  (cv$Num 2))) (cv_if (cv_lt (cv$Num 0) (cv_snd cv0)) (cv$Num 2) (cv$Num 0))) (cv$Num 0)) -/
def cv_bvi_tailrec_decide_ty (cv_v0 : cv) (cv_v : cv) : cv :=
  let cv0 := cv.Pair cv_v0 cv_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv0))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv0)) (cv.Num 2)
        (cv_if (cv_lt (cv.Num 0) (cv_snd cv0)) (cv_if (cv_lt (cv.Num 1) (cv_snd cv0)) (cv.Num 2) (cv.Num 1))
          (cv.Num 2)))
      (cv_if (cv_lt (cv.Num 0) (cv_snd cv0)) (cv.Num 2) (cv.Num 0)))
    (cv.Num 0)

/- HOL4: ∀cv_x_v0 cv_x_v.
    cv_MAP2_decide_ty cv_x_v cv_x_v0 =
    (let
       cv0 = cv$Pair cv_x_v0 cv_x_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_ispair (cv_snd cv0))
               (cv$Pair (cv_bvi_tailrec_decide_ty (cv_fst (cv_fst cv0)) (cv_fst (cv_snd cv0)))
                  (cv_MAP2_decide_ty (cv_snd (cv_snd cv0)) (cv_snd (cv_fst cv0)))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) -/
def cv_MAP2_decide_ty (cv_x_v : cv) (cv_x_v0 : cv) : cv :=
  let cv0 := cv.Pair cv_x_v0 cv_x_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_fst cv0))
      (cv_if (cv_ispair (cv_snd cv0))
        (cv.Pair (cv_bvi_tailrec_decide_ty (cv_fst (cv_fst cv0)) (cv_fst (cv_snd cv0)))
          (cv_MAP2_decide_ty (cv_snd (cv_snd cv0)) (cv_snd (cv_fst cv0))))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_i.
    cv_genlist_0_lam_Op_BlockOp_ElemA_2 cv_x_v cv_x_i =
    cv_if (cv_lt (cv$Num 0) cv_x_v)
      (let
         cv0 = cv_sub cv_x_v (cv$Num 1)
       in
         cv$Pair
           (cv$Pair (cv$Num 8)
              (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) cv_x_i))
                 (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0))))
           (cv_genlist_0_lam_Op_BlockOp_ElemA_2 cv0 (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_genlist_0_lam_Op_BlockOp_ElemA_2 (cv_x_v : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_x_v)
    (let cv0 := cv_sub cv_x_v (cv.Num 1);
    cv.Pair
      (cv.Pair (cv.Num 8)
        (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) cv_x_i)) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 0))))
      (cv_genlist_0_lam_Op_BlockOp_ElemA_2 cv0 (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_i.
    cv_genlist_0_lam_Var___1___1 cv_x_v cv_x_i =
    cv_if (cv_lt (cv$Num 0) cv_x_v)
      (let
         cv0 = cv_sub cv_x_v (cv$Num 1)
       in
         cv$Pair (cv$Pair (cv$Num 0) (cv_add cv_x_i (cv$Num 1)))
           (cv_genlist_0_lam_Var___1___1 cv0 (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_genlist_0_lam_Var___1___1 (cv_x_v : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_x_v)
    (let cv0 := cv_sub cv_x_v (cv.Num 1);
    cv.Pair (cv.Pair (cv.Num 0) (cv_add cv_x_i (cv.Num 1)))
      (cv_genlist_0_lam_Var___1___1 cv0 (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_n cv_num_args cv_c.
    cv_clos_to_bvl_code_for_recc_case cv_n cv_num_args cv_c =
    cv$Pair (cv_add cv_num_args (cv$Num 1))
      (cv$Pair (cv$Num 2)
         (cv$Pair
            (cv$Pair
               (cv$Pair (cv$Num 8)
                  (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv$Num 2)))
                     (cv$Pair (cv$Pair (cv$Num 0) cv_num_args) (cv$Num 0)))) (cv$Num 0))
            (cv$Pair (cv$Num 2)
               (cv$Pair
                  (cv_APPEND (cv_genlist_0_lam_Var___1___1 cv_num_args (cv$Num 0))
                     (cv_genlist_0_lam_Op_BlockOp_ElemA_2 cv_n (cv$Num 0))) cv_c)))) -/
def cv_clos_to_bvl_code_for_recc_case (cv_n : cv) (cv_num_args : cv) (cv_c : cv) : cv :=
  cv.Pair (cv_add cv_num_args (cv.Num 1))
    (cv.Pair (cv.Num 2)
      (cv.Pair
        (cv.Pair
          (cv.Pair (cv.Num 8)
            (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) (cv.Num 2)))
              (cv.Pair (cv.Pair (cv.Num 0) cv_num_args) (cv.Num 0))))
          (cv.Num 0))
        (cv.Pair (cv.Num 2)
          (cv.Pair
            (cv_APPEND (cv_genlist_0_lam_Var___1___1 cv_num_args (cv.Num 0))
              (cv_genlist_0_lam_Op_BlockOp_ElemA_2 cv_n (cv.Num 0)))
            cv_c))))

/- HOL4: ∀cv_y_v cv_x_v0 cv_x_v.
    cv_MAP2_code_for_recc_case_MAP_FS cv_x_v cv_x_v0 cv_y_v =
    (let
       cv0 = cv$Pair cv_x_v0 cv_x_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_ispair (cv_snd cv0))
               (cv$Pair (cv_clos_to_bvl_code_for_recc_case cv_y_v (cv_fst (cv_fst cv0)) (cv_fst (cv_snd cv0)))
                  (cv_MAP2_code_for_recc_case_MAP_FS (cv_snd (cv_snd cv0)) (cv_snd (cv_fst cv0)) cv_y_v)) (cv$Num 0))
            (cv$Num 0)) (cv$Num 0)) -/
def cv_MAP2_code_for_recc_case_MAP_FS (cv_x_v : cv) (cv_x_v0 : cv) (cv_y_v : cv) : cv :=
  let cv0 := cv.Pair cv_x_v0 cv_x_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_fst cv0))
      (cv_if (cv_ispair (cv_snd cv0))
        (cv.Pair (cv_clos_to_bvl_code_for_recc_case cv_y_v (cv_fst (cv_fst cv0)) (cv_fst (cv_snd cv0)))
          (cv_MAP2_code_for_recc_case_MAP_FS (cv_snd (cv_snd cv0)) (cv_snd (cv_fst cv0)) cv_y_v))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: (∀cv_v cv_data.
     cv_nsMap_alt cv_data cv_v =
     cv_if (cv_ispair cv_v)
       (cv$Pair (cv_MAP_lam_pair_CASE_lam_lam____ (cv_fst cv_v) cv_data) (cv_nsMap_alts cv_data (cv_snd cv_v)))
       (cv$Num 0)) ∧
  ∀cv_v cv_data.
    cv_nsMap_alts cv_data cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv$Pair (cv$Pair (cv_fst (cv_fst cv_v)) (cv_nsMap_alt cv_data (cv_snd (cv_fst cv_v))))
            (cv_nsMap_alts cv_data (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0) -/
mutual
def cv_nsMap_alt (cv_data : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv.Pair (cv_MAP_lam_pair_CASE_lam_lam____ (cv_fst cv_v) cv_data) (cv_nsMap_alts cv_data (cv_snd cv_v))) (cv.Num 0)
def cv_nsMap_alts (cv_data : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv.Pair (cv.Pair (cv_fst (cv_fst cv_v)) (cv_nsMap_alt cv_data (cv_snd (cv_fst cv_v))))
        (cv_nsMap_alts cv_data (cv_snd cv_v)))
      (cv.Num 0))
    (cv.Num 0)
end

/- HOL4: ∀cv_k cv_x cv_v.
    cv_namespace_nsBind cv_k cv_x cv_v =
    cv_if (cv_ispair cv_v) (cv$Pair (cv$Pair (cv$Pair cv_k cv_x) (cv_fst cv_v)) (cv_snd cv_v)) (cv$Num 0) -/
def cv_namespace_nsBind (cv_k : cv) (cv_x : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv.Pair (cv.Pair (cv.Pair cv_k cv_x) (cv_fst cv_v)) (cv_snd cv_v)) (cv.Num 0)

/- HOL4: ∀cv. cv_namespace_nsEmpty cv = cv$Pair (cv$Num 0) (cv$Num 0) -/
def cv_namespace_nsEmpty (cv : HOL.cv) : HOL.cv := HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)

/- HOL4: ∀cv_i cv_t.
    cv_source_to_flat_lookup_inc cv_i cv_t =
    (let
       cv0 = cv_lookup cv_i cv_t
     in
       cv_if (cv_ispair cv0) (cv$Pair (cv_snd cv0) (cv_insert cv_i (cv_add (cv_snd cv0) (cv$Num 1)) cv_t))
         (cv$Pair (cv$Num 0) (cv_insert cv_i (cv$Num 1) cv_t))) -/
def cv_source_to_flat_lookup_inc (cv_i : cv) (cv_t : cv) : cv :=
  let cv0 := cv_lookup cv_i cv_t;
  cv_if (cv_ispair cv0) (cv.Pair (cv_snd cv0) (cv_insert cv_i (cv_add (cv_snd cv0) (cv.Num 1)) cv_t))
    (cv.Pair (cv.Num 0) (cv_insert cv_i (cv.Num 1) cv_t))

/- HOL4: ∀cv_v.
    cv_source_to_flat_alloc_tags1 cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (let
            cv0 = cv_source_to_flat_alloc_tags1 (cv_snd cv_v)
          in
            cv_if (cv_ispair cv0)
              (cv_if (cv_ispair (cv_snd cv0))
                 (let
                    cv1 = cv_LENGTH (cv_snd (cv_fst cv_v));
                    cv2 =
                      cv_source_to_flat_lookup_inc (cv_if (cv_lt (cv$Num 0) cv1) (cv$Num 1) (cv$Num 0))
                        (cv_fst (cv_snd cv0))
                  in
                    cv_if (cv_ispair cv2)
                      (cv$Pair (cv_namespace_nsBind (cv_fst (cv_fst cv_v)) (cv_fst cv2) (cv_fst cv0))
                         (cv$Pair (cv_snd cv2) (cv$Pair (cv$Pair (cv_fst cv2) cv1) (cv_snd (cv_snd cv0))))) (cv$Num 0))
                 (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
      (cv$Pair (cv_namespace_nsEmpty (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
def cv_source_to_flat_alloc_tags1 (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (let cv0 := cv_source_to_flat_alloc_tags1 (cv_snd cv_v);
      cv_if (cv_ispair cv0)
        (cv_if (cv_ispair (cv_snd cv0))
          (let cv1 := cv_LENGTH (cv_snd (cv_fst cv_v));
          let cv2 :=
            cv_source_to_flat_lookup_inc (cv_if (cv_lt (cv.Num 0) cv1) (cv.Num 1) (cv.Num 0)) (cv_fst (cv_snd cv0));
          cv_if (cv_ispair cv2)
            (cv.Pair (cv_namespace_nsBind (cv_fst (cv_fst cv_v)) (cv_fst cv2) (cv_fst cv0))
              (cv.Pair (cv_snd cv2) (cv.Pair (cv.Pair (cv_fst cv2) cv1) (cv_snd (cv_snd cv0)))))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Pair (cv_namespace_nsEmpty (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0)))

/- HOL4: ∀cv_tid cv_ctors.
    cv_source_to_flat_alloc_tags cv_tid cv_ctors =
    (let
       cv0 = cv_source_to_flat_alloc_tags1 (cv_REVERSE cv_ctors)
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_snd cv0))
            (let
               cv1 = cv$Pair (cv$Num 1) (cv$Pair cv_tid (cv_REVERSE (cv_snd (cv_snd cv0))))
             in
               cv$Pair (cv_nsMap_alt cv1 (cv_fst cv0)) (cv_fst (cv_snd cv0))) (cv$Num 0)) (cv$Num 0)) -/
def cv_source_to_flat_alloc_tags (cv_tid : cv) (cv_ctors : cv) : cv :=
  let cv0 := cv_source_to_flat_alloc_tags1 (cv_REVERSE cv_ctors);
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_snd cv0))
      (let cv1 := cv.Pair (cv.Num 1) (cv.Pair cv_tid (cv_REVERSE (cv_snd (cv_snd cv0))));
      cv.Pair (cv_nsMap_alt cv1 (cv_fst cv0)) (cv_fst (cv_snd cv0)))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_source_to_flat_recordtype.next_indices.seldef.tidx cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (cv$Num 0) -/
def cv_source_to_flat_recordtype.next_indices.seldef.tidx (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (cv.Num 0)

/- HOL4: ∀cv_y_next cv_x_v cv_x_i.
    cv_list_mapi_0_lam_lam_pair_CASE_ cv_x_v cv_y_next cv_x_i =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
               (cv_source_to_flat_alloc_tags
                  (cv_add (cv_source_to_flat_recordtype.next_indices.seldef.tidx cv_y_next) cv_x_i)
                  (cv_snd (cv_snd (cv_fst cv_x_v)))) (cv$Num 0)) (cv$Num 0))
         (cv_list_mapi_0_lam_lam_pair_CASE_ (cv_snd cv_x_v) cv_y_next (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_list_mapi_0_lam_lam_pair_CASE_ (cv_x_v : cv) (cv_y_next : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
          (cv_source_to_flat_alloc_tags
            (cv_add (cv_source_to_flat_recordtype.next_indices.seldef.tidx cv_y_next) cv_x_i)
            (cv_snd (cv_snd (cv_fst cv_x_v))))
          (cv.Num 0))
        (cv.Num 0))
      (cv_list_mapi_0_lam_lam_pair_CASE_ (cv_snd cv_x_v) cv_y_next (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀v0 v1 v2.
    from_source_to_flat_source_to_flat_next_indices (next_indices v0 v1 v2) =
    cv$Pair (cv$Num v0) (cv$Pair (cv$Num v1) (cv$Num v2)) -/
def from_source_to_flat_source_to_flat_next_indices : next_indices → cv
  | { vidx := v0, tidx := v1, eidx := v2 } => cv.Pair (cv.Num v0) (cv.Pair (cv.Num v1) (cv.Num v2))

/- HOL4: from_pattern_semantics_pattern_semantics_pat Any = cv$Num 0 ∧
  from_pattern_semantics_pattern_semantics_pat (Cons v0 v1) =
  cv$Pair (cv$Num 1)
    (cv$Pair (from_option (from_pair cv$Num (from_option (from_list (from_pair cv$Num cv$Num)))) v0)
       (from_list from_pattern_semantics_pattern_semantics_pat v1)) ∧
  from_pattern_semantics_pattern_semantics_pat (Or v0 v1) =
  cv$Pair (cv$Num 2)
    (cv$Pair (from_pattern_semantics_pattern_semantics_pat v0) (from_pattern_semantics_pattern_semantics_pat v1)) ∧
  from_pattern_semantics_pattern_semantics_pat (Lit v0) = cv$Pair (cv$Num 3) (from_ast_ast_lit v0) ∧
  from_pattern_semantics_pattern_semantics_pat (Ref v0) =
  cv$Pair (cv$Num 4) (from_pattern_semantics_pattern_semantics_pat v0) -/
def from_pattern_semantics_pattern_semantics_pat : pattern_semantics.pat → cv
  | pattern_semantics.Any => cv.Num 0
  | pattern_semantics.Cons v0 v1 =>
    cv.Pair (cv.Num 1)
      (cv.Pair (from_option (from_pair cv.Num (from_option (from_list (from_pair cv.Num cv.Num)))) v0)
        (from_list from_pattern_semantics_pattern_semantics_pat v1))
  | pattern_semantics.pat.Or v0 v1 =>
    cv.Pair (cv.Num 2)
      (cv.Pair (from_pattern_semantics_pattern_semantics_pat v0) (from_pattern_semantics_pattern_semantics_pat v1))
  | pattern_semantics.Lit v0 => cv.Pair (cv.Num 3) (from_ast_ast_lit v0)
  | pattern_semantics.Ref v0 => cv.Pair (cv.Num 4) (from_pattern_semantics_pattern_semantics_pat v0)

/- HOL4: ∀cv_y_v1 cv_x_v cv_x_i.
    cv_list_mapi_0_lam_lam___Op_None_ cv_x_v cv_y_v1 cv_x_i =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv$Pair (cv_fst cv_x_v)
            (cv$Pair (cv$Num 10)
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) cv_x_i)) (cv$Pair cv_y_v1 (cv$Num 0))))))
         (cv_list_mapi_0_lam_lam___Op_None_ (cv_snd cv_x_v) cv_y_v1 (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_list_mapi_0_lam_lam___Op_None_ (cv_x_v : cv) (cv_y_v1 : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv.Pair (cv_fst cv_x_v)
        (cv.Pair (cv.Num 10)
          (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) cv_x_i)) (cv.Pair cv_y_v1 (cv.Num 0))))))
      (cv_list_mapi_0_lam_lam___Op_None_ (cv_snd cv_x_v) cv_y_v1 (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_y_t cv_x_v cv_x_i.
    cv_genlist_0_Var_LENGTH cv_x_v cv_y_t cv_x_i =
    cv_if (cv_lt (cv$Num 0) cv_x_v)
      (let
         cv0 = cv_sub cv_x_v (cv$Num 1)
       in
         cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_y_t cv_x_i))
           (cv_genlist_0_Var_LENGTH cv0 cv_y_t (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_genlist_0_Var_LENGTH (cv_x_v : cv) (cv_y_t : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_x_v)
    (let cv0 := cv_sub cv_x_v (cv.Num 1);
    cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_y_t cv_x_i))
      (cv_genlist_0_Var_LENGTH cv0 cv_y_t (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_i.
    cv_genlist_0_Var_LENGTH_1 cv_x_v cv_x_i =
    cv_if (cv_lt (cv$Num 0) cv_x_v)
      (let
         cv0 = cv_sub cv_x_v (cv$Num 1)
       in
         cv$Pair (cv$Pair (cv$Num 0) cv_x_i) (cv_genlist_0_Var_LENGTH_1 cv0 (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_genlist_0_Var_LENGTH_1 (cv_x_v : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_x_v)
    (let cv0 := cv_sub cv_x_v (cv.Num 1);
    cv.Pair (cv.Pair (cv.Num 0) cv_x_i) (cv_genlist_0_Var_LENGTH_1 cv0 (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_i.
    cv_genlist_0_lam_Var cv_x_v cv_x_i =
    cv_if (cv_lt (cv$Num 0) cv_x_v)
      (let
         cv0 = cv_sub cv_x_v (cv$Num 1)
       in
         cv$Pair (cv$Pair (cv$Num 0) cv_x_i) (cv_genlist_0_lam_Var cv0 (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_genlist_0_lam_Var (cv_x_v : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_x_v)
    (let cv0 := cv_sub cv_x_v (cv.Num 1);
    cv.Pair (cv.Pair (cv.Num 0) cv_x_i) (cv_genlist_0_lam_Var cv0 (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_y_y_n cv_y_x_i cv_x_v cv_x_i.
    cv_genlist_0_lam_Var_______2___1 cv_x_v cv_y_x_i cv_y_y_n cv_x_i =
    cv_if (cv_lt (cv$Num 0) cv_x_v)
      (let
         cv0 = cv_sub cv_x_v (cv$Num 1)
       in
         cv$Pair (cv$Pair (cv$Num 0) (cv_sub (cv_add (cv_add cv_x_i (cv$Num 2)) cv_y_y_n) cv_y_x_i))
           (cv_genlist_0_lam_Var_______2___1 cv0 cv_y_x_i cv_y_y_n (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_genlist_0_lam_Var_______2___1 (cv_x_v : cv) (cv_y_x_i : cv) (cv_y_y_n : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_x_v)
    (let cv0 := cv_sub cv_x_v (cv.Num 1);
    cv.Pair (cv.Pair (cv.Num 0) (cv_sub (cv_add (cv_add cv_x_i (cv.Num 2)) cv_y_y_n) cv_y_x_i))
      (cv_genlist_0_lam_Var_______2___1 cv0 cv_y_x_i cv_y_y_n (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_i.
    cv_genlist_0_lam_Var___3__ cv_x_v cv_x_i =
    cv_if (cv_lt (cv$Num 0) cv_x_v)
      (let
         cv0 = cv_sub cv_x_v (cv$Num 1)
       in
         cv$Pair (cv$Pair (cv$Num 0) (cv_add cv_x_i (cv$Num 3)))
           (cv_genlist_0_lam_Var___3__ cv0 (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_genlist_0_lam_Var___3__ (cv_x_v : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_x_v)
    (let cv0 := cv_sub cv_x_v (cv.Num 1);
    cv.Pair (cv.Pair (cv.Num 0) (cv_add cv_x_i (cv.Num 3))) (cv_genlist_0_lam_Var___3__ cv0 (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_i.
    cv_genlist_0_lam_Var___2___1 cv_x_v cv_x_i =
    cv_if (cv_lt (cv$Num 0) cv_x_v)
      (let
         cv0 = cv_sub cv_x_v (cv$Num 1)
       in
         cv$Pair (cv$Pair (cv$Num 0) (cv_add cv_x_i (cv$Num 2)))
           (cv_genlist_0_lam_Var___2___1 cv0 (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_genlist_0_lam_Var___2___1 (cv_x_v : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_x_v)
    (let cv0 := cv_sub cv_x_v (cv.Num 1);
    cv.Pair (cv.Pair (cv.Num 0) (cv_add cv_x_i (cv.Num 2)))
      (cv_genlist_0_lam_Var___2___1 cv0 (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_y_total_args cv_y_prev_args cv_x_v cv_x_i.
    cv_genlist_0_lam_Op_BlockOp_ElemA cv_x_v cv_y_prev_args cv_y_total_args cv_x_i =
    cv_if (cv_lt (cv$Num 0) cv_x_v)
      (let
         cv0 = cv_sub cv_x_v (cv$Num 1)
       in
         cv$Pair
           (cv$Pair (cv$Num 8)
              (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv_add cv_x_i (cv$Num 3))))
                 (cv$Pair (cv$Pair (cv$Num 0) (cv_add (cv_sub cv_y_total_args cv_y_prev_args) (cv$Num 1))) (cv$Num 0))))
           (cv_genlist_0_lam_Op_BlockOp_ElemA cv0 cv_y_prev_args cv_y_total_args (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_genlist_0_lam_Op_BlockOp_ElemA (cv_x_v : cv) (cv_y_prev_args : cv) (cv_y_total_args : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_x_v)
    (let cv0 := cv_sub cv_x_v (cv.Num 1);
    cv.Pair
      (cv.Pair (cv.Num 8)
        (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) (cv_add cv_x_i (cv.Num 3))))
          (cv.Pair (cv.Pair (cv.Num 0) (cv_add (cv_sub cv_y_total_args cv_y_prev_args) (cv.Num 1))) (cv.Num 0))))
      (cv_genlist_0_lam_Op_BlockOp_ElemA cv0 cv_y_prev_args cv_y_total_args (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_y_cl cv_x_v cv_x_i.
    cv_genlist_0_lam_Op_BlockOp_ElemA_1 cv_x_v cv_y_cl cv_x_i =
    cv_if (cv_lt (cv$Num 0) cv_x_v)
      (let
         cv0 = cv_sub cv_x_v (cv$Num 1)
       in
         cv$Pair
           (cv$Pair (cv$Num 8)
              (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv_add cv_x_i (cv$Num 2)))) (cv$Pair cv_y_cl (cv$Num 0))))
           (cv_genlist_0_lam_Op_BlockOp_ElemA_1 cv0 cv_y_cl (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_genlist_0_lam_Op_BlockOp_ElemA_1 (cv_x_v : cv) (cv_y_cl : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_x_v)
    (let cv0 := cv_sub cv_x_v (cv.Num 1);
    cv.Pair
      (cv.Pair (cv.Num 8)
        (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) (cv_add cv_x_i (cv.Num 2)))) (cv.Pair cv_y_cl (cv.Num 0))))
      (cv_genlist_0_lam_Op_BlockOp_ElemA_1 cv0 cv_y_cl (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_n. cv_clos_to_bvl_mk_label cv_n = cv$Pair (cv$Num 8) (cv$Pair (cv$Pair (cv$Num 0) cv_n) (cv$Num 0)) -/
def cv_clos_to_bvl_mk_label (cv_n : cv) : cv :=
  cv.Pair (cv.Num 8) (cv.Pair (cv.Pair (cv.Num 0) cv_n) (cv.Num 0))

/- HOL4: ∀cv_max_app cv_tot cv_prev.
    cv_clos_to_bvl_partial_app_fn_location cv_max_app cv_tot cv_prev =
    cv_add (cv_add cv_max_app (cv_div (cv_mul cv_tot (cv_sub cv_tot (cv$Num 1))) (cv$Num 2))) cv_prev -/
def cv_clos_to_bvl_partial_app_fn_location (cv_max_app : cv) (cv_tot : cv) (cv_prev : cv) : cv :=
  cv_add (cv_add cv_max_app (cv_div (cv_mul cv_tot (cv_sub cv_tot (cv.Num 1))) (cv.Num 2))) cv_prev

/- HOL4: ∀cv_y_y_max_app cv_y_x_i cv_x_v cv_x_i.
    cv_genlist_0_lam_mk_label_partial cv_x_v cv_y_x_i cv_y_y_max_app cv_x_i =
    cv_if (cv_lt (cv$Num 0) cv_x_v)
      (let
         cv0 = cv_sub cv_x_v (cv$Num 1)
       in
         cv$Pair (cv_clos_to_bvl_mk_label (cv_clos_to_bvl_partial_app_fn_location cv_y_y_max_app cv_y_x_i cv_x_i))
           (cv_genlist_0_lam_mk_label_partial cv0 cv_y_x_i cv_y_y_max_app (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_genlist_0_lam_mk_label_partial (cv_x_v : cv) (cv_y_x_i : cv) (cv_y_y_max_app : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_x_v)
    (let cv0 := cv_sub cv_x_v (cv.Num 1);
    cv.Pair (cv_clos_to_bvl_mk_label (cv_clos_to_bvl_partial_app_fn_location cv_y_y_max_app cv_y_x_i cv_x_i))
      (cv_genlist_0_lam_mk_label_partial cv0 cv_y_x_i cv_y_y_max_app (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_y_max_app cv_x_v cv_x_i.
    cv_genlist_0_lam_Op_BlockOp_Cons_ cv_x_v cv_y_max_app cv_x_i =
    cv_if (cv_lt (cv$Num 0) cv_x_v)
      (let
         cv0 = cv_sub cv_x_v (cv$Num 1)
       in
         cv$Pair
           (cv$Pair (cv$Num 8)
              (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv$Num 0)))
                 (cv_REVERSE (cv_genlist_0_lam_mk_label_partial cv_x_i cv_x_i cv_y_max_app (cv$Num 0)))))
           (cv_genlist_0_lam_Op_BlockOp_Cons_ cv0 cv_y_max_app (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_genlist_0_lam_Op_BlockOp_Cons_ (cv_x_v : cv) (cv_y_max_app : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_x_v)
    (let cv0 := cv_sub cv_x_v (cv.Num 1);
    cv.Pair
      (cv.Pair (cv.Num 8)
        (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv.Num 0)))
          (cv_REVERSE (cv_genlist_0_lam_mk_label_partial cv_x_i cv_x_i cv_y_max_app (cv.Num 0)))))
      (cv_genlist_0_lam_Op_BlockOp_Cons_ cv0 cv_y_max_app (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_n. cv_clos_to_bvl_generic_app_fn_location cv_n = cv_n -/
def cv_clos_to_bvl_generic_app_fn_location (cv_n : cv) : cv := cv_n

/- HOL4: ∀cv_cl cv_args.
    cv_clos_to_bvl_mk_cl_call cv_cl cv_args =
    cv$Pair (cv$Num 1)
      (cv$Pair
         (cv$Pair (cv$Num 8)
            (cv$Pair
               (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 16) (cv$Pair (cv$Num 1) (cv_sub (cv_LENGTH cv_args) (cv$Num 1)))))
               (cv$Pair
                  (cv$Pair (cv$Num 8)
                     (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv$Num 1))) (cv$Pair cv_cl (cv$Num 0))))
                  (cv$Num 0))))
         (cv$Pair
            (cv$Pair (cv$Num 6)
               (cv$Pair (cv_sub (cv_LENGTH cv_args) (cv$Num 1))
                  (cv$Pair (cv$Num 0)
                     (cv_APPEND (cv_APPEND cv_args (cv$Pair cv_cl (cv$Num 0)))
                        (cv$Pair
                           (cv$Pair (cv$Num 8)
                              (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv$Num 0))) (cv$Pair cv_cl (cv$Num 0))))
                           (cv$Num 0))))))
            (cv$Pair (cv$Num 6)
               (cv$Pair (cv$Num 0)
                  (cv$Pair
                     (cv$Pair (cv$Num 1)
                        (cv_clos_to_bvl_generic_app_fn_location (cv_sub (cv_LENGTH cv_args) (cv$Num 1))))
                     (cv_APPEND cv_args (cv$Pair cv_cl (cv$Num 0)))))))) -/
def cv_clos_to_bvl_mk_cl_call (cv_cl : cv) (cv_args : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair
      (cv.Pair (cv.Num 8)
        (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 16) (cv.Pair (cv.Num 1) (cv_sub (cv_LENGTH cv_args) (cv.Num 1)))))
          (cv.Pair
            (cv.Pair (cv.Num 8)
              (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) (cv.Num 1))) (cv.Pair cv_cl (cv.Num 0))))
            (cv.Num 0))))
      (cv.Pair
        (cv.Pair (cv.Num 6)
          (cv.Pair (cv_sub (cv_LENGTH cv_args) (cv.Num 1))
            (cv.Pair (cv.Num 0)
              (cv_APPEND (cv_APPEND cv_args (cv.Pair cv_cl (cv.Num 0)))
                (cv.Pair
                  (cv.Pair (cv.Num 8)
                    (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) (cv.Num 0))) (cv.Pair cv_cl (cv.Num 0))))
                  (cv.Num 0))))))
        (cv.Pair (cv.Num 6)
          (cv.Pair (cv.Num 0)
            (cv.Pair
              (cv.Pair (cv.Num 1) (cv_clos_to_bvl_generic_app_fn_location (cv_sub (cv_LENGTH cv_args) (cv.Num 1))))
              (cv_APPEND cv_args (cv.Pair cv_cl (cv.Num 0))))))))

/- HOL4: ∀cv_y_n cv_x_v cv_x_i.
    cv_genlist_0_lam_Let_CONS_Call_NO cv_x_v cv_y_n cv_x_i =
    cv_if (cv_lt (cv$Num 0) cv_x_v)
      (let
         cv0 = cv_sub cv_x_v (cv$Num 1)
       in
         cv$Pair
           (cv$Pair (cv$Num 2)
              (cv$Pair
                 (cv$Pair
                    (cv$Pair (cv$Num 6)
                       (cv$Pair cv_x_i
                          (cv$Pair (cv$Num 0)
                             (cv_APPEND
                                (cv_APPEND
                                   (cv_genlist_0_lam_Var_______2___1 (cv_add cv_x_i (cv$Num 1)) cv_x_i cv_y_n (cv$Num 0))
                                   (cv$Pair (cv$Pair (cv$Num 0) (cv_add cv_y_n (cv$Num 3))) (cv$Num 0)))
                                (cv$Pair
                                   (cv$Pair (cv$Num 8)
                                      (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv$Num 0)))
                                         (cv$Pair (cv$Pair (cv$Num 0) (cv_add cv_y_n (cv$Num 3))) (cv$Num 0))))
                                   (cv$Num 0)))))) (cv$Num 0))
                 (cv_clos_to_bvl_mk_cl_call (cv$Pair (cv$Num 0) (cv$Num 0))
                    (cv_genlist_0_lam_Var___3__ (cv_sub cv_y_n cv_x_i) (cv$Num 0)))))
           (cv_genlist_0_lam_Let_CONS_Call_NO cv0 cv_y_n (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_genlist_0_lam_Let_CONS_Call_NO (cv_x_v : cv) (cv_y_n : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_x_v)
    (let cv0 := cv_sub cv_x_v (cv.Num 1);
    cv.Pair
      (cv.Pair (cv.Num 2)
        (cv.Pair
          (cv.Pair
            (cv.Pair (cv.Num 6)
              (cv.Pair cv_x_i
                (cv.Pair (cv.Num 0)
                  (cv_APPEND
                    (cv_APPEND (cv_genlist_0_lam_Var_______2___1 (cv_add cv_x_i (cv.Num 1)) cv_x_i cv_y_n (cv.Num 0))
                      (cv.Pair (cv.Pair (cv.Num 0) (cv_add cv_y_n (cv.Num 3))) (cv.Num 0)))
                    (cv.Pair
                      (cv.Pair (cv.Num 8)
                        (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) (cv.Num 0)))
                          (cv.Pair (cv.Pair (cv.Num 0) (cv_add cv_y_n (cv.Num 3))) (cv.Num 0))))
                      (cv.Num 0))))))
            (cv.Num 0))
          (cv_clos_to_bvl_mk_cl_call (cv.Pair (cv.Num 0) (cv.Num 0))
            (cv_genlist_0_lam_Var___3__ (cv_sub cv_y_n cv_x_i) (cv.Num 0)))))
      (cv_genlist_0_lam_Let_CONS_Call_NO cv0 cv_y_n (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_total_args cv_prev_args.
    cv_clos_to_bvl_generate_partial_app_closure_fn cv_total_args cv_prev_args =
    cv$Pair (cv$Num 2)
      (cv$Pair
         (cv$Pair
            (cv$Pair (cv$Num 8)
               (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv$Num 2)))
                  (cv$Pair (cv$Pair (cv$Num 0) (cv_sub cv_total_args cv_prev_args)) (cv$Num 0)))) (cv$Num 0))
         (cv$Pair (cv$Num 6)
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 0)
                  (cv_APPEND
                     (cv_APPEND
                        (cv_APPEND (cv_genlist_0_lam_Var___1___1 (cv_sub cv_total_args cv_prev_args) (cv$Num 0))
                           (cv_genlist_0_lam_Op_BlockOp_ElemA (cv_add cv_prev_args (cv$Num 1)) cv_prev_args
                              cv_total_args (cv$Num 0))) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0)))
                     (cv$Pair
                        (cv$Pair (cv$Num 8)
                           (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv$Num 0)))
                              (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0)))) (cv$Num 0))))))) -/
def cv_clos_to_bvl_generate_partial_app_closure_fn (cv_total_args : cv) (cv_prev_args : cv) : cv :=
  cv.Pair (cv.Num 2)
    (cv.Pair
      (cv.Pair
        (cv.Pair (cv.Num 8)
          (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) (cv.Num 2)))
            (cv.Pair (cv.Pair (cv.Num 0) (cv_sub cv_total_args cv_prev_args)) (cv.Num 0))))
        (cv.Num 0))
      (cv.Pair (cv.Num 6)
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 0)
            (cv_APPEND
              (cv_APPEND
                (cv_APPEND (cv_genlist_0_lam_Var___1___1 (cv_sub cv_total_args cv_prev_args) (cv.Num 0))
                  (cv_genlist_0_lam_Op_BlockOp_ElemA (cv_add cv_prev_args (cv.Num 1)) cv_prev_args cv_total_args
                    (cv.Num 0)))
                (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 0)))
              (cv.Pair
                (cv.Pair (cv.Num 8)
                  (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) (cv.Num 0)))
                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 0))))
                (cv.Num 0)))))))

/- HOL4: ∀cv_y_x_i cv_x_v cv_x_i.
    cv_genlist_0_lam_______1_generate cv_x_v cv_y_x_i cv_x_i =
    cv_if (cv_lt (cv$Num 0) cv_x_v)
      (let
         cv0 = cv_sub cv_x_v (cv$Num 1)
       in
         cv$Pair
           (cv$Pair (cv_add (cv_sub cv_y_x_i cv_x_i) (cv$Num 1))
              (cv_clos_to_bvl_generate_partial_app_closure_fn cv_y_x_i cv_x_i))
           (cv_genlist_0_lam_______1_generate cv0 cv_y_x_i (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_genlist_0_lam_______1_generate (cv_x_v : cv) (cv_y_x_i : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_x_v)
    (let cv0 := cv_sub cv_x_v (cv.Num 1);
    cv.Pair
      (cv.Pair (cv_add (cv_sub cv_y_x_i cv_x_i) (cv.Num 1))
        (cv_clos_to_bvl_generate_partial_app_closure_fn cv_y_x_i cv_x_i))
      (cv_genlist_0_lam_______1_generate cv0 cv_y_x_i (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_i.
    cv_genlist_0_lam_genlist_0_lam___ cv_x_v cv_x_i =
    cv_if (cv_lt (cv$Num 0) cv_x_v)
      (let
         cv0 = cv_sub cv_x_v (cv$Num 1)
       in
         cv$Pair (cv_genlist_0_lam_______1_generate cv_x_i cv_x_i (cv$Num 0))
           (cv_genlist_0_lam_genlist_0_lam___ cv0 (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_genlist_0_lam_genlist_0_lam___ (cv_x_v : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_x_v)
    (let cv0 := cv_sub cv_x_v (cv.Num 1);
    cv.Pair (cv_genlist_0_lam_______1_generate cv_x_i cv_x_i (cv.Num 0))
      (cv_genlist_0_lam_genlist_0_lam___ cv0 (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_n.
    cv_presLang_num_to_varn_aux cv_n =
    cv_if (cv_lt cv_n (cv$Num 26)) (cv$Pair (cv_add (cv$Num 97) cv_n) (cv$Num 0))
      (cv_APPEND (cv_presLang_num_to_varn_aux (cv_sub (cv_div cv_n (cv$Num 26)) (cv$Num 1)))
         (cv$Pair (cv_add (cv$Num 97) (cv_mod cv_n (cv$Num 26))) (cv$Num 0))) -/
def cv_presLang_num_to_varn_aux (cv_n : cv) : cv :=
  cv_if (cv_lt cv_n (cv.Num 26)) (cv.Pair (cv_add (cv.Num 97) cv_n) (cv.Num 0))
    (cv_APPEND (cv_presLang_num_to_varn_aux (cv_sub (cv_div cv_n (cv.Num 26)) (cv.Num 1)))
      (cv.Pair (cv_add (cv.Num 97) (cv_mod cv_n (cv.Num 26))) (cv.Num 0)))

/- HOL4: ∀cv_n. cv_presLang_num_to_varn cv_n = cv$Pair (cv$Num 0) (cv_presLang_num_to_varn_aux cv_n) -/
def cv_presLang_num_to_varn (cv_n : cv) : cv := cv.Pair (cv.Num 0) (cv_presLang_num_to_varn_aux cv_n)

/- HOL4: ∀cv_n. cv_presLang_display_num_as_varn cv_n = cv_presLang_string_imp (cv_presLang_num_to_varn cv_n) -/
def cv_presLang_display_num_as_varn (cv_n : cv) : cv := cv_presLang_string_imp (cv_presLang_num_to_varn cv_n)

/- HOL4: ∀cv_y_h cv_x_v cv_x_i.
    cv_genlist_0_lam_display_num_as_v cv_x_v cv_y_h cv_x_i =
    cv_if (cv_lt (cv$Num 0) cv_x_v)
      (let
         cv0 = cv_sub cv_x_v (cv$Num 1)
       in
         cv$Pair (cv_presLang_display_num_as_varn (cv_add cv_y_h cv_x_i))
           (cv_genlist_0_lam_display_num_as_v cv0 cv_y_h (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_genlist_0_lam_display_num_as_v (cv_x_v : cv) (cv_y_h : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_x_v)
    (let cv0 := cv_sub cv_x_v (cv.Num 1);
    cv.Pair (cv_presLang_display_num_as_varn (cv_add cv_y_h cv_x_i))
      (cv_genlist_0_lam_display_num_as_v cv0 cv_y_h (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

theorem _root_.HOL.cv_TAKE_num (n v : cv) (h : cvp v = 0) : c2n (cv_LENGTH (cv_TAKE n v)) = 0 := by
  rw [cv_TAKE]; simp [cv_if, CvLess.c2b_ispair, h, cv_LENGTH_num, c2n]
theorem _root_.HOL.cv_TAKE_le (n v : cv) : c2n (cv_LENGTH (cv_TAKE n v)) ≤ c2n n := by
  induction v generalizing n with
  | Num k => rw [cv_TAKE_num _ _ rfl]; exact Nat.zero_le _
  | Pair a b _ ih =>
    rw [cv_TAKE]; simp only [cv_if, CvLess.c2b_ispair, cvp, if_true, cv_snd]
    split
    · rw [cv_LENGTH_pair]; have := ih (cv_sub n (.Num 1)); rename_i h; simp only [CvLess.c2b_lt, cv_sub, c2n] at *; omega
    · rw [cv_LENGTH_num]; exact Nat.zero_le _
theorem _root_.HOL.cv_DROP_le (n v : cv) : c2n (cv_LENGTH (cv_DROP n v)) ≤ c2n (cv_LENGTH v) - c2n n := by
  induction v generalizing n with
  | Num k => rw [cv_DROP]; simp [cv_if, CvLess.c2b_ispair, cvp, cv_LENGTH_num, c2n]
  | Pair a b _ ih =>
    rw [cv_DROP]; simp only [cv_if, CvLess.c2b_ispair, cvp, if_true, cv_snd]
    split
    · rw [cv_LENGTH_pair]; have := ih (cv_sub n (.Num 1)); rename_i h; simp only [CvLess.c2b_lt, cv_sub, c2n] at *; omega
    · rename_i h; rw [cv_LENGTH_pair]
      have := CvLess.fact n; simp only [CvLess.c2b_lt, CvLess.n_num, CvLess.p_num] at h
      simp only [cv_LENGTH_pair, true_and] at *; omega

/- HOL4: ∀cv_xs cv_n.
    cv_bvl_jump_JumpList cv_n cv_xs =
    (let
       cv0 = cv_LENGTH cv_xs
     in
       cv_if (cv_lt (cv$Num 0) cv0)
         (cv_if (cv_eq cv0 (cv$Num 1)) (cv_fst cv_xs)
            (let
               cv1 = cv_div cv0 (cv$Num 2);
               cv2 = cv_TAKE cv1 cv_xs;
               cv3 = cv_DROP cv1 cv_xs;
               cv4 =
                 cv_if
                   (cv_if (cv_lt (cv_add cv_n cv0) (cv$Num 1000000)) (cv_lt (cv_add cv_n cv1) (cv$Num 1000000))
                      (cv$Num 0))
                   (cv$Pair (cv$Num 8)
                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 11) (cv$Num 5)))
                         (cv$Pair
                            (cv$Pair (cv$Num 8)
                               (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv_add cv_n cv1))) (cv$Num 0)))
                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0)))))
                   (cv$Pair (cv$Num 8)
                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6))
                         (cv$Pair
                            (cv$Pair (cv$Num 8)
                               (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv_add cv_n cv1))) (cv$Num 0)))
                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0)))))
             in
               cv$Pair (cv$Num 1)
                 (cv$Pair cv4 (cv$Pair (cv_bvl_jump_JumpList cv_n cv2) (cv_bvl_jump_JumpList (cv_add cv_n cv1) cv3)))))
         (cv$Pair (cv$Num 8) (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))) -/
def cv_bvl_jump_JumpList : cv → cv → cv
  | cv_n, cv_xs =>
    let cv0 := cv_LENGTH cv_xs;
    if h : c2b (cv_lt (cv.Num 0) cv0) then
      if h : c2b (cv_eq cv0 (cv.Num 1)) then cv_fst cv_xs
      else
        let cv1 := cv_div cv0 (cv.Num 2);
        let cv2 := cv_TAKE cv1 cv_xs;
        let cv3 := cv_DROP cv1 cv_xs;
        let cv4 :=
          cv_if (cv_if (cv_lt (cv_add cv_n cv0) (cv.Num 1000000)) (cv_lt (cv_add cv_n cv1) (cv.Num 1000000)) (cv.Num 0))
            (cv.Pair (cv.Num 8)
              (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 11) (cv.Num 5)))
                (cv.Pair
                  (cv.Pair (cv.Num 8) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv_add cv_n cv1))) (cv.Num 0)))
                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 0)))))
            (cv.Pair (cv.Num 8)
              (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 6))
                (cv.Pair
                  (cv.Pair (cv.Num 8) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv_add cv_n cv1))) (cv.Num 0)))
                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 0)))));
        cv.Pair (cv.Num 1)
          (cv.Pair cv4 (cv.Pair (cv_bvl_jump_JumpList cv_n cv2) (cv_bvl_jump_JumpList (cv_add cv_n cv1) cv3)))
    else cv.Pair (cv.Num 8) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0))
  termination_by _ xs => c2n (cv_LENGTH xs)
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_x cv_xs.
    cv_bvl_jump_Jump cv_x cv_xs =
    cv$Pair (cv$Num 2) (cv$Pair (cv$Pair cv_x (cv$Num 0)) (cv_bvl_jump_JumpList (cv$Num 0) cv_xs)) -/
def cv_bvl_jump_Jump (cv_x : cv) (cv_xs : cv) : cv :=
  cv.Pair (cv.Num 2) (cv.Pair (cv.Pair cv_x (cv.Num 0)) (cv_bvl_jump_JumpList (cv.Num 0) cv_xs))

/- HOL4: ∀cv_x_x cv_x_v.
    cv_FUNPOW_Tick cv_x_x cv_x_v =
    cv_if (cv_lt (cv$Num 0) cv_x_v)
      (let cv0 = cv_sub cv_x_v (cv$Num 1) in cv_FUNPOW_Tick (cv$Pair (cv$Num 5) cv_x_x) cv0) cv_x_x -/
def cv_FUNPOW_Tick (cv_x_x : cv) (cv_x_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_x_v)
    (let cv0 := cv_sub cv_x_v (cv.Num 1);
    cv_FUNPOW_Tick (cv.Pair (cv.Num 5) cv_x_x) cv0)
    cv_x_x

/- HOL4: ∀cv_n cv_e. cv_bvl_mk_tick cv_n cv_e = cv_FUNPOW_Tick cv_e cv_n -/
def cv_bvl_mk_tick (cv_n : cv) (cv_e : cv) : cv := cv_FUNPOW_Tick cv_e cv_n

/- HOL4: ∀cv_b cv_i.
    cv_clos_to_bvl_mk_el cv_b cv_i =
    cv$Pair (cv$Num 8) (cv$Pair (cv$Pair (cv$Num 6) (cv$Num 2)) (cv$Pair cv_i (cv$Pair cv_b (cv$Num 0)))) -/
def cv_clos_to_bvl_mk_el (cv_b : cv) (cv_i : cv) : cv :=
  cv.Pair (cv.Num 8) (cv.Pair (cv.Pair (cv.Num 6) (cv.Num 2)) (cv.Pair cv_i (cv.Pair cv_b (cv.Num 0))))

/- HOL4: ∀cv_max_app cv_tot_exp cv_prev_exp.
    cv_clos_to_bvl_partial_app_fn_location_code cv_max_app cv_tot_exp cv_prev_exp =
    cv_clos_to_bvl_mk_el
      (cv_clos_to_bvl_mk_el
         (cv$Pair (cv$Num 8) (cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0))) cv_tot_exp)
      cv_prev_exp -/
def cv_clos_to_bvl_partial_app_fn_location_code (cv_max_app : cv) (cv_tot_exp : cv) (cv_prev_exp : cv) : cv :=
  cv_clos_to_bvl_mk_el
    (cv_clos_to_bvl_mk_el (cv.Pair (cv.Num 8) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0)))
      cv_tot_exp)
    cv_prev_exp

/- HOL4: ∀cv_max_app cv_n.
    cv_clos_to_bvl_generate_generic_app cv_max_app cv_n =
    cv$Pair (cv$Num 2)
      (cv$Pair
         (cv$Pair
            (cv$Pair (cv$Num 8)
               (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 11) (cv$Num 1)))
                  (cv$Pair (cv_clos_to_bvl_mk_const (cv_add cv_n (cv$Num 1)))
                     (cv$Pair
                        (cv$Pair (cv$Num 8)
                           (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv$Num 1)))
                              (cv$Pair (cv$Pair (cv$Num 0) (cv_add cv_n (cv$Num 1))) (cv$Num 0)))) (cv$Num 0)))))
            (cv$Num 0))
         (cv$Pair (cv$Num 1)
            (cv$Pair
               (cv$Pair (cv$Num 8)
                  (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 11) (cv$Num 5)))
                     (cv$Pair (cv_clos_to_bvl_mk_const (cv$Num 0)) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0)))))
               (cv$Pair
                  (cv_bvl_jump_Jump
                     (cv$Pair (cv$Num 8)
                        (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv$Num 1)))
                           (cv$Pair (cv$Pair (cv$Num 0) (cv_add cv_n (cv$Num 2))) (cv$Num 0))))
                     (cv_genlist_0_lam_Let_CONS_Call_NO cv_n cv_n (cv$Num 0)))
                  (cv_bvl_mk_tick cv_n
                     (cv$Pair (cv$Num 1)
                        (cv$Pair
                           (cv$Pair (cv$Num 8)
                              (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 4) (cv$Num 30)))
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv_add cv_n (cv$Num 2))) (cv$Num 0))))
                           (cv$Pair
                              (cv$Pair (cv$Num 8)
                                 (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv$Num 31)))
                                    (cv_REVERSE
                                       (cv$Pair
                                          (cv_clos_to_bvl_partial_app_fn_location_code cv_max_app
                                             (cv$Pair (cv$Num 8)
                                                (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv$Num 1)))
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv_add cv_n (cv$Num 2))) (cv$Num 0))))
                                             (cv_clos_to_bvl_mk_const cv_n))
                                          (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                             (cv$Pair (cv$Pair (cv$Num 0) (cv_add cv_n (cv$Num 2)))
                                                (cv_genlist_0_lam_Var___1___1 (cv_add cv_n (cv$Num 1)) (cv$Num 0))))))))
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair
                                    (cv$Pair
                                       (cv$Pair (cv$Num 8)
                                          (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 11) (cv$Num 1)))
                                             (cv$Pair (cv_clos_to_bvl_mk_const (cv$Num 3))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 8)
                                                      (cv$Pair (cv$Pair (cv$Num 4) (cv$Num 5))
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv_add cv_n (cv$Num 2)))
                                                            (cv$Num 0)))) (cv$Num 0))))) (cv$Num 0))
                                    (cv$Pair (cv$Num 8)
                                       (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 9) (cv$Num 31)))
                                          (cv_REVERSE
                                             (cv$Pair (cv$Pair (cv$Num 0) (cv_add cv_n (cv$Num 3)))
                                                (cv$Pair (cv_clos_to_bvl_mk_const (cv$Num 3))
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 8)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 11) (cv$Num 0)))
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                                  (cv$Pair
                                                                     (cv_clos_to_bvl_mk_const (cv_add cv_n (cv$Num 4)))
                                                                     (cv$Num 0)))))
                                                         (cv$Pair
                                                            (cv_clos_to_bvl_partial_app_fn_location_code cv_max_app
                                                               (cv$Pair (cv$Num 8)
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 2)
                                                                        (cv$Pair (cv$Num 11) (cv$Num 0)))
                                                                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 8)
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 2)
                                                                                    (cv$Pair (cv$Num 11) (cv$Num 0)))
                                                                                 (cv$Pair
                                                                                    (cv_clos_to_bvl_mk_const
                                                                                       (cv_add cv_n (cv$Num 1)))
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 0) (cv$Num 1))
                                                                                       (cv$Num 0))))) (cv$Num 0)))))
                                                               (cv$Pair (cv$Num 8)
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 2)
                                                                        (cv$Pair (cv$Num 11) (cv$Num 0)))
                                                                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                                        (cv$Pair (cv_clos_to_bvl_mk_const cv_n)
                                                                           (cv$Num 0))))))
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 8)
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 4)
                                                                           (cv$Pair (cv$Num 1) (cv$Num 2)))
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 0) (cv_add cv_n (cv$Num 3)))
                                                                           (cv$Num 0))))
                                                                  (cv_genlist_0_lam_Var___2___1 (cv_add cv_n (cv$Num 1))
                                                                     (cv$Num 0)))))))))))))))))))))) -/
def cv_clos_to_bvl_generate_generic_app (cv_max_app : cv) (cv_n : cv) : cv :=
  cv.Pair (cv.Num 2)
    (cv.Pair
      (cv.Pair
        (cv.Pair (cv.Num 8)
          (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 11) (cv.Num 1)))
            (cv.Pair (cv_clos_to_bvl_mk_const (cv_add cv_n (cv.Num 1)))
              (cv.Pair
                (cv.Pair (cv.Num 8)
                  (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) (cv.Num 1)))
                    (cv.Pair (cv.Pair (cv.Num 0) (cv_add cv_n (cv.Num 1))) (cv.Num 0))))
                (cv.Num 0)))))
        (cv.Num 0))
      (cv.Pair (cv.Num 1)
        (cv.Pair
          (cv.Pair (cv.Num 8)
            (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 11) (cv.Num 5)))
              (cv.Pair (cv_clos_to_bvl_mk_const (cv.Num 0)) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 0)))))
          (cv.Pair
            (cv_bvl_jump_Jump
              (cv.Pair (cv.Num 8)
                (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) (cv.Num 1)))
                  (cv.Pair (cv.Pair (cv.Num 0) (cv_add cv_n (cv.Num 2))) (cv.Num 0))))
              (cv_genlist_0_lam_Let_CONS_Call_NO cv_n cv_n (cv.Num 0)))
            (cv_bvl_mk_tick cv_n
              (cv.Pair (cv.Num 1)
                (cv.Pair
                  (cv.Pair (cv.Num 8)
                    (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 4) (cv.Num 30)))
                      (cv.Pair (cv.Pair (cv.Num 0) (cv_add cv_n (cv.Num 2))) (cv.Num 0))))
                  (cv.Pair
                    (cv.Pair (cv.Num 8)
                      (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv.Num 31)))
                        (cv_REVERSE
                          (cv.Pair
                            (cv_clos_to_bvl_partial_app_fn_location_code cv_max_app
                              (cv.Pair (cv.Num 8)
                                (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) (cv.Num 1)))
                                  (cv.Pair (cv.Pair (cv.Num 0) (cv_add cv_n (cv.Num 2))) (cv.Num 0))))
                              (cv_clos_to_bvl_mk_const cv_n))
                            (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0))
                              (cv.Pair (cv.Pair (cv.Num 0) (cv_add cv_n (cv.Num 2)))
                                (cv_genlist_0_lam_Var___1___1 (cv_add cv_n (cv.Num 1)) (cv.Num 0))))))))
                    (cv.Pair (cv.Num 2)
                      (cv.Pair
                        (cv.Pair
                          (cv.Pair (cv.Num 8)
                            (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 11) (cv.Num 1)))
                              (cv.Pair (cv_clos_to_bvl_mk_const (cv.Num 3))
                                (cv.Pair
                                  (cv.Pair (cv.Num 8)
                                    (cv.Pair (cv.Pair (cv.Num 4) (cv.Num 5))
                                      (cv.Pair (cv.Pair (cv.Num 0) (cv_add cv_n (cv.Num 2))) (cv.Num 0))))
                                  (cv.Num 0)))))
                          (cv.Num 0))
                        (cv.Pair (cv.Num 8)
                          (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 9) (cv.Num 31)))
                            (cv_REVERSE
                              (cv.Pair (cv.Pair (cv.Num 0) (cv_add cv_n (cv.Num 3)))
                                (cv.Pair (cv_clos_to_bvl_mk_const (cv.Num 3))
                                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0))
                                    (cv.Pair
                                      (cv.Pair (cv.Num 8)
                                        (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 11) (cv.Num 0)))
                                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0))
                                            (cv.Pair (cv_clos_to_bvl_mk_const (cv_add cv_n (cv.Num 4))) (cv.Num 0)))))
                                      (cv.Pair
                                        (cv_clos_to_bvl_partial_app_fn_location_code cv_max_app
                                          (cv.Pair (cv.Num 8)
                                            (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 11) (cv.Num 0)))
                                              (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0))
                                                (cv.Pair
                                                  (cv.Pair (cv.Num 8)
                                                    (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 11) (cv.Num 0)))
                                                      (cv.Pair (cv_clos_to_bvl_mk_const (cv_add cv_n (cv.Num 1)))
                                                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0)))))
                                                  (cv.Num 0)))))
                                          (cv.Pair (cv.Num 8)
                                            (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 11) (cv.Num 0)))
                                              (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0))
                                                (cv.Pair (cv_clos_to_bvl_mk_const cv_n) (cv.Num 0))))))
                                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1))
                                          (cv.Pair
                                            (cv.Pair (cv.Num 8)
                                              (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) (cv.Num 2)))
                                                (cv.Pair (cv.Pair (cv.Num 0) (cv_add cv_n (cv.Num 3))) (cv.Num 0))))
                                            (cv_genlist_0_lam_Var___2___1 (cv_add cv_n (cv.Num 1))
                                              (cv.Num 0))))))))))))))))))))))

/- HOL4: ∀cv_y_max_app cv_x_v cv_x_i.
    cv_genlist_0_lam_____2_generate_g cv_x_v cv_y_max_app cv_x_i =
    cv_if (cv_lt (cv$Num 0) cv_x_v)
      (let
         cv0 = cv_sub cv_x_v (cv$Num 1)
       in
         cv$Pair (cv$Pair (cv_add cv_x_i (cv$Num 2)) (cv_clos_to_bvl_generate_generic_app cv_y_max_app cv_x_i))
           (cv_genlist_0_lam_____2_generate_g cv0 cv_y_max_app (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_genlist_0_lam_____2_generate_g (cv_x_v : cv) (cv_y_max_app : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_x_v)
    (let cv0 := cv_sub cv_x_v (cv.Num 1);
    cv.Pair (cv.Pair (cv_add cv_x_i (cv.Num 2)) (cv_clos_to_bvl_generate_generic_app cv_y_max_app cv_x_i))
      (cv_genlist_0_lam_____2_generate_g cv0 cv_y_max_app (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_Let_None_NONE_App_None_S cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 9)
         (cv$Pair (cv$Num 3)
            (cv$Pair (cv$Num 0) (cv$Pair (cv_fst cv_x_v) (cv_FOLDR_Let_None_NONE_App_None_S (cv_snd cv_x_v) cv_x_e)))))
      cv_x_e -/
def cv_FOLDR_Let_None_NONE_App_None_S (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 9)
      (cv.Pair (cv.Num 3)
        (cv.Pair (cv.Num 0) (cv.Pair (cv_fst cv_x_v) (cv_FOLDR_Let_None_NONE_App_None_S (cv_snd cv_x_v) cv_x_e)))))
    cv_x_e

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_lam_lam_pair_CASE_lam_la cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_ispair (cv_fst cv_x_v))
         (cv_namespace_nsBind (cv_fst (cv_fst cv_x_v)) (cv_snd (cv_fst cv_x_v))
            (cv_FOLDR_lam_lam_pair_CASE_lam_la (cv_snd cv_x_v) cv_x_e)) (cv$Num 0)) cv_x_e -/
def cv_FOLDR_lam_lam_pair_CASE_lam_la (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_ispair (cv_fst cv_x_v))
      (cv_namespace_nsBind (cv_fst (cv_fst cv_x_v)) (cv_snd (cv_fst cv_x_v))
        (cv_FOLDR_lam_lam_pair_CASE_lam_la (cv_snd cv_x_v) cv_x_e))
      (cv.Num 0))
    cv_x_e

/- HOL4: from_db_vars_db_vars_db_var_set Empty = cv$Num 0 ∧
  (∀v0. from_db_vars_db_vars_db_var_set (Var v0) = cv$Pair (cv$Num 1) (cv$Num v0)) ∧
  (∀v0 v1.
     from_db_vars_db_vars_db_var_set (Shift v0 v1) =
     cv$Pair (cv$Num 2) (cv$Pair (cv$Num v0) (from_db_vars_db_vars_db_var_set v1))) ∧
  ∀v0 v1.
    from_db_vars_db_vars_db_var_set (Union v0 v1) =
    cv$Pair (cv$Num 3) (cv$Pair (from_db_vars_db_vars_db_var_set v0) (from_db_vars_db_vars_db_var_set v1)) -/
def from_db_vars_db_vars_db_var_set : db_var_set → cv
  | db_vars.Empty => cv.Num 0
  | db_vars.Var v0 => cv.Pair (cv.Num 1) (cv.Num v0)
  | db_vars.Shift v0 v1 => cv.Pair (cv.Num 2) (cv.Pair (cv.Num v0) (from_db_vars_db_vars_db_var_set v1))
  | db_vars.Union v0 v1 =>
    cv.Pair (cv.Num 3) (cv.Pair (from_db_vars_db_vars_db_var_set v0) (from_db_vars_db_vars_db_var_set v1))

/- HOL4: ∀cv_v0 cv_v.
    cv_namespace_nsAppend cv_v0 cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_ispair (cv_snd cv0))
               (cv$Pair (cv_APPEND (cv_fst (cv_fst cv0)) (cv_fst (cv_snd cv0)))
                  (cv_APPEND (cv_snd (cv_fst cv0)) (cv_snd (cv_snd cv0)))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) -/
def cv_namespace_nsAppend (cv_v0 : cv) (cv_v : cv) : cv :=
  let cv0 := cv.Pair cv_v0 cv_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_fst cv0))
      (cv_if (cv_ispair (cv_snd cv0))
        (cv.Pair (cv_APPEND (cv_fst (cv_fst cv0)) (cv_fst (cv_snd cv0)))
          (cv_APPEND (cv_snd (cv_fst cv0)) (cv_snd (cv_snd cv0))))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDL_lam_lam_pair_CASE_lam_la' cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv_FOLDL_lam_lam_pair_CASE_lam_la' (cv_snd cv_x_v)
         (cv_if (cv_ispair (cv_fst cv_x_v)) (cv_namespace_nsAppend (cv_fst (cv_fst cv_x_v)) cv_x_e) (cv$Num 0))) cv_x_e -/
def cv_FOLDL_lam_lam_pair_CASE_lam_la' (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_FOLDL_lam_lam_pair_CASE_lam_la' (cv_snd cv_x_v)
      (cv_if (cv_ispair (cv_fst cv_x_v)) (cv_namespace_nsAppend (cv_fst (cv_fst cv_x_v)) cv_x_e) (cv.Num 0)))
    cv_x_e

/- HOL4: (∀cv_v.
     cv_source_dce_total_pat cv_v =
     cv_if (cv_ispair cv_v)
       (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv_source_dce_total_pat (cv_fst (cv_snd cv_v))) (cv$Num 0))
          (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
                (cv_if (cv_ispair (cv_fst (cv_snd cv_v))) (cv$Num 0)
                   (cv_source_dce_total_pat_list (cv_snd (cv_snd cv_v)))) (cv$Num 0)) (cv$Num 1))) (cv$Num 1)) ∧
  ∀cv_v.
    cv_source_dce_total_pat_list cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_source_dce_total_pat (cv_fst cv_v)) (cv_source_dce_total_pat_list (cv_snd cv_v)) (cv$Num 0)) (cv$Num 1) -/
mutual
def cv_source_dce_total_pat (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv_source_dce_total_pat (cv_fst (cv_snd cv_v))) (cv.Num 0))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
          (cv_if (cv_ispair (cv_fst (cv_snd cv_v))) (cv.Num 0) (cv_source_dce_total_pat_list (cv_snd (cv_snd cv_v))))
          (cv.Num 0))
        (cv.Num 1)))
    (cv.Num 1)
def cv_source_dce_total_pat_list (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_source_dce_total_pat (cv_fst cv_v)) (cv_source_dce_total_pat_list (cv_snd cv_v)) (cv.Num 0)) (cv.Num 1)
end

/- HOL4: ∀cv_x_v.
    cv_EXISTS_total_pat_MAP_FST cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_source_dce_total_pat (cv_fst cv_x_v)) (cv$Num 1) (cv_EXISTS_total_pat_MAP_FST (cv_snd cv_x_v)))
      (cv$Num 0) -/
def cv_EXISTS_total_pat_MAP_FST (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_source_dce_total_pat (cv_fst cv_x_v)) (cv.Num 1) (cv_EXISTS_total_pat_MAP_FST (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_name cv_v.
    cv_bvi_tailrec_is_rec cv_name cv_v =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)
               (cv_eq (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair (cv$Num 1) cv_name))))) (cv$Num 0) -/
def cv_bvi_tailrec_is_rec (cv_name : cv) (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v)) (cv.Num 0)
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)
          (cv_eq (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv.Num 1) cv_name)))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_y_loc.
    cv_EXISTS_is_rec cv_x_v cv_y_loc =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_bvi_tailrec_is_rec cv_y_loc (cv_fst cv_x_v)) (cv$Num 1) (cv_EXISTS_is_rec (cv_snd cv_x_v) cv_y_loc))
      (cv$Num 0) -/
def cv_EXISTS_is_rec (cv_x_v : cv) (cv_y_loc : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_bvi_tailrec_is_rec cv_y_loc (cv_fst cv_x_v)) (cv.Num 1) (cv_EXISTS_is_rec (cv_snd cv_x_v) cv_y_loc))
    (cv.Num 0)

/- HOL4: (∀cv_v.
     cv_free_alt cv_v =
     cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
                (let
                   cv0 = cv_free_alts (cv_snd (cv_snd (cv_snd cv_v)))
                 in
                   cv_if (cv_ispair cv0)
                     (cv$Pair
                        (cv$Pair (cv$Num 10)
                           (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst cv0))))
                        (cv_snd cv0)) (cv$Num 0))
                (let
                   cv0 = cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                   cv1 = cv_free_let_alts cv0 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                   cv2 = cv_map_fst cv1;
                   cv3 = cv_db_vars_list_mk_Union (cv_map_snd cv1);
                   cv4 = cv_free_alt (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                 in
                   cv_if (cv_ispair cv4)
                     (cv$Pair
                        (cv$Pair (cv$Num 9)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv_db_vars_vars_to_list cv3)) (cv$Pair cv2 (cv_fst cv4))))))
                        (cv_db_vars_mk_Union cv3
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv_snd cv4)))))
                     (cv$Num 0)))
             (let
                cv0 = cv_free_alt (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
              in
                cv_if (cv_ispair cv0)
                  (let
                     cv1 = cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd cv0))
                   in
                     cv$Pair
                       (cv$Pair (cv$Num 8)
                          (cv$Pair (cv_fst (cv_snd cv_v))
                             (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                (cv$Pair (cv$Pair (cv$Num 1) (cv_db_vars_vars_to_list cv1))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_fst cv0)))))) cv1)
                  (cv$Num 0)))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
                (let
                   cv0 = cv_free_alt (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                 in
                   cv_if (cv_ispair cv0)
                     (let
                        cv1 = cv_free_alts (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                      in
                        cv_if (cv_ispair cv1)
                          (cv$Pair
                             (cv$Pair (cv$Num 7)
                                (cv$Pair (cv_fst (cv_snd cv_v))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair (cv_fst cv0) (cv_fst cv1)))))
                             (cv_db_vars_mk_Union (cv_snd cv0) (cv_snd cv1))) (cv$Num 0)) (cv$Num 0))
                (let
                   cv0 = cv_free_alts (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                 in
                   cv_if (cv_ispair cv0)
                     (cv$Pair
                        (cv$Pair (cv$Num 6)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst cv0))))) (cv_snd cv0))
                     (cv$Num 0)))
             (let
                cv0 = cv_free_alt (cv_snd (cv_snd cv_v))
              in
                cv_if (cv_ispair cv0)
                  (cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_fst cv0))) (cv_snd cv0)) (cv$Num 0))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
                (let
                   cv0 = cv_free_alt (cv_fst (cv_snd (cv_snd cv_v)))
                 in
                   cv_if (cv_ispair cv0)
                     (let
                        cv1 = cv_free_alt (cv_snd (cv_snd (cv_snd cv_v)))
                      in
                        cv_if (cv_ispair cv1)
                          (cv$Pair
                             (cv$Pair (cv$Num 4) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst cv0) (cv_fst cv1))))
                             (cv_db_vars_mk_Union (cv_snd cv0) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 1) (cv_snd cv1)))))
                          (cv$Num 0)) (cv$Num 0))
                (let
                   cv0 = cv_free_alt (cv_snd (cv_snd cv_v))
                 in
                   cv_if (cv_ispair cv0)
                     (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_fst cv0))) (cv_snd cv0))
                     (cv$Num 0)))
             (let
                cv0 = cv_free_alts (cv_fst (cv_snd (cv_snd cv_v)))
              in
                cv_if (cv_ispair cv0)
                  (let
                     cv1 = cv_free_alt (cv_snd (cv_snd (cv_snd cv_v)))
                   in
                     cv_if (cv_ispair cv1)
                       (cv$Pair
                          (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst cv0) (cv_fst cv1))))
                          (cv_db_vars_mk_Union (cv_snd cv0)
                             (cv$Pair (cv$Num 2) (cv$Pair (cv_LENGTH (cv_fst (cv_snd (cv_snd cv_v)))) (cv_snd cv1)))))
                       (cv$Num 0)) (cv$Num 0)))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (let
                cv0 = cv_free_alt (cv_fst (cv_snd (cv_snd cv_v)))
              in
                cv_if (cv_ispair cv0)
                  (let
                     cv1 = cv_free_alt (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                   in
                     cv_if (cv_ispair cv1)
                       (let
                          cv2 = cv_free_alt (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                        in
                          cv_if (cv_ispair cv2)
                            (cv$Pair
                               (cv$Pair (cv$Num 1)
                                  (cv$Pair (cv_fst (cv_snd cv_v))
                                     (cv$Pair (cv_fst cv0) (cv$Pair (cv_fst cv1) (cv_fst cv2)))))
                               (cv_db_vars_mk_Union (cv_snd cv0) (cv_db_vars_mk_Union (cv_snd cv1) (cv_snd cv2))))
                            (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
             (cv_if (cv_ispair cv_v)
                (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                   (cv$Pair (cv$Num 1) (cv_snd (cv_snd cv_v)))) (cv$Num 0))))) ∧
  (∀cv_v.
     cv_free_alts cv_v =
     cv_if (cv_ispair cv_v)
       (let
          cv0 = cv_free_alt (cv_fst cv_v)
        in
          cv_if (cv_ispair cv0)
            (let
               cv1 = cv_free_alts (cv_snd cv_v)
             in
               cv_if (cv_ispair cv1)
                 (cv$Pair (cv$Pair (cv_fst cv0) (cv_fst cv1)) (cv_db_vars_mk_Union (cv_snd cv0) (cv_snd cv1)))
                 (cv$Num 0)) (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Num 0))) ∧
  ∀cv_v cv_m.
    cv_free_let_alts cv_m cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (let
            cv0 = cv_free_alt (cv_snd (cv_fst cv_v))
          in
            cv_if (cv_ispair cv0)
              (cv$Pair
                 (cv$Pair (cv$Pair (cv_fst (cv_fst cv_v)) (cv_fst cv0))
                    (cv$Pair (cv$Num 2) (cv$Pair (cv_add (cv_fst (cv_fst cv_v)) cv_m) (cv_snd cv0))))
                 (cv_free_let_alts cv_m (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
mutual
def cv_free_alt : cv → cv
  | cv_v =>
    if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
            let cv0 := cv_free_alts (cv_snd (cv_snd (cv_snd cv_v)));
            cv_if (cv_ispair cv0)
              (cv.Pair
                (cv.Pair (cv.Num 10)
                  (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst cv0))))
                (cv_snd cv0))
              (cv.Num 0)
          else
            let cv0 := cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
            let cv1 := cv_free_let_alts cv0 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
            let cv2 := cv_map_fst cv1;
            let cv3 := cv_db_vars_list_mk_Union (cv_map_snd cv1);
            let cv4 := cv_free_alt (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
            cv_if (cv_ispair cv4)
              (cv.Pair
                (cv.Pair (cv.Num 9)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv.Pair (cv.Num 1) (cv_db_vars_vars_to_list cv3)) (cv.Pair cv2 (cv_fst cv4))))))
                (cv_db_vars_mk_Union cv3
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv_snd cv4)))))
              (cv.Num 0)
        else
          let cv0 := cv_free_alt (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
          cv_if (cv_ispair cv0)
            (let cv1 := cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd cv0));
            cv.Pair
              (cv.Pair (cv.Num 8)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv.Pair (cv.Num 1) (cv_db_vars_vars_to_list cv1))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_fst cv0))))))
              cv1)
            (cv.Num 0)
      else
        if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
            let cv0 := cv_free_alt (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
            if h : c2b (cv_ispair cv0) then
              let cv1 := cv_free_alts (cv_snd (cv_snd (cv_snd (cv_snd cv_v))));
              cv_if (cv_ispair cv1)
                (cv.Pair
                  (cv.Pair (cv.Num 7)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv_fst cv0) (cv_fst cv1)))))
                  (cv_db_vars_mk_Union (cv_snd cv0) (cv_snd cv1)))
                (cv.Num 0)
            else cv.Num 0
          else
            let cv0 := cv_free_alts (cv_snd (cv_snd (cv_snd (cv_snd cv_v))));
            cv_if (cv_ispair cv0)
              (cv.Pair
                (cv.Pair (cv.Num 6)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst cv0)))))
                (cv_snd cv0))
              (cv.Num 0)
        else
          let cv0 := cv_free_alt (cv_snd (cv_snd cv_v));
          cv_if (cv_ispair cv0) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_fst cv0))) (cv_snd cv0))
            (cv.Num 0)
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
            let cv0 := cv_free_alt (cv_fst (cv_snd (cv_snd cv_v)));
            if h : c2b (cv_ispair cv0) then
              let cv1 := cv_free_alt (cv_snd (cv_snd (cv_snd cv_v)));
              cv_if (cv_ispair cv1)
                (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst cv0) (cv_fst cv1))))
                  (cv_db_vars_mk_Union (cv_snd cv0) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 1) (cv_snd cv1)))))
                (cv.Num 0)
            else cv.Num 0
          else
            let cv0 := cv_free_alt (cv_snd (cv_snd cv_v));
            cv_if (cv_ispair cv0)
              (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_fst cv0))) (cv_snd cv0)) (cv.Num 0)
        else
          let cv0 := cv_free_alts (cv_fst (cv_snd (cv_snd cv_v)));
          if h : c2b (cv_ispair cv0) then
            let cv1 := cv_free_alt (cv_snd (cv_snd (cv_snd cv_v)));
            cv_if (cv_ispair cv1)
              (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst cv0) (cv_fst cv1))))
                (cv_db_vars_mk_Union (cv_snd cv0)
                  (cv.Pair (cv.Num 2) (cv.Pair (cv_LENGTH (cv_fst (cv_snd (cv_snd cv_v)))) (cv_snd cv1)))))
              (cv.Num 0)
          else cv.Num 0
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          let cv0 := cv_free_alt (cv_fst (cv_snd (cv_snd cv_v)));
          if h : c2b (cv_ispair cv0) then
            let cv1 := cv_free_alt (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
            if h : c2b (cv_ispair cv1) then
              let cv2 := cv_free_alt (cv_snd (cv_snd (cv_snd (cv_snd cv_v))));
              cv_if (cv_ispair cv2)
                (cv.Pair
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst cv0) (cv.Pair (cv_fst cv1) (cv_fst cv2)))))
                  (cv_db_vars_mk_Union (cv_snd cv0) (cv_db_vars_mk_Union (cv_snd cv1) (cv_snd cv2))))
                (cv.Num 0)
            else cv.Num 0
          else cv.Num 0
        else
          cv_if (cv_ispair cv_v)
            (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
              (cv.Pair (cv.Num 1) (cv_snd (cv_snd cv_v))))
            (cv.Num 0)
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_free_alts : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      let cv0 := cv_free_alt (cv_fst cv_v);
      if h : c2b (cv_ispair cv0) then
        let cv1 := cv_free_alts (cv_snd cv_v);
        cv_if (cv_ispair cv1)
          (cv.Pair (cv.Pair (cv_fst cv0) (cv_fst cv1)) (cv_db_vars_mk_Union (cv_snd cv0) (cv_snd cv1))) (cv.Num 0)
      else cv.Num 0
    else cv.Pair (cv.Num 0) (cv.Num 0)
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_free_let_alts : cv → cv → cv
  | cv_m, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        let cv0 := cv_free_alt (cv_snd (cv_fst cv_v));
        if h : c2b (cv_ispair cv0) then
          cv.Pair
            (cv.Pair (cv.Pair (cv_fst (cv_fst cv_v)) (cv_fst cv0))
              (cv.Pair (cv.Num 2) (cv.Pair (cv_add (cv_fst (cv_fst cv_v)) cv_m) (cv_snd cv0))))
            (cv_free_let_alts cv_m (cv_snd cv_v))
        else cv.Num 0
      else cv.Num 0
    else cv.Num 0
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_v. cv_clos_known_free cv_v = cv_free_alts cv_v -/
def cv_clos_known_free (cv_v : cv) : cv := cv_free_alts cv_v

/- HOL4: ∀cv_xs. cv_clos_call_free cv_xs = cv_clos_known_free cv_xs -/
def cv_clos_call_free (cv_xs : cv) : cv := cv_clos_known_free cv_xs

/- HOL4: ∀cv_x.
    cv_clos_call_closed cv_x =
    cv_eq (cv_db_vars_db_to_set (cv_snd (cv_clos_call_free (cv$Pair cv_x (cv$Num 0))))) (cv$Num 0) -/
def cv_clos_call_closed (cv_x : cv) : cv :=
  cv_eq (cv_db_vars_db_to_set (cv_snd (cv_clos_call_free (cv.Pair cv_x (cv.Num 0))))) (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_EVERY_UNCURRY_lam_lam_pair_CAS cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv_if
         (let
            cv0 = cv_fst (cv_fst cv_x_v)
          in
            cv_if (cv_ispair cv0)
              (cv_clos_call_closed
                 (cv$Pair (cv$Num 8)
                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                       (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv_fst cv0) (cv_snd (cv_fst cv_x_v))))))))
              (cv$Num 0)) (cv_EVERY_UNCURRY_lam_lam_pair_CAS (cv_snd cv_x_v)) (cv$Num 0)) (cv$Num 1) -/
def cv_EVERY_UNCURRY_lam_lam_pair_CAS (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if
      (let cv0 := cv_fst (cv_fst cv_x_v);
      cv_if (cv_ispair cv0)
        (cv_clos_call_closed
          (cv.Pair (cv.Num 8)
            (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0))
              (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv_fst cv0) (cv_snd (cv_fst cv_x_v))))))))
        (cv.Num 0))
      (cv_EVERY_UNCURRY_lam_lam_pair_CAS (cv_snd cv_x_v)) (cv.Num 0))
    (cv.Num 1)

/- HOL4: ∀cv_i.
    cv_backend_common_small_enough_int cv_i =
    cv_if (cv_if (cv_int_lt cv_i (cv_int_neg (cv$Num 268435457))) (cv$Num 0) (cv$Num 1))
      (cv_if (cv_int_lt (cv$Num 268435457) cv_i) (cv$Num 0) (cv$Num 1)) (cv$Num 0) -/
def cv_backend_common_small_enough_int (cv_i : cv) : cv :=
  cv_if (cv_if (cv_int_lt cv_i (cv_int_neg (cv.Num 268435457))) (cv.Num 0) (cv.Num 1))
    (cv_if (cv_int_lt (cv.Num 268435457) cv_i) (cv.Num 0) (cv.Num 1)) (cv.Num 0)

/- HOL4: ∀cv_v0 cv_v.
    cv_bvi_tmc_pure_op cv_v0 cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst cv0)))
               (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_fst cv0))) (cv$Num 0)
                  (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_fst cv0))) (cv$Num 0)
                     (cv_if (cv_ispair (cv_snd (cv_fst cv0)))
                        (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd (cv_fst cv0)))) (cv$Num 0)
                           (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_fst cv0)))) (cv$Num 0)
                              (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_fst cv0)))) (cv$Num 0) (cv$Num 1))))
                        (cv$Num 0))))
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst cv0)))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst cv0))) (cv$Num 0)
                     (cv_if (cv_ispair (cv_snd (cv_fst cv0)))
                        (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_fst cv0)))) (cv$Num 0)
                           (cv_if (cv_ispair (cv_snd cv0)) (cv$Num 0)
                              (cv_backend_common_small_enough_int (cv_snd (cv_snd (cv_fst cv0)))))) (cv$Num 0)))
                  (cv$Num 0))) (cv$Num 0)) (cv$Num 0)) -/
def cv_bvi_tmc_pure_op (cv_v0 : cv) (cv_v : cv) : cv :=
  let cv0 := cv.Pair cv_v0 cv_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_fst cv0))
      (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst cv0)))
        (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_fst cv0))) (cv.Num 0)
          (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_fst cv0))) (cv.Num 0)
            (cv_if (cv_ispair (cv_snd (cv_fst cv0)))
              (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd (cv_fst cv0)))) (cv.Num 0)
                (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_fst cv0)))) (cv.Num 0)
                  (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_fst cv0)))) (cv.Num 0) (cv.Num 1))))
              (cv.Num 0))))
        (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst cv0)))
          (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst cv0))) (cv.Num 0)
            (cv_if (cv_ispair (cv_snd (cv_fst cv0)))
              (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_fst cv0)))) (cv.Num 0)
                (cv_if (cv_ispair (cv_snd cv0)) (cv.Num 0)
                  (cv_backend_common_small_enough_int (cv_snd (cv_snd (cv_fst cv0))))))
              (cv.Num 0)))
          (cv.Num 0)))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: (∀cv_v cv_n.
     cv_bvi_tmc_pure_exp cv_n cv_v =
     cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v)) (cv$Num 0)
             (cv_if (cv_bvi_tmc_pure_op (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))
                (cv_bvi_tmc_pure_exps cv_n (cv_snd (cv_snd cv_v))) (cv$Num 0))) (cv$Num 0))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Num 0)
             (cv_if (cv_bvi_tmc_pure_exp cv_n (cv_snd (cv_snd cv_v))) (cv_bvi_tmc_pure_exps cv_n (cv_fst (cv_snd cv_v)))
                (cv$Num 0)))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Num 0)
             (cv_if (cv_ispair cv_v) (cv_lt (cv_snd cv_v) cv_n) (cv$Num 0))))) ∧
  ∀cv_v cv_n.
    cv_bvi_tmc_pure_exps cv_n cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_bvi_tmc_pure_exp cv_n (cv_fst cv_v)) (cv_bvi_tmc_pure_exps cv_n (cv_snd cv_v)) (cv$Num 0)) (cv$Num 1) -/
mutual
def cv_bvi_tmc_pure_exp (cv_n : cv) (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v)) (cv.Num 0)
        (cv_if (cv_bvi_tmc_pure_op (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))
          (cv_bvi_tmc_pure_exps cv_n (cv_snd (cv_snd cv_v))) (cv.Num 0)))
      (cv.Num 0))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Num 0)
        (cv_if (cv_bvi_tmc_pure_exp cv_n (cv_snd (cv_snd cv_v))) (cv_bvi_tmc_pure_exps cv_n (cv_fst (cv_snd cv_v)))
          (cv.Num 0)))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Num 0)
        (cv_if (cv_ispair cv_v) (cv_lt (cv_snd cv_v) cv_n) (cv.Num 0))))
def cv_bvi_tmc_pure_exps (cv_n : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_bvi_tmc_pure_exp cv_n (cv_fst cv_v)) (cv_bvi_tmc_pure_exps cv_n (cv_snd cv_v)) (cv.Num 0)) (cv.Num 1)
end

/- HOL4: ∀cv_x_v cv_y_m.
    cv_EVERY_pure_exp cv_x_v cv_y_m =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_bvi_tmc_pure_exp cv_y_m (cv_fst cv_x_v)) (cv_EVERY_pure_exp (cv_snd cv_x_v) cv_y_m) (cv$Num 0))
      (cv$Num 1) -/
def cv_EVERY_pure_exp (cv_x_v : cv) (cv_y_m : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_bvi_tmc_pure_exp cv_y_m (cv_fst cv_x_v)) (cv_EVERY_pure_exp (cv_snd cv_x_v) cv_y_m) (cv.Num 0))
    (cv.Num 1)

/- HOL4: ∀cv_v cv_n.
    cv_source_dce_is_used cv_v cv_n =
    cv_if (cv_ispair cv_v) (cv_ispair (cv_st_get (cv_fst cv_v) (cv_mlstring_explode cv_n))) (cv$Num 0) -/
def cv_source_dce_is_used (cv_v : cv) (cv_n : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_ispair (cv_st_get (cv_fst cv_v) (cv_mlstring_explode cv_n))) (cv.Num 0)

/- HOL4: ∀cv_x_v cv_y_used.
    cv_EVERY_lam_pair_CASE_lam_lam_pa cv_x_v cv_y_used =
    cv_if (cv_ispair cv_x_v)
      (cv_if
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
               (cv_sub (cv$Num 1) (cv_source_dce_is_used cv_y_used (cv_fst (cv_fst cv_x_v)))) (cv$Num 0)) (cv$Num 0))
         (cv_EVERY_lam_pair_CASE_lam_lam_pa (cv_snd cv_x_v) cv_y_used) (cv$Num 0)) (cv$Num 1) -/
def cv_EVERY_lam_pair_CASE_lam_lam_pa (cv_x_v : cv) (cv_y_used : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
          (cv_sub (cv.Num 1) (cv_source_dce_is_used cv_y_used (cv_fst (cv_fst cv_x_v)))) (cv.Num 0))
        (cv.Num 0))
      (cv_EVERY_lam_pair_CASE_lam_lam_pa (cv_snd cv_x_v) cv_y_used) (cv.Num 0))
    (cv.Num 1)

/- HOL4: from_source_dce_source_dce_long_names (Names v0) =
  cv$Pair (cv$Num 0)
    (from_list
       (from_pair from_mlstring_mlstring_mlstring
          (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names)) v0) -/
def from_source_dce_source_dce_long_names : long_names → cv
  | Names v0 =>
    cv.Pair (cv.Num 0)
      (from_list
        (from_pair from_mlstring_mlstring_mlstring
          (from_pair (from_mlstring_fmap from_unit) from_source_dce_source_dce_long_names))
        v0)

/- HOL4: ∀cv_x_v cv_y_used.
    cv_EVERY_lam___is_used_pat_bindin cv_x_v cv_y_used =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_sub (cv$Num 1) (cv_source_dce_is_used cv_y_used (cv_fst cv_x_v)))
         (cv_EVERY_lam___is_used_pat_bindin (cv_snd cv_x_v) cv_y_used) (cv$Num 0)) (cv$Num 1) -/
def cv_EVERY_lam___is_used_pat_bindin (cv_x_v : cv) (cv_y_used : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_sub (cv.Num 1) (cv_source_dce_is_used cv_y_used (cv_fst cv_x_v)))
      (cv_EVERY_lam___is_used_pat_bindin (cv_snd cv_x_v) cv_y_used) (cv.Num 0))
    (cv.Num 1)

/- HOL4: ∀cv_v.
    cv_clos_op_dest_Constant cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv$Num 0)
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 10) (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                           (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_v))))
                              (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd (cv_snd cv_v))))
                                 (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv_snd (cv_snd (cv_snd cv_v)))))
                                 (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 2) (cv_snd (cv_snd (cv_snd cv_v))))))
                              (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_v))))
                                 (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0))))
                        (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))) (cv$Num 0)) (cv$Num 0) -/
def cv_clos_op_dest_Constant (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v)) (cv.Num 0)
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv.Num 0)
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 10) (cv_fst (cv_snd cv_v)))
                (cv_if (cv_lt (cv.Num 12) (cv_fst (cv_snd cv_v))) (cv.Num 0)
                  (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 2) (cv_snd (cv_snd (cv_snd cv_v))))))
                    (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0))))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_dest_Op_dest_Constant cv_x_v =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_x_v))
      (cv_if (cv_lt (cv$Num 7) (cv_fst cv_x_v))
         (cv_if (cv_lt (cv$Num 8) (cv_fst cv_x_v))
            (cv_if (cv_lt (cv$Num 9) (cv_fst cv_x_v))
               (let
                  cv0 = cv_clos_op_dest_Constant (cv_fst (cv_snd (cv_snd cv_x_v)))
                in
                  cv_if (cv_ispair cv0) (cv$Pair (cv$Num 1) (cv$Pair (cv_snd cv0) (cv_snd (cv_snd (cv_snd cv_x_v)))))
                    (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_dest_Op_dest_Constant (cv_x_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_x_v))
    (cv_if (cv_lt (cv.Num 7) (cv_fst cv_x_v))
      (cv_if (cv_lt (cv.Num 8) (cv_fst cv_x_v))
        (cv_if (cv_lt (cv.Num 9) (cv_fst cv_x_v))
          (let cv0 := cv_clos_op_dest_Constant (cv_fst (cv_snd (cv_snd cv_x_v)));
          cv_if (cv_ispair cv0) (cv.Pair (cv.Num 1) (cv.Pair (cv_snd cv0) (cv_snd (cv_snd (cv_snd cv_x_v)))))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_x.
    cv_dest_Op_Nil_dest_Constant cv_x_x =
    (let
       cv0 = cv_dest_Op_dest_Constant cv_x_x
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_snd cv0))
            (cv_if (cv_NULL (cv_snd (cv_snd cv0))) (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv0))) (cv$Num 0)) (cv$Num 0))
         (cv$Num 0)) -/
def cv_dest_Op_Nil_dest_Constant (cv_x_x : cv) : cv :=
  let cv0 := cv_dest_Op_dest_Constant cv_x_x;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_snd cv0))
      (cv_if (cv_NULL (cv_snd (cv_snd cv0))) (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv0))) (cv.Num 0)) (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_clos_op_dest_Const cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Num 0)
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                     (cv$Pair (cv$Num 1) (cv_snd (cv_snd cv_v)))) (cv$Num 0))) (cv$Num 0))) (cv$Num 0) -/
def cv_clos_op_dest_Const (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Num 0)
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v))) (cv.Num 0) (cv.Pair (cv.Num 1) (cv_snd (cv_snd cv_v))))
            (cv.Num 0)))
        (cv.Num 0)))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_dest_Op_dest_Const cv_x_v =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_x_v))
      (cv_if (cv_lt (cv$Num 7) (cv_fst cv_x_v))
         (cv_if (cv_lt (cv$Num 8) (cv_fst cv_x_v))
            (cv_if (cv_lt (cv$Num 9) (cv_fst cv_x_v))
               (let
                  cv0 = cv_clos_op_dest_Const (cv_fst (cv_snd (cv_snd cv_x_v)))
                in
                  cv_if (cv_ispair cv0) (cv$Pair (cv$Num 1) (cv$Pair (cv_snd cv0) (cv_snd (cv_snd (cv_snd cv_x_v)))))
                    (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_dest_Op_dest_Const (cv_x_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_x_v))
    (cv_if (cv_lt (cv.Num 7) (cv_fst cv_x_v))
      (cv_if (cv_lt (cv.Num 8) (cv_fst cv_x_v))
        (cv_if (cv_lt (cv.Num 9) (cv_fst cv_x_v))
          (let cv0 := cv_clos_op_dest_Const (cv_fst (cv_snd (cv_snd cv_x_v)));
          cv_if (cv_ispair cv0) (cv.Pair (cv.Num 1) (cv.Pair (cv_snd cv0) (cv_snd (cv_snd (cv_snd cv_x_v)))))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_x.
    cv_dest_Op_Nil_dest_Const cv_x_x =
    (let
       cv0 = cv_dest_Op_dest_Const cv_x_x
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_snd cv0))
            (cv_if (cv_NULL (cv_snd (cv_snd cv0))) (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv0))) (cv$Num 0)) (cv$Num 0))
         (cv$Num 0)) -/
def cv_dest_Op_Nil_dest_Const (cv_x_x : cv) : cv :=
  let cv0 := cv_dest_Op_dest_Const cv_x_x;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_snd cv0))
      (cv_if (cv_NULL (cv_snd (cv_snd cv0))) (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv0))) (cv.Num 0)) (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_x.
    cv_dest_Op_Nil_dest_Cons cv_x_x =
    (let
       cv0 = cv_dest_Op_dest_Cons cv_x_x
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_snd cv0))
            (cv_if (cv_NULL (cv_snd (cv_snd cv0))) (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv0))) (cv$Num 0)) (cv$Num 0))
         (cv$Num 0)) -/
def cv_dest_Op_Nil_dest_Cons (cv_x_x : cv) : cv :=
  let cv0 := cv_dest_Op_dest_Cons cv_x_x;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_snd cv0))
      (cv_if (cv_NULL (cv_snd (cv_snd cv0))) (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv0))) (cv.Num 0)) (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_acc.
    cv_spt_fold_union cv_acc cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_spt_fold_union
               (cv_union (cv_fst (cv_snd (cv_snd cv_v))) (cv_spt_fold_union cv_acc (cv_fst (cv_snd cv_v))))
               (cv_snd (cv_snd (cv_snd cv_v))))
            (cv_spt_fold_union (cv_spt_fold_union cv_acc (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v))))
         (cv_union (cv_snd cv_v) cv_acc)) cv_acc -/
def cv_spt_fold_union (cv_acc : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv_spt_fold_union (cv_union (cv_fst (cv_snd (cv_snd cv_v))) (cv_spt_fold_union cv_acc (cv_fst (cv_snd cv_v))))
          (cv_snd (cv_snd (cv_snd cv_v))))
        (cv_spt_fold_union (cv_spt_fold_union cv_acc (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v))))
      (cv_union (cv_snd cv_v) cv_acc))
    cv_acc

/- HOL4: ∀cv_reachable cv_tree.
    cv_spt_closure_closure_spt cv_reachable cv_tree =
    (let
       cv0 = cv_inter cv_tree cv_reachable;
       cv1 = cv_spt_fold_union (cv$Num 0) cv0
     in
       cv_if (cv_subspt cv1 cv_reachable) cv_reachable (cv_spt_closure_closure_spt (cv_union cv_reachable cv1) cv_tree)) -/
/-- the loop of `cv_spt_closure_closure_spt`: the next arguments, or the result -/
def run_cv_spt_closure_closure_spt : (cv × cv) → (cv × cv) ⊕ cv
  | (cv_reachable, cv_tree) =>
    let cv0 := cv_inter cv_tree cv_reachable
    let cv1 := cv_spt_fold_union (cv.Num 0) cv0
    if c2b (cv_subspt cv1 cv_reachable) then
      .inr (cv_reachable)
    else
      .inl (cv_union cv_reachable cv1, cv_tree)
def cv_spt_closure_closure_spt (cv_reachable cv_tree : cv) : cv := TAILREC run_cv_spt_closure_closure_spt (cv_reachable, cv_tree)

/- HOL4: (∀cv_v.
     cv_ast_pat_bindings cv_v =
     cv_if (cv_ispair cv_v)
       (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v)) (cv_ast_pat_bindings (cv_fst (cv_snd cv_v)))
                (cv_APPEND (cv_ast_pat_bindings (cv_fst (cv_snd cv_v))) (cv$Pair (cv_snd (cv_snd cv_v)) (cv$Num 0))))
             (cv_ast_pat_bindings (cv_snd cv_v)))
          (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv_ast_pats_bindings (cv_snd (cv_snd cv_v))) (cv$Num 0))
             (cv$Pair (cv_snd cv_v) (cv$Num 0)))) (cv$Num 0)) ∧
  ∀cv_v.
    cv_ast_pats_bindings cv_v =
    cv_if (cv_ispair cv_v) (cv_APPEND (cv_ast_pats_bindings (cv_snd cv_v)) (cv_ast_pat_bindings (cv_fst cv_v)))
      (cv$Num 0) -/
mutual
def cv_ast_pat_bindings (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v)) (cv_ast_pat_bindings (cv_fst (cv_snd cv_v)))
          (cv_APPEND (cv_ast_pat_bindings (cv_fst (cv_snd cv_v))) (cv.Pair (cv_snd (cv_snd cv_v)) (cv.Num 0))))
        (cv_ast_pat_bindings (cv_snd cv_v)))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv_ast_pats_bindings (cv_snd (cv_snd cv_v))) (cv.Num 0))
        (cv.Pair (cv_snd cv_v) (cv.Num 0))))
    (cv.Num 0)
def cv_ast_pats_bindings (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_APPEND (cv_ast_pats_bindings (cv_snd cv_v)) (cv_ast_pat_bindings (cv_fst cv_v))) (cv.Num 0)
end

/- HOL4: ∀cv_op.
    cv_source_dce_alloc_op cv_op =
    cv_if (cv_ispair cv_op)
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_op))
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_op))
            (cv_if (cv_lt (cv$Num 53) (cv_fst cv_op)) (cv$Num 0)
               (cv_if (cv_ispair (cv_snd cv_op))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_op))) (cv$Num 0) (cv$Num 1)) (cv$Num 0))) (cv$Num 0))
         (cv$Num 0))
      (cv_if (cv_lt (cv$Num 30) cv_op)
         (cv_if (cv_lt (cv$Num 43) cv_op) (cv$Num 0)
            (cv_if (cv_lt (cv$Num 36) cv_op)
               (cv_if (cv_lt (cv$Num 39) cv_op) (cv_if (cv_lt (cv$Num 41) cv_op) (cv$Num 0) (cv$Num 1)) (cv$Num 0))
               (cv$Num 0)))
         (cv_if (cv_lt (cv$Num 17) cv_op) (cv$Num 0)
            (cv_if (cv_lt (cv$Num 10) cv_op) (cv$Num 0)
               (cv_if (cv_lt (cv$Num 6) cv_op)
                  (cv_if (cv_lt (cv$Num 8) cv_op) (cv_if (cv_lt (cv$Num 9) cv_op) (cv$Num 1) (cv$Num 0)) (cv$Num 0))
                  (cv$Num 0))))) -/
def cv_source_dce_alloc_op (cv_op : cv) : cv :=
  cv_if (cv_ispair cv_op)
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_op))
      (cv_if (cv_lt (cv.Num 7) (cv_fst cv_op))
        (cv_if (cv_lt (cv.Num 53) (cv_fst cv_op)) (cv.Num 0)
          (cv_if (cv_ispair (cv_snd cv_op)) (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_op))) (cv.Num 0) (cv.Num 1))
            (cv.Num 0)))
        (cv.Num 0))
      (cv.Num 0))
    (cv_if (cv_lt (cv.Num 30) cv_op)
      (cv_if (cv_lt (cv.Num 43) cv_op) (cv.Num 0)
        (cv_if (cv_lt (cv.Num 36) cv_op)
          (cv_if (cv_lt (cv.Num 39) cv_op) (cv_if (cv_lt (cv.Num 41) cv_op) (cv.Num 0) (cv.Num 1)) (cv.Num 0))
          (cv.Num 0)))
      (cv_if (cv_lt (cv.Num 17) cv_op) (cv.Num 0)
        (cv_if (cv_lt (cv.Num 10) cv_op) (cv.Num 0)
          (cv_if (cv_lt (cv.Num 6) cv_op)
            (cv_if (cv_lt (cv.Num 8) cv_op) (cv_if (cv_lt (cv.Num 9) cv_op) (cv.Num 1) (cv.Num 0)) (cv.Num 0))
            (cv.Num 0)))))

/- HOL4: ∀cv_v.
    cv_source_dce_dest_int_lit cv_v =
    cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 13) (cv_fst cv_v)) (cv$Num 0) (cv_source_dce_dest_int_lit (cv_fst (cv_snd cv_v))))
         (cv$Num 0))
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Num 0)
               (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                     (cv_if (cv_ispair (cv_snd cv_v)) (cv$Pair (cv$Num 1) (cv_snd (cv_snd cv_v))) (cv$Num 0)))))
            (cv$Num 0))) -/
def cv_source_dce_dest_int_lit (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 11) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 13) (cv_fst cv_v)) (cv.Num 0) (cv_source_dce_dest_int_lit (cv_fst (cv_snd cv_v))))
      (cv.Num 0))
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Num 0)
          (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v))) (cv.Num 0)
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v))) (cv.Num 0)
              (cv_if (cv_ispair (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv_snd (cv_snd cv_v))) (cv.Num 0)))))
        (cv.Num 0)))

/- HOL4: ∀cv_op cv_es.
    cv_source_dce_alloc_app cv_op cv_es =
    cv_if (cv_source_dce_alloc_op cv_op) (cv$Num 1)
      (cv_if (cv_if (cv_eq cv_op (cv$Num 39)) (cv$Num 1) (cv_eq cv_op (cv$Num 12)))
         (cv_if (cv_ispair cv_es)
            (let
               cv0 = cv_source_dce_dest_int_lit (cv_fst cv_es)
             in
               cv_if (cv_ispair cv0) (cv_if (cv_int_lt (cv_snd cv0) (cv$Num 0)) (cv$Num 0) (cv$Num 1)) (cv$Num 0))
            (cv$Num 0)) (cv$Num 0)) -/
def cv_source_dce_alloc_app (cv_op : cv) (cv_es : cv) : cv :=
  cv_if (cv_source_dce_alloc_op cv_op) (cv.Num 1)
    (cv_if (cv_if (cv_eq cv_op (cv.Num 39)) (cv.Num 1) (cv_eq cv_op (cv.Num 12)))
      (cv_if (cv_ispair cv_es)
        (let cv0 := cv_source_dce_dest_int_lit (cv_fst cv_es);
        cv_if (cv_ispair cv0) (cv_if (cv_int_lt (cv_snd cv0) (cv.Num 0)) (cv.Num 0) (cv.Num 1)) (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))

/- HOL4: ∀cv_op.
    cv_source_dce_pure_op cv_op =
    cv_if (cv_ispair cv_op)
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_op))
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_op)) (cv$Num 0)
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_op)) (cv$Num 1)
               (cv_sub (cv$Num 1)
                  (cv_if (cv_eq (cv_fst (cv_snd cv_op)) (cv$Num 1)) (cv_eq (cv_snd (cv_snd cv_op)) (cv$Num 2))
                     (cv$Num 0)))))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_op)) (cv$Num 0)
            (cv_if (cv_ispair (cv_fst (cv_snd cv_op)))
               (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst (cv_snd cv_op))))
                  (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_fst (cv_snd cv_op)))) (cv$Num 1)
                     (cv_sub (cv$Num 1) (cv_eq (cv_snd (cv_snd cv_op)) (cv$Num 1))))
                  (cv_sub (cv$Num 1) (cv_eq (cv_snd (cv_snd cv_op)) (cv$Num 1)))) (cv$Num 1))))
      (cv_if (cv_lt (cv$Num 30) cv_op)
         (cv_if (cv_lt (cv$Num 43) cv_op)
            (cv_if (cv_lt (cv$Num 49) cv_op)
               (cv_if (cv_lt (cv$Num 52) cv_op)
                  (cv_if (cv_lt (cv$Num 55) cv_op) (cv$Num 0) (cv_if (cv_lt (cv$Num 54) cv_op) (cv$Num 0) (cv$Num 1)))
                  (cv$Num 0)) (cv$Num 0))
            (cv_if (cv_lt (cv$Num 36) cv_op)
               (cv_if (cv_lt (cv$Num 39) cv_op)
                  (cv_if (cv_lt (cv$Num 41) cv_op) (cv_if (cv_lt (cv$Num 42) cv_op) (cv$Num 1) (cv$Num 0)) (cv$Num 0))
                  (cv_if (cv_lt (cv$Num 37) cv_op) (cv_if (cv_lt (cv$Num 38) cv_op) (cv$Num 0) (cv$Num 1)) (cv$Num 0)))
               (cv_if (cv_lt (cv$Num 33) cv_op) (cv_if (cv_lt (cv$Num 34) cv_op) (cv$Num 1) (cv$Num 0))
                  (cv_if (cv_lt (cv$Num 31) cv_op) (cv_if (cv_lt (cv$Num 32) cv_op) (cv$Num 0) (cv$Num 1)) (cv$Num 0)))))
         (cv_if (cv_lt (cv$Num 17) cv_op)
            (cv_if (cv_lt (cv$Num 23) cv_op)
               (cv_if (cv_lt (cv$Num 26) cv_op) (cv_if (cv_lt (cv$Num 28) cv_op) (cv$Num 1) (cv$Num 0)) (cv$Num 0))
               (cv$Num 0))
            (cv_if (cv_lt (cv$Num 10) cv_op)
               (cv_if (cv_lt (cv$Num 13) cv_op)
                  (cv_if (cv_lt (cv$Num 15) cv_op) (cv$Num 0) (cv_if (cv_lt (cv$Num 14) cv_op) (cv$Num 0) (cv$Num 1)))
                  (cv_if (cv_lt (cv$Num 11) cv_op) (cv$Num 0) (cv$Num 1)))
               (cv_if (cv_lt (cv$Num 6) cv_op) (cv$Num 0) (cv_if (cv_lt (cv$Num 4) cv_op) (cv$Num 0) (cv$Num 1)))))) -/
def cv_source_dce_pure_op (cv_op : cv) : cv :=
  cv_if (cv_ispair cv_op)
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_op))
      (cv_if (cv_lt (cv.Num 7) (cv_fst cv_op)) (cv.Num 0)
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_op)) (cv.Num 1)
          (cv_sub (cv.Num 1)
            (cv_if (cv_eq (cv_fst (cv_snd cv_op)) (cv.Num 1)) (cv_eq (cv_snd (cv_snd cv_op)) (cv.Num 2)) (cv.Num 0)))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_op)) (cv.Num 0)
        (cv_if (cv_ispair (cv_fst (cv_snd cv_op)))
          (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_snd cv_op))))
            (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_fst (cv_snd cv_op)))) (cv.Num 1)
              (cv_sub (cv.Num 1) (cv_eq (cv_snd (cv_snd cv_op)) (cv.Num 1))))
            (cv_sub (cv.Num 1) (cv_eq (cv_snd (cv_snd cv_op)) (cv.Num 1))))
          (cv.Num 1))))
    (cv_if (cv_lt (cv.Num 30) cv_op)
      (cv_if (cv_lt (cv.Num 43) cv_op)
        (cv_if (cv_lt (cv.Num 49) cv_op)
          (cv_if (cv_lt (cv.Num 52) cv_op)
            (cv_if (cv_lt (cv.Num 55) cv_op) (cv.Num 0) (cv_if (cv_lt (cv.Num 54) cv_op) (cv.Num 0) (cv.Num 1)))
            (cv.Num 0))
          (cv.Num 0))
        (cv_if (cv_lt (cv.Num 36) cv_op)
          (cv_if (cv_lt (cv.Num 39) cv_op)
            (cv_if (cv_lt (cv.Num 41) cv_op) (cv_if (cv_lt (cv.Num 42) cv_op) (cv.Num 1) (cv.Num 0)) (cv.Num 0))
            (cv_if (cv_lt (cv.Num 37) cv_op) (cv_if (cv_lt (cv.Num 38) cv_op) (cv.Num 0) (cv.Num 1)) (cv.Num 0)))
          (cv_if (cv_lt (cv.Num 33) cv_op) (cv_if (cv_lt (cv.Num 34) cv_op) (cv.Num 1) (cv.Num 0))
            (cv_if (cv_lt (cv.Num 31) cv_op) (cv_if (cv_lt (cv.Num 32) cv_op) (cv.Num 0) (cv.Num 1)) (cv.Num 0)))))
      (cv_if (cv_lt (cv.Num 17) cv_op)
        (cv_if (cv_lt (cv.Num 23) cv_op)
          (cv_if (cv_lt (cv.Num 26) cv_op) (cv_if (cv_lt (cv.Num 28) cv_op) (cv.Num 1) (cv.Num 0)) (cv.Num 0))
          (cv.Num 0))
        (cv_if (cv_lt (cv.Num 10) cv_op)
          (cv_if (cv_lt (cv.Num 13) cv_op)
            (cv_if (cv_lt (cv.Num 15) cv_op) (cv.Num 0) (cv_if (cv_lt (cv.Num 14) cv_op) (cv.Num 0) (cv.Num 1)))
            (cv_if (cv_lt (cv.Num 11) cv_op) (cv.Num 0) (cv.Num 1)))
          (cv_if (cv_lt (cv.Num 6) cv_op) (cv.Num 0) (cv_if (cv_lt (cv.Num 4) cv_op) (cv.Num 0) (cv.Num 1))))))

/- HOL4: (∀cv_v.
     cv_source_dce_pure_exp cv_v =
     cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 13) (cv_fst cv_v)) (cv$Num 0) (cv_source_dce_pure_exp (cv_fst (cv_snd cv_v))))
          (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v)) (cv_source_dce_pure_exp (cv_snd (cv_snd cv_v)))
                (cv_if (cv_source_dce_pure_exp (cv_fst (cv_snd (cv_snd cv_v))))
                   (cv_source_dce_pure_exp (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)))
             (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                (cv_if (cv_source_dce_pure_exp (cv_fst (cv_snd cv_v)))
                   (cv_if (cv_EXISTS_total_pat_MAP_FST (cv_map_fst (cv_snd (cv_snd cv_v))))
                      (cv_source_dce_pure_exp_pes (cv_snd (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0))
                (cv_if (cv_source_dce_pure_exp (cv_fst (cv_snd cv_v)))
                   (cv_if (cv_source_dce_pure_exp (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv_source_dce_pure_exp (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)) (cv$Num 0)))))
       (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
                (cv_if (cv_source_dce_pure_exp (cv_fst (cv_snd (cv_snd cv_v))))
                   (cv_source_dce_pure_exp (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))
                (cv_if
                   (cv_if (cv_source_dce_pure_op (cv_fst (cv_snd cv_v))) (cv$Num 1)
                      (cv_source_dce_alloc_app (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                   (cv_source_dce_pure_exp_list (cv_snd (cv_snd cv_v))) (cv$Num 0))) (cv$Num 1))
          (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv_source_dce_pure_exp_list (cv_snd (cv_snd cv_v))) (cv$Num 1))
             (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv_source_dce_pure_exp (cv_fst (cv_snd cv_v))) (cv$Num 0))))) ∧
  (∀cv_v.
     cv_source_dce_pure_exp_list cv_v =
     cv_if (cv_ispair cv_v)
       (cv_if (cv_source_dce_pure_exp (cv_fst cv_v)) (cv_source_dce_pure_exp_list (cv_snd cv_v)) (cv$Num 0)) (cv$Num 1)) ∧
  ∀cv_v.
    cv_source_dce_pure_exp_pes cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_source_dce_pure_exp (cv_snd (cv_fst cv_v))) (cv_source_dce_pure_exp_pes (cv_snd cv_v)) (cv$Num 0))
         (cv$Num 0)) (cv$Num 1) -/
mutual
def cv_source_dce_pure_exp : cv → cv
  | cv_v =>
    if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 11) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 13) (cv_fst cv_v)) then cv.Num 0 else cv_source_dce_pure_exp (cv_fst (cv_snd cv_v))
      else
        if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 10) (cv_fst cv_v)) then cv_source_dce_pure_exp (cv_snd (cv_snd cv_v))
          else
            if h : c2b (cv_source_dce_pure_exp (cv_fst (cv_snd (cv_snd cv_v)))) then
              cv_source_dce_pure_exp (cv_snd (cv_snd (cv_snd cv_v)))
            else cv.Num 0
        else
          if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
            if h : c2b (cv_source_dce_pure_exp (cv_fst (cv_snd cv_v))) then
              if h : c2b (cv_EXISTS_total_pat_MAP_FST (cv_map_fst (cv_snd (cv_snd cv_v)))) then
                cv_source_dce_pure_exp_pes (cv_snd (cv_snd cv_v))
              else cv.Num 0
            else cv.Num 0
          else
            if h : c2b (cv_source_dce_pure_exp (cv_fst (cv_snd cv_v))) then
              if h : c2b (cv_source_dce_pure_exp (cv_fst (cv_snd (cv_snd cv_v)))) then
                cv_source_dce_pure_exp (cv_snd (cv_snd (cv_snd cv_v)))
              else cv.Num 0
            else cv.Num 0
    else
      if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
            if h : c2b (cv_source_dce_pure_exp (cv_fst (cv_snd (cv_snd cv_v)))) then
              cv_source_dce_pure_exp (cv_snd (cv_snd (cv_snd cv_v)))
            else cv.Num 0
          else
            if h :
                c2b
                  (cv_if (cv_source_dce_pure_op (cv_fst (cv_snd cv_v))) (cv.Num 1)
                    (cv_source_dce_alloc_app (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) then
              cv_source_dce_pure_exp_list (cv_snd (cv_snd cv_v))
            else cv.Num 0
        else cv.Num 1
      else
        if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then cv_source_dce_pure_exp_list (cv_snd (cv_snd cv_v))
          else cv.Num 1
        else if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then cv_source_dce_pure_exp (cv_fst (cv_snd cv_v)) else cv.Num 0
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_source_dce_pure_exp_list : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_source_dce_pure_exp (cv_fst cv_v)) then cv_source_dce_pure_exp_list (cv_snd cv_v) else cv.Num 0
    else cv.Num 1
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_source_dce_pure_exp_pes : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        if h : c2b (cv_source_dce_pure_exp (cv_snd (cv_fst cv_v))) then cv_source_dce_pure_exp_pes (cv_snd cv_v)
        else cv.Num 0
      else cv.Num 0
    else cv.Num 1
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_used cv_v.
    cv_source_dce_can_remove cv_used cv_v =
    cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v)) (cv$Num 0)
               (cv_sub (cv$Num 1) (cv_source_dce_is_used cv_used (cv_snd cv_v)))) (cv$Num 0)) (cv$Num 0))
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Num 1) (cv$Num 0))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv_EVERY_lam_pair_CASE_lam_lam_pa (cv_snd (cv_snd cv_v)) cv_used)
            (cv_if (cv_ispair cv_v)
               (cv_if (cv_source_dce_pure_exp (cv_snd (cv_snd (cv_snd cv_v))))
                  (cv_if (cv_source_dce_total_pat (cv_fst (cv_snd (cv_snd cv_v))))
                     (cv_EVERY_lam___is_used_pat_bindin (cv_ast_pat_bindings (cv_fst (cv_snd (cv_snd cv_v)))) cv_used)
                     (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))) -/
def cv_source_dce_can_remove (cv_used : cv) (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v)) (cv.Num 0)
          (cv_sub (cv.Num 1) (cv_source_dce_is_used cv_used (cv_snd cv_v))))
        (cv.Num 0))
      (cv.Num 0))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Num 1) (cv.Num 0))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv_EVERY_lam_pair_CASE_lam_lam_pa (cv_snd (cv_snd cv_v)) cv_used)
        (cv_if (cv_ispair cv_v)
          (cv_if (cv_source_dce_pure_exp (cv_snd (cv_snd (cv_snd cv_v))))
            (cv_if (cv_source_dce_total_pat (cv_fst (cv_snd (cv_snd cv_v))))
              (cv_EVERY_lam___is_used_pat_bindin (cv_ast_pat_bindings (cv_fst (cv_snd (cv_snd cv_v)))) cv_used)
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0))))

/- HOL4: (∀cv_v cv_used.
     cv_source_dce_prune_pat cv_used cv_v =
     cv_if (cv_ispair cv_v)
       (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
                (cv$Pair (cv$Num 6)
                   (cv$Pair (cv_source_dce_prune_pat cv_used (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v))))
                (cv_if (cv_source_dce_is_used cv_used (cv_snd (cv_snd cv_v)))
                   (cv$Pair (cv$Num 5)
                      (cv$Pair (cv_source_dce_prune_pat cv_used (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v))))
                   (cv_source_dce_prune_pat cv_used (cv_fst (cv_snd cv_v)))))
             (cv$Pair (cv$Num 4) (cv_source_dce_prune_pat cv_used (cv_snd cv_v))))
          (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
                (cv$Pair (cv$Num 3)
                   (cv$Pair (cv_fst (cv_snd cv_v)) (cv_source_dce_prune_pat_list cv_used (cv_snd (cv_snd cv_v)))))
                (cv$Pair (cv$Num 2) (cv_snd cv_v)))
             (cv_if (cv_source_dce_is_used cv_used (cv_snd cv_v)) (cv$Pair (cv$Num 1) (cv_snd cv_v)) (cv$Num 0))))
       (cv$Num 0)) ∧
  ∀cv_v cv_used.
    cv_source_dce_prune_pat_list cv_used cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair (cv_source_dce_prune_pat cv_used (cv_fst cv_v)) (cv_source_dce_prune_pat_list cv_used (cv_snd cv_v)))
      (cv$Num 0) -/
mutual
def cv_source_dce_prune_pat (cv_used : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
          (cv.Pair (cv.Num 6) (cv.Pair (cv_source_dce_prune_pat cv_used (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v))))
          (cv_if (cv_source_dce_is_used cv_used (cv_snd (cv_snd cv_v)))
            (cv.Pair (cv.Num 5)
              (cv.Pair (cv_source_dce_prune_pat cv_used (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v))))
            (cv_source_dce_prune_pat cv_used (cv_fst (cv_snd cv_v)))))
        (cv.Pair (cv.Num 4) (cv_source_dce_prune_pat cv_used (cv_snd cv_v))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv_fst (cv_snd cv_v)) (cv_source_dce_prune_pat_list cv_used (cv_snd (cv_snd cv_v)))))
          (cv.Pair (cv.Num 2) (cv_snd cv_v)))
        (cv_if (cv_source_dce_is_used cv_used (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv_snd cv_v)) (cv.Num 0))))
    (cv.Num 0)
def cv_source_dce_prune_pat_list (cv_used : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv.Pair (cv_source_dce_prune_pat cv_used (cv_fst cv_v)) (cv_source_dce_prune_pat_list cv_used (cv_snd cv_v)))
    (cv.Num 0)
end

/- HOL4: ∀cv_used cv_v.
    cv_source_dce_prune_dec cv_used cv_v =
    cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
               (cv$Pair (cv$Num 8) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
               (cv$Pair (cv$Num 7) (cv_snd cv_v)))
            (cv$Pair (cv$Num 6) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
         (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
            (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
            (cv$Pair (cv$Num 4)
               (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv$Pair (cv$Num 3)
               (cv$Pair (cv_fst (cv_snd cv_v))
                  (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                     (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
            (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
            (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
            (cv_if (cv_ispair cv_v)
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv_fst (cv_snd cv_v))
                     (cv$Pair (cv_source_dce_prune_pat cv_used (cv_fst (cv_snd (cv_snd cv_v))))
                        (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)))) -/
def cv_source_dce_prune_dec (cv_used : cv) (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
          (cv.Pair (cv.Num 8) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
          (cv.Pair (cv.Num 7) (cv_snd cv_v)))
        (cv.Pair (cv.Num 6) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
        (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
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
        (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
        (cv_if (cv_ispair cv_v)
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_source_dce_prune_pat cv_used (cv_fst (cv_snd (cv_snd cv_v))))
                (cv_snd (cv_snd (cv_snd cv_v))))))
          (cv.Num 0))))

/- HOL4: ∀cv. cv_source_dce_empty_names cv = cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)) -/
def cv_source_dce_empty_names (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0))

/- HOL4: ∀cv_v cv_mn.
    cv_source_dce_lookup_mod cv_v cv_mn =
    cv_if (cv_ispair cv_v)
      (let
         cv0 = cv_ALOOKUP (cv_snd cv_v) cv_mn
       in
         cv_if (cv_ispair cv0) (cv_snd cv0) (cv_source_dce_empty_names (cv$Num 0))) (cv$Num 0) -/
def cv_source_dce_lookup_mod (cv_v : cv) (cv_mn : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (let cv0 := cv_ALOOKUP (cv_snd cv_v) cv_mn;
    cv_if (cv_ispair cv0) (cv_snd cv0) (cv_source_dce_empty_names (cv.Num 0)))
    (cv.Num 0)

/- HOL4: ∀cv_mn cv_v.
    cv_source_dce_strip_mod cv_mn cv_v =
    cv_if (cv_ispair cv_v) (cv_source_dce_lookup_mod (cv_snd cv_v) cv_mn) (cv$Num 0) -/
def cv_source_dce_strip_mod (cv_mn : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_source_dce_lookup_mod (cv_snd cv_v) cv_mn) (cv.Num 0)

/- HOL4: ∀cv_v cv_s cv_mn.
    cv_source_dce_upd_alist cv_v cv_mn cv_s =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_eq (cv_fst (cv_fst cv_v)) cv_mn) (cv$Pair (cv$Pair cv_mn cv_s) (cv_snd cv_v))
            (cv$Pair (cv$Pair (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v)))
               (cv_source_dce_upd_alist (cv_snd cv_v) cv_mn cv_s))) (cv$Num 0))
      (cv$Pair (cv$Pair cv_mn cv_s) (cv$Num 0)) -/
def cv_source_dce_upd_alist (cv_v : cv) (cv_mn : cv) (cv_s : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv_if (cv_eq (cv_fst (cv_fst cv_v)) cv_mn) (cv.Pair (cv.Pair cv_mn cv_s) (cv_snd cv_v))
        (cv.Pair (cv.Pair (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v)))
          (cv_source_dce_upd_alist (cv_snd cv_v) cv_mn cv_s)))
      (cv.Num 0))
    (cv.Pair (cv.Pair cv_mn cv_s) (cv.Num 0))

/- HOL4: ∀cv_v cv_mn cv_s.
    cv_source_dce_insert_mod cv_v cv_mn cv_s =
    cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv_source_dce_upd_alist (cv_snd cv_v) cv_mn cv_s)) (cv$Num 0) -/
def cv_source_dce_insert_mod (cv_v : cv) (cv_mn : cv) (cv_s : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 0) (cv_source_dce_upd_alist (cv_snd cv_v) cv_mn cv_s)) (cv.Num 0)

/- HOL4: (∀cv_v0 cv_v.
     cv_source_dce_union_names cv_v0 cv_v =
     (let
        cv0 = cv$Pair cv_v0 cv_v
      in
        cv_if (cv_ispair cv0)
          (cv_if (cv_ispair (cv_fst cv0))
             (cv_if (cv_ispair (cv_snd cv0))
                (cv$Pair (cv_st_union (cv_fst (cv_fst cv0)) (cv_fst (cv_snd cv0)))
                   (cv_source_dce_union_longs (cv_snd (cv_fst cv0)) (cv_snd (cv_snd cv0)))) (cv$Num 0)) (cv$Num 0))
          (cv$Num 0))) ∧
  ∀cv_v cv_l.
    cv_source_dce_union_longs cv_v cv_l =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
            (cv_source_dce_union_longs (cv$Pair (cv$Num 0) (cv_snd (cv_snd cv_v)))
               (cv_source_dce_insert_mod cv_l (cv_fst (cv_fst (cv_snd cv_v)))
                  (cv_source_dce_union_names (cv_snd (cv_fst (cv_snd cv_v)))
                     (cv_source_dce_lookup_mod cv_l (cv_fst (cv_fst (cv_snd cv_v))))))) (cv$Num 0)) cv_l) (cv$Num 0) -/
mutual
def cv_source_dce_union_names (cv_v0 : cv) (cv_v : cv) : cv :=
  let cv0 := cv.Pair cv_v0 cv_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_fst cv0))
      (cv_if (cv_ispair (cv_snd cv0))
        (cv.Pair (cv_st_union (cv_fst (cv_fst cv0)) (cv_fst (cv_snd cv0)))
          (cv_source_dce_union_longs (cv_snd (cv_fst cv0)) (cv_snd (cv_snd cv0))))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)
def cv_source_dce_union_longs (cv_v : cv) (cv_l : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
        (cv_source_dce_union_longs (cv.Pair (cv.Num 0) (cv_snd (cv_snd cv_v)))
          (cv_source_dce_insert_mod cv_l (cv_fst (cv_fst (cv_snd cv_v)))
            (cv_source_dce_union_names (cv_snd (cv_fst (cv_snd cv_v)))
              (cv_source_dce_lookup_mod cv_l (cv_fst (cv_fst (cv_snd cv_v)))))))
        (cv.Num 0))
      cv_l)
    (cv.Num 0)
end

/- HOL4: ∀cv_v.
    cv_source_dce_dec_binds cv_v =
    cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v)) (cv$Num 0) (cv$Pair (cv_snd cv_v) (cv$Num 0))) (cv$Num 0))
         (cv$Num 0))
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv_map_fst (cv_snd (cv_snd cv_v)))
            (cv_if (cv_ispair cv_v) (cv_ast_pat_bindings (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0)))) -/
def cv_source_dce_dec_binds (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v)) (cv.Num 0) (cv.Pair (cv_snd cv_v) (cv.Num 0))) (cv.Num 0))
      (cv.Num 0))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv_map_fst (cv_snd (cv_snd cv_v)))
        (cv_if (cv_ispair cv_v) (cv_ast_pat_bindings (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 0))))

/- HOL4: ∀cv_v cv_n.
    cv_source_dce_delete_name cv_v cv_n =
    cv_if (cv_ispair cv_v) (cv$Pair (cv_st_del (cv_fst cv_v) (cv_mlstring_explode cv_n)) (cv_snd cv_v)) (cv$Num 0) -/
def cv_source_dce_delete_name (cv_v : cv) (cv_n : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv.Pair (cv_st_del (cv_fst cv_v) (cv_mlstring_explode cv_n)) (cv_snd cv_v)) (cv.Num 0)

/- HOL4: ∀cv_s cv_v.
    cv_source_dce_delete_names cv_s cv_v =
    cv_if (cv_ispair cv_v) (cv_source_dce_delete_names (cv_source_dce_delete_name cv_s (cv_fst cv_v)) (cv_snd cv_v))
      cv_s -/
def cv_source_dce_delete_names (cv_s : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_source_dce_delete_names (cv_source_dce_delete_name cv_s (cv_fst cv_v)) (cv_snd cv_v)) cv_s

/- HOL4: ∀cv_v0 cv_v.
    cv_source_dce_add_name cv_v0 cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv0)))
               (cv$Pair (cv_fst (cv_fst cv0))
                  (cv_source_dce_insert_mod (cv_snd (cv_fst cv0)) (cv_fst (cv_snd (cv_snd cv0)))
                     (cv_source_dce_add_name
                        (cv_source_dce_lookup_mod (cv_snd (cv_fst cv0)) (cv_fst (cv_snd (cv_snd cv0))))
                        (cv_snd (cv_snd (cv_snd cv0))))))
               (cv_if (cv_ispair (cv_snd cv0))
                  (cv$Pair (cv_st_set (cv_fst (cv_fst cv0)) (cv_mlstring_explode (cv_snd (cv_snd cv0))) (cv$Num 0))
                     (cv_snd (cv_fst cv0))) (cv$Num 0))) (cv$Num 0)) (cv$Num 0)) -/
def cv_source_dce_add_name (cv_v0 : cv) (cv_v : cv) : cv :=
  let cv0 := cv.Pair cv_v0 cv_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_fst cv0))
      (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv0)))
        (cv.Pair (cv_fst (cv_fst cv0))
          (cv_source_dce_insert_mod (cv_snd (cv_fst cv0)) (cv_fst (cv_snd (cv_snd cv0)))
            (cv_source_dce_add_name (cv_source_dce_lookup_mod (cv_snd (cv_fst cv0)) (cv_fst (cv_snd (cv_snd cv0))))
              (cv_snd (cv_snd (cv_snd cv0))))))
        (cv_if (cv_ispair (cv_snd cv0))
          (cv.Pair (cv_st_set (cv_fst (cv_fst cv0)) (cv_mlstring_explode (cv_snd (cv_snd cv0))) (cv.Num 0))
            (cv_snd (cv_fst cv0)))
          (cv.Num 0)))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_locals cv_acc cv_v.
    cv_free_vars_id cv_locals cv_acc cv_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
      (cv_source_dce_add_name cv_acc (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
      (cv_if (cv_ispair cv_v)
         (cv_if (cv_list_mem (cv_snd cv_v) cv_locals) cv_acc
            (cv_source_dce_add_name cv_acc (cv$Pair (cv$Num 0) (cv_snd cv_v)))) (cv$Num 0)) -/
def cv_free_vars_id (cv_locals : cv) (cv_acc : cv) (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
    (cv_source_dce_add_name cv_acc (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
    (cv_if (cv_ispair cv_v)
      (cv_if (cv_list_mem (cv_snd cv_v) cv_locals) cv_acc
        (cv_source_dce_add_name cv_acc (cv.Pair (cv.Num 0) (cv_snd cv_v))))
      (cv.Num 0))

/- HOL4: ∀cv_v.
    cv_fun_names cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_ispair (cv_snd (cv_fst cv_v))) (cv$Pair (cv_fst (cv_fst cv_v)) (cv_fun_names (cv_snd cv_v)))
            (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_fun_names (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv_if (cv_ispair (cv_snd (cv_fst cv_v))) (cv.Pair (cv_fst (cv_fst cv_v)) (cv_fun_names (cv_snd cv_v)))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_l. cv_opt_cons cv_v cv_l = cv_if (cv_ispair cv_v) (cv$Pair (cv_snd cv_v) cv_l) cv_l -/
def cv_opt_cons (cv_v : cv) (cv_l : cv) : cv := cv_if (cv_ispair cv_v) (cv.Pair (cv_snd cv_v) cv_l) cv_l

/- HOL4: (∀cv_v cv_locals cv_acc.
     cv_free_vars_alt cv_locals cv_acc cv_v =
     cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 13) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 14) (cv_fst cv_v)) (cv_free_vars_alt cv_locals cv_acc (cv_fst (cv_snd cv_v)))
                (cv_free_vars_alt cv_locals cv_acc (cv_snd (cv_snd cv_v))))
             (cv_free_vars_alt cv_locals cv_acc (cv_fst (cv_snd cv_v))))
          (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
                (cv_free_vars_alt_funs (cv_APPEND (cv_fun_names (cv_fst (cv_snd cv_v))) cv_locals)
                   (cv_free_vars_alt (cv_APPEND (cv_fun_names (cv_fst (cv_snd cv_v))) cv_locals) cv_acc
                      (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd cv_v)))
                (cv_free_vars_alt (cv_opt_cons (cv_fst (cv_snd cv_v)) cv_locals)
                   (cv_free_vars_alt cv_locals cv_acc (cv_fst (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd cv_v)))))
             (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                (cv_free_vars_alt_pes cv_locals (cv_free_vars_alt cv_locals cv_acc (cv_fst (cv_snd cv_v)))
                   (cv_snd (cv_snd cv_v)))
                (cv_free_vars_alt cv_locals
                   (cv_free_vars_alt cv_locals (cv_free_vars_alt cv_locals cv_acc (cv_fst (cv_snd cv_v)))
                      (cv_fst (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd cv_v)))))))
       (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
                (cv_free_vars_alt cv_locals (cv_free_vars_alt cv_locals cv_acc (cv_fst (cv_snd (cv_snd cv_v))))
                   (cv_snd (cv_snd (cv_snd cv_v)))) (cv_free_vars_alt_list cv_locals cv_acc (cv_snd (cv_snd cv_v))))
             (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
                (cv_free_vars_alt (cv$Pair (cv_fst (cv_snd cv_v)) cv_locals) cv_acc (cv_snd (cv_snd cv_v)))
                (cv_free_vars_id cv_locals cv_acc (cv_snd cv_v))))
          (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv_free_vars_alt_list cv_locals cv_acc (cv_snd (cv_snd cv_v)))
                cv_acc)
             (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
                (cv_free_vars_alt_pes cv_locals (cv_free_vars_alt cv_locals cv_acc (cv_fst (cv_snd cv_v)))
                   (cv_snd (cv_snd cv_v)))
                (cv_if (cv_ispair cv_v) (cv_free_vars_alt cv_locals cv_acc (cv_snd cv_v)) (cv$Num 0)))))) ∧
  (∀cv_v cv_locals cv_acc.
     cv_free_vars_alt_list cv_locals cv_acc cv_v =
     cv_if (cv_ispair cv_v)
       (cv_free_vars_alt_list cv_locals (cv_free_vars_alt cv_locals cv_acc (cv_fst cv_v)) (cv_snd cv_v)) cv_acc) ∧
  (∀cv_v cv_locals cv_acc.
     cv_free_vars_alt_pes cv_locals cv_acc cv_v =
     cv_if (cv_ispair cv_v)
       (cv_if (cv_ispair (cv_fst cv_v))
          (cv_free_vars_alt_pes cv_locals
             (cv_free_vars_alt (cv_APPEND (cv_ast_pat_bindings (cv_fst (cv_fst cv_v))) cv_locals) cv_acc
                (cv_snd (cv_fst cv_v))) (cv_snd cv_v)) (cv$Num 0)) cv_acc) ∧
  ∀cv_v cv_locals cv_acc.
    cv_free_vars_alt_funs cv_locals cv_acc cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_ispair (cv_snd (cv_fst cv_v)))
            (cv_free_vars_alt_funs cv_locals
               (cv_free_vars_alt (cv$Pair (cv_fst (cv_snd (cv_fst cv_v))) cv_locals) cv_acc
                  (cv_snd (cv_snd (cv_fst cv_v)))) (cv_snd cv_v)) (cv$Num 0)) (cv$Num 0)) cv_acc -/
mutual
def cv_free_vars_alt : cv → cv → cv → cv
  | cv_locals, cv_acc, cv_v =>
    if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 11) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 13) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 14) (cv_fst cv_v)) then cv_free_vars_alt cv_locals cv_acc (cv_fst (cv_snd cv_v))
          else cv_free_vars_alt cv_locals cv_acc (cv_snd (cv_snd cv_v))
        else cv_free_vars_alt cv_locals cv_acc (cv_fst (cv_snd cv_v))
      else
        if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 10) (cv_fst cv_v)) then
            cv_free_vars_alt_funs (cv_APPEND (cv_fun_names (cv_fst (cv_snd cv_v))) cv_locals)
              (cv_free_vars_alt (cv_APPEND (cv_fun_names (cv_fst (cv_snd cv_v))) cv_locals) cv_acc (cv_snd (cv_snd cv_v)))
              (cv_fst (cv_snd cv_v))
          else
            cv_free_vars_alt (cv_opt_cons (cv_fst (cv_snd cv_v)) cv_locals)
              (cv_free_vars_alt cv_locals cv_acc (cv_fst (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd cv_v)))
        else
          if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
            cv_free_vars_alt_pes cv_locals (cv_free_vars_alt cv_locals cv_acc (cv_fst (cv_snd cv_v)))
              (cv_snd (cv_snd cv_v))
          else
            cv_free_vars_alt cv_locals
              (cv_free_vars_alt cv_locals (cv_free_vars_alt cv_locals cv_acc (cv_fst (cv_snd cv_v)))
                (cv_fst (cv_snd (cv_snd cv_v))))
              (cv_snd (cv_snd (cv_snd cv_v)))
    else
      if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
            cv_free_vars_alt cv_locals (cv_free_vars_alt cv_locals cv_acc (cv_fst (cv_snd (cv_snd cv_v))))
              (cv_snd (cv_snd (cv_snd cv_v)))
          else cv_free_vars_alt_list cv_locals cv_acc (cv_snd (cv_snd cv_v))
        else
          if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
            cv_free_vars_alt (cv.Pair (cv_fst (cv_snd cv_v)) cv_locals) cv_acc (cv_snd (cv_snd cv_v))
          else cv_free_vars_id cv_locals cv_acc (cv_snd cv_v)
      else
        if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then cv_free_vars_alt_list cv_locals cv_acc (cv_snd (cv_snd cv_v))
          else cv_acc
        else
          if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
            cv_free_vars_alt_pes cv_locals (cv_free_vars_alt cv_locals cv_acc (cv_fst (cv_snd cv_v)))
              (cv_snd (cv_snd cv_v))
          else if h : c2b (cv_ispair cv_v) then cv_free_vars_alt cv_locals cv_acc (cv_snd cv_v) else cv.Num 0
  termination_by _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_free_vars_alt_list : cv → cv → cv → cv
  | cv_locals, cv_acc, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      cv_free_vars_alt_list cv_locals (cv_free_vars_alt cv_locals cv_acc (cv_fst cv_v)) (cv_snd cv_v)
    else cv_acc
  termination_by _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_free_vars_alt_pes : cv → cv → cv → cv
  | cv_locals, cv_acc, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        cv_free_vars_alt_pes cv_locals
          (cv_free_vars_alt (cv_APPEND (cv_ast_pat_bindings (cv_fst (cv_fst cv_v))) cv_locals) cv_acc
            (cv_snd (cv_fst cv_v)))
          (cv_snd cv_v)
      else cv.Num 0
    else cv_acc
  termination_by _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_free_vars_alt_funs : cv → cv → cv → cv
  | cv_locals, cv_acc, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        if h : c2b (cv_ispair (cv_snd (cv_fst cv_v))) then
          cv_free_vars_alt_funs cv_locals
            (cv_free_vars_alt (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) cv_locals) cv_acc (cv_snd (cv_snd (cv_fst cv_v))))
            (cv_snd cv_v)
        else cv.Num 0
      else cv.Num 0
    else cv_acc
  termination_by _ _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

end to_data_cv
