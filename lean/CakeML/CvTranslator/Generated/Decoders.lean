import CakeML.CvTranslator.Generated.BackendWordCv7
import CakeML.CvTranslator.CvNested
/-! HOL4's decoders `to_X` for the types of the compiler that `to_data_cv` and `backend_cv` encode with `from_X`. The evaluator theorems do not mention
them; the replay of HOL4's proofs needs them, because it uses that decoding undoes encoding. -/
noncomputable section
open Classical
set_option linter.unusedVariables false

namespace to_data_cv
open HOL
open asm (AddCarry AddOverflow Addr Arch32 Arch64 Arith Binop FP FPAbs FPAdd FPDiv FPEqual FPFma FPFromInt FPLess FPLessEqual FPMov FPMovFromReg FPMovToReg FPMul FPNeg FPSqrt FPSub FPToInt IDiv IMul Imm JumpReg Load16 Load32 Load8 Loc LongDiv LongMul Lower Mem NotEqual NotLess NotLower NotTest Reg Store16 Store32 Store8 SubOverflow Test addr arch_width arith asm binop cmp fp inst memop reg_imm)
open ast (dec opb shift test thunk_op word_size)
open backend_common (Andw BVI_Worker Metadata MustInline Orw SmallAdd SmallDiv SmallEqual SmallGreater SmallGreaterEq SmallLess SmallLessEq SmallMod SmallMult SmallSub SourceLoc Stub annotation metadata opw smallnum_op tra)
open backend_passes (Bvi Bvl Data Flat Source Stack Word any_prog)
open basis_cv (to_mlstring_fmap to_mlstring_mlstring)
open bvi (LetCall)
open bvi_tailrec (assoc_op v_ty)
open bvi_tmc (CallBlock RCall call_block)
open closLang (AllocGlobal BlockOp BoolNot BoolTest BoundsCheckArray BoundsCheckBit BoundsCheckBlock BoundsCheckByte Build ConcatByteVec ConfigGC ConsExtend ConstCons ConstInt ConstStr ConstWord64 Constant CopyByte CopyWord DerefBit DerefByte DerefByteVec ElemAt EqualConst FP_bop FP_cmp FP_top FP_uop FinaliseCons Fn FromList FromListByte GlobOp Global GlobalsPtr GreaterEq IntOp IsSmallnum Length LengthBlock LengthByte LengthByteVec LessEq ListAppend MemOp Mult MutCons PolyCompare PtrEqual RefArray RefByte ScanByte SetGlobal SetGlobalsPtr Smallnum Str StringCmp TagEq ThunkOp ToListByte Update UpdateBit UpdateByte UpdateCons W64 WordFromInt WordFromWord WordOp WordOpw WordShift WordShiftVar WordTest WordToInt XorByte block_op const const_part glob_op int_op mem_op word_op)
open clos_known (ClosNoInline Impossible Other gO_Int gO_None gO_NullTuple globalOpt inlD_Annotate inlD_LetInline inlD_Nothing inliningDecision val_approx)
open dataLang (MakeSpace)
open data_to_word (Generational Simple gc_kind)
open db_vars (db_var_set)
open displayLang (Item sExp)
open ffi (ExtCall MappedRead MappedWrite SharedMem ffiname shmem_op)
open flatLang (Fun GlobalVarAlloc GlobalVarInit GlobalVarLookup Mat Pany Pas Pcon Plit Pref Pvar Src Var_local)
open fpSem (FP_Abs FP_Add FP_Div FP_Equal FP_Fma FP_Greater FP_GreaterEqual FP_Less FP_LessEqual FP_Mul FP_Neg FP_Sqrt FP_Sub fp_bop fp_cmp_t fp_top fp_uop)
open labLang (Asm Asmi CallFFI LabAsm Section ShareMem asm_or_shmem asm_with_lab lab line sec)
open lab_to_target (shmem_info_num)
open mlstring (mlstring)
open pattern_common (EmptyPos Pos position)
open pattern_exh (RefC TagC TupC ctor)
open pattern_semantics (Conj Disj Fail Leaf LitEq PosTest TypeFail dGuard dTest dTree)
open presLang (tap_config)
open source_cv (to_ast_dec to_ast_exp to_ast_lit to_ast_op to_ast_opb to_ast_shift to_ast_test to_ast_thunk_op to_ast_word_size to_namespace_namespace)
open source_dce (Names long_names)
open source_lift_consts (KeepValue Lift LiftFunctions LiftValues lift_mode lift_tree)
open source_to_flat (Glob InfoLit InfoPrim Local NoInfo environment environment_generation_store environment_store glob_info next_indices var_name)
open stackLang (AllocSize BitmapBase BitmapBuffer BitmapBufferEnd BitmapLoad CodeBuffer CodeBufferEnd CurrHeap EndOfHeap GenStart GlobReal Globals Handler HeapLength JumpLower NextFree OtherHeap ProgStart RawCall ShMemOp StackAlloc StackFree StackGetSize StackLoad StackLoadAny StackSetSize StackStore StackStoreAny Temp TriggerGC store_name)
open wordLang (Lookup MustTerminate PtrEq ShareInst)

/- HOL4: to_asm_binop v =
  if v = cv$Num 0 then Add
  else if v = cv$Num 1 then Sub
  else if v = cv$Num 2 then And
  else if v = cv$Num 3 then Or
  else Xor -/
def to_asm_binop (v : cv) : binop :=
  if v = cv.Num 0 then asm.Add
  else if v = cv.Num 1 then asm.Sub else if v = cv.Num 2 then asm.And else if v = cv.Num 3 then asm.Or else asm.Xor

/- HOL4: to_asm_cmp v =
  if v = cv$Num 0 then Equal
  else if v = cv$Num 1 then Lower
  else if v = cv$Num 2 then Less
  else if v = cv$Num 3 then Test
  else if v = cv$Num 4 then NotEqual
  else if v = cv$Num 5 then NotLower
  else if v = cv$Num 6 then NotLess
  else NotTest -/
def to_asm_cmp (v : cv) : cmp :=
  if v = cv.Num 0 then asm.Equal
  else
    if v = cv.Num 1 then Lower
    else
      if v = cv.Num 2 then asm.Less
      else
        if v = cv.Num 3 then Test
        else
          if v = cv.Num 4 then NotEqual
          else if v = cv.Num 5 then NotLower else if v = cv.Num 6 then NotLess else NotTest

/- HOL4: to_asm_addr v = Addr (cv$c2n (cv_fst v)) (to_int (cv_snd v)) -/
def to_asm_addr (v : cv) : addr := Addr (c2n (cv_fst v)) (to_int (cv_snd v))

/- HOL4: to_asm_reg_imm v = if cv_has_shape [SOME 0] v then Reg (cv$c2n (cv_snd v)) else Imm (to_int (cv_snd v)) -/
def to_asm_reg_imm (v : cv) : reg_imm :=
  if cv_has_shape [some 0] v then Reg (c2n (cv_snd v)) else Imm (to_int (cv_snd v))

/- HOL4: to_asm_arith v =
  if cv_has_shape [SOME 0; NONE; NONE; NONE] v then
    Binop (to_asm_binop (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (to_asm_reg_imm (cv_snd (cv_snd (cv_snd (cv_snd v)))))
  else if cv_has_shape [SOME 1; NONE; NONE; NONE] v then
    Shift (to_ast_shift (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (to_asm_reg_imm (cv_snd (cv_snd (cv_snd (cv_snd v)))))
  else if cv_has_shape [SOME 2; NONE; NONE] v then
    Div (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v)))) (cv$c2n (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 3; NONE; NONE; NONE] v then
    LongMul (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (cv$c2n (cv_snd (cv_snd (cv_snd (cv_snd v)))))
  else if cv_has_shape [SOME 4; NONE; NONE; NONE; NONE] v then
    LongDiv (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
      (cv$c2n (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))
  else if cv_has_shape [SOME 5; NONE; NONE; NONE] v then
    AddCarry (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (cv$c2n (cv_snd (cv_snd (cv_snd (cv_snd v)))))
  else if cv_has_shape [SOME 6; NONE; NONE; NONE] v then
    AddOverflow (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (cv$c2n (cv_snd (cv_snd (cv_snd (cv_snd v)))))
  else if cv_has_shape [SOME 7; NONE; NONE; NONE] v then
    SubOverflow (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (cv$c2n (cv_snd (cv_snd (cv_snd (cv_snd v)))))
  else if cv_has_shape [SOME 8; NONE; NONE; NONE] v then
    IMul (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (cv$c2n (cv_snd (cv_snd (cv_snd (cv_snd v)))))
  else
    IDiv (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (cv$c2n (cv_snd (cv_snd (cv_snd (cv_snd v))))) -/
def to_asm_arith (v : cv) : arith :=
  if cv_has_shape [some 0, none, none, none] v then
    Binop (to_asm_binop (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
      (c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (to_asm_reg_imm (cv_snd (cv_snd (cv_snd (cv_snd v)))))
  else
    if cv_has_shape [some 1, none, none, none] v then
      asm.Shift (to_ast_shift (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
        (c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (to_asm_reg_imm (cv_snd (cv_snd (cv_snd (cv_snd v)))))
    else
      if cv_has_shape [some 2, none, none] v then
        asm.Div (c2n (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v)))) (c2n (cv_snd (cv_snd (cv_snd v))))
      else
        if cv_has_shape [some 3, none, none, none] v then
          LongMul (c2n (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
            (c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (c2n (cv_snd (cv_snd (cv_snd (cv_snd v)))))
        else
          if cv_has_shape [some 4, none, none, none, none] v then
            LongDiv (c2n (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
              (c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (c2n (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
              (c2n (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))
          else
            if cv_has_shape [some 5, none, none, none] v then
              AddCarry (c2n (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
                (c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (c2n (cv_snd (cv_snd (cv_snd (cv_snd v)))))
            else
              if cv_has_shape [some 6, none, none, none] v then
                AddOverflow (c2n (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
                  (c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (c2n (cv_snd (cv_snd (cv_snd (cv_snd v)))))
              else
                if cv_has_shape [some 7, none, none, none] v then
                  SubOverflow (c2n (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
                    (c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (c2n (cv_snd (cv_snd (cv_snd (cv_snd v)))))
                else
                  if cv_has_shape [some 8, none, none, none] v then
                    IMul (c2n (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
                      (c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (c2n (cv_snd (cv_snd (cv_snd (cv_snd v)))))
                  else
                    IDiv (c2n (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
                      (c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (c2n (cv_snd (cv_snd (cv_snd (cv_snd v)))))

/- HOL4: to_asm_fp v =
  if cv_has_shape [SOME 0; NONE; NONE] v then
    FPLess (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v)))) (cv$c2n (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 1; NONE; NONE] v then
    FPLessEqual (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v)))) (cv$c2n (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 2; NONE; NONE] v then
    FPEqual (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v)))) (cv$c2n (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 3; NONE] v then FPAbs (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 4; NONE] v then FPNeg (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 5; NONE] v then FPSqrt (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 6; NONE; NONE] v then
    FPAdd (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v)))) (cv$c2n (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 7; NONE; NONE] v then
    FPSub (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v)))) (cv$c2n (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 8; NONE; NONE] v then
    FPMul (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v)))) (cv$c2n (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 9; NONE; NONE] v then
    FPDiv (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v)))) (cv$c2n (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 10; NONE; NONE] v then
    FPFma (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v)))) (cv$c2n (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 11; NONE] v then FPMov (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 12; NONE; NONE] v then
    FPMovToReg (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v)))) (cv$c2n (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 13; NONE; NONE] v then
    FPMovFromReg (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (cv$c2n (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 14; NONE] v then FPToInt (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v)))
  else FPFromInt (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v))) -/
def to_asm_fp (v : cv) : fp :=
  if cv_has_shape [some 0, none, none] v then
    FPLess (c2n (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v)))) (c2n (cv_snd (cv_snd (cv_snd v))))
  else
    if cv_has_shape [some 1, none, none] v then
      FPLessEqual (c2n (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v)))) (c2n (cv_snd (cv_snd (cv_snd v))))
    else
      if cv_has_shape [some 2, none, none] v then
        FPEqual (c2n (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v)))) (c2n (cv_snd (cv_snd (cv_snd v))))
      else
        if cv_has_shape [some 3, none] v then FPAbs (c2n (cv_fst (cv_snd v))) (c2n (cv_snd (cv_snd v)))
        else
          if cv_has_shape [some 4, none] v then FPNeg (c2n (cv_fst (cv_snd v))) (c2n (cv_snd (cv_snd v)))
          else
            if cv_has_shape [some 5, none] v then FPSqrt (c2n (cv_fst (cv_snd v))) (c2n (cv_snd (cv_snd v)))
            else
              if cv_has_shape [some 6, none, none] v then
                FPAdd (c2n (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v)))) (c2n (cv_snd (cv_snd (cv_snd v))))
              else
                if cv_has_shape [some 7, none, none] v then
                  FPSub (c2n (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v)))) (c2n (cv_snd (cv_snd (cv_snd v))))
                else
                  if cv_has_shape [some 8, none, none] v then
                    FPMul (c2n (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
                      (c2n (cv_snd (cv_snd (cv_snd v))))
                  else
                    if cv_has_shape [some 9, none, none] v then
                      FPDiv (c2n (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
                        (c2n (cv_snd (cv_snd (cv_snd v))))
                    else
                      if cv_has_shape [some 10, none, none] v then
                        FPFma (c2n (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
                          (c2n (cv_snd (cv_snd (cv_snd v))))
                      else
                        if cv_has_shape [some 11, none] v then FPMov (c2n (cv_fst (cv_snd v))) (c2n (cv_snd (cv_snd v)))
                        else
                          if cv_has_shape [some 12, none, none] v then
                            FPMovToReg (c2n (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
                              (c2n (cv_snd (cv_snd (cv_snd v))))
                          else
                            if cv_has_shape [some 13, none, none] v then
                              FPMovFromReg (c2n (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
                                (c2n (cv_snd (cv_snd (cv_snd v))))
                            else
                              if cv_has_shape [some 14, none] v then
                                FPToInt (c2n (cv_fst (cv_snd v))) (c2n (cv_snd (cv_snd v)))
                              else FPFromInt (c2n (cv_fst (cv_snd v))) (c2n (cv_snd (cv_snd v)))

/- HOL4: to_asm_memop v =
  if v = cv$Num 0 then Load
  else if v = cv$Num 1 then Load8
  else if v = cv$Num 2 then Load16
  else if v = cv$Num 3 then Load32
  else if v = cv$Num 4 then Store
  else if v = cv$Num 5 then Store8
  else if v = cv$Num 6 then Store16
  else Store32 -/
def to_asm_memop (v : cv) : memop :=
  if v = cv.Num 0 then asm.Load
  else
    if v = cv.Num 1 then Load8
    else
      if v = cv.Num 2 then Load16
      else
        if v = cv.Num 3 then Load32
        else
          if v = cv.Num 4 then asm.Store else if v = cv.Num 5 then Store8 else if v = cv.Num 6 then Store16 else Store32

/- HOL4: to_asm_inst v =
  if v = cv$Num 0 then Skip
  else if cv_has_shape [SOME 1; NONE] v then Const (cv$c2n (cv_fst (cv_snd v))) (to_int (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 2] v then Arith (to_asm_arith (cv_snd v))
  else if cv_has_shape [SOME 3; NONE; NONE] v then
    Mem (to_asm_memop (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (to_asm_addr (cv_snd (cv_snd (cv_snd v))))
  else FP (to_asm_fp (cv_snd v)) -/
def to_asm_inst (v : cv) : inst :=
  if v = cv.Num 0 then asm.Skip
  else
    if cv_has_shape [some 1, none] v then asm.Const (c2n (cv_fst (cv_snd v))) (to_int (cv_snd (cv_snd v)))
    else
      if cv_has_shape [some 2] v then Arith (to_asm_arith (cv_snd v))
      else
        if cv_has_shape [some 3, none, none] v then
          Mem (to_asm_memop (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
            (to_asm_addr (cv_snd (cv_snd (cv_snd v))))
        else FP (to_asm_fp (cv_snd v))

/- HOL4: to_stackLang_store_name v =
  if v = cv$Num 0 then NextFree
  else if v = cv$Num 1 then EndOfHeap
  else if v = cv$Num 2 then TriggerGC
  else if v = cv$Num 3 then HeapLength
  else if v = cv$Num 4 then ProgStart
  else if v = cv$Num 5 then BitmapBase
  else if v = cv$Num 6 then CurrHeap
  else if v = cv$Num 7 then OtherHeap
  else if v = cv$Num 8 then AllocSize
  else if v = cv$Num 9 then Globals
  else if v = cv$Num 10 then GlobReal
  else if v = cv$Num 11 then Handler
  else if v = cv$Num 12 then GenStart
  else if v = cv$Num 13 then CodeBuffer
  else if v = cv$Num 14 then CodeBufferEnd
  else if v = cv$Num 15 then BitmapBuffer
  else if v = cv$Num 16 then BitmapBufferEnd
  else Temp (to_word (cv_snd v)) -/
def to_stackLang_store_name (v : cv) : store_name :=
  if v = cv.Num 0 then NextFree
  else
    if v = cv.Num 1 then EndOfHeap
    else
      if v = cv.Num 2 then TriggerGC
      else
        if v = cv.Num 3 then HeapLength
        else
          if v = cv.Num 4 then ProgStart
          else
            if v = cv.Num 5 then BitmapBase
            else
              if v = cv.Num 6 then CurrHeap
              else
                if v = cv.Num 7 then OtherHeap
                else
                  if v = cv.Num 8 then AllocSize
                  else
                    if v = cv.Num 9 then Globals
                    else
                      if v = cv.Num 10 then GlobReal
                      else
                        if v = cv.Num 11 then Handler
                        else
                          if v = cv.Num 12 then GenStart
                          else
                            if v = cv.Num 13 then CodeBuffer
                            else
                              if v = cv.Num 14 then CodeBufferEnd
                              else
                                if v = cv.Num 15 then BitmapBuffer
                                else if v = cv.Num 16 then BitmapBufferEnd else Temp (to_word (cv_snd v))

/- HOL4: to_wordLang_exp v =
  if cv_has_shape [SOME 3] v then Load (to_wordLang_exp (cv_snd v))
  else if cv_has_shape [SOME 4; NONE] v then
    Op (to_asm_binop (cv_fst (cv_snd v))) (to_list to_wordLang_exp (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 5; NONE; NONE] v then
    Shift (to_ast_shift (cv_fst (cv_snd v))) (to_wordLang_exp (cv_fst (cv_snd (cv_snd v))))
      (to_wordLang_exp (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 0] v then Const (to_int (cv_snd v))
  else if cv_has_shape [SOME 1] v then Var (cv$c2n (cv_snd v))
  else Lookup (to_stackLang_store_name (cv_snd v)) -/
def to_wordLang_exp : cv → wordLang.exp
  | v =>
    if cv_has_shape [some 3] v then wordLang.Load (to_wordLang_exp (cv_snd v))
    else
      if cv_has_shape [some 4, none] v then
        wordLang.Op (to_asm_binop (cv_fst (cv_snd v))) (to_list to_wordLang_exp (cv_snd (cv_snd v)))
      else
        if cv_has_shape [some 5, none, none] v then
          wordLang.Shift (to_ast_shift (cv_fst (cv_snd v))) (to_wordLang_exp (cv_fst (cv_snd (cv_snd v))))
            (to_wordLang_exp (cv_snd (cv_snd (cv_snd v))))
        else
          if cv_has_shape [some 0] v then wordLang.Const (to_int (cv_snd v))
          else
            if cv_has_shape [some 1] v then wordLang.Var (c2n (cv_snd v)) else Lookup (to_stackLang_store_name (cv_snd v))
  termination_by x => sizeOf x
  decreasing_by all_goals cv_nested

/- HOL4: to_wordLang_prog v =
  if cv_has_shape [SOME 7] v then MustTerminate (to_wordLang_prog (cv_snd v))
  else if cv_has_shape [SOME 8; NONE; NONE; NONE] v then
    Call
      (to_option
         (to_pair (to_list cv$c2n)
            (to_pair (to_pair (to_sptree_spt to_unit) (to_sptree_spt to_unit))
               (to_pair to_wordLang_prog (to_pair cv$c2n cv$c2n)))) (cv_fst (cv_snd v)))
      (to_option cv$c2n (cv_fst (cv_snd (cv_snd v)))) (to_list cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd v)))))
      (to_option (to_pair cv$c2n (to_pair to_wordLang_prog (to_pair cv$c2n cv$c2n)))
         (cv_snd (cv_snd (cv_snd (cv_snd v)))))
  else if cv_has_shape [SOME 9; NONE] v then
    Seq (to_wordLang_prog (cv_fst (cv_snd v))) (to_wordLang_prog (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 10; NONE; NONE; NONE; NONE] v then
    If (to_asm_cmp (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (to_asm_reg_imm (cv_fst (cv_snd (cv_snd (cv_snd v)))))
      (to_wordLang_prog (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
      (to_wordLang_prog (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))
  else if cv_has_shape [SOME 11; NONE; NONE] v then
    Loop (to_sptree_spt to_unit (cv_fst (cv_snd v))) (to_wordLang_prog (cv_fst (cv_snd (cv_snd v))))
      (to_sptree_spt to_unit (cv_snd (cv_snd (cv_snd v))))
  else if v = cv$Num 0 then Skip
  else if cv_has_shape [SOME 1; NONE] v then
    Move (cv$c2n (cv_fst (cv_snd v))) (to_list (to_pair cv$c2n cv$c2n) (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 2] v then Inst (to_asm_inst (cv_snd v))
  else if cv_has_shape [SOME 3; NONE] v then Assign (cv$c2n (cv_fst (cv_snd v))) (to_wordLang_exp (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 4; NONE] v then
    Get (cv$c2n (cv_fst (cv_snd v))) (to_stackLang_store_name (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 5; NONE] v then
    Set (to_stackLang_store_name (cv_fst (cv_snd v))) (to_wordLang_exp (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 6; NONE] v then Store (to_wordLang_exp (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 12; NONE] v then
    Alloc (cv$c2n (cv_fst (cv_snd v))) (to_pair (to_sptree_spt to_unit) (to_sptree_spt to_unit) (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 13; NONE; NONE; NONE; NONE] v then
    StoreConsts (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
      (to_list (to_pair cv$c2b to_int) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))
  else if cv_has_shape [SOME 14] v then Raise (cv$c2n (cv_snd v))
  else if cv_has_shape [SOME 15; NONE] v then Return (cv$c2n (cv_fst (cv_snd v))) (to_list cv$c2n (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 16] v then Break (cv$c2n (cv_snd v))
  else if cv_has_shape [SOME 17] v then Continue (cv$c2n (cv_snd v))
  else if v = cv$Num 18 then Tick
  else if cv_has_shape [SOME 19; NONE; NONE] v then
    OpCurrHeap (to_asm_binop (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (cv$c2n (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 20; NONE] v then LocValue (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 21; NONE; NONE; NONE; NONE; NONE] v then
    Install (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
      (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))
      (to_pair (to_sptree_spt to_unit) (to_sptree_spt to_unit) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))
  else if cv_has_shape [SOME 22; NONE] v then DataBufferWrite (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 23; NONE; NONE; NONE; NONE; NONE] v then
    FFI (to_mlstring_mlstring (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
      (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))
      (to_pair (to_sptree_spt to_unit) (to_sptree_spt to_unit) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))
  else if cv_has_shape [SOME 24; NONE; NONE] v then
    ShareInst (to_asm_memop (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (to_wordLang_exp (cv_snd (cv_snd (cv_snd v))))
  else
    PtrEq (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (to_int (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
      (to_int (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))) -/
def to_wordLang_prog : cv → wordLang.prog
  | v =>
    if cv_has_shape [some 7] v then MustTerminate (to_wordLang_prog (cv_snd v))
    else
      if cv_has_shape [some 8, none, none, none] v then
        wordLang.Call
          (to_option
            (to_pair (to_list c2n)
              (to_pair (to_pair (to_sptree_spt to_unit) (to_sptree_spt to_unit))
                (to_pair to_wordLang_prog (to_pair c2n c2n))))
            (cv_fst (cv_snd v)))
          (to_option c2n (cv_fst (cv_snd (cv_snd v)))) (to_list c2n (cv_fst (cv_snd (cv_snd (cv_snd v)))))
          (to_option (to_pair c2n (to_pair to_wordLang_prog (to_pair c2n c2n))) (cv_snd (cv_snd (cv_snd (cv_snd v)))))
      else
        if cv_has_shape [some 9, none] v then
          wordLang.Seq (to_wordLang_prog (cv_fst (cv_snd v))) (to_wordLang_prog (cv_snd (cv_snd v)))
        else
          if cv_has_shape [some 10, none, none, none, none] v then
            wordLang.If (to_asm_cmp (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
              (to_asm_reg_imm (cv_fst (cv_snd (cv_snd (cv_snd v)))))
              (to_wordLang_prog (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
              (to_wordLang_prog (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))
          else
            if cv_has_shape [some 11, none, none] v then
              wordLang.Loop (to_sptree_spt to_unit (cv_fst (cv_snd v))) (to_wordLang_prog (cv_fst (cv_snd (cv_snd v))))
                (to_sptree_spt to_unit (cv_snd (cv_snd (cv_snd v))))
            else
              if v = cv.Num 0 then wordLang.Skip
              else
                if cv_has_shape [some 1, none] v then
                  wordLang.Move (c2n (cv_fst (cv_snd v))) (to_list (to_pair c2n c2n) (cv_snd (cv_snd v)))
                else
                  if cv_has_shape [some 2] v then wordLang.Inst (to_asm_inst (cv_snd v))
                  else
                    if cv_has_shape [some 3, none] v then
                      wordLang.Assign (c2n (cv_fst (cv_snd v))) (to_wordLang_exp (cv_snd (cv_snd v)))
                    else
                      if cv_has_shape [some 4, none] v then
                        wordLang.Get (c2n (cv_fst (cv_snd v))) (to_stackLang_store_name (cv_snd (cv_snd v)))
                      else
                        if cv_has_shape [some 5, none] v then
                          wordLang.Set (to_stackLang_store_name (cv_fst (cv_snd v))) (to_wordLang_exp (cv_snd (cv_snd v)))
                        else
                          if cv_has_shape [some 6, none] v then
                            wordLang.Store (to_wordLang_exp (cv_fst (cv_snd v))) (c2n (cv_snd (cv_snd v)))
                          else
                            if cv_has_shape [some 12, none] v then
                              wordLang.Alloc (c2n (cv_fst (cv_snd v)))
                                (to_pair (to_sptree_spt to_unit) (to_sptree_spt to_unit) (cv_snd (cv_snd v)))
                            else
                              if cv_has_shape [some 13, none, none, none, none] v then
                                wordLang.StoreConsts (c2n (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
                                  (c2n (cv_fst (cv_snd (cv_snd (cv_snd v)))))
                                  (c2n (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
                                  (to_list (to_pair c2b to_int) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))
                              else
                                if cv_has_shape [some 14] v then wordLang.Raise (c2n (cv_snd v))
                                else
                                  if cv_has_shape [some 15, none] v then
                                    wordLang.Return (c2n (cv_fst (cv_snd v))) (to_list c2n (cv_snd (cv_snd v)))
                                  else
                                    if cv_has_shape [some 16] v then wordLang.Break (c2n (cv_snd v))
                                    else
                                      if cv_has_shape [some 17] v then wordLang.Continue (c2n (cv_snd v))
                                      else
                                        if v = cv.Num 18 then wordLang.Tick
                                        else
                                          if cv_has_shape [some 19, none, none] v then
                                            wordLang.OpCurrHeap (to_asm_binop (cv_fst (cv_snd v)))
                                              (c2n (cv_fst (cv_snd (cv_snd v)))) (c2n (cv_snd (cv_snd (cv_snd v))))
                                          else
                                            if cv_has_shape [some 20, none] v then
                                              wordLang.LocValue (c2n (cv_fst (cv_snd v))) (c2n (cv_snd (cv_snd v)))
                                            else
                                              if cv_has_shape [some 21, none, none, none, none, none] v then
                                                wordLang.Install (c2n (cv_fst (cv_snd v)))
                                                  (c2n (cv_fst (cv_snd (cv_snd v))))
                                                  (c2n (cv_fst (cv_snd (cv_snd (cv_snd v)))))
                                                  (c2n (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
                                                  (c2n (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))
                                                  (to_pair (to_sptree_spt to_unit) (to_sptree_spt to_unit)
                                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))
                                              else
                                                if cv_has_shape [some 22, none] v then
                                                  wordLang.DataBufferWrite (c2n (cv_fst (cv_snd v)))
                                                    (c2n (cv_snd (cv_snd v)))
                                                else
                                                  if cv_has_shape [some 23, none, none, none, none, none] v then
                                                    wordLang.FFI (to_mlstring_mlstring (cv_fst (cv_snd v)))
                                                      (c2n (cv_fst (cv_snd (cv_snd v))))
                                                      (c2n (cv_fst (cv_snd (cv_snd (cv_snd v)))))
                                                      (c2n (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
                                                      (c2n (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))
                                                      (to_pair (to_sptree_spt to_unit) (to_sptree_spt to_unit)
                                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))
                                                  else
                                                    if cv_has_shape [some 24, none, none] v then
                                                      ShareInst (to_asm_memop (cv_fst (cv_snd v)))
                                                        (c2n (cv_fst (cv_snd (cv_snd v))))
                                                        (to_wordLang_exp (cv_snd (cv_snd (cv_snd v))))
                                                    else
                                                      PtrEq (c2n (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
                                                        (c2n (cv_fst (cv_snd (cv_snd (cv_snd v)))))
                                                        (to_int (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
                                                        (to_int (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))
  termination_by x => sizeOf x
  decreasing_by all_goals cv_nested

/- HOL4: to_word_to_word_config v = config (cv$c2n (cv_fst v)) (to_list (to_option (to_sptree_spt cv$c2n)) (cv_snd v)) -/
def to_word_to_word_config (v : cv) : word_to_word.config :=
  { reg_alg := c2n (cv_fst v), col_oracle := to_list (to_option (to_sptree_spt c2n)) (cv_snd v) }

/- HOL4: to_word_to_stack_config v = config (cv$c2n (cv_fst v)) (to_sptree_spt cv$c2n (cv_snd v)) -/
def to_word_to_stack_config (v : cv) : word_to_stack.config :=
  { bitmaps_length := c2n (cv_fst v), stack_frame_size := to_sptree_spt c2n (cv_snd v) }

/- HOL4: to_stackLang_prog v =
  if cv_has_shape [SOME 5; NONE; NONE] v then
    Call (to_option (to_pair to_stackLang_prog (to_pair cv$c2n (to_pair cv$c2n cv$c2n))) (cv_fst (cv_snd v)))
      (to_sum cv$c2n cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (to_option (to_pair to_stackLang_prog (to_pair cv$c2n cv$c2n)) (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 6; NONE] v then
    Seq (to_stackLang_prog (cv_fst (cv_snd v))) (to_stackLang_prog (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 7; NONE; NONE; NONE; NONE] v then
    If (to_asm_cmp (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (to_asm_reg_imm (cv_fst (cv_snd (cv_snd (cv_snd v)))))
      (to_stackLang_prog (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
      (to_stackLang_prog (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))
  else if cv_has_shape [SOME 8] v then Loop (to_stackLang_prog (cv_snd v))
  else if v = cv$Num 0 then Skip
  else if cv_has_shape [SOME 1] v then Inst (to_asm_inst (cv_snd v))
  else if cv_has_shape [SOME 2; NONE] v then
    Get (cv$c2n (cv_fst (cv_snd v))) (to_stackLang_store_name (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 3; NONE] v then
    Set (to_stackLang_store_name (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 4; NONE; NONE] v then
    OpCurrHeap (to_asm_binop (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (cv$c2n (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 9; NONE; NONE] v then
    JumpLower (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v)))) (cv$c2n (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 10] v then Alloc (cv$c2n (cv_snd v))
  else if cv_has_shape [SOME 11; NONE; NONE] v then
    StoreConsts (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (to_option cv$c2n (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 12] v then Raise (cv$c2n (cv_snd v))
  else if cv_has_shape [SOME 13] v then Return (cv$c2n (cv_snd v))
  else if cv_has_shape [SOME 14] v then Break (cv$c2n (cv_snd v))
  else if cv_has_shape [SOME 15] v then Continue (cv$c2n (cv_snd v))
  else if cv_has_shape [SOME 16; NONE; NONE; NONE; NONE; NONE] v then
    FFI (to_mlstring_mlstring (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
      (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))
      (cv$c2n (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))
  else if v = cv$Num 17 then Tick
  else if cv_has_shape [SOME 18; NONE; NONE] v then
    LocValue (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v)))) (cv$c2n (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 19; NONE; NONE; NONE; NONE; NONE] v then
    Install (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
      (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))
      (cv$c2n (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))
  else if cv_has_shape [SOME 20; NONE; NONE] v then
    ShMemOp (to_asm_memop (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (to_asm_addr (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 21; NONE] v then DataBufferWrite (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 22] v then RawCall (cv$c2n (cv_snd v))
  else if cv_has_shape [SOME 23] v then StackAlloc (cv$c2n (cv_snd v))
  else if cv_has_shape [SOME 24] v then StackFree (cv$c2n (cv_snd v))
  else if cv_has_shape [SOME 25; NONE] v then StackStore (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 26; NONE] v then StackStoreAny (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 27; NONE] v then StackLoad (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 28; NONE] v then StackLoadAny (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 29] v then StackGetSize (cv$c2n (cv_snd v))
  else if cv_has_shape [SOME 30] v then StackSetSize (cv$c2n (cv_snd v))
  else if cv_has_shape [SOME 31; NONE] v then BitmapLoad (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v)))
  else Halt (cv$c2n (cv_snd v)) -/
def to_stackLang_prog : cv → stackLang.prog
  | v =>
    if cv_has_shape [some 5, none, none] v then
      stackLang.Call (to_option (to_pair to_stackLang_prog (to_pair c2n (to_pair c2n c2n))) (cv_fst (cv_snd v)))
        (to_sum c2n c2n (cv_fst (cv_snd (cv_snd v))))
        (to_option (to_pair to_stackLang_prog (to_pair c2n c2n)) (cv_snd (cv_snd (cv_snd v))))
    else
      if cv_has_shape [some 6, none] v then
        stackLang.Seq (to_stackLang_prog (cv_fst (cv_snd v))) (to_stackLang_prog (cv_snd (cv_snd v)))
      else
        if cv_has_shape [some 7, none, none, none, none] v then
          stackLang.If (to_asm_cmp (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
            (to_asm_reg_imm (cv_fst (cv_snd (cv_snd (cv_snd v)))))
            (to_stackLang_prog (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
            (to_stackLang_prog (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))
        else
          if cv_has_shape [some 8] v then stackLang.Loop (to_stackLang_prog (cv_snd v))
          else
            if v = cv.Num 0 then stackLang.Skip
            else
              if cv_has_shape [some 1] v then stackLang.Inst (to_asm_inst (cv_snd v))
              else
                if cv_has_shape [some 2, none] v then
                  stackLang.Get (c2n (cv_fst (cv_snd v))) (to_stackLang_store_name (cv_snd (cv_snd v)))
                else
                  if cv_has_shape [some 3, none] v then
                    stackLang.Set (to_stackLang_store_name (cv_fst (cv_snd v))) (c2n (cv_snd (cv_snd v)))
                  else
                    if cv_has_shape [some 4, none, none] v then
                      stackLang.OpCurrHeap (to_asm_binop (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
                        (c2n (cv_snd (cv_snd (cv_snd v))))
                    else
                      if cv_has_shape [some 9, none, none] v then
                        JumpLower (c2n (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
                          (c2n (cv_snd (cv_snd (cv_snd v))))
                      else
                        if cv_has_shape [some 10] v then stackLang.Alloc (c2n (cv_snd v))
                        else
                          if cv_has_shape [some 11, none, none] v then
                            stackLang.StoreConsts (c2n (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
                              (to_option c2n (cv_snd (cv_snd (cv_snd v))))
                          else
                            if cv_has_shape [some 12] v then stackLang.Raise (c2n (cv_snd v))
                            else
                              if cv_has_shape [some 13] v then stackLang.Return (c2n (cv_snd v))
                              else
                                if cv_has_shape [some 14] v then stackLang.Break (c2n (cv_snd v))
                                else
                                  if cv_has_shape [some 15] v then stackLang.Continue (c2n (cv_snd v))
                                  else
                                    if cv_has_shape [some 16, none, none, none, none, none] v then
                                      stackLang.FFI (to_mlstring_mlstring (cv_fst (cv_snd v)))
                                        (c2n (cv_fst (cv_snd (cv_snd v)))) (c2n (cv_fst (cv_snd (cv_snd (cv_snd v)))))
                                        (c2n (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
                                        (c2n (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))
                                        (c2n (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))
                                    else
                                      if v = cv.Num 17 then stackLang.Tick
                                      else
                                        if cv_has_shape [some 18, none, none] v then
                                          stackLang.LocValue (c2n (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
                                            (c2n (cv_snd (cv_snd (cv_snd v))))
                                        else
                                          if cv_has_shape [some 19, none, none, none, none, none] v then
                                            stackLang.Install (c2n (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
                                              (c2n (cv_fst (cv_snd (cv_snd (cv_snd v)))))
                                              (c2n (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
                                              (c2n (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))
                                              (c2n (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))
                                          else
                                            if cv_has_shape [some 20, none, none] v then
                                              ShMemOp (to_asm_memop (cv_fst (cv_snd v)))
                                                (c2n (cv_fst (cv_snd (cv_snd v))))
                                                (to_asm_addr (cv_snd (cv_snd (cv_snd v))))
                                            else
                                              if cv_has_shape [some 21, none] v then
                                                stackLang.DataBufferWrite (c2n (cv_fst (cv_snd v)))
                                                  (c2n (cv_snd (cv_snd v)))
                                              else
                                                if cv_has_shape [some 22] v then RawCall (c2n (cv_snd v))
                                                else
                                                  if cv_has_shape [some 23] v then StackAlloc (c2n (cv_snd v))
                                                  else
                                                    if cv_has_shape [some 24] v then StackFree (c2n (cv_snd v))
                                                    else
                                                      if cv_has_shape [some 25, none] v then
                                                        StackStore (c2n (cv_fst (cv_snd v))) (c2n (cv_snd (cv_snd v)))
                                                      else
                                                        if cv_has_shape [some 26, none] v then
                                                          StackStoreAny (c2n (cv_fst (cv_snd v)))
                                                            (c2n (cv_snd (cv_snd v)))
                                                        else
                                                          if cv_has_shape [some 27, none] v then
                                                            StackLoad (c2n (cv_fst (cv_snd v))) (c2n (cv_snd (cv_snd v)))
                                                          else
                                                            if cv_has_shape [some 28, none] v then
                                                              StackLoadAny (c2n (cv_fst (cv_snd v)))
                                                                (c2n (cv_snd (cv_snd v)))
                                                            else
                                                              if cv_has_shape [some 29] v then
                                                                StackGetSize (c2n (cv_snd v))
                                                              else
                                                                if cv_has_shape [some 30] v then
                                                                  StackSetSize (c2n (cv_snd v))
                                                                else
                                                                  if cv_has_shape [some 31, none] v then
                                                                    BitmapLoad (c2n (cv_fst (cv_snd v)))
                                                                      (c2n (cv_snd (cv_snd v)))
                                                                  else stackLang.Halt (c2n (cv_snd v))
  termination_by x => sizeOf x
  decreasing_by all_goals cv_nested

/- HOL4: to_stack_to_lab_config v =
  config (to_sptree_spt cv$c2n (cv_fst v)) (cv$c2b (cv_fst (cv_snd v))) (cv$c2b (cv_snd (cv_snd v))) -/
def to_stack_to_lab_config (v : cv) : stack_to_lab.config :=
  { reg_names := to_sptree_spt c2n (cv_fst v), jump := c2b (cv_fst (cv_snd v)), perf_calls := c2b (cv_snd (cv_snd v)) }

/- HOL4: to_backend_common_tra v =
  if cv_has_shape [SOME 1; NONE] v then to_backend_common_tra (cv_fst (cv_snd v)) ▷ cv$c2n (cv_snd (cv_snd v))
  else if cv_has_shape [SOME 2; NONE] v then
    Union (to_backend_common_tra (cv_fst (cv_snd v))) (to_backend_common_tra (cv_snd (cv_snd v)))
  else if cv_has_shape [NONE; NONE; NONE; NONE] v then
    SourceLoc (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (cv$c2n (cv_snd (cv_snd (cv_snd (cv_snd v)))))
  else None -/
def to_backend_common_tra : cv → tra
  | v =>
    if cv_has_shape [some 1, none] v then
      backend_common.Cons (to_backend_common_tra (cv_fst (cv_snd v))) (c2n (cv_snd (cv_snd v)))
    else
      if cv_has_shape [some 2, none] v then
        backend_common.Union (to_backend_common_tra (cv_fst (cv_snd v))) (to_backend_common_tra (cv_snd (cv_snd v)))
      else
        if cv_has_shape [none, none, none, none] v then
          SourceLoc (c2n (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
            (c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (c2n (cv_snd (cv_snd (cv_snd (cv_snd v)))))
        else backend_common.None
  termination_by x => sizeOf x
  decreasing_by all_goals cv_nested

/- HOL4: to_source_to_flat_glob_info v =
  if v = cv$Num 0 then NoInfo
  else if cv_has_shape [SOME 1] v then InfoLit (to_ast_lit (cv_snd v))
  else InfoPrim (cv$c2n (cv_fst (cv_snd v))) (to_ast_op (cv_snd (cv_snd v))) -/
def to_source_to_flat_glob_info (v : cv) : glob_info :=
  if v = cv.Num 0 then NoInfo
  else
    if cv_has_shape [some 1] v then InfoLit (to_ast_lit (cv_snd v))
    else InfoPrim (c2n (cv_fst (cv_snd v))) (to_ast_op (cv_snd (cv_snd v)))

/- HOL4: to_source_to_flat_var_name v =
  if cv_has_shape [SOME 0; NONE; NONE] v then
    Glob (to_backend_common_tra (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (to_source_to_flat_glob_info (cv_snd (cv_snd (cv_snd v))))
  else Local (to_backend_common_tra (cv_fst (cv_snd v))) (to_mlstring_mlstring (cv_snd (cv_snd v))) -/
def to_source_to_flat_var_name (v : cv) : var_name :=
  if cv_has_shape [some 0, none, none] v then
    Glob (to_backend_common_tra (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
      (to_source_to_flat_glob_info (cv_snd (cv_snd (cv_snd v))))
  else Local (to_backend_common_tra (cv_fst (cv_snd v))) (to_mlstring_mlstring (cv_snd (cv_snd v)))

/- HOL4: to_source_to_flat_next_indices v =
  next_indices (cv$c2n (cv_fst v)) (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v))) -/
def to_source_to_flat_next_indices (v : cv) : next_indices :=
  { vidx := c2n (cv_fst v), tidx := c2n (cv_fst (cv_snd v)), eidx := c2n (cv_snd (cv_snd v)) }

/- HOL4: to_source_to_flat_environment v =
  environment
    (to_namespace_namespace to_mlstring_mlstring to_mlstring_mlstring
       (to_pair cv$c2n (to_option (to_pair cv$c2n (to_list (to_pair cv$c2n cv$c2n))))) (cv_fst v))
    (to_namespace_namespace to_mlstring_mlstring to_mlstring_mlstring to_source_to_flat_var_name (cv_snd v)) -/
def to_source_to_flat_environment (v : cv) : environment :=
  environment.mk
    (to_namespace_namespace to_mlstring_mlstring to_mlstring_mlstring
      (to_pair c2n (to_option (to_pair c2n (to_list (to_pair c2n c2n))))) (cv_fst v))
    (to_namespace_namespace to_mlstring_mlstring to_mlstring_mlstring to_source_to_flat_var_name (cv_snd v))

/- HOL4: to_source_to_flat_environment_store v =
  environment_store (cv$c2n (cv_fst v)) (to_sptree_spt (to_sptree_spt to_source_to_flat_environment) (cv_snd v)) -/
def to_source_to_flat_environment_store (v : cv) : environment_store :=
  { next := c2n (cv_fst v), env_gens := to_sptree_spt (to_sptree_spt to_source_to_flat_environment) (cv_snd v) }

/- HOL4: to_source_to_flat_environment_generation_store v =
  environment_generation_store (cv$c2n (cv_fst v)) (cv$c2n (cv_fst (cv_snd v)))
    (to_sptree_spt to_source_to_flat_environment (cv_snd (cv_snd v))) -/
def to_source_to_flat_environment_generation_store (v : cv) : environment_generation_store :=
  {
    next := c2n (cv_fst v), generation := c2n (cv_fst (cv_snd v)),
    envs := to_sptree_spt to_source_to_flat_environment (cv_snd (cv_snd v)) }

/- HOL4: to_flat_pattern_config v = config (cv$c2n (cv_snd v)) -/
def to_flat_pattern_config (v : cv) : flat_pattern.config := { pat_heuristic := c2n (cv_snd v) }

/- HOL4: to_source_to_flat_config v =
  config (to_source_to_flat_next_indices (cv_fst v)) (to_source_to_flat_environment (cv_fst (cv_snd v)))
    (to_flat_pattern_config (cv_fst (cv_snd (cv_snd v))))
    (to_source_to_flat_environment_store (cv_snd (cv_snd (cv_snd v)))) -/
def to_source_to_flat_config (v : cv) : source_to_flat.config :=
  {
    next := to_source_to_flat_next_indices (cv_fst v), mod_env := to_source_to_flat_environment (cv_fst (cv_snd v)),
    pattern_cfg := to_flat_pattern_config (cv_fst (cv_snd (cv_snd v))),
    envs := to_source_to_flat_environment_store (cv_snd (cv_snd (cv_snd v))) }

/- HOL4: to_source_lift_consts_lift_tree v =
  if cv_has_shape [NONE; NONE; NONE] v then
    Lift (to_ast_exp (cv_fst v)) (to_mlstring_fmap to_unit (cv_fst (cv_snd v))) (cv$c2b (cv_fst (cv_snd (cv_snd v))))
      (to_list to_source_lift_consts_lift_tree (cv_snd (cv_snd (cv_snd v))))
  else ARB -/
def to_source_lift_consts_lift_tree : cv → lift_tree
  | v =>
    if cv_has_shape [none, none, none] v then
      Lift (to_ast_exp (cv_fst v)) (to_mlstring_fmap to_unit (cv_fst (cv_snd v))) (c2b (cv_fst (cv_snd (cv_snd v))))
        (to_list to_source_lift_consts_lift_tree (cv_snd (cv_snd (cv_snd v))))
    else ARB
  termination_by x => sizeOf x
  decreasing_by all_goals cv_nested

/- HOL4: to_source_lift_consts_lift_mode v =
  if v = cv$Num 0 then KeepValue else if v = cv$Num 1 then LiftValues else LiftFunctions -/
def to_source_lift_consts_lift_mode (v : cv) : lift_mode :=
  if v = cv.Num 0 then KeepValue else if v = cv.Num 1 then LiftValues else LiftFunctions

/- HOL4: to_source_dce_long_names v =
  if cv_has_shape [NONE] v then
    Names
      (to_list (to_pair to_mlstring_mlstring (to_pair (to_mlstring_fmap to_unit) to_source_dce_long_names)) (cv_snd v))
  else ARB -/
def to_source_dce_long_names : cv → long_names
  | v =>
    if cv_has_shape [none] v then
      Names
        (to_list (to_pair to_mlstring_mlstring (to_pair (to_mlstring_fmap to_unit) to_source_dce_long_names)) (cv_snd v))
    else ARB
  termination_by x => sizeOf x
  decreasing_by all_goals cv_nested

/- HOL4: to_presLang_tap_config v = tap_config (cv$c2b (cv_snd v)) -/
def to_presLang_tap_config (v : cv) : tap_config := { explore_flag := c2b (cv_snd v) }

/- HOL4: to_pattern_semantics_pat v =
  if cv_has_shape [SOME 1; NONE] v then
    Cons (to_option (to_pair cv$c2n (to_option (to_list (to_pair cv$c2n cv$c2n)))) (cv_fst (cv_snd v)))
      (to_list to_pattern_semantics_pat (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 2; NONE] v then
    Or (to_pattern_semantics_pat (cv_fst (cv_snd v))) (to_pattern_semantics_pat (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 4] v then Ref (to_pattern_semantics_pat (cv_snd v))
  else if v = cv$Num 0 then Any
  else Lit (to_ast_lit (cv_snd v)) -/
def to_pattern_semantics_pat : cv → pattern_semantics.pat
  | v =>
    if cv_has_shape [some 1, none] v then
      pattern_semantics.Cons (to_option (to_pair c2n (to_option (to_list (to_pair c2n c2n)))) (cv_fst (cv_snd v)))
        (to_list to_pattern_semantics_pat (cv_snd (cv_snd v)))
    else
      if cv_has_shape [some 2, none] v then
        pattern_semantics.pat.Or (to_pattern_semantics_pat (cv_fst (cv_snd v)))
          (to_pattern_semantics_pat (cv_snd (cv_snd v)))
      else
        if cv_has_shape [some 4] v then pattern_semantics.Ref (to_pattern_semantics_pat (cv_snd v))
        else if v = cv.Num 0 then pattern_semantics.Any else pattern_semantics.Lit (to_ast_lit (cv_snd v))
  termination_by x => sizeOf x
  decreasing_by all_goals cv_nested

/- HOL4: to_pattern_common_position v =
  if cv_has_shape [NONE] v then Pos (cv$c2n (cv_fst v)) (to_pattern_common_position (cv_snd v)) else EmptyPos -/
def to_pattern_common_position : cv → position
  | v =>
    if cv_has_shape [none] v then Pos (c2n (cv_fst v)) (to_pattern_common_position (cv_snd v)) else EmptyPos
  termination_by x => sizeOf x
  decreasing_by all_goals cv_nested

/- HOL4: to_pattern_semantics_dTest v =
  if cv_has_shape [SOME 0; NONE] v then TagLenEq (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v)))
  else LitEq (to_ast_lit (cv_snd v)) -/
def to_pattern_semantics_dTest (v : cv) : dTest :=
  if cv_has_shape [some 0, none] v then pattern_semantics.TagLenEq (c2n (cv_fst (cv_snd v))) (c2n (cv_snd (cv_snd v)))
  else LitEq (to_ast_lit (cv_snd v))

/- HOL4: to_pattern_semantics_dGuard v =
  if cv_has_shape [SOME 1] v then Not (to_pattern_semantics_dGuard (cv_snd v))
  else if cv_has_shape [SOME 2; NONE] v then
    Conj (to_pattern_semantics_dGuard (cv_fst (cv_snd v))) (to_pattern_semantics_dGuard (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 3; NONE] v then
    Disj (to_pattern_semantics_dGuard (cv_fst (cv_snd v))) (to_pattern_semantics_dGuard (cv_snd (cv_snd v)))
  else if cv_has_shape [NONE; NONE] v then
    PosTest (to_pattern_common_position (cv_fst (cv_snd v))) (to_pattern_semantics_dTest (cv_snd (cv_snd v)))
  else True -/
def to_pattern_semantics_dGuard : cv → dGuard
  | v =>
    if cv_has_shape [some 1] v then dGuard.Not (to_pattern_semantics_dGuard (cv_snd v))
    else
      if cv_has_shape [some 2, none] v then
        Conj (to_pattern_semantics_dGuard (cv_fst (cv_snd v))) (to_pattern_semantics_dGuard (cv_snd (cv_snd v)))
      else
        if cv_has_shape [some 3, none] v then
          Disj (to_pattern_semantics_dGuard (cv_fst (cv_snd v))) (to_pattern_semantics_dGuard (cv_snd (cv_snd v)))
        else
          if cv_has_shape [none, none] v then
            PosTest (to_pattern_common_position (cv_fst (cv_snd v))) (to_pattern_semantics_dTest (cv_snd (cv_snd v)))
          else dGuard.True
  termination_by x => sizeOf x
  decreasing_by all_goals cv_nested

/- HOL4: to_pattern_semantics_dTree v =
  if cv_has_shape [SOME 3; NONE; NONE] v then
    If (to_pattern_semantics_dGuard (cv_fst (cv_snd v))) (to_pattern_semantics_dTree (cv_fst (cv_snd (cv_snd v))))
      (to_pattern_semantics_dTree (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [NONE] v then Leaf (cv$c2n (cv_snd v))
  else if v = cv$Num 1 then Fail
  else TypeFail -/
def to_pattern_semantics_dTree : cv → dTree
  | v =>
    if cv_has_shape [some 3, none, none] v then
      dTree.If (to_pattern_semantics_dGuard (cv_fst (cv_snd v))) (to_pattern_semantics_dTree (cv_fst (cv_snd (cv_snd v))))
        (to_pattern_semantics_dTree (cv_snd (cv_snd (cv_snd v))))
    else if cv_has_shape [none] v then Leaf (c2n (cv_snd v)) else if v = cv.Num 1 then Fail else TypeFail
  termination_by x => sizeOf x
  decreasing_by all_goals cv_nested

/- HOL4: to_pattern_exh_ctor v =
  if cv_has_shape [SOME 0; NONE] v then TagC (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v)))
  else if cv_has_shape [NONE] v then TupC (cv$c2n (cv_snd v))
  else RefC -/
def to_pattern_exh_ctor (v : cv) : ctor :=
  if cv_has_shape [some 0, none] v then TagC (c2n (cv_fst (cv_snd v))) (c2n (cv_snd (cv_snd v)))
  else if cv_has_shape [none] v then TupC (c2n (cv_snd v)) else RefC

/- HOL4: to_backend_common_annotation v = if v = cv$Num 0 then MustInline else if v = cv$Num 1 then Stub else BVI_Worker -/
def to_backend_common_annotation (v : cv) : annotation :=
  if v = cv.Num 0 then MustInline else if v = cv.Num 1 then Stub else BVI_Worker

/- HOL4: to_backend_common_metadata v =
  Metadata (to_mlstring_mlstring (cv_fst v)) (to_list to_backend_common_annotation (cv_snd v)) -/
def to_backend_common_metadata (v : cv) : metadata :=
  Metadata (to_mlstring_mlstring (cv_fst v)) (to_list to_backend_common_annotation (cv_snd v))

/- HOL4: to_asm_asm v =
  if cv_has_shape [SOME 0] v then Inst (to_asm_inst (cv_snd v))
  else if cv_has_shape [SOME 1] v then Jump (to_int (cv_snd v))
  else if cv_has_shape [SOME 2; NONE; NONE; NONE] v then
    JumpCmp (to_asm_cmp (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (to_asm_reg_imm (cv_fst (cv_snd (cv_snd (cv_snd v))))) (to_int (cv_snd (cv_snd (cv_snd (cv_snd v)))))
  else if cv_has_shape [SOME 3] v then Call (to_int (cv_snd v))
  else if cv_has_shape [SOME 4] v then JumpReg (cv$c2n (cv_snd v))
  else Loc (cv$c2n (cv_fst (cv_snd v))) (to_int (cv_snd (cv_snd v))) -/
def to_asm_asm (v : cv) : asm :=
  if cv_has_shape [some 0] v then asm.Inst (to_asm_inst (cv_snd v))
  else
    if cv_has_shape [some 1] v then asm.Jump (to_int (cv_snd v))
    else
      if cv_has_shape [some 2, none, none, none] v then
        asm.JumpCmp (to_asm_cmp (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
          (to_asm_reg_imm (cv_fst (cv_snd (cv_snd (cv_snd v))))) (to_int (cv_snd (cv_snd (cv_snd (cv_snd v)))))
      else
        if cv_has_shape [some 3] v then asm.Call (to_int (cv_snd v))
        else
          if cv_has_shape [some 4] v then JumpReg (c2n (cv_snd v))
          else Loc (c2n (cv_fst (cv_snd v))) (to_int (cv_snd (cv_snd v)))

/- HOL4: to_labLang_asm_or_shmem v =
  if cv_has_shape [SOME 0] v then Asmi (to_asm_asm (cv_snd v))
  else
    ShareMem (to_asm_memop (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (to_asm_addr (cv_snd (cv_snd (cv_snd v)))) -/
def to_labLang_asm_or_shmem (v : cv) : asm_or_shmem :=
  if cv_has_shape [some 0] v then Asmi (to_asm_asm (cv_snd v))
  else
    ShareMem (to_asm_memop (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
      (to_asm_addr (cv_snd (cv_snd (cv_snd v))))

/- HOL4: to_labLang_lab v = Lab (cv$c2n (cv_fst v)) (cv$c2n (cv_snd v)) -/
def to_labLang_lab (v : cv) : lab := labLang.Lab (c2n (cv_fst v)) (c2n (cv_snd v))

/- HOL4: to_labLang_asm_with_lab v =
  if cv_has_shape [SOME 0] v then Jump (to_labLang_lab (cv_snd v))
  else if cv_has_shape [SOME 1; NONE; NONE; NONE] v then
    JumpCmp (to_asm_cmp (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (to_asm_reg_imm (cv_fst (cv_snd (cv_snd (cv_snd v))))) (to_labLang_lab (cv_snd (cv_snd (cv_snd (cv_snd v)))))
  else if cv_has_shape [SOME 2] v then Call (to_labLang_lab (cv_snd v))
  else if cv_has_shape [SOME 3; NONE] v then LocValue (cv$c2n (cv_fst (cv_snd v))) (to_labLang_lab (cv_snd (cv_snd v)))
  else if cv_has_shape [NONE] v then CallFFI (to_mlstring_mlstring (cv_snd v))
  else if v = cv$Num 5 then Install
  else Halt -/
def to_labLang_asm_with_lab (v : cv) : asm_with_lab :=
  if cv_has_shape [some 0] v then labLang.Jump (to_labLang_lab (cv_snd v))
  else
    if cv_has_shape [some 1, none, none, none] v then
      labLang.JumpCmp (to_asm_cmp (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
        (to_asm_reg_imm (cv_fst (cv_snd (cv_snd (cv_snd v))))) (to_labLang_lab (cv_snd (cv_snd (cv_snd (cv_snd v)))))
    else
      if cv_has_shape [some 2] v then labLang.Call (to_labLang_lab (cv_snd v))
      else
        if cv_has_shape [some 3, none] v then
          labLang.LocValue (c2n (cv_fst (cv_snd v))) (to_labLang_lab (cv_snd (cv_snd v)))
        else
          if cv_has_shape [none] v then CallFFI (to_mlstring_mlstring (cv_snd v))
          else if v = cv.Num 5 then labLang.Install else labLang.Halt

/- HOL4: to_labLang_line v =
  if cv_has_shape [SOME 0; NONE; NONE] v then
    Label (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v)))) (cv$c2n (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 1; NONE; NONE] v then
    Asm (to_labLang_asm_or_shmem (cv_fst (cv_snd v))) (to_list to_word (cv_fst (cv_snd (cv_snd v))))
      (cv$c2n (cv_snd (cv_snd (cv_snd v))))
  else
    LabAsm (to_labLang_asm_with_lab (cv_fst (cv_snd v))) (to_int (cv_fst (cv_snd (cv_snd v))))
      (to_list to_word (cv_fst (cv_snd (cv_snd (cv_snd v))))) (cv$c2n (cv_snd (cv_snd (cv_snd (cv_snd v))))) -/
def to_labLang_line (v : cv) : line :=
  if cv_has_shape [some 0, none, none] v then
    labLang.Label (c2n (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v)))) (c2n (cv_snd (cv_snd (cv_snd v))))
  else
    if cv_has_shape [some 1, none, none] v then
      Asm (to_labLang_asm_or_shmem (cv_fst (cv_snd v))) (to_list to_word (cv_fst (cv_snd (cv_snd v))))
        (c2n (cv_snd (cv_snd (cv_snd v))))
    else
      LabAsm (to_labLang_asm_with_lab (cv_fst (cv_snd v))) (to_int (cv_fst (cv_snd (cv_snd v))))
        (to_list to_word (cv_fst (cv_snd (cv_snd (cv_snd v))))) (c2n (cv_snd (cv_snd (cv_snd (cv_snd v)))))

/- HOL4: to_labLang_sec v =
  Section (cv$c2n (cv_fst v)) (to_list to_labLang_line (cv_fst (cv_snd v)))
    (to_backend_common_metadata (cv_snd (cv_snd v))) -/
def to_labLang_sec (v : cv) : sec :=
  Section (c2n (cv_fst v)) (to_list to_labLang_line (cv_fst (cv_snd v)))
    (to_backend_common_metadata (cv_snd (cv_snd v)))

/- HOL4: to_lab_to_target_shmem_info_num v =
  shmem_info_num (cv$c2n (cv_fst v)) (to_word (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
    (to_int (cv_fst (cv_snd (cv_snd (cv_snd v))))) (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
    (cv$c2n (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))) -/
def to_lab_to_target_shmem_info_num (v : cv) : shmem_info_num :=
  {
    entry_pc := c2n (cv_fst v), nbytes := to_word (cv_fst (cv_snd v)), addr_reg := c2n (cv_fst (cv_snd (cv_snd v))),
    addr_off := to_int (cv_fst (cv_snd (cv_snd (cv_snd v)))), reg := c2n (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))),
    exit_pc := c2n (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))) }

/- HOL4: to_ffi_shmem_op v = if v = cv$Num 0 then MappedRead else MappedWrite -/
def to_ffi_shmem_op (v : cv) : shmem_op := if v = cv.Num 0 then MappedRead else MappedWrite

/- HOL4: to_ffi_ffiname v =
  if cv_has_shape [SOME 0] v then ExtCall (to_mlstring_mlstring (cv_snd v)) else SharedMem (to_ffi_shmem_op (cv_snd v)) -/
def to_ffi_ffiname (v : cv) : ffiname :=
  if cv_has_shape [some 0] v then ExtCall (to_mlstring_mlstring (cv_snd v)) else SharedMem (to_ffi_shmem_op (cv_snd v))

/- HOL4: to_lab_to_target_config v =
  config (to_sptree_spt (to_sptree_spt cv$c2n) (cv_fst v))
    (to_list (to_pair to_mlstring_mlstring (to_pair cv$c2n cv$c2n)) (cv_fst (cv_snd v)))
    (cv$c2n (cv_fst (cv_snd (cv_snd v)))) (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd v)))))
    (to_option (to_list to_ffi_ffiname) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
    (to_list to_lab_to_target_shmem_info_num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))
    (cv$c2n (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))) -/
def to_lab_to_target_config (v : cv) : lab_to_target.config :=
  {
    labels := to_sptree_spt (to_sptree_spt c2n) (cv_fst v),
    sec_pos_len := to_list (to_pair to_mlstring_mlstring (to_pair c2n c2n)) (cv_fst (cv_snd v)),
    pos := c2n (cv_fst (cv_snd (cv_snd v))), init_clock := c2n (cv_fst (cv_snd (cv_snd (cv_snd v)))),
    ffi_names := to_option (to_list to_ffi_ffiname) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))),
    shmem_extra := to_list to_lab_to_target_shmem_info_num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))),
    hash_size := c2n (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))) }

/- HOL4: to_fpSem_fp_uop v = if v = cv$Num 0 then FP_Abs else if v = cv$Num 1 then FP_Neg else FP_Sqrt -/
def to_fpSem_fp_uop (v : cv) : fp_uop :=
  if v = cv.Num 0 then FP_Abs else if v = cv.Num 1 then FP_Neg else FP_Sqrt

/- HOL4: to_fpSem_fp_top v = FP_Fma -/
def to_fpSem_fp_top (v : cv) : fp_top := FP_Fma

/- HOL4: to_fpSem_fp_cmp v =
  if v = cv$Num 0 then FP_Less
  else if v = cv$Num 1 then FP_LessEqual
  else if v = cv$Num 2 then FP_Greater
  else if v = cv$Num 3 then FP_GreaterEqual
  else FP_Equal -/
def to_fpSem_fp_cmp (v : cv) : fp_cmp_t :=
  if v = cv.Num 0 then FP_Less
  else
    if v = cv.Num 1 then FP_LessEqual
    else if v = cv.Num 2 then FP_Greater else if v = cv.Num 3 then FP_GreaterEqual else FP_Equal

/- HOL4: to_fpSem_fp_bop v =
  if v = cv$Num 0 then FP_Add else if v = cv$Num 1 then FP_Sub else if v = cv$Num 2 then FP_Mul else FP_Div -/
def to_fpSem_fp_bop (v : cv) : fp_bop :=
  if v = cv.Num 0 then FP_Add else if v = cv.Num 1 then FP_Sub else if v = cv.Num 2 then FP_Mul else FP_Div

/- HOL4: to_flatLang_pat v =
  if cv_has_shape [SOME 3; NONE] v then
    Pcon (to_option (to_pair cv$c2n (to_option (to_pair cv$c2n (to_list (to_pair cv$c2n cv$c2n))))) (cv_fst (cv_snd v)))
      (to_list to_flatLang_pat (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 4; NONE] v then
    Pas (to_flatLang_pat (cv_fst (cv_snd v))) (to_mlstring_mlstring (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 5] v then Pref (to_flatLang_pat (cv_snd v))
  else if v = cv$Num 0 then Pany
  else if cv_has_shape [SOME 1] v then Pvar (to_mlstring_mlstring (cv_snd v))
  else Plit (to_ast_lit (cv_snd v)) -/
def to_flatLang_pat : cv → flatLang.pat
  | v =>
    if cv_has_shape [some 3, none] v then
      Pcon (to_option (to_pair c2n (to_option (to_pair c2n (to_list (to_pair c2n c2n))))) (cv_fst (cv_snd v)))
        (to_list to_flatLang_pat (cv_snd (cv_snd v)))
    else
      if cv_has_shape [some 4, none] v then
        Pas (to_flatLang_pat (cv_fst (cv_snd v))) (to_mlstring_mlstring (cv_snd (cv_snd v)))
      else
        if cv_has_shape [some 5] v then Pref (to_flatLang_pat (cv_snd v))
        else
          if v = cv.Num 0 then Pany
          else if cv_has_shape [some 1] v then Pvar (to_mlstring_mlstring (cv_snd v)) else Plit (to_ast_lit (cv_snd v))
  termination_by x => sizeOf x
  decreasing_by all_goals cv_nested

/- HOL4: to_flatLang_op v =
  if cv_has_shape [SOME 0] v then Src (to_ast_op (cv_snd v))
  else if cv_has_shape [SOME 1] v then GlobalVarAlloc (cv$c2n (cv_snd v))
  else if cv_has_shape [SOME 2] v then GlobalVarInit (cv$c2n (cv_snd v))
  else if cv_has_shape [SOME 3] v then GlobalVarLookup (cv$c2n (cv_snd v))
  else if cv_has_shape [SOME 4; NONE] v then TagLenEq (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 5] v then LenEq (cv$c2n (cv_snd v))
  else if cv_has_shape [NONE] v then El (cv$c2n (cv_snd v))
  else Id -/
def to_flatLang_op (v : cv) : flatLang.op :=
  if cv_has_shape [some 0] v then Src (to_ast_op (cv_snd v))
  else
    if cv_has_shape [some 1] v then GlobalVarAlloc (c2n (cv_snd v))
    else
      if cv_has_shape [some 2] v then GlobalVarInit (c2n (cv_snd v))
      else
        if cv_has_shape [some 3] v then GlobalVarLookup (c2n (cv_snd v))
        else
          if cv_has_shape [some 4, none] v then flatLang.TagLenEq (c2n (cv_fst (cv_snd v))) (c2n (cv_snd (cv_snd v)))
          else
            if cv_has_shape [some 5] v then flatLang.LenEq (c2n (cv_snd v))
            else if cv_has_shape [none] v then flatLang.El (c2n (cv_snd v)) else flatLang.Id

/- HOL4: to_flatLang_exp v =
  if cv_has_shape [SOME 0; NONE] v then
    Raise (to_backend_common_tra (cv_fst (cv_snd v))) (to_flatLang_exp (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 1; NONE; NONE] v then
    Handle (to_backend_common_tra (cv_fst (cv_snd v))) (to_flatLang_exp (cv_fst (cv_snd (cv_snd v))))
      (to_list (to_pair to_flatLang_pat to_flatLang_exp) (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 3; NONE; NONE] v then
    Con (to_backend_common_tra (cv_fst (cv_snd v)))
      (to_option (to_pair cv$c2n (to_option cv$c2n)) (cv_fst (cv_snd (cv_snd v))))
      (to_list to_flatLang_exp (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 5; NONE; NONE] v then
    Fun (to_mlstring_mlstring (cv_fst (cv_snd v))) (to_mlstring_mlstring (cv_fst (cv_snd (cv_snd v))))
      (to_flatLang_exp (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 6; NONE; NONE] v then
    App (to_backend_common_tra (cv_fst (cv_snd v))) (to_flatLang_op (cv_fst (cv_snd (cv_snd v))))
      (to_list to_flatLang_exp (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 7; NONE; NONE; NONE] v then
    If (to_backend_common_tra (cv_fst (cv_snd v))) (to_flatLang_exp (cv_fst (cv_snd (cv_snd v))))
      (to_flatLang_exp (cv_fst (cv_snd (cv_snd (cv_snd v))))) (to_flatLang_exp (cv_snd (cv_snd (cv_snd (cv_snd v)))))
  else if cv_has_shape [SOME 8; NONE; NONE] v then
    Mat (to_backend_common_tra (cv_fst (cv_snd v))) (to_flatLang_exp (cv_fst (cv_snd (cv_snd v))))
      (to_list (to_pair to_flatLang_pat to_flatLang_exp) (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 9; NONE; NONE; NONE] v then
    Let (to_backend_common_tra (cv_fst (cv_snd v))) (to_option to_mlstring_mlstring (cv_fst (cv_snd (cv_snd v))))
      (to_flatLang_exp (cv_fst (cv_snd (cv_snd (cv_snd v))))) (to_flatLang_exp (cv_snd (cv_snd (cv_snd (cv_snd v)))))
  else if cv_has_shape [SOME 10; NONE; NONE] v then
    Letrec (to_mlstring_mlstring (cv_fst (cv_snd v)))
      (to_list (to_pair to_mlstring_mlstring (to_pair to_mlstring_mlstring to_flatLang_exp))
         (cv_fst (cv_snd (cv_snd v)))) (to_flatLang_exp (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 11; NONE] v then
    Tick (to_backend_common_tra (cv_fst (cv_snd v))) (to_flatLang_exp (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 2; NONE] v then
    Lit (to_backend_common_tra (cv_fst (cv_snd v))) (to_ast_lit (cv_snd (cv_snd v)))
  else Var_local (to_backend_common_tra (cv_fst (cv_snd v))) (to_mlstring_mlstring (cv_snd (cv_snd v))) -/
def to_flatLang_exp : cv → flatLang.exp
  | v =>
    if cv_has_shape [some 0, none] v then
      flatLang.Raise (to_backend_common_tra (cv_fst (cv_snd v))) (to_flatLang_exp (cv_snd (cv_snd v)))
    else
      if cv_has_shape [some 1, none, none] v then
        flatLang.Handle (to_backend_common_tra (cv_fst (cv_snd v))) (to_flatLang_exp (cv_fst (cv_snd (cv_snd v))))
          (to_list (to_pair to_flatLang_pat to_flatLang_exp) (cv_snd (cv_snd (cv_snd v))))
      else
        if cv_has_shape [some 3, none, none] v then
          flatLang.Con (to_backend_common_tra (cv_fst (cv_snd v)))
            (to_option (to_pair c2n (to_option c2n)) (cv_fst (cv_snd (cv_snd v))))
            (to_list to_flatLang_exp (cv_snd (cv_snd (cv_snd v))))
        else
          if cv_has_shape [some 5, none, none] v then
            Fun (to_mlstring_mlstring (cv_fst (cv_snd v))) (to_mlstring_mlstring (cv_fst (cv_snd (cv_snd v))))
              (to_flatLang_exp (cv_snd (cv_snd (cv_snd v))))
          else
            if cv_has_shape [some 6, none, none] v then
              flatLang.App (to_backend_common_tra (cv_fst (cv_snd v))) (to_flatLang_op (cv_fst (cv_snd (cv_snd v))))
                (to_list to_flatLang_exp (cv_snd (cv_snd (cv_snd v))))
            else
              if cv_has_shape [some 7, none, none, none] v then
                flatLang.If (to_backend_common_tra (cv_fst (cv_snd v))) (to_flatLang_exp (cv_fst (cv_snd (cv_snd v))))
                  (to_flatLang_exp (cv_fst (cv_snd (cv_snd (cv_snd v)))))
                  (to_flatLang_exp (cv_snd (cv_snd (cv_snd (cv_snd v)))))
              else
                if cv_has_shape [some 8, none, none] v then
                  Mat (to_backend_common_tra (cv_fst (cv_snd v))) (to_flatLang_exp (cv_fst (cv_snd (cv_snd v))))
                    (to_list (to_pair to_flatLang_pat to_flatLang_exp) (cv_snd (cv_snd (cv_snd v))))
                else
                  if cv_has_shape [some 9, none, none, none] v then
                    flatLang.Let (to_backend_common_tra (cv_fst (cv_snd v)))
                      (to_option to_mlstring_mlstring (cv_fst (cv_snd (cv_snd v))))
                      (to_flatLang_exp (cv_fst (cv_snd (cv_snd (cv_snd v)))))
                      (to_flatLang_exp (cv_snd (cv_snd (cv_snd (cv_snd v)))))
                  else
                    if cv_has_shape [some 10, none, none] v then
                      flatLang.Letrec (to_mlstring_mlstring (cv_fst (cv_snd v)))
                        (to_list (to_pair to_mlstring_mlstring (to_pair to_mlstring_mlstring to_flatLang_exp))
                          (cv_fst (cv_snd (cv_snd v))))
                        (to_flatLang_exp (cv_snd (cv_snd (cv_snd v))))
                    else
                      if cv_has_shape [some 11, none] v then
                        flatLang.Tick (to_backend_common_tra (cv_fst (cv_snd v))) (to_flatLang_exp (cv_snd (cv_snd v)))
                      else
                        if cv_has_shape [some 2, none] v then
                          flatLang.Lit (to_backend_common_tra (cv_fst (cv_snd v))) (to_ast_lit (cv_snd (cv_snd v)))
                        else
                          Var_local (to_backend_common_tra (cv_fst (cv_snd v))) (to_mlstring_mlstring (cv_snd (cv_snd v)))
  termination_by x => sizeOf x
  decreasing_by all_goals cv_nested

/- HOL4: to_displayLang_sExp v =
  if cv_has_shape [SOME 0; NONE; NONE] v then
    Item (to_option to_backend_common_tra (cv_fst (cv_snd v))) (to_mlstring_mlstring (cv_fst (cv_snd (cv_snd v))))
      (to_list to_displayLang_sExp (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 2] v then Tuple (to_list to_displayLang_sExp (cv_snd v))
  else if cv_has_shape [SOME 3] v then List (to_list to_displayLang_sExp (cv_snd v))
  else String (to_mlstring_mlstring (cv_snd v)) -/
def to_displayLang_sExp : cv → sExp
  | v =>
    if cv_has_shape [some 0, none, none] v then
      Item (to_option to_backend_common_tra (cv_fst (cv_snd v))) (to_mlstring_mlstring (cv_fst (cv_snd (cv_snd v))))
        (to_list to_displayLang_sExp (cv_snd (cv_snd (cv_snd v))))
    else
      if cv_has_shape [some 2] v then displayLang.Tuple (to_list to_displayLang_sExp (cv_snd v))
      else
        if cv_has_shape [some 3] v then displayLang.List (to_list to_displayLang_sExp (cv_snd v))
        else displayLang.String (to_mlstring_mlstring (cv_snd v))
  termination_by x => sizeOf x
  decreasing_by all_goals cv_nested

/- HOL4: to_db_vars_db_var_set v =
  if cv_has_shape [SOME 2; NONE] v then Shift (cv$c2n (cv_fst (cv_snd v))) (to_db_vars_db_var_set (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 3; NONE] v then
    Union (to_db_vars_db_var_set (cv_fst (cv_snd v))) (to_db_vars_db_var_set (cv_snd (cv_snd v)))
  else if v = cv$Num 0 then Empty
  else Var (cv$c2n (cv_snd v)) -/
def to_db_vars_db_var_set : cv → db_var_set
  | v =>
    if cv_has_shape [some 2, none] v then
      db_vars.Shift (c2n (cv_fst (cv_snd v))) (to_db_vars_db_var_set (cv_snd (cv_snd v)))
    else
      if cv_has_shape [some 3, none] v then
        db_vars.Union (to_db_vars_db_var_set (cv_fst (cv_snd v))) (to_db_vars_db_var_set (cv_snd (cv_snd v)))
      else if v = cv.Num 0 then db_vars.Empty else db_vars.Var (c2n (cv_snd v))
  termination_by x => sizeOf x
  decreasing_by all_goals cv_nested

/- HOL4: to_closLang_const v =
  if cv_has_shape [SOME 0; NONE] v then
    ConstCons (cv$c2n (cv_fst (cv_snd v))) (to_list to_closLang_const (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 1] v then ConstInt (to_int (cv_snd v))
  else if cv_has_shape [SOME 2] v then ConstStr (to_mlstring_mlstring (cv_snd v))
  else ConstWord64 (to_word (cv_snd v)) -/
def to_closLang_const : cv → const
  | v =>
    if cv_has_shape [some 0, none] v then
      ConstCons (c2n (cv_fst (cv_snd v))) (to_list to_closLang_const (cv_snd (cv_snd v)))
    else
      if cv_has_shape [some 1] v then ConstInt (to_int (cv_snd v))
      else
        if cv_has_shape [some 2] v then ConstStr (to_mlstring_mlstring (cv_snd v)) else ConstWord64 (to_word (cv_snd v))
  termination_by x => sizeOf x
  decreasing_by all_goals cv_nested

/- HOL4: to_closLang_const_part v =
  if cv_has_shape [SOME 0; NONE] v then Con (cv$c2n (cv_fst (cv_snd v))) (to_list cv$c2n (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 1] v then Int (to_int (cv_snd v))
  else if cv_has_shape [SOME 2] v then Str (to_mlstring_mlstring (cv_snd v))
  else W64 (to_word (cv_snd v)) -/
def to_closLang_const_part (v : cv) : const_part :=
  if cv_has_shape [some 0, none] v then closLang.Con (c2n (cv_fst (cv_snd v))) (to_list c2n (cv_snd (cv_snd v)))
  else
    if cv_has_shape [some 1] v then const_part.Int (to_int (cv_snd v))
    else if cv_has_shape [some 2] v then Str (to_mlstring_mlstring (cv_snd v)) else W64 (to_word (cv_snd v))

/- HOL4: to_closLang_block_op v =
  if cv_has_shape [SOME 0] v then Cons (cv$c2n (cv_snd v))
  else if cv_has_shape [SOME 1] v then ElemAt (cv$c2n (cv_snd v))
  else if cv_has_shape [SOME 2; NONE] v then TagLenEq (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 3] v then LenEq (cv$c2n (cv_snd v))
  else if cv_has_shape [SOME 4] v then TagEq (cv$c2n (cv_snd v))
  else if v = cv$Num 5 then LengthBlock
  else if cv_has_shape [SOME 6] v then BoolTest (to_ast_test (cv_snd v))
  else if v = cv$Num 7 then BoolNot
  else if v = cv$Num 8 then BoundsCheckBlock
  else if cv_has_shape [SOME 9] v then ConsExtend (cv$c2n (cv_snd v))
  else if cv_has_shape [SOME 10] v then FromList (cv$c2n (cv_snd v))
  else if v = cv$Num 11 then ListAppend
  else if cv_has_shape [SOME 12] v then Constant (to_closLang_const (cv_snd v))
  else if v = cv$Num 13 then Equal
  else if v = cv$Num 14 then PolyCompare
  else if v = cv$Num 15 then PtrEqual
  else if cv_has_shape [SOME 16] v then EqualConst (to_closLang_const_part (cv_snd v))
  else Build (to_list to_closLang_const_part (cv_snd v)) -/
def to_closLang_block_op (v : cv) : block_op :=
  if cv_has_shape [some 0] v then closLang.Cons (c2n (cv_snd v))
  else
    if cv_has_shape [some 1] v then ElemAt (c2n (cv_snd v))
    else
      if cv_has_shape [some 2, none] v then closLang.TagLenEq (c2n (cv_fst (cv_snd v))) (c2n (cv_snd (cv_snd v)))
      else
        if cv_has_shape [some 3] v then closLang.LenEq (c2n (cv_snd v))
        else
          if cv_has_shape [some 4] v then TagEq (c2n (cv_snd v))
          else
            if v = cv.Num 5 then LengthBlock
            else
              if cv_has_shape [some 6] v then BoolTest (to_ast_test (cv_snd v))
              else
                if v = cv.Num 7 then BoolNot
                else
                  if v = cv.Num 8 then BoundsCheckBlock
                  else
                    if cv_has_shape [some 9] v then ConsExtend (c2n (cv_snd v))
                    else
                      if cv_has_shape [some 10] v then FromList (c2n (cv_snd v))
                      else
                        if v = cv.Num 11 then ListAppend
                        else
                          if cv_has_shape [some 12] v then Constant (to_closLang_const (cv_snd v))
                          else
                            if v = cv.Num 13 then closLang.Equal
                            else
                              if v = cv.Num 14 then PolyCompare
                              else
                                if v = cv.Num 15 then PtrEqual
                                else
                                  if cv_has_shape [some 16] v then EqualConst (to_closLang_const_part (cv_snd v))
                                  else Build (to_list to_closLang_const_part (cv_snd v))

/- HOL4: to_closLang_glob_op v =
  if cv_has_shape [SOME 0] v then Global (cv$c2n (cv_snd v))
  else if cv_has_shape [NONE] v then SetGlobal (cv$c2n (cv_snd v))
  else if v = cv$Num 2 then AllocGlobal
  else if v = cv$Num 3 then GlobalsPtr
  else SetGlobalsPtr -/
def to_closLang_glob_op (v : cv) : glob_op :=
  if cv_has_shape [some 0] v then Global (c2n (cv_snd v))
  else
    if cv_has_shape [none] v then SetGlobal (c2n (cv_snd v))
    else if v = cv.Num 2 then AllocGlobal else if v = cv.Num 3 then GlobalsPtr else SetGlobalsPtr

/- HOL4: to_backend_common_smallnum_op v =
  if v = cv$Num 0 then SmallAdd
  else if v = cv$Num 1 then SmallSub
  else if v = cv$Num 2 then SmallMult
  else if v = cv$Num 3 then SmallDiv
  else if v = cv$Num 4 then SmallMod
  else if v = cv$Num 5 then SmallLess
  else if v = cv$Num 6 then SmallLessEq
  else if v = cv$Num 7 then SmallGreater
  else if v = cv$Num 8 then SmallGreaterEq
  else SmallEqual -/
def to_backend_common_smallnum_op (v : cv) : smallnum_op :=
  if v = cv.Num 0 then SmallAdd
  else
    if v = cv.Num 1 then SmallSub
    else
      if v = cv.Num 2 then SmallMult
      else
        if v = cv.Num 3 then SmallDiv
        else
          if v = cv.Num 4 then SmallMod
          else
            if v = cv.Num 5 then SmallLess
            else
              if v = cv.Num 6 then SmallLessEq
              else if v = cv.Num 7 then SmallGreater else if v = cv.Num 8 then SmallGreaterEq else SmallEqual

/- HOL4: to_closLang_int_op v =
  if cv_has_shape [SOME 0] v then Const (to_int (cv_snd v))
  else if v = cv$Num 1 then Add
  else if v = cv$Num 2 then Sub
  else if v = cv$Num 3 then Mult
  else if v = cv$Num 4 then Div
  else if v = cv$Num 5 then Mod
  else if v = cv$Num 6 then Less
  else if v = cv$Num 7 then LessEq
  else if v = cv$Num 8 then Greater
  else if v = cv$Num 9 then GreaterEq
  else if cv_has_shape [SOME 10] v then IsSmallnum (cv$c2b (cv_snd v))
  else Smallnum (to_backend_common_smallnum_op (cv_snd v)) -/
def to_closLang_int_op (v : cv) : int_op :=
  if cv_has_shape [some 0] v then closLang.Const (to_int (cv_snd v))
  else
    if v = cv.Num 1 then int_op.Add
    else
      if v = cv.Num 2 then int_op.Sub
      else
        if v = cv.Num 3 then Mult
        else
          if v = cv.Num 4 then int_op.Div
          else
            if v = cv.Num 5 then int_op.Mod
            else
              if v = cv.Num 6 then closLang.Less
              else
                if v = cv.Num 7 then LessEq
                else
                  if v = cv.Num 8 then closLang.Greater
                  else
                    if v = cv.Num 9 then GreaterEq
                    else
                      if cv_has_shape [some 10] v then IsSmallnum (c2b (cv_snd v))
                      else Smallnum (to_backend_common_smallnum_op (cv_snd v))

/- HOL4: to_closLang_mem_op v =
  if v = cv$Num 0 then Ref
  else if v = cv$Num 1 then Update
  else if v = cv$Num 2 then El
  else if v = cv$Num 3 then Length
  else if v = cv$Num 4 then LengthByte
  else if cv_has_shape [SOME 5] v then RefByte (cv$c2b (cv_snd v))
  else if v = cv$Num 6 then RefArray
  else if cv_has_shape [SOME 7] v then ScanByte (cv$c2b (cv_snd v))
  else if v = cv$Num 8 then DerefByte
  else if v = cv$Num 9 then UpdateByte
  else if v = cv$Num 10 then DerefBit
  else if v = cv$Num 11 then UpdateBit
  else if v = cv$Num 12 then ConcatByteVec
  else if cv_has_shape [SOME 13] v then CopyWord (cv$c2b (cv_snd v))
  else if cv_has_shape [SOME 14] v then CopyByte (cv$c2b (cv_snd v))
  else if v = cv$Num 15 then FromListByte
  else if v = cv$Num 16 then ToListByte
  else if v = cv$Num 17 then LengthByteVec
  else if v = cv$Num 18 then DerefByteVec
  else if cv_has_shape [SOME 19; NONE] v then StringCmp (cv$c2b (cv_fst (cv_snd v))) (to_ast_opb (cv_snd (cv_snd v)))
  else if v = cv$Num 20 then XorByte
  else if v = cv$Num 21 then BoundsCheckArray
  else if v = cv$Num 22 then BoundsCheckBit
  else if cv_has_shape [SOME 23] v then BoundsCheckByte (cv$c2b (cv_snd v))
  else if cv_has_shape [NONE; NONE] v then MutCons (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v)))
  else if v = cv$Num 25 then UpdateCons
  else if v = cv$Num 26 then FinaliseCons
  else ConfigGC -/
def to_closLang_mem_op (v : cv) : mem_op :=
  if v = cv.Num 0 then closLang.Ref
  else
    if v = cv.Num 1 then Update
    else
      if v = cv.Num 2 then closLang.El
      else
        if v = cv.Num 3 then Length
        else
          if v = cv.Num 4 then LengthByte
          else
            if cv_has_shape [some 5] v then RefByte (c2b (cv_snd v))
            else
              if v = cv.Num 6 then RefArray
              else
                if cv_has_shape [some 7] v then ScanByte (c2b (cv_snd v))
                else
                  if v = cv.Num 8 then DerefByte
                  else
                    if v = cv.Num 9 then UpdateByte
                    else
                      if v = cv.Num 10 then DerefBit
                      else
                        if v = cv.Num 11 then UpdateBit
                        else
                          if v = cv.Num 12 then ConcatByteVec
                          else
                            if cv_has_shape [some 13] v then CopyWord (c2b (cv_snd v))
                            else
                              if cv_has_shape [some 14] v then CopyByte (c2b (cv_snd v))
                              else
                                if v = cv.Num 15 then FromListByte
                                else
                                  if v = cv.Num 16 then ToListByte
                                  else
                                    if v = cv.Num 17 then LengthByteVec
                                    else
                                      if v = cv.Num 18 then DerefByteVec
                                      else
                                        if cv_has_shape [some 19, none] v then
                                          StringCmp (c2b (cv_fst (cv_snd v))) (to_ast_opb (cv_snd (cv_snd v)))
                                        else
                                          if v = cv.Num 20 then XorByte
                                          else
                                            if v = cv.Num 21 then BoundsCheckArray
                                            else
                                              if v = cv.Num 22 then BoundsCheckBit
                                              else
                                                if cv_has_shape [some 23] v then BoundsCheckByte (c2b (cv_snd v))
                                                else
                                                  if cv_has_shape [none, none] v then
                                                    MutCons (c2n (cv_fst (cv_snd v))) (c2n (cv_snd (cv_snd v)))
                                                  else
                                                    if v = cv.Num 25 then UpdateCons
                                                    else if v = cv.Num 26 then FinaliseCons else ConfigGC

/- HOL4: to_backend_common_opw v =
  if v = cv$Num 0 then Andw
  else if v = cv$Num 1 then Orw
  else if v = cv$Num 2 then Xor
  else if v = cv$Num 3 then Add
  else Sub -/
def to_backend_common_opw (v : cv) : opw :=
  if v = cv.Num 0 then Andw
  else
    if v = cv.Num 1 then Orw
    else if v = cv.Num 2 then backend_common.Xor else if v = cv.Num 3 then backend_common.Add else backend_common.Sub

/- HOL4: to_closLang_word_op v =
  if cv_has_shape [SOME 0; NONE] v then
    WordOpw (to_ast_word_size (cv_fst (cv_snd v))) (to_backend_common_opw (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 1; NONE; NONE] v then
    WordShift (to_ast_word_size (cv_fst (cv_snd v))) (to_ast_shift (cv_fst (cv_snd (cv_snd v))))
      (cv$c2n (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 2; NONE] v then
    WordShiftVar (to_ast_word_size (cv_fst (cv_snd v))) (to_ast_shift (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 3; NONE] v then
    WordTest (to_ast_word_size (cv_fst (cv_snd v))) (to_ast_test (cv_snd (cv_snd v)))
  else if v = cv$Num 4 then WordFromInt
  else if v = cv$Num 5 then WordToInt
  else if cv_has_shape [SOME 6] v then WordFromWord (cv$c2b (cv_snd v))
  else if cv_has_shape [SOME 7] v then FP_cmp (to_fpSem_fp_cmp (cv_snd v))
  else if cv_has_shape [SOME 8] v then FP_uop (to_fpSem_fp_uop (cv_snd v))
  else if cv_has_shape [SOME 9] v then FP_bop (to_fpSem_fp_bop (cv_snd v))
  else FP_top (to_fpSem_fp_top (cv_snd v)) -/
def to_closLang_word_op (v : cv) : word_op :=
  if cv_has_shape [some 0, none] v then
    WordOpw (to_ast_word_size (cv_fst (cv_snd v))) (to_backend_common_opw (cv_snd (cv_snd v)))
  else
    if cv_has_shape [some 1, none, none] v then
      WordShift (to_ast_word_size (cv_fst (cv_snd v))) (to_ast_shift (cv_fst (cv_snd (cv_snd v))))
        (c2n (cv_snd (cv_snd (cv_snd v))))
    else
      if cv_has_shape [some 2, none] v then
        WordShiftVar (to_ast_word_size (cv_fst (cv_snd v))) (to_ast_shift (cv_snd (cv_snd v)))
      else
        if cv_has_shape [some 3, none] v then
          WordTest (to_ast_word_size (cv_fst (cv_snd v))) (to_ast_test (cv_snd (cv_snd v)))
        else
          if v = cv.Num 4 then WordFromInt
          else
            if v = cv.Num 5 then WordToInt
            else
              if cv_has_shape [some 6] v then WordFromWord (c2b (cv_snd v))
              else
                if cv_has_shape [some 7] v then FP_cmp (to_fpSem_fp_cmp (cv_snd v))
                else
                  if cv_has_shape [some 8] v then FP_uop (to_fpSem_fp_uop (cv_snd v))
                  else
                    if cv_has_shape [some 9] v then FP_bop (to_fpSem_fp_bop (cv_snd v))
                    else FP_top (to_fpSem_fp_top (cv_snd v))

/- HOL4: to_closLang_op v =
  if cv_has_shape [SOME 0] v then Label (cv$c2n (cv_snd v))
  else if cv_has_shape [SOME 1] v then FFI (to_mlstring_mlstring (cv_snd v))
  else if cv_has_shape [SOME 2] v then IntOp (to_closLang_int_op (cv_snd v))
  else if cv_has_shape [SOME 3] v then WordOp (to_closLang_word_op (cv_snd v))
  else if cv_has_shape [SOME 4] v then BlockOp (to_closLang_block_op (cv_snd v))
  else if cv_has_shape [SOME 5] v then GlobOp (to_closLang_glob_op (cv_snd v))
  else if cv_has_shape [SOME 6] v then MemOp (to_closLang_mem_op (cv_snd v))
  else if v = cv$Num 7 then Install
  else ThunkOp (to_ast_thunk_op (cv_snd v)) -/
def to_closLang_op (v : cv) : closLang.op :=
  if cv_has_shape [some 0] v then closLang.Label (c2n (cv_snd v))
  else
    if cv_has_shape [some 1] v then closLang.FFI (to_mlstring_mlstring (cv_snd v))
    else
      if cv_has_shape [some 2] v then IntOp (to_closLang_int_op (cv_snd v))
      else
        if cv_has_shape [some 3] v then WordOp (to_closLang_word_op (cv_snd v))
        else
          if cv_has_shape [some 4] v then BlockOp (to_closLang_block_op (cv_snd v))
          else
            if cv_has_shape [some 5] v then GlobOp (to_closLang_glob_op (cv_snd v))
            else
              if cv_has_shape [some 6] v then MemOp (to_closLang_mem_op (cv_snd v))
              else if v = cv.Num 7 then closLang.Install else ThunkOp (to_ast_thunk_op (cv_snd v))

/- HOL4: to_dataLang_prog v =
  if cv_has_shape [SOME 2; NONE; NONE; NONE] v then
    Call (to_option (to_pair (to_list cv$c2n) (to_sptree_spt to_unit)) (cv_fst (cv_snd v)))
      (to_option cv$c2n (cv_fst (cv_snd (cv_snd v)))) (to_list cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd v)))))
      (to_option (to_pair cv$c2n to_dataLang_prog) (cv_snd (cv_snd (cv_snd (cv_snd v)))))
  else if cv_has_shape [SOME 4; NONE] v then
    Seq (to_dataLang_prog (cv_fst (cv_snd v))) (to_dataLang_prog (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 5; NONE; NONE] v then
    If (cv$c2n (cv_fst (cv_snd v))) (to_dataLang_prog (cv_fst (cv_snd (cv_snd v))))
      (to_dataLang_prog (cv_snd (cv_snd (cv_snd v))))
  else if v = cv$Num 0 then Skip
  else if cv_has_shape [SOME 1; NONE] v then Move (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 3; NONE; NONE; NONE] v then
    Assign (cv$c2n (cv_fst (cv_snd v))) (to_closLang_op (cv_fst (cv_snd (cv_snd v))))
      (to_list cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd v)))))
      (to_option (to_sptree_spt to_unit) (cv_snd (cv_snd (cv_snd (cv_snd v)))))
  else if cv_has_shape [SOME 6; NONE] v then
    MakeSpace (cv$c2n (cv_fst (cv_snd v))) (to_sptree_spt to_unit (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 7] v then Raise (cv$c2n (cv_snd v))
  else if cv_has_shape [SOME 8] v then Return (to_list cv$c2n (cv_snd v))
  else if v = cv$Num 9 then Tick
  else
    Force (to_option (to_pair cv$c2n (to_sptree_spt to_unit)) (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (cv$c2n (cv_snd (cv_snd (cv_snd v)))) -/
def to_dataLang_prog : cv → dataLang.prog
  | v =>
    if cv_has_shape [some 2, none, none, none] v then
      dataLang.Call (to_option (to_pair (to_list c2n) (to_sptree_spt to_unit)) (cv_fst (cv_snd v)))
        (to_option c2n (cv_fst (cv_snd (cv_snd v)))) (to_list c2n (cv_fst (cv_snd (cv_snd (cv_snd v)))))
        (to_option (to_pair c2n to_dataLang_prog) (cv_snd (cv_snd (cv_snd (cv_snd v)))))
    else
      if cv_has_shape [some 4, none] v then
        dataLang.Seq (to_dataLang_prog (cv_fst (cv_snd v))) (to_dataLang_prog (cv_snd (cv_snd v)))
      else
        if cv_has_shape [some 5, none, none] v then
          dataLang.If (c2n (cv_fst (cv_snd v))) (to_dataLang_prog (cv_fst (cv_snd (cv_snd v))))
            (to_dataLang_prog (cv_snd (cv_snd (cv_snd v))))
        else
          if v = cv.Num 0 then dataLang.Skip
          else
            if cv_has_shape [some 1, none] v then dataLang.Move (c2n (cv_fst (cv_snd v))) (c2n (cv_snd (cv_snd v)))
            else
              if cv_has_shape [some 3, none, none, none] v then
                dataLang.Assign (c2n (cv_fst (cv_snd v))) (to_closLang_op (cv_fst (cv_snd (cv_snd v))))
                  (to_list c2n (cv_fst (cv_snd (cv_snd (cv_snd v)))))
                  (to_option (to_sptree_spt to_unit) (cv_snd (cv_snd (cv_snd (cv_snd v)))))
              else
                if cv_has_shape [some 6, none] v then
                  MakeSpace (c2n (cv_fst (cv_snd v))) (to_sptree_spt to_unit (cv_snd (cv_snd v)))
                else
                  if cv_has_shape [some 7] v then dataLang.Raise (c2n (cv_snd v))
                  else
                    if cv_has_shape [some 8] v then dataLang.Return (to_list c2n (cv_snd v))
                    else
                      if v = cv.Num 9 then dataLang.Tick
                      else
                        dataLang.Force (to_option (to_pair c2n (to_sptree_spt to_unit)) (cv_fst (cv_snd v)))
                          (c2n (cv_fst (cv_snd (cv_snd v)))) (c2n (cv_snd (cv_snd (cv_snd v))))
  termination_by x => sizeOf x
  decreasing_by all_goals cv_nested

/- HOL4: to_data_to_word_gc_kind v =
  if v = cv$Num 0 then None else if v = cv$Num 1 then Simple else Generational (to_list cv$c2n (cv_snd v)) -/
def to_data_to_word_gc_kind (v : cv) : gc_kind :=
  if v = cv.Num 0 then data_to_word.None else if v = cv.Num 1 then Simple else Generational (to_list c2n (cv_snd v))

/- HOL4: to_asm_arch_width v = if v = cv$Num 0 then Arch32 else Arch64 -/
def to_asm_arch_width (v : cv) : arch_width := if v = cv.Num 0 then Arch32 else Arch64

/- HOL4: to_data_to_word_config v =
  config (cv$c2n (cv_fst v)) (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
    (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (to_asm_arch_width (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
    (cv$c2b (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))
    (cv$c2b (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))))
    (cv$c2b (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))))
    (cv$c2b (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))))))
    (cv$c2b (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))))))
    (cv$c2b (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))))))))
    (cv$c2b
       (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))))))))
    (cv$c2b
       (cv_fst
          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))))))))))
    (to_data_to_word_gc_kind
       (cv_snd
          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))))))))) -/
def to_data_to_word_config (v : cv) : data_to_word.config :=
  {
    tag_bits := c2n (cv_fst v), len_bits := c2n (cv_fst (cv_snd v)), pad_bits := c2n (cv_fst (cv_snd (cv_snd v))),
    len_size := c2n (cv_fst (cv_snd (cv_snd (cv_snd v)))),
    arch_width := to_asm_arch_width (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))),
    has_div := c2b (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))),
    has_longdiv := c2b (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))),
    has_imul := c2b (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))),
    has_idiv := c2b (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))))),
    has_fp_ops := c2b (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))))),
    has_fp_tern :=
      c2b (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))))))),
    be :=
      c2b (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))))))),
    call_empty_ffi :=
      c2b
        (cv_fst
          (cv_snd
            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))))))))),
    gc_kind :=
      to_data_to_word_gc_kind
        (cv_snd
          (cv_snd
            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))))))))) }

/- HOL4: to_closLang_exp v =
  if cv_has_shape [SOME 1; NONE; NONE; NONE] v then
    If (to_backend_common_tra (cv_fst (cv_snd v))) (to_closLang_exp (cv_fst (cv_snd (cv_snd v))))
      (to_closLang_exp (cv_fst (cv_snd (cv_snd (cv_snd v))))) (to_closLang_exp (cv_snd (cv_snd (cv_snd (cv_snd v)))))
  else if cv_has_shape [SOME 2; NONE; NONE] v then
    Let (to_backend_common_tra (cv_fst (cv_snd v))) (to_list to_closLang_exp (cv_fst (cv_snd (cv_snd v))))
      (to_closLang_exp (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 3; NONE] v then
    Raise (to_backend_common_tra (cv_fst (cv_snd v))) (to_closLang_exp (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 4; NONE; NONE] v then
    Handle (to_backend_common_tra (cv_fst (cv_snd v))) (to_closLang_exp (cv_fst (cv_snd (cv_snd v))))
      (to_closLang_exp (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 5; NONE] v then
    Tick (to_backend_common_tra (cv_fst (cv_snd v))) (to_closLang_exp (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 6; NONE; NONE; NONE] v then
    Call (to_backend_common_tra (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (to_list to_closLang_exp (cv_snd (cv_snd (cv_snd (cv_snd v)))))
  else if cv_has_shape [SOME 7; NONE; NONE; NONE] v then
    App (to_backend_common_tra (cv_fst (cv_snd v))) (to_option cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (to_closLang_exp (cv_fst (cv_snd (cv_snd (cv_snd v)))))
      (to_list to_closLang_exp (cv_snd (cv_snd (cv_snd (cv_snd v)))))
  else if cv_has_shape [SOME 8; NONE; NONE; NONE; NONE] v then
    Fn (to_mlstring_mlstring (cv_fst (cv_snd v))) (to_option cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (to_option (to_list cv$c2n) (cv_fst (cv_snd (cv_snd (cv_snd v)))))
      (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
      (to_closLang_exp (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))
  else if cv_has_shape [SOME 9; NONE; NONE; NONE; NONE] v then
    Letrec (to_list to_mlstring_mlstring (cv_fst (cv_snd v))) (to_option cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (to_option (to_list cv$c2n) (cv_fst (cv_snd (cv_snd (cv_snd v)))))
      (to_list (to_pair cv$c2n to_closLang_exp) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
      (to_closLang_exp (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))
  else if cv_has_shape [SOME 10; NONE; NONE] v then
    Op (to_backend_common_tra (cv_fst (cv_snd v))) (to_closLang_op (cv_fst (cv_snd (cv_snd v))))
      (to_list to_closLang_exp (cv_snd (cv_snd (cv_snd v))))
  else Var (to_backend_common_tra (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v))) -/
def to_closLang_exp : cv → closLang.exp
  | v =>
    if cv_has_shape [some 1, none, none, none] v then
      closLang.If (to_backend_common_tra (cv_fst (cv_snd v))) (to_closLang_exp (cv_fst (cv_snd (cv_snd v))))
        (to_closLang_exp (cv_fst (cv_snd (cv_snd (cv_snd v))))) (to_closLang_exp (cv_snd (cv_snd (cv_snd (cv_snd v)))))
    else
      if cv_has_shape [some 2, none, none] v then
        closLang.Let (to_backend_common_tra (cv_fst (cv_snd v))) (to_list to_closLang_exp (cv_fst (cv_snd (cv_snd v))))
          (to_closLang_exp (cv_snd (cv_snd (cv_snd v))))
      else
        if cv_has_shape [some 3, none] v then
          closLang.Raise (to_backend_common_tra (cv_fst (cv_snd v))) (to_closLang_exp (cv_snd (cv_snd v)))
        else
          if cv_has_shape [some 4, none, none] v then
            closLang.Handle (to_backend_common_tra (cv_fst (cv_snd v))) (to_closLang_exp (cv_fst (cv_snd (cv_snd v))))
              (to_closLang_exp (cv_snd (cv_snd (cv_snd v))))
          else
            if cv_has_shape [some 5, none] v then
              closLang.Tick (to_backend_common_tra (cv_fst (cv_snd v))) (to_closLang_exp (cv_snd (cv_snd v)))
            else
              if cv_has_shape [some 6, none, none, none] v then
                closLang.Call (to_backend_common_tra (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
                  (c2n (cv_fst (cv_snd (cv_snd (cv_snd v)))))
                  (to_list to_closLang_exp (cv_snd (cv_snd (cv_snd (cv_snd v)))))
              else
                if cv_has_shape [some 7, none, none, none] v then
                  closLang.App (to_backend_common_tra (cv_fst (cv_snd v))) (to_option c2n (cv_fst (cv_snd (cv_snd v))))
                    (to_closLang_exp (cv_fst (cv_snd (cv_snd (cv_snd v)))))
                    (to_list to_closLang_exp (cv_snd (cv_snd (cv_snd (cv_snd v)))))
                else
                  if cv_has_shape [some 8, none, none, none, none] v then
                    Fn (to_mlstring_mlstring (cv_fst (cv_snd v))) (to_option c2n (cv_fst (cv_snd (cv_snd v))))
                      (to_option (to_list c2n) (cv_fst (cv_snd (cv_snd (cv_snd v)))))
                      (c2n (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
                      (to_closLang_exp (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))
                  else
                    if cv_has_shape [some 9, none, none, none, none] v then
                      closLang.Letrec (to_list to_mlstring_mlstring (cv_fst (cv_snd v)))
                        (to_option c2n (cv_fst (cv_snd (cv_snd v))))
                        (to_option (to_list c2n) (cv_fst (cv_snd (cv_snd (cv_snd v)))))
                        (to_list (to_pair c2n to_closLang_exp) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
                        (to_closLang_exp (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))
                    else
                      if cv_has_shape [some 10, none, none] v then
                        closLang.Op (to_backend_common_tra (cv_fst (cv_snd v)))
                          (to_closLang_op (cv_fst (cv_snd (cv_snd v))))
                          (to_list to_closLang_exp (cv_snd (cv_snd (cv_snd v))))
                      else closLang.Var (to_backend_common_tra (cv_fst (cv_snd v))) (c2n (cv_snd (cv_snd v)))
  termination_by x => sizeOf x
  decreasing_by all_goals cv_nested

/- HOL4: to_clos_known_val_approx v =
  if cv_has_shape [SOME 2; NONE] v then
    Tuple (cv$c2n (cv_fst (cv_snd v))) (to_list to_clos_known_val_approx (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 0; NONE] v then ClosNoInline (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 1; NONE; NONE; NONE] v then
    Clos (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (to_closLang_exp (cv_fst (cv_snd (cv_snd (cv_snd v))))) (cv$c2n (cv_snd (cv_snd (cv_snd (cv_snd v)))))
  else if cv_has_shape [NONE] v then Int (to_int (cv_snd v))
  else if v = cv$Num 4 then Other
  else Impossible -/
def to_clos_known_val_approx : cv → val_approx
  | v =>
    if cv_has_shape [some 2, none] v then
      clos_known.Tuple (c2n (cv_fst (cv_snd v))) (to_list to_clos_known_val_approx (cv_snd (cv_snd v)))
    else
      if cv_has_shape [some 0, none] v then ClosNoInline (c2n (cv_fst (cv_snd v))) (c2n (cv_snd (cv_snd v)))
      else
        if cv_has_shape [some 1, none, none, none] v then
          clos_known.Clos (c2n (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
            (to_closLang_exp (cv_fst (cv_snd (cv_snd (cv_snd v))))) (c2n (cv_snd (cv_snd (cv_snd (cv_snd v)))))
        else
          if cv_has_shape [none] v then val_approx.Int (to_int (cv_snd v)) else if v = cv.Num 4 then Other else Impossible
  termination_by x => sizeOf x
  decreasing_by all_goals cv_nested

/- HOL4: to_clos_known_config v =
  config (cv$c2n (cv_fst v)) (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
    (to_sptree_spt to_clos_known_val_approx (cv_snd (cv_snd (cv_snd v)))) -/
def to_clos_known_config (v : cv) : clos_known.config :=
  {
    inline_max_body_size := c2n (cv_fst v), inline_factor := c2n (cv_fst (cv_snd v)),
    initial_inline_factor := c2n (cv_fst (cv_snd (cv_snd v))),
    val_approx_spt := to_sptree_spt to_clos_known_val_approx (cv_snd (cv_snd (cv_snd v))) }

/- HOL4: to_clos_to_bvl_config v =
  config (cv$c2n (cv_fst v)) (cv$c2n (cv_fst (cv_snd v))) (cv$c2b (cv_fst (cv_snd (cv_snd v))))
    (to_option to_clos_known_config (cv_fst (cv_snd (cv_snd (cv_snd v)))))
    (cv$c2b (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
    (to_pair (to_sptree_spt to_unit) (to_list (to_pair cv$c2n (to_pair cv$c2n to_closLang_exp)))
       (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))
    (cv$c2n (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))) -/
def to_clos_to_bvl_config (v : cv) : clos_to_bvl.config :=
  {
    next_loc := c2n (cv_fst v), start := c2n (cv_fst (cv_snd v)), do_mti := c2b (cv_fst (cv_snd (cv_snd v))),
    known_conf := to_option to_clos_known_config (cv_fst (cv_snd (cv_snd (cv_snd v)))),
    do_call := c2b (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))),
    call_state :=
      to_pair (to_sptree_spt to_unit) (to_list (to_pair c2n (to_pair c2n to_closLang_exp)))
        (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))),
    max_app := c2n (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))) }

/- HOL4: to_clos_known_inliningDecision v =
  if v = cv$Num 0 then inlD_Nothing
  else if cv_has_shape [SOME 1] v then inlD_Annotate (cv$c2n (cv_snd v))
  else inlD_LetInline (to_closLang_exp (cv_snd v)) -/
def to_clos_known_inliningDecision (v : cv) : inliningDecision :=
  if v = cv.Num 0 then inlD_Nothing
  else if cv_has_shape [some 1] v then inlD_Annotate (c2n (cv_snd v)) else inlD_LetInline (to_closLang_exp (cv_snd v))

/- HOL4: to_clos_known_globalOpt v =
  if cv_has_shape [SOME 0] v then gO_Int (to_int (cv_snd v))
  else if cv_has_shape [NONE] v then gO_NullTuple (cv$c2n (cv_snd v))
  else gO_None -/
def to_clos_known_globalOpt (v : cv) : globalOpt :=
  if cv_has_shape [some 0] v then gO_Int (to_int (cv_snd v))
  else if cv_has_shape [none] v then gO_NullTuple (c2n (cv_snd v)) else gO_None

/- HOL4: to_bvl_exp v =
  if cv_has_shape [SOME 1; NONE; NONE] v then
    If (to_bvl_exp (cv_fst (cv_snd v))) (to_bvl_exp (cv_fst (cv_snd (cv_snd v))))
      (to_bvl_exp (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 2; NONE] v then
    Let (to_list to_bvl_exp (cv_fst (cv_snd v))) (to_bvl_exp (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 3] v then Raise (to_bvl_exp (cv_snd v))
  else if cv_has_shape [SOME 4; NONE] v then Handle (to_bvl_exp (cv_fst (cv_snd v))) (to_bvl_exp (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 5] v then Tick (to_bvl_exp (cv_snd v))
  else if cv_has_shape [SOME 6; NONE; NONE] v then
    Call (cv$c2n (cv_fst (cv_snd v))) (to_option cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (to_list to_bvl_exp (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 8; NONE] v then
    Op (to_closLang_op (cv_fst (cv_snd v))) (to_list to_bvl_exp (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 0] v then Var (cv$c2n (cv_snd v))
  else Force (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v))) -/
def to_bvl_exp : cv → bvl.exp
  | v =>
    if cv_has_shape [some 1, none, none] v then
      bvl.If (to_bvl_exp (cv_fst (cv_snd v))) (to_bvl_exp (cv_fst (cv_snd (cv_snd v))))
        (to_bvl_exp (cv_snd (cv_snd (cv_snd v))))
    else
      if cv_has_shape [some 2, none] v then
        bvl.Let (to_list to_bvl_exp (cv_fst (cv_snd v))) (to_bvl_exp (cv_snd (cv_snd v)))
      else
        if cv_has_shape [some 3] v then bvl.Raise (to_bvl_exp (cv_snd v))
        else
          if cv_has_shape [some 4, none] v then
            bvl.Handle (to_bvl_exp (cv_fst (cv_snd v))) (to_bvl_exp (cv_snd (cv_snd v)))
          else
            if cv_has_shape [some 5] v then bvl.Tick (to_bvl_exp (cv_snd v))
            else
              if cv_has_shape [some 6, none, none] v then
                bvl.Call (c2n (cv_fst (cv_snd v))) (to_option c2n (cv_fst (cv_snd (cv_snd v))))
                  (to_list to_bvl_exp (cv_snd (cv_snd (cv_snd v))))
              else
                if cv_has_shape [some 8, none] v then
                  bvl.Op (to_closLang_op (cv_fst (cv_snd v))) (to_list to_bvl_exp (cv_snd (cv_snd v)))
                else
                  if cv_has_shape [some 0] v then bvl.Var (c2n (cv_snd v))
                  else bvl.Force (c2n (cv_fst (cv_snd v))) (c2n (cv_snd (cv_snd v)))
  termination_by x => sizeOf x
  decreasing_by all_goals cv_nested

/- HOL4: to_bvi_exp v =
  if cv_has_shape [SOME 1; NONE; NONE] v then
    If (to_bvi_exp (cv_fst (cv_snd v))) (to_bvi_exp (cv_fst (cv_snd (cv_snd v))))
      (to_bvi_exp (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 2; NONE] v then
    Let (to_list to_bvi_exp (cv_fst (cv_snd v))) (to_bvi_exp (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 3] v then Raise (to_bvi_exp (cv_snd v))
  else if cv_has_shape [SOME 4] v then Tick (to_bvi_exp (cv_snd v))
  else if cv_has_shape [SOME 5; NONE; NONE; NONE] v then
    Call (cv$c2n (cv_fst (cv_snd v))) (to_option cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (to_list to_bvi_exp (cv_fst (cv_snd (cv_snd (cv_snd v)))))
      (to_option to_bvi_exp (cv_snd (cv_snd (cv_snd (cv_snd v)))))
  else if cv_has_shape [SOME 7; NONE] v then
    Op (to_closLang_op (cv_fst (cv_snd v))) (to_list to_bvi_exp (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 8; NONE; NONE; NONE; NONE] v then
    LetCall (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (to_list to_bvi_exp (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
      (to_bvi_exp (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))
  else if cv_has_shape [SOME 9] v then Return (to_list to_bvi_exp (cv_snd v))
  else if cv_has_shape [SOME 0] v then Var (cv$c2n (cv_snd v))
  else Force (cv$c2n (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v))) -/
def to_bvi_exp : cv → bvi.exp
  | v =>
    if cv_has_shape [some 1, none, none] v then
      bvi.If (to_bvi_exp (cv_fst (cv_snd v))) (to_bvi_exp (cv_fst (cv_snd (cv_snd v))))
        (to_bvi_exp (cv_snd (cv_snd (cv_snd v))))
    else
      if cv_has_shape [some 2, none] v then
        bvi.Let (to_list to_bvi_exp (cv_fst (cv_snd v))) (to_bvi_exp (cv_snd (cv_snd v)))
      else
        if cv_has_shape [some 3] v then bvi.Raise (to_bvi_exp (cv_snd v))
        else
          if cv_has_shape [some 4] v then bvi.Tick (to_bvi_exp (cv_snd v))
          else
            if cv_has_shape [some 5, none, none, none] v then
              bvi.Call (c2n (cv_fst (cv_snd v))) (to_option c2n (cv_fst (cv_snd (cv_snd v))))
                (to_list to_bvi_exp (cv_fst (cv_snd (cv_snd (cv_snd v)))))
                (to_option to_bvi_exp (cv_snd (cv_snd (cv_snd (cv_snd v)))))
            else
              if cv_has_shape [some 7, none] v then
                bvi.Op (to_closLang_op (cv_fst (cv_snd v))) (to_list to_bvi_exp (cv_snd (cv_snd v)))
              else
                if cv_has_shape [some 8, none, none, none, none] v then
                  LetCall (c2n (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
                    (c2n (cv_fst (cv_snd (cv_snd (cv_snd v)))))
                    (to_list to_bvi_exp (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
                    (to_bvi_exp (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))
                else
                  if cv_has_shape [some 9] v then bvi.Return (to_list to_bvi_exp (cv_snd v))
                  else
                    if cv_has_shape [some 0] v then bvi.Var (c2n (cv_snd v))
                    else bvi.Force (c2n (cv_fst (cv_snd v))) (c2n (cv_snd (cv_snd v)))
  termination_by x => sizeOf x
  decreasing_by all_goals cv_nested

/- HOL4: to_bvl_to_bvi_config v =
  config (cv$c2n (cv_fst v)) (cv$c2n (cv_fst (cv_snd v))) (cv$c2b (cv_fst (cv_snd (cv_snd v))))
    (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
    (cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))
    (cv$c2b (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))))
    (cv$c2b (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))))
    (to_sptree_spt (to_pair cv$c2n to_bvl_exp)
       (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))))))
    (to_sptree_spt (to_pair cv$c2n to_bvi_exp)
       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))))) -/
def to_bvl_to_bvi_config (v : cv) : bvl_to_bvi.config :=
  bvl_to_bvi.recordtype.config (c2n (cv_fst v)) (c2n (cv_fst (cv_snd v))) (c2b (cv_fst (cv_snd (cv_snd v))))
    (c2n (cv_fst (cv_snd (cv_snd (cv_snd v))))) (c2n (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
    (c2n (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))
    (c2b (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))))
    (c2b (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))))
    (to_sptree_spt (to_pair c2n to_bvl_exp)
      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))))))
    (to_sptree_spt (to_pair c2n to_bvi_exp)
      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))))))

/- HOL4: to_bvi_tmc_call_block v =
  if cv_has_shape [SOME 0; NONE; NONE; NONE] v then
    CallBlock (cv$c2n (cv_fst (cv_snd v))) (to_list cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (to_bvi_tmc_call_block (cv_fst (cv_snd (cv_snd (cv_snd v)))))
      (to_list cv$c2n (cv_snd (cv_snd (cv_snd (cv_snd v)))))
  else RCall (cv$c2n (cv_fst (cv_snd v))) (to_list cv$c2n (cv_snd (cv_snd v))) -/
def to_bvi_tmc_call_block : cv → call_block
  | v =>
    if cv_has_shape [some 0, none, none, none] v then
      CallBlock (c2n (cv_fst (cv_snd v))) (to_list c2n (cv_fst (cv_snd (cv_snd v))))
        (to_bvi_tmc_call_block (cv_fst (cv_snd (cv_snd (cv_snd v))))) (to_list c2n (cv_snd (cv_snd (cv_snd (cv_snd v)))))
    else RCall (c2n (cv_fst (cv_snd v))) (to_list c2n (cv_snd (cv_snd v)))
  termination_by x => sizeOf x
  decreasing_by all_goals cv_nested

/- HOL4: to_bvi_tailrec_v_ty v = if v = cv$Num 0 then Int else if v = cv$Num 1 then List else Any -/
def to_bvi_tailrec_v_ty (v : cv) : v_ty :=
  if v = cv.Num 0 then v_ty.Int else if v = cv.Num 1 then v_ty.List else v_ty.Any

/- HOL4: to_bvi_tailrec_assoc_op v =
  if v = cv$Num 0 then Plus else if v = cv$Num 1 then Times else if v = cv$Num 2 then Append else Noop -/
def to_bvi_tailrec_assoc_op (v : cv) : assoc_op :=
  if v = cv.Num 0 then assoc_op.Plus
  else if v = cv.Num 1 then assoc_op.Times else if v = cv.Num 2 then assoc_op.Append else assoc_op.Noop

/- HOL4: to_backend_config v =
  config (to_source_to_flat_config (cv_fst v)) (to_clos_to_bvl_config (cv_fst (cv_snd v)))
    (to_bvl_to_bvi_config (cv_fst (cv_snd (cv_snd v)))) (to_data_to_word_config (cv_fst (cv_snd (cv_snd (cv_snd v)))))
    (to_word_to_word_config (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
    (to_word_to_stack_config (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))
    (to_stack_to_lab_config (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))))
    (to_lab_to_target_config (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))))
    (to_list (to_pair to_mlstring_mlstring (to_pair cv$c2n cv$c2n))
       (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))))))
    (to_presLang_tap_config (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))))))
    (to_list to_mlstring_mlstring
       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))))))) -/
def to_backend_config (v : cv) : backend.config :=
  {
    source_conf := to_source_to_flat_config (cv_fst v), clos_conf := to_clos_to_bvl_config (cv_fst (cv_snd v)),
    bvl_conf := to_bvl_to_bvi_config (cv_fst (cv_snd (cv_snd v))),
    data_conf := to_data_to_word_config (cv_fst (cv_snd (cv_snd (cv_snd v)))),
    word_to_word_conf := to_word_to_word_config (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))),
    word_conf := to_word_to_stack_config (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))),
    stack_conf := to_stack_to_lab_config (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))),
    lab_conf := to_lab_to_target_config (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))),
    symbols :=
      to_list (to_pair to_mlstring_mlstring (to_pair c2n c2n))
        (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))))),
    tap_conf :=
      to_presLang_tap_config
        (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))))),
    exported :=
      to_list to_mlstring_mlstring
        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))))) }

/- HOL4: to_backend_passes_any_prog v =
  if cv_has_shape [SOME 0] v then Source (to_list to_ast_dec (cv_snd v))
  else if cv_has_shape [SOME 1] v then Flat (to_list to_flatLang_exp (cv_snd v))
  else if cv_has_shape [SOME 2; NONE] v then
    Clos (to_list to_closLang_exp (cv_fst (cv_snd v)))
      (to_list (to_pair cv$c2n (to_pair cv$c2n (to_pair to_closLang_exp to_backend_common_metadata)))
         (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 3] v then
    Bvl (to_list (to_pair cv$c2n (to_pair cv$c2n (to_pair to_bvl_exp to_backend_common_metadata))) (cv_snd v))
  else if cv_has_shape [SOME 4] v then
    Bvi (to_list (to_pair cv$c2n (to_pair cv$c2n (to_pair to_bvi_exp to_backend_common_metadata))) (cv_snd v))
  else if cv_has_shape [SOME 5] v then
    Data (to_list (to_pair cv$c2n (to_pair cv$c2n (to_pair to_dataLang_prog to_backend_common_metadata))) (cv_snd v))
  else if cv_has_shape [SOME 6] v then
    Word (to_list (to_pair cv$c2n (to_pair cv$c2n (to_pair to_wordLang_prog to_backend_common_metadata))) (cv_snd v))
  else if cv_has_shape [SOME 7] v then
    Stack (to_list (to_pair cv$c2n (to_pair to_stackLang_prog to_backend_common_metadata)) (cv_snd v))
  else Lab (to_list to_labLang_sec (cv_snd v)) -/
def to_backend_passes_any_prog (v : cv) : any_prog :=
  if cv_has_shape [some 0] v then Source (to_list to_ast_dec (cv_snd v))
  else
    if cv_has_shape [some 1] v then Flat (to_list to_flatLang_exp (cv_snd v))
    else
      if cv_has_shape [some 2, none] v then
        backend_passes.Clos (to_list to_closLang_exp (cv_fst (cv_snd v)))
          (to_list (to_pair c2n (to_pair c2n (to_pair to_closLang_exp to_backend_common_metadata))) (cv_snd (cv_snd v)))
      else
        if cv_has_shape [some 3] v then
          Bvl (to_list (to_pair c2n (to_pair c2n (to_pair to_bvl_exp to_backend_common_metadata))) (cv_snd v))
        else
          if cv_has_shape [some 4] v then
            Bvi (to_list (to_pair c2n (to_pair c2n (to_pair to_bvi_exp to_backend_common_metadata))) (cv_snd v))
          else
            if cv_has_shape [some 5] v then
              Data
                (to_list (to_pair c2n (to_pair c2n (to_pair to_dataLang_prog to_backend_common_metadata))) (cv_snd v))
            else
              if cv_has_shape [some 6] v then
                Word
                  (to_list (to_pair c2n (to_pair c2n (to_pair to_wordLang_prog to_backend_common_metadata))) (cv_snd v))
              else
                if cv_has_shape [some 7] v then
                  Stack (to_list (to_pair c2n (to_pair to_stackLang_prog to_backend_common_metadata)) (cv_snd v))
                else backend_passes.Lab (to_list to_labLang_sec (cv_snd v))

end to_data_cv

namespace backend_cv
open HOL
open asm (binop)
open balanced_map (Bin Tip balanced_map)
open basis_cv (to_mlstring_mlstring)
open data_to_word (Bitwise Carried word_op_type)
open mlstring (mlstring)
open num_tree_enc_dec (num_tree)
open reg_alloc (Branch Delta Set clash_tree)
open semanticPrimitives (ExnStamp TypeStamp stamp)
open source_cv (to_namespace_id)
open stackLang (store_name)
open to_data_cv (to_asm_binop to_stackLang_store_name)
open word_copy (copy_state)
open word_cse (knowledge)

/- HOL4: to_balanced_map_balanced_map t0 t1 v =
  if cv_has_shape [NONE; NONE; NONE; NONE] v then
    Bin (cv$c2n (cv_fst v)) (t0 (cv_fst (cv_snd v))) (t1 (cv_fst (cv_snd (cv_snd v))))
      (to_balanced_map_balanced_map t0 t1 (cv_fst (cv_snd (cv_snd (cv_snd v)))))
      (to_balanced_map_balanced_map t0 t1 (cv_snd (cv_snd (cv_snd (cv_snd v)))))
  else Tip -/
def to_balanced_map_balanced_map {κ vT : Type} : (cv → κ) → (cv → vT) → cv → balanced_map κ vT
  | t0, t1, v =>
    if cv_has_shape [none, none, none, none] v then
      Bin (c2n (cv_fst v)) (t0 (cv_fst (cv_snd v))) (t1 (cv_fst (cv_snd (cv_snd v))))
        (to_balanced_map_balanced_map t0 t1 (cv_fst (cv_snd (cv_snd (cv_snd v)))))
        (to_balanced_map_balanced_map t0 t1 (cv_snd (cv_snd (cv_snd (cv_snd v)))))
    else Tip
  termination_by _ _ x => sizeOf x
  decreasing_by all_goals cv_nested

/- HOL4: to_word_cse_knowledge v =
  knowledge (to_sptree_spt cv$c2n (cv_fst v)) (to_sptree_spt cv$c2n (cv_fst (cv_snd v)))
    (to_list (to_pair to_stackLang_store_name cv$c2n) (cv_fst (cv_snd (cv_snd v))))
    (to_balanced_map_balanced_map (to_list cv$c2n) cv$c2n (cv_fst (cv_snd (cv_snd (cv_snd v)))))
    (to_balanced_map_balanced_map (to_list cv$c2n) cv$c2n (cv_snd (cv_snd (cv_snd (cv_snd v))))) -/
def to_word_cse_knowledge (v : cv) : knowledge :=
  word_cse.recordtype.knowledge (to_sptree_spt c2n (cv_fst v)) (to_sptree_spt c2n (cv_fst (cv_snd v)))
    (to_list (to_pair to_stackLang_store_name c2n) (cv_fst (cv_snd (cv_snd v))))
    (to_balanced_map_balanced_map (to_list c2n) c2n (cv_fst (cv_snd (cv_snd (cv_snd v)))))
    (to_balanced_map_balanced_map (to_list c2n) c2n (cv_snd (cv_snd (cv_snd (cv_snd v)))))

/- HOL4: to_word_copy_copy_state v =
  copy_state (to_sptree_spt cv$c2n (cv_fst v)) (to_sptree_spt cv$c2n (cv_fst (cv_snd v)))
    (to_list (to_pair to_stackLang_store_name cv$c2n) (cv_fst (cv_snd (cv_snd v))))
    (cv$c2n (cv_snd (cv_snd (cv_snd v)))) -/
def to_word_copy_copy_state (v : cv) : copy_state :=
  word_copy.recordtype.copy_state (to_sptree_spt c2n (cv_fst v)) (to_sptree_spt c2n (cv_fst (cv_snd v)))
    (to_list (to_pair to_stackLang_store_name c2n) (cv_fst (cv_snd (cv_snd v)))) (c2n (cv_snd (cv_snd (cv_snd v))))

/- HOL4: to_con_check v =
  if cv_has_shape [SOME 1; NONE] v then
    OpenCheck (to_list to_mlstring_mlstring (cv_fst (cv_snd v))) (to_list to_con_check (cv_snd (cv_snd v)))
  else
    ConCheck (to_namespace_id to_mlstring_mlstring to_mlstring_mlstring (cv_fst (cv_snd v)))
      (cv$c2n (cv_snd (cv_snd v))) -/
def to_con_check : cv → con_check
  | v =>
    if cv_has_shape [some 1, none] v then
      con_check.OpenCheck (to_list to_mlstring_mlstring (cv_fst (cv_snd v))) (to_list to_con_check (cv_snd (cv_snd v)))
    else
      con_check.ConCheck (to_namespace_id to_mlstring_mlstring to_mlstring_mlstring (cv_fst (cv_snd v)))
        (c2n (cv_snd (cv_snd v)))
  termination_by x => sizeOf x
  decreasing_by all_goals cv_nested

/- HOL4: to_ternaryComparisons_ordering v = if v = cv$Num 0 then Less else if v = cv$Num 1 then Equal else Greater -/
def to_ternaryComparisons_ordering (v : cv) : ordering :=
  if v = cv.Num 0 then LESS else if v = cv.Num 1 then EQUAL else GREATER

/- HOL4: to_semanticPrimitives_stamp v =
  if cv_has_shape [SOME 0; NONE; NONE] v then
    TypeStamp (to_mlstring_mlstring (cv_fst (cv_snd v))) (cv$c2n (cv_fst (cv_snd (cv_snd v))))
      (cv$c2n (cv_snd (cv_snd (cv_snd v))))
  else ExnStamp (cv$c2n (cv_snd v)) -/
def to_semanticPrimitives_stamp (v : cv) : stamp :=
  if cv_has_shape [some 0, none, none] v then
    TypeStamp (to_mlstring_mlstring (cv_fst (cv_snd v))) (c2n (cv_fst (cv_snd (cv_snd v))))
      (c2n (cv_snd (cv_snd (cv_snd v))))
  else ExnStamp (c2n (cv_snd v))

/- HOL4: to_reg_alloc_clash_tree v =
  if cv_has_shape [SOME 2; NONE; NONE] v then
    Branch (to_option (to_sptree_spt to_unit) (cv_fst (cv_snd v)))
      (to_reg_alloc_clash_tree (cv_fst (cv_snd (cv_snd v)))) (to_reg_alloc_clash_tree (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 3; NONE] v then
    Seq (to_reg_alloc_clash_tree (cv_fst (cv_snd v))) (to_reg_alloc_clash_tree (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 0; NONE] v then
    Delta (to_list cv$c2n (cv_fst (cv_snd v))) (to_list cv$c2n (cv_snd (cv_snd v)))
  else Set (to_sptree_spt to_unit (cv_snd v)) -/
def to_reg_alloc_clash_tree : cv → clash_tree
  | v =>
    if cv_has_shape [some 2, none, none] v then
      Branch (to_option (to_sptree_spt to_unit) (cv_fst (cv_snd v)))
        (to_reg_alloc_clash_tree (cv_fst (cv_snd (cv_snd v)))) (to_reg_alloc_clash_tree (cv_snd (cv_snd (cv_snd v))))
    else
      if cv_has_shape [some 3, none] v then
        reg_alloc.Seq (to_reg_alloc_clash_tree (cv_fst (cv_snd v))) (to_reg_alloc_clash_tree (cv_snd (cv_snd v)))
      else
        if cv_has_shape [some 0, none] v then Delta (to_list c2n (cv_fst (cv_snd v))) (to_list c2n (cv_snd (cv_snd v)))
        else Set (to_sptree_spt to_unit (cv_snd v))
  termination_by x => sizeOf x
  decreasing_by all_goals cv_nested

/- HOL4: to_num_tree_enc_dec_num_tree v =
  if cv_has_shape [NONE] v then Tree (cv$c2n (cv_fst v)) (to_list to_num_tree_enc_dec_num_tree (cv_snd v)) else ARB -/
def to_num_tree_enc_dec_num_tree : cv → num_tree
  | v =>
    if cv_has_shape [none] v then num_tree.Tree (c2n (cv_fst v)) (to_list to_num_tree_enc_dec_num_tree (cv_snd v))
    else ARB
  termination_by x => sizeOf x
  decreasing_by all_goals cv_nested

/- HOL4: to_data_to_word_word_op_type v =
  if cv_has_shape [SOME 0] v then Bitwise (to_asm_binop (cv_snd v)) else Carried (to_asm_binop (cv_snd v)) -/
def to_data_to_word_word_op_type (v : cv) : word_op_type :=
  if cv_has_shape [some 0] v then Bitwise (to_asm_binop (cv_snd v)) else Carried (to_asm_binop (cv_snd v))

end backend_cv

