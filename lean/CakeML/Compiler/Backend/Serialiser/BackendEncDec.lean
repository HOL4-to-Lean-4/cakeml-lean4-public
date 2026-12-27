import CakeML.Compiler.Backend.Backend
import CakeML.Compiler.Backend.Serialiser.NumTreeEncDec
import CakeML.Aux.M16PartC.Codec
import CakeML.Aux.M16PartD.Tree

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace backend_enc_dec
open HOL
open asm (Arch32 Arch64 arch_width)
open ast (Aalloc AallocEmpty AallocFixed Absolute Alength AllocThunk AltCompare Arith Asr Asub Asub_unsafe Aupdate Aupdate_unsafe Aw8ScanEq Aw8ScanNeq Aw8alloc Aw8length Aw8sub Aw8subBit Aw8subBit_unsafe Aw8sub_unsafe Aw8update Aw8updateBit Aw8updateBit_unsafe Aw8update_unsafe BoolT CharT Compare CopyArrArr CopyArrVec CopyAw8Aw8 CopyAw8Str CopyStrAw8 CopyStrStr CopyVecArr CopyVecVec Env_id Equality Eval Evaluated Explode FMA Float64 Float64T ForceThunk FromTo Geq Gt Implode IntLit IntT Leq Lsl Lsr Lt NotEvaluated Opapp Opassign Opderef Opref PtrEq Ror RoundDown Shift Sqrt StrLit StrScanEq StrScanNeq StrT Strcat Strlen Strsub Strsub_unsafe Test TowardsZero UnsafeIndexArith UnsafeIndexTest UpdateThunk VfromList Vlength Vsub Vsub_unsafe W8 Word64 Word8 WordT XorAw8Str_unsafe arith div_round opb prim_type shift test thunk_mode thunk_op word_size)
open backend_common (Andw Orw SmallAdd SmallDiv SmallEqual SmallGreater SmallGreaterEq SmallLess SmallLessEq SmallMod SmallMult SmallSub SourceLoc opw smallnum_op tra)
open bvi (LetCall Return)
open closLang (AllocGlobal App BlockOp BoolNot BoolTest BoundsCheckArray BoundsCheckBit BoundsCheckBlock BoundsCheckByte Build Con ConcatByteVec ConsExtend Const ConstCons ConstInt ConstStr ConstWord64 Constant CopyByte CopyWord DerefBit DerefByte DerefByteVec El ElemAt EqualConst FP_bop FP_cmp FP_top FP_uop FinaliseCons Fn FromList FromListByte GlobOp Global GlobalsPtr GreaterEq Install IntOp IsSmallnum Label LenEq Length LengthBlock LengthByte LengthByteVec LessEq Letrec MemOp Mult MutCons PtrEqual Ref RefArray RefByte ScanByte SetGlobal SetGlobalsPtr Smallnum Str StringCmp TagEq TagLenEq ToListByte Update UpdateBit UpdateByte UpdateCons WordFromInt WordFromWord WordOp WordOpw WordShift WordShiftVar WordTest WordToInt XorByte block_op const const_part glob_op int_op mem_op word_op)
open clos_known (Clos ClosNoInline Impossible Other Tuple val_approx)
open data_to_word (Generational Simple gc_kind)
open ffi (ExtCall MappedRead MappedWrite SharedMem ffiname shmem_op)
open fpSem (FP_Abs FP_Add FP_Div FP_Equal FP_Fma FP_Greater FP_GreaterEqual FP_Less FP_LessEqual FP_Mul FP_Neg FP_Sqrt FP_Sub fp_bop fp_cmp_t fp_top fp_uop)
open lab_to_target (shmem_info_num)
open misc (app_list)
open mlstring (implode mlstring)
open num_list_enc_dec (append_rev bool_dec bool_enc chars_to_nums int_dec int_enc list_dec list_enc namespace_dec namespace_enc num_dec num_enc option_dec option_enc prod_dec prod_enc rev_nums_to_chars spt_dec spt_enc unit_dec unit_enc word_dec word_enc)
open num_tree_enc_dec (bool_dec' bool_enc' chr_dec' chr_enc' int_dec' int_enc' list_dec' list_enc' nth num_dec' num_enc' num_tree num_tree_dec num_tree_enc option_dec' option_enc' pair_dec' pair_enc' word64_dec' word64_enc')
open presLang (tap_config)
open source_to_flat (Glob InfoLit InfoPrim Local NoInfo environment environment_store glob_info next_indices var_name)

/- HOL4: (∀v0 v1 v2 v3.
     backend_common_tra_enc' (SourceLoc v0 v1 v2 v3) = Tree 0 [num_enc' v0; num_enc' v1; num_enc' v2; num_enc' v3]) ∧
  (∀v0 v1. backend_common_tra_enc' (v0 ▷ v1) = Tree 1 [backend_common_tra_enc' v0; num_enc' v1]) ∧
  (∀v0 v1. backend_common_tra_enc' (Union v0 v1) = Tree 2 [backend_common_tra_enc' v0; backend_common_tra_enc' v1]) ∧
  backend_common_tra_enc' None = Tree 3 [] -/
def backend_common_tra_enc' : tra → num_tree
  | SourceLoc v0 v1 v2 v3 => num_tree.Tree 0 [num_enc' v0, num_enc' v1, num_enc' v2, num_enc' v3]
  | backend_common.Cons v0 v1 => num_tree.Tree 1 [backend_common_tra_enc' v0, num_enc' v1]
  | backend_common.Union v0 v1 => num_tree.Tree 2 [backend_common_tra_enc' v0, backend_common_tra_enc' v1]
  | backend_common.None => num_tree.Tree 3 []

/- HOL4: ∀xs n.
    backend_common_tra_dec' (Tree n xs) =
    if n = 0 then SourceLoc (num_dec' (nth 0 xs)) (num_dec' (nth 1 xs)) (num_dec' (nth 2 xs)) (num_dec' (nth 3 xs))
    else if n = 1 then backend_common_tra_dec' (nth 0 xs) ▷ num_dec' (nth 1 xs)
    else if n = 2 then Union (backend_common_tra_dec' (nth 0 xs)) (backend_common_tra_dec' (nth 1 xs))
    else None -/
def backend_common_tra_dec' : num_tree → tra
  | num_tree.Tree n xs =>
    if n = 0 then SourceLoc (num_dec' (nth 0 xs)) (num_dec' (nth 1 xs)) (num_dec' (nth 2 xs)) (num_dec' (nth 3 xs))
    else
      if n = 1 then backend_common.Cons (backend_common_tra_dec' (nth 0 xs)) (num_dec' (nth 1 xs))
      else
        if n = 2 then backend_common.Union (backend_common_tra_dec' (nth 0 xs)) (backend_common_tra_dec' (nth 1 xs))
        else backend_common.None
  termination_by x => sizeOf x
  decreasing_by all_goals hol_decreasing

/- HOL4: ∀v0. mlstring_enc' (implode v0) = Tree 0 [list_enc' chr_enc' v0] -/
def mlstring_enc' : mlstring → num_tree
  | implode v0 => num_tree.Tree 0 [list_enc' chr_enc' v0]

/- HOL4: (∀v1 v0. closLang_const_enc' (ConstCons v0 v1) = Tree 0 [num_enc' v0; list_enc' closLang_const_enc' v1]) ∧
  (∀v0. closLang_const_enc' (ConstInt v0) = Tree 1 [int_enc' v0]) ∧
  (∀v0. closLang_const_enc' (ConstStr v0) = Tree 2 [mlstring_enc' v0]) ∧
  ∀v0. closLang_const_enc' (ConstWord64 v0) = Tree 3 [word64_enc' v0] -/
def closLang_const_enc' : const → num_tree
  | ConstCons v0 v1 => num_tree.Tree 0 [num_enc' v0, list_enc' closLang_const_enc' v1]
  | ConstInt v0 => num_tree.Tree 1 [int_enc' v0]
  | ConstStr v0 => num_tree.Tree 2 [mlstring_enc' v0]
  | ConstWord64 v0 => num_tree.Tree 3 [word64_enc' v0]

/- HOL4: ∀n xs. mlstring_dec' (Tree n xs) = implode (list_dec' chr_dec' (nth 0 xs)) -/
def mlstring_dec' : num_tree → mlstring
  | num_tree.Tree n xs => implode (list_dec' chr_dec' (nth 0 xs))

/- HOL4: ∀xs n.
    closLang_const_dec' (Tree n xs) =
    if n = 0 then ConstCons (num_dec' (nth 0 xs)) (list_dec' closLang_const_dec' (nth 1 xs))
    else if n = 1 then ConstInt (int_dec' (nth 0 xs))
    else if n = 2 then ConstStr (mlstring_dec' (nth 0 xs))
    else ConstWord64 (word64_dec' (nth 0 xs)) -/
def closLang_const_dec' : num_tree → const
  | num_tree.Tree n xs =>
    if n = 0 then ConstCons (num_dec' (nth 0 xs)) (list_dec' closLang_const_dec' (nth 1 xs))
    else
      if n = 1 then ConstInt (int_dec' (nth 0 xs))
      else if n = 2 then ConstStr (mlstring_dec' (nth 0 xs)) else ConstWord64 (word64_dec' (nth 0 xs))
  termination_by x => sizeOf x
  decreasing_by all_goals hol_decreasing

/- HOL4: ∀n. word8_enc' n = Tree (w2n n) [] -/
def word8_enc' (n : word (Fin 8)) : num_tree := num_tree.Tree (w2n n) []

/- HOL4: ∀n xs. word8_dec' (Tree n xs) = n2w n -/
def word8_dec' : num_tree → word (Fin 8)
  | num_tree.Tree n xs => n2w n

/- HOL4: ast_thunk_mode_enc' Evaluated = Tree 0 [] ∧ ast_thunk_mode_enc' NotEvaluated = Tree 1 [] -/
def ast_thunk_mode_enc' : thunk_mode → num_tree
  | Evaluated => num_tree.Tree 0 []
  | NotEvaluated => num_tree.Tree 1 []

/- HOL4: (∀v0. ast_thunk_op_enc' (AllocThunk v0) = Tree 0 [ast_thunk_mode_enc' v0]) ∧
  (∀v0. ast_thunk_op_enc' (UpdateThunk v0) = Tree 1 [ast_thunk_mode_enc' v0]) ∧ ast_thunk_op_enc' ForceThunk = Tree 2 [] -/
def ast_thunk_op_enc' : thunk_op → num_tree
  | AllocThunk v0 => num_tree.Tree 0 [ast_thunk_mode_enc' v0]
  | UpdateThunk v0 => num_tree.Tree 1 [ast_thunk_mode_enc' v0]
  | ForceThunk => num_tree.Tree 2 []

/- HOL4: ast_opb_enc' Lt = Tree 0 [] ∧ ast_opb_enc' Gt = Tree 1 [] ∧ ast_opb_enc' Leq = Tree 2 [] ∧
  ast_opb_enc' Geq = Tree 3 [] -/
def ast_opb_enc' : opb → num_tree
  | Lt => num_tree.Tree 0 []
  | Gt => num_tree.Tree 1 []
  | Leq => num_tree.Tree 2 []
  | Geq => num_tree.Tree 3 []

/- HOL4: ast_test_enc' Equal = Tree 0 [] ∧ (∀v0. ast_test_enc' (Compare v0) = Tree 1 [ast_opb_enc' v0]) ∧
  ∀v0. ast_test_enc' (AltCompare v0) = Tree 2 [ast_opb_enc' v0] -/
def ast_test_enc' : test → num_tree
  | ast.Equal => num_tree.Tree 0 []
  | Compare v0 => num_tree.Tree 1 [ast_opb_enc' v0]
  | AltCompare v0 => num_tree.Tree 2 [ast_opb_enc' v0]

/- HOL4: (∀v0 v1. closLang_const_part_enc' (Con v0 v1) = Tree 0 [num_enc' v0; list_enc' num_enc' v1]) ∧
  (∀v0. closLang_const_part_enc' (Int v0) = Tree 1 [int_enc' v0]) ∧
  (∀v0. closLang_const_part_enc' (Str v0) = Tree 2 [mlstring_enc' v0]) ∧
  ∀v0. closLang_const_part_enc' (W64 v0) = Tree 3 [word64_enc' v0] -/
def closLang_const_part_enc' : const_part → num_tree
  | Con v0 v1 => num_tree.Tree 0 [num_enc' v0, list_enc' num_enc' v1]
  | const_part.Int v0 => num_tree.Tree 1 [int_enc' v0]
  | Str v0 => num_tree.Tree 2 [mlstring_enc' v0]
  | closLang.W64 v0 => num_tree.Tree 3 [word64_enc' v0]

/- HOL4: (∀v0. closLang_block_op_enc' (Cons v0) = Tree 0 [num_enc' v0]) ∧
  (∀v0. closLang_block_op_enc' (ElemAt v0) = Tree 1 [num_enc' v0]) ∧
  (∀v0 v1. closLang_block_op_enc' (TagLenEq v0 v1) = Tree 2 [num_enc' v0; num_enc' v1]) ∧
  (∀v0. closLang_block_op_enc' (LenEq v0) = Tree 3 [num_enc' v0]) ∧
  (∀v0. closLang_block_op_enc' (TagEq v0) = Tree 4 [num_enc' v0]) ∧ closLang_block_op_enc' LengthBlock = Tree 5 [] ∧
  (∀v0. closLang_block_op_enc' (BoolTest v0) = Tree 6 [ast_test_enc' v0]) ∧ closLang_block_op_enc' BoolNot = Tree 7 [] ∧
  closLang_block_op_enc' BoundsCheckBlock = Tree 8 [] ∧
  (∀v0. closLang_block_op_enc' (ConsExtend v0) = Tree 9 [num_enc' v0]) ∧
  (∀v0. closLang_block_op_enc' (FromList v0) = Tree 10 [num_enc' v0]) ∧ closLang_block_op_enc' ListAppend = Tree 11 [] ∧
  (∀v0. closLang_block_op_enc' (Constant v0) = Tree 12 [closLang_const_enc' v0]) ∧
  closLang_block_op_enc' Equal = Tree 13 [] ∧ closLang_block_op_enc' PolyCompare = Tree 14 [] ∧
  closLang_block_op_enc' PtrEqual = Tree 15 [] ∧
  (∀v0. closLang_block_op_enc' (EqualConst v0) = Tree 16 [closLang_const_part_enc' v0]) ∧
  ∀v0. closLang_block_op_enc' (Build v0) = Tree 17 [list_enc' closLang_const_part_enc' v0] -/
def closLang_block_op_enc' : block_op → num_tree
  | closLang.Cons v0 => num_tree.Tree 0 [num_enc' v0]
  | ElemAt v0 => num_tree.Tree 1 [num_enc' v0]
  | TagLenEq v0 v1 => num_tree.Tree 2 [num_enc' v0, num_enc' v1]
  | LenEq v0 => num_tree.Tree 3 [num_enc' v0]
  | TagEq v0 => num_tree.Tree 4 [num_enc' v0]
  | LengthBlock => num_tree.Tree 5 []
  | BoolTest v0 => num_tree.Tree 6 [ast_test_enc' v0]
  | BoolNot => num_tree.Tree 7 []
  | BoundsCheckBlock => num_tree.Tree 8 []
  | ConsExtend v0 => num_tree.Tree 9 [num_enc' v0]
  | FromList v0 => num_tree.Tree 10 [num_enc' v0]
  | closLang.ListAppend => num_tree.Tree 11 []
  | Constant v0 => num_tree.Tree 12 [closLang_const_enc' v0]
  | closLang.Equal => num_tree.Tree 13 []
  | closLang.PolyCompare => num_tree.Tree 14 []
  | PtrEqual => num_tree.Tree 15 []
  | EqualConst v0 => num_tree.Tree 16 [closLang_const_part_enc' v0]
  | Build v0 => num_tree.Tree 17 [list_enc' closLang_const_part_enc' v0]

/- HOL4: (∀v0. closLang_glob_op_enc' (Global v0) = Tree 0 [num_enc' v0]) ∧
  (∀v0. closLang_glob_op_enc' (SetGlobal v0) = Tree 1 [num_enc' v0]) ∧ closLang_glob_op_enc' AllocGlobal = Tree 2 [] ∧
  closLang_glob_op_enc' GlobalsPtr = Tree 3 [] ∧ closLang_glob_op_enc' SetGlobalsPtr = Tree 4 [] -/
def closLang_glob_op_enc' : glob_op → num_tree
  | Global v0 => num_tree.Tree 0 [num_enc' v0]
  | SetGlobal v0 => num_tree.Tree 1 [num_enc' v0]
  | AllocGlobal => num_tree.Tree 2 []
  | GlobalsPtr => num_tree.Tree 3 []
  | SetGlobalsPtr => num_tree.Tree 4 []

/- HOL4: backend_common_smallnum_op_enc' SmallAdd = Tree 0 [] ∧ backend_common_smallnum_op_enc' SmallSub = Tree 1 [] ∧
  backend_common_smallnum_op_enc' SmallMult = Tree 2 [] ∧ backend_common_smallnum_op_enc' SmallDiv = Tree 3 [] ∧
  backend_common_smallnum_op_enc' SmallMod = Tree 4 [] ∧ backend_common_smallnum_op_enc' SmallLess = Tree 5 [] ∧
  backend_common_smallnum_op_enc' SmallLessEq = Tree 6 [] ∧ backend_common_smallnum_op_enc' SmallGreater = Tree 7 [] ∧
  backend_common_smallnum_op_enc' SmallGreaterEq = Tree 8 [] ∧ backend_common_smallnum_op_enc' SmallEqual = Tree 9 [] -/
def backend_common_smallnum_op_enc' : smallnum_op → num_tree
  | SmallAdd => num_tree.Tree 0 []
  | SmallSub => num_tree.Tree 1 []
  | SmallMult => num_tree.Tree 2 []
  | SmallDiv => num_tree.Tree 3 []
  | SmallMod => num_tree.Tree 4 []
  | SmallLess => num_tree.Tree 5 []
  | SmallLessEq => num_tree.Tree 6 []
  | SmallGreater => num_tree.Tree 7 []
  | SmallGreaterEq => num_tree.Tree 8 []
  | SmallEqual => num_tree.Tree 9 []

/- HOL4: (∀v0. closLang_int_op_enc' (Const v0) = Tree 0 [int_enc' v0]) ∧ closLang_int_op_enc' Add = Tree 1 [] ∧
  closLang_int_op_enc' Sub = Tree 2 [] ∧ closLang_int_op_enc' Mult = Tree 3 [] ∧ closLang_int_op_enc' Div = Tree 4 [] ∧
  closLang_int_op_enc' Mod = Tree 5 [] ∧ closLang_int_op_enc' Less = Tree 6 [] ∧
  closLang_int_op_enc' LessEq = Tree 7 [] ∧ closLang_int_op_enc' Greater = Tree 8 [] ∧
  closLang_int_op_enc' GreaterEq = Tree 9 [] ∧ (∀v0. closLang_int_op_enc' (IsSmallnum v0) = Tree 10 [bool_enc' v0]) ∧
  ∀v0. closLang_int_op_enc' (Smallnum v0) = Tree 11 [backend_common_smallnum_op_enc' v0] -/
def closLang_int_op_enc' : int_op → num_tree
  | Const v0 => num_tree.Tree 0 [int_enc' v0]
  | int_op.Add => num_tree.Tree 1 []
  | int_op.Sub => num_tree.Tree 2 []
  | Mult => num_tree.Tree 3 []
  | int_op.Div => num_tree.Tree 4 []
  | int_op.Mod => num_tree.Tree 5 []
  | closLang.Less => num_tree.Tree 6 []
  | LessEq => num_tree.Tree 7 []
  | closLang.Greater => num_tree.Tree 8 []
  | GreaterEq => num_tree.Tree 9 []
  | IsSmallnum v0 => num_tree.Tree 10 [bool_enc' v0]
  | Smallnum v0 => num_tree.Tree 11 [backend_common_smallnum_op_enc' v0]

/- HOL4: closLang_mem_op_enc' Ref = Tree 0 [] ∧ closLang_mem_op_enc' Update = Tree 1 [] ∧ closLang_mem_op_enc' El = Tree 2 [] ∧
  closLang_mem_op_enc' Length = Tree 3 [] ∧ closLang_mem_op_enc' LengthByte = Tree 4 [] ∧
  (∀v0. closLang_mem_op_enc' (RefByte v0) = Tree 5 [bool_enc' v0]) ∧ closLang_mem_op_enc' RefArray = Tree 6 [] ∧
  (∀v0. closLang_mem_op_enc' (ScanByte v0) = Tree 7 [bool_enc' v0]) ∧ closLang_mem_op_enc' DerefByte = Tree 8 [] ∧
  closLang_mem_op_enc' UpdateByte = Tree 9 [] ∧ closLang_mem_op_enc' DerefBit = Tree 10 [] ∧
  closLang_mem_op_enc' UpdateBit = Tree 11 [] ∧ closLang_mem_op_enc' ConcatByteVec = Tree 12 [] ∧
  (∀v0. closLang_mem_op_enc' (CopyWord v0) = Tree 13 [bool_enc' v0]) ∧
  (∀v0. closLang_mem_op_enc' (CopyByte v0) = Tree 14 [bool_enc' v0]) ∧ closLang_mem_op_enc' FromListByte = Tree 15 [] ∧
  closLang_mem_op_enc' ToListByte = Tree 16 [] ∧ closLang_mem_op_enc' LengthByteVec = Tree 17 [] ∧
  closLang_mem_op_enc' DerefByteVec = Tree 18 [] ∧
  (∀v0 v1. closLang_mem_op_enc' (StringCmp v0 v1) = Tree 19 [bool_enc' v0; ast_opb_enc' v1]) ∧
  closLang_mem_op_enc' XorByte = Tree 20 [] ∧ closLang_mem_op_enc' BoundsCheckArray = Tree 21 [] ∧
  closLang_mem_op_enc' BoundsCheckBit = Tree 22 [] ∧
  (∀v0. closLang_mem_op_enc' (BoundsCheckByte v0) = Tree 23 [bool_enc' v0]) ∧
  (∀v0 v1. closLang_mem_op_enc' (MutCons v0 v1) = Tree 24 [num_enc' v0; num_enc' v1]) ∧
  closLang_mem_op_enc' UpdateCons = Tree 25 [] ∧ closLang_mem_op_enc' FinaliseCons = Tree 26 [] ∧
  closLang_mem_op_enc' ConfigGC = Tree 27 [] -/
def closLang_mem_op_enc' : mem_op → num_tree
  | Ref => num_tree.Tree 0 []
  | Update => num_tree.Tree 1 []
  | El => num_tree.Tree 2 []
  | Length => num_tree.Tree 3 []
  | LengthByte => num_tree.Tree 4 []
  | RefByte v0 => num_tree.Tree 5 [bool_enc' v0]
  | RefArray => num_tree.Tree 6 []
  | ScanByte v0 => num_tree.Tree 7 [bool_enc' v0]
  | DerefByte => num_tree.Tree 8 []
  | UpdateByte => num_tree.Tree 9 []
  | DerefBit => num_tree.Tree 10 []
  | UpdateBit => num_tree.Tree 11 []
  | ConcatByteVec => num_tree.Tree 12 []
  | CopyWord v0 => num_tree.Tree 13 [bool_enc' v0]
  | CopyByte v0 => num_tree.Tree 14 [bool_enc' v0]
  | FromListByte => num_tree.Tree 15 []
  | ToListByte => num_tree.Tree 16 []
  | LengthByteVec => num_tree.Tree 17 []
  | DerefByteVec => num_tree.Tree 18 []
  | StringCmp v0 v1 => num_tree.Tree 19 [bool_enc' v0, ast_opb_enc' v1]
  | XorByte => num_tree.Tree 20 []
  | BoundsCheckArray => num_tree.Tree 21 []
  | BoundsCheckBit => num_tree.Tree 22 []
  | BoundsCheckByte v0 => num_tree.Tree 23 [bool_enc' v0]
  | MutCons v0 v1 => num_tree.Tree 24 [num_enc' v0, num_enc' v1]
  | UpdateCons => num_tree.Tree 25 []
  | FinaliseCons => num_tree.Tree 26 []
  | closLang.ConfigGC => num_tree.Tree 27 []

/- HOL4: ast_shift_enc' Lsl = Tree 0 [] ∧ ast_shift_enc' Lsr = Tree 1 [] ∧ ast_shift_enc' Asr = Tree 2 [] ∧
  ast_shift_enc' Ror = Tree 3 [] -/
def ast_shift_enc' : shift → num_tree
  | Lsl => num_tree.Tree 0 []
  | Lsr => num_tree.Tree 1 []
  | Asr => num_tree.Tree 2 []
  | Ror => num_tree.Tree 3 []

/- HOL4: ast_word_size_enc' W8 = Tree 0 [] ∧ ast_word_size_enc' W64 = Tree 1 [] -/
def ast_word_size_enc' : word_size → num_tree
  | W8 => num_tree.Tree 0 []
  | ast.W64 => num_tree.Tree 1 []

/- HOL4: backend_common_opw_enc' Andw = Tree 0 [] ∧ backend_common_opw_enc' Orw = Tree 1 [] ∧
  backend_common_opw_enc' Xor = Tree 2 [] ∧ backend_common_opw_enc' Add = Tree 3 [] ∧
  backend_common_opw_enc' Sub = Tree 4 [] -/
def backend_common_opw_enc' : opw → num_tree
  | Andw => num_tree.Tree 0 []
  | Orw => num_tree.Tree 1 []
  | backend_common.Xor => num_tree.Tree 2 []
  | backend_common.Add => num_tree.Tree 3 []
  | backend_common.Sub => num_tree.Tree 4 []

/- HOL4: fpSem_fp_bop_enc' FP_Add = Tree 0 [] ∧ fpSem_fp_bop_enc' FP_Sub = Tree 1 [] ∧ fpSem_fp_bop_enc' FP_Mul = Tree 2 [] ∧
  fpSem_fp_bop_enc' FP_Div = Tree 3 [] -/
def fpSem_fp_bop_enc' : fp_bop → num_tree
  | FP_Add => num_tree.Tree 0 []
  | FP_Sub => num_tree.Tree 1 []
  | FP_Mul => num_tree.Tree 2 []
  | FP_Div => num_tree.Tree 3 []

/- HOL4: fpSem_fp_cmp_enc' FP_Less = Tree 0 [] ∧ fpSem_fp_cmp_enc' FP_LessEqual = Tree 1 [] ∧
  fpSem_fp_cmp_enc' FP_Greater = Tree 2 [] ∧ fpSem_fp_cmp_enc' FP_GreaterEqual = Tree 3 [] ∧
  fpSem_fp_cmp_enc' FP_Equal = Tree 4 [] -/
def fpSem_fp_cmp_enc' : fp_cmp_t → num_tree
  | FP_Less => num_tree.Tree 0 []
  | FP_LessEqual => num_tree.Tree 1 []
  | FP_Greater => num_tree.Tree 2 []
  | FP_GreaterEqual => num_tree.Tree 3 []
  | FP_Equal => num_tree.Tree 4 []

/- HOL4: fpSem_fp_top_enc' FP_Fma = Tree 0 [] -/
def fpSem_fp_top_enc' : fp_top → num_tree
  | FP_Fma => num_tree.Tree 0 []

/- HOL4: fpSem_fp_uop_enc' FP_Abs = Tree 0 [] ∧ fpSem_fp_uop_enc' FP_Neg = Tree 1 [] ∧ fpSem_fp_uop_enc' FP_Sqrt = Tree 2 [] -/
def fpSem_fp_uop_enc' : fp_uop → num_tree
  | FP_Abs => num_tree.Tree 0 []
  | FP_Neg => num_tree.Tree 1 []
  | FP_Sqrt => num_tree.Tree 2 []

/- HOL4: (∀v0 v1. closLang_word_op_enc' (WordOpw v0 v1) = Tree 0 [ast_word_size_enc' v0; backend_common_opw_enc' v1]) ∧
  (∀v0 v1 v2.
     closLang_word_op_enc' (WordShift v0 v1 v2) = Tree 1 [ast_word_size_enc' v0; ast_shift_enc' v1; num_enc' v2]) ∧
  (∀v0 v1. closLang_word_op_enc' (WordShiftVar v0 v1) = Tree 2 [ast_word_size_enc' v0; ast_shift_enc' v1]) ∧
  (∀v0 v1. closLang_word_op_enc' (WordTest v0 v1) = Tree 3 [ast_word_size_enc' v0; ast_test_enc' v1]) ∧
  closLang_word_op_enc' WordFromInt = Tree 4 [] ∧ closLang_word_op_enc' WordToInt = Tree 5 [] ∧
  (∀v0. closLang_word_op_enc' (WordFromWord v0) = Tree 6 [bool_enc' v0]) ∧
  (∀v0. closLang_word_op_enc' (FP_cmp v0) = Tree 7 [fpSem_fp_cmp_enc' v0]) ∧
  (∀v0. closLang_word_op_enc' (FP_uop v0) = Tree 8 [fpSem_fp_uop_enc' v0]) ∧
  (∀v0. closLang_word_op_enc' (FP_bop v0) = Tree 9 [fpSem_fp_bop_enc' v0]) ∧
  ∀v0. closLang_word_op_enc' (FP_top v0) = Tree 10 [fpSem_fp_top_enc' v0] -/
def closLang_word_op_enc' : word_op → num_tree
  | WordOpw v0 v1 => num_tree.Tree 0 [ast_word_size_enc' v0, backend_common_opw_enc' v1]
  | WordShift v0 v1 v2 => num_tree.Tree 1 [ast_word_size_enc' v0, ast_shift_enc' v1, num_enc' v2]
  | WordShiftVar v0 v1 => num_tree.Tree 2 [ast_word_size_enc' v0, ast_shift_enc' v1]
  | WordTest v0 v1 => num_tree.Tree 3 [ast_word_size_enc' v0, ast_test_enc' v1]
  | WordFromInt => num_tree.Tree 4 []
  | WordToInt => num_tree.Tree 5 []
  | WordFromWord v0 => num_tree.Tree 6 [bool_enc' v0]
  | FP_cmp v0 => num_tree.Tree 7 [fpSem_fp_cmp_enc' v0]
  | FP_uop v0 => num_tree.Tree 8 [fpSem_fp_uop_enc' v0]
  | FP_bop v0 => num_tree.Tree 9 [fpSem_fp_bop_enc' v0]
  | FP_top v0 => num_tree.Tree 10 [fpSem_fp_top_enc' v0]

/- HOL4: (∀v0. closLang_op_enc' (Label v0) = Tree 0 [num_enc' v0]) ∧
  (∀v0. closLang_op_enc' (FFI v0) = Tree 1 [mlstring_enc' v0]) ∧
  (∀v0. closLang_op_enc' (IntOp v0) = Tree 2 [closLang_int_op_enc' v0]) ∧
  (∀v0. closLang_op_enc' (WordOp v0) = Tree 3 [closLang_word_op_enc' v0]) ∧
  (∀v0. closLang_op_enc' (BlockOp v0) = Tree 4 [closLang_block_op_enc' v0]) ∧
  (∀v0. closLang_op_enc' (GlobOp v0) = Tree 5 [closLang_glob_op_enc' v0]) ∧
  (∀v0. closLang_op_enc' (MemOp v0) = Tree 6 [closLang_mem_op_enc' v0]) ∧ closLang_op_enc' Install = Tree 7 [] ∧
  ∀v0. closLang_op_enc' (ThunkOp v0) = Tree 8 [ast_thunk_op_enc' v0] -/
def closLang_op_enc' : closLang.op → num_tree
  | Label v0 => num_tree.Tree 0 [num_enc' v0]
  | closLang.FFI v0 => num_tree.Tree 1 [mlstring_enc' v0]
  | IntOp v0 => num_tree.Tree 2 [closLang_int_op_enc' v0]
  | WordOp v0 => num_tree.Tree 3 [closLang_word_op_enc' v0]
  | BlockOp v0 => num_tree.Tree 4 [closLang_block_op_enc' v0]
  | GlobOp v0 => num_tree.Tree 5 [closLang_glob_op_enc' v0]
  | MemOp v0 => num_tree.Tree 6 [closLang_mem_op_enc' v0]
  | Install => num_tree.Tree 7 []
  | closLang.ThunkOp v0 => num_tree.Tree 8 [ast_thunk_op_enc' v0]

/- HOL4: (∀v1 v0. closLang_exp_enc' (Var v0 v1) = Tree 0 [backend_common_tra_enc' v0; num_enc' v1]) ∧
  (∀v3 v2 v1 v0.
     closLang_exp_enc' (If v0 v1 v2 v3) =
     Tree 1 [backend_common_tra_enc' v0; closLang_exp_enc' v1; closLang_exp_enc' v2; closLang_exp_enc' v3]) ∧
  (∀v2 v1 v0.
     closLang_exp_enc' (Let v0 v1 v2) =
     Tree 2 [backend_common_tra_enc' v0; list_enc' closLang_exp_enc' v1; closLang_exp_enc' v2]) ∧
  (∀v1 v0. closLang_exp_enc' (Raise v0 v1) = Tree 3 [backend_common_tra_enc' v0; closLang_exp_enc' v1]) ∧
  (∀v2 v1 v0.
     closLang_exp_enc' (Handle v0 v1 v2) =
     Tree 4 [backend_common_tra_enc' v0; closLang_exp_enc' v1; closLang_exp_enc' v2]) ∧
  (∀v1 v0. closLang_exp_enc' (Tick v0 v1) = Tree 5 [backend_common_tra_enc' v0; closLang_exp_enc' v1]) ∧
  (∀v3 v2 v1 v0.
     closLang_exp_enc' (Call v0 v1 v2 v3) =
     Tree 6 [backend_common_tra_enc' v0; num_enc' v1; num_enc' v2; list_enc' closLang_exp_enc' v3]) ∧
  (∀v3 v2 v1 v0.
     closLang_exp_enc' (App v0 v1 v2 v3) =
     Tree 7 [backend_common_tra_enc' v0; option_enc' num_enc' v1; closLang_exp_enc' v2; list_enc' closLang_exp_enc' v3]) ∧
  (∀v4 v3 v2 v1 v0.
     closLang_exp_enc' (Fn v0 v1 v2 v3 v4) =
     Tree 8
       [mlstring_enc' v0; option_enc' num_enc' v1; option_enc' (list_enc' num_enc') v2; num_enc' v3;
        closLang_exp_enc' v4]) ∧
  (∀v4 v3 v2 v1 v0.
     closLang_exp_enc' (Letrec v0 v1 v2 v3 v4) =
     Tree 9
       [list_enc' mlstring_enc' v0; option_enc' num_enc' v1; option_enc' (list_enc' num_enc') v2;
        list_enc' (pair_enc' num_enc' closLang_exp_enc') v3; closLang_exp_enc' v4]) ∧
  ∀v2 v1 v0.
    closLang_exp_enc' (Op v0 v1 v2) =
    Tree 10 [backend_common_tra_enc' v0; closLang_op_enc' v1; list_enc' closLang_exp_enc' v2] -/
def closLang_exp_enc' : closLang.exp → num_tree
  | closLang.Var v0 v1 => num_tree.Tree 0 [backend_common_tra_enc' v0, num_enc' v1]
  | closLang.If v0 v1 v2 v3 =>
    num_tree.Tree 1 [backend_common_tra_enc' v0, closLang_exp_enc' v1, closLang_exp_enc' v2, closLang_exp_enc' v3]
  | closLang.Let v0 v1 v2 =>
    num_tree.Tree 2 [backend_common_tra_enc' v0, list_enc' closLang_exp_enc' v1, closLang_exp_enc' v2]
  | closLang.Raise v0 v1 => num_tree.Tree 3 [backend_common_tra_enc' v0, closLang_exp_enc' v1]
  | closLang.Handle v0 v1 v2 =>
    num_tree.Tree 4 [backend_common_tra_enc' v0, closLang_exp_enc' v1, closLang_exp_enc' v2]
  | closLang.Tick v0 v1 => num_tree.Tree 5 [backend_common_tra_enc' v0, closLang_exp_enc' v1]
  | closLang.Call v0 v1 v2 v3 =>
    num_tree.Tree 6 [backend_common_tra_enc' v0, num_enc' v1, num_enc' v2, list_enc' closLang_exp_enc' v3]
  | App v0 v1 v2 v3 =>
    num_tree.Tree 7
      [backend_common_tra_enc' v0, option_enc' num_enc' v1, closLang_exp_enc' v2, list_enc' closLang_exp_enc' v3]
  | Fn v0 v1 v2 v3 v4 =>
    num_tree.Tree 8
      [mlstring_enc' v0, option_enc' num_enc' v1, option_enc' (list_enc' num_enc') v2, num_enc' v3, closLang_exp_enc' v4]
  | Letrec v0 v1 v2 v3 v4 =>
    num_tree.Tree 9
      [list_enc' mlstring_enc' v0, option_enc' num_enc' v1, option_enc' (list_enc' num_enc') v2,
        list_enc' (pair_enc' num_enc' closLang_exp_enc') v3, closLang_exp_enc' v4]
  | closLang.Op v0 v1 v2 =>
    num_tree.Tree 10 [backend_common_tra_enc' v0, closLang_op_enc' v1, list_enc' closLang_exp_enc' v2]
  termination_by x => sizeOf x
  decreasing_by all_goals hol_decreasing

/- HOL4: ∀n xs. ast_thunk_mode_dec' (Tree n xs) = if n = 0 then Evaluated else NotEvaluated -/
def ast_thunk_mode_dec' : num_tree → thunk_mode
  | num_tree.Tree n xs => if n = 0 then Evaluated else NotEvaluated

/- HOL4: ∀n xs.
    ast_thunk_op_dec' (Tree n xs) =
    if n = 0 then AllocThunk (ast_thunk_mode_dec' (nth 0 xs))
    else if n = 1 then UpdateThunk (ast_thunk_mode_dec' (nth 0 xs))
    else ForceThunk -/
def ast_thunk_op_dec' : num_tree → thunk_op
  | num_tree.Tree n xs =>
    if n = 0 then AllocThunk (ast_thunk_mode_dec' (nth 0 xs))
    else if n = 1 then UpdateThunk (ast_thunk_mode_dec' (nth 0 xs)) else ForceThunk

/- HOL4: ∀n xs. ast_opb_dec' (Tree n xs) = if n = 0 then Lt else if n = 1 then Gt else if n = 2 then Leq else Geq -/
def ast_opb_dec' : num_tree → opb
  | num_tree.Tree n xs => if n = 0 then Lt else if n = 1 then Gt else if n = 2 then Leq else Geq

/- HOL4: ∀n xs.
    ast_test_dec' (Tree n xs) =
    if n = 0 then Equal else if n = 1 then Compare (ast_opb_dec' (nth 0 xs)) else AltCompare (ast_opb_dec' (nth 0 xs)) -/
def ast_test_dec' : num_tree → test
  | num_tree.Tree n xs =>
    if n = 0 then ast.Equal else if n = 1 then Compare (ast_opb_dec' (nth 0 xs)) else AltCompare (ast_opb_dec' (nth 0 xs))

/- HOL4: ∀n xs.
    closLang_const_part_dec' (Tree n xs) =
    if n = 0 then Con (num_dec' (nth 0 xs)) (list_dec' num_dec' (nth 1 xs))
    else if n = 1 then Int (int_dec' (nth 0 xs))
    else if n = 2 then Str (mlstring_dec' (nth 0 xs))
    else W64 (word64_dec' (nth 0 xs)) -/
def closLang_const_part_dec' : num_tree → const_part
  | num_tree.Tree n xs =>
    if n = 0 then Con (num_dec' (nth 0 xs)) (list_dec' num_dec' (nth 1 xs))
    else
      if n = 1 then const_part.Int (int_dec' (nth 0 xs))
      else if n = 2 then Str (mlstring_dec' (nth 0 xs)) else closLang.W64 (word64_dec' (nth 0 xs))

/- HOL4: ∀n xs.
    closLang_block_op_dec' (Tree n xs) =
    if n = 0 then Cons (num_dec' (nth 0 xs))
    else if n = 1 then ElemAt (num_dec' (nth 0 xs))
    else if n = 2 then TagLenEq (num_dec' (nth 0 xs)) (num_dec' (nth 1 xs))
    else if n = 3 then LenEq (num_dec' (nth 0 xs))
    else if n = 4 then TagEq (num_dec' (nth 0 xs))
    else if n = 5 then LengthBlock
    else if n = 6 then BoolTest (ast_test_dec' (nth 0 xs))
    else if n = 7 then BoolNot
    else if n = 8 then BoundsCheckBlock
    else if n = 9 then ConsExtend (num_dec' (nth 0 xs))
    else if n = 10 then FromList (num_dec' (nth 0 xs))
    else if n = 11 then ListAppend
    else if n = 12 then Constant (closLang_const_dec' (nth 0 xs))
    else if n = 13 then Equal
    else if n = 14 then PolyCompare
    else if n = 15 then PtrEqual
    else if n = 16 then EqualConst (closLang_const_part_dec' (nth 0 xs))
    else Build (list_dec' closLang_const_part_dec' (nth 0 xs)) -/
def closLang_block_op_dec' : num_tree → block_op
  | num_tree.Tree n xs =>
    if n = 0 then closLang.Cons (num_dec' (nth 0 xs))
    else
      if n = 1 then ElemAt (num_dec' (nth 0 xs))
      else
        if n = 2 then TagLenEq (num_dec' (nth 0 xs)) (num_dec' (nth 1 xs))
        else
          if n = 3 then LenEq (num_dec' (nth 0 xs))
          else
            if n = 4 then TagEq (num_dec' (nth 0 xs))
            else
              if n = 5 then LengthBlock
              else
                if n = 6 then BoolTest (ast_test_dec' (nth 0 xs))
                else
                  if n = 7 then BoolNot
                  else
                    if n = 8 then BoundsCheckBlock
                    else
                      if n = 9 then ConsExtend (num_dec' (nth 0 xs))
                      else
                        if n = 10 then FromList (num_dec' (nth 0 xs))
                        else
                          if n = 11 then closLang.ListAppend
                          else
                            if n = 12 then Constant (closLang_const_dec' (nth 0 xs))
                            else
                              if n = 13 then closLang.Equal
                              else
                                if n = 14 then closLang.PolyCompare
                                else
                                  if n = 15 then PtrEqual
                                  else
                                    if n = 16 then EqualConst (closLang_const_part_dec' (nth 0 xs))
                                    else Build (list_dec' closLang_const_part_dec' (nth 0 xs))

/- HOL4: ∀n xs.
    closLang_glob_op_dec' (Tree n xs) =
    if n = 0 then Global (num_dec' (nth 0 xs))
    else if n = 1 then SetGlobal (num_dec' (nth 0 xs))
    else if n = 2 then AllocGlobal
    else if n = 3 then GlobalsPtr
    else SetGlobalsPtr -/
def closLang_glob_op_dec' : num_tree → glob_op
  | num_tree.Tree n xs =>
    if n = 0 then Global (num_dec' (nth 0 xs))
    else
      if n = 1 then SetGlobal (num_dec' (nth 0 xs))
      else if n = 2 then AllocGlobal else if n = 3 then GlobalsPtr else SetGlobalsPtr

/- HOL4: ∀n xs.
    backend_common_smallnum_op_dec' (Tree n xs) =
    if n = 0 then SmallAdd
    else if n = 1 then SmallSub
    else if n = 2 then SmallMult
    else if n = 3 then SmallDiv
    else if n = 4 then SmallMod
    else if n = 5 then SmallLess
    else if n = 6 then SmallLessEq
    else if n = 7 then SmallGreater
    else if n = 8 then SmallGreaterEq
    else SmallEqual -/
def backend_common_smallnum_op_dec' : num_tree → smallnum_op
  | num_tree.Tree n xs =>
    if n = 0 then SmallAdd
    else
      if n = 1 then SmallSub
      else
        if n = 2 then SmallMult
        else
          if n = 3 then SmallDiv
          else
            if n = 4 then SmallMod
            else
              if n = 5 then SmallLess
              else
                if n = 6 then SmallLessEq
                else if n = 7 then SmallGreater else if n = 8 then SmallGreaterEq else SmallEqual

/- HOL4: ∀n xs.
    closLang_int_op_dec' (Tree n xs) =
    if n = 0 then Const (int_dec' (nth 0 xs))
    else if n = 1 then Add
    else if n = 2 then Sub
    else if n = 3 then Mult
    else if n = 4 then Div
    else if n = 5 then Mod
    else if n = 6 then Less
    else if n = 7 then LessEq
    else if n = 8 then Greater
    else if n = 9 then GreaterEq
    else if n = 10 then IsSmallnum (bool_dec' (nth 0 xs))
    else Smallnum (backend_common_smallnum_op_dec' (nth 0 xs)) -/
def closLang_int_op_dec' : num_tree → int_op
  | num_tree.Tree n xs =>
    if n = 0 then Const (int_dec' (nth 0 xs))
    else
      if n = 1 then int_op.Add
      else
        if n = 2 then int_op.Sub
        else
          if n = 3 then Mult
          else
            if n = 4 then int_op.Div
            else
              if n = 5 then int_op.Mod
              else
                if n = 6 then closLang.Less
                else
                  if n = 7 then LessEq
                  else
                    if n = 8 then closLang.Greater
                    else
                      if n = 9 then GreaterEq
                      else
                        if n = 10 then IsSmallnum (bool_dec' (nth 0 xs))
                        else Smallnum (backend_common_smallnum_op_dec' (nth 0 xs))

/- HOL4: ∀n xs.
    closLang_mem_op_dec' (Tree n xs) =
    if n = 0 then Ref
    else if n = 1 then Update
    else if n = 2 then El
    else if n = 3 then Length
    else if n = 4 then LengthByte
    else if n = 5 then RefByte (bool_dec' (nth 0 xs))
    else if n = 6 then RefArray
    else if n = 7 then ScanByte (bool_dec' (nth 0 xs))
    else if n = 8 then DerefByte
    else if n = 9 then UpdateByte
    else if n = 10 then DerefBit
    else if n = 11 then UpdateBit
    else if n = 12 then ConcatByteVec
    else if n = 13 then CopyWord (bool_dec' (nth 0 xs))
    else if n = 14 then CopyByte (bool_dec' (nth 0 xs))
    else if n = 15 then FromListByte
    else if n = 16 then ToListByte
    else if n = 17 then LengthByteVec
    else if n = 18 then DerefByteVec
    else if n = 19 then StringCmp (bool_dec' (nth 0 xs)) (ast_opb_dec' (nth 1 xs))
    else if n = 20 then XorByte
    else if n = 21 then BoundsCheckArray
    else if n = 22 then BoundsCheckBit
    else if n = 23 then BoundsCheckByte (bool_dec' (nth 0 xs))
    else if n = 24 then MutCons (num_dec' (nth 0 xs)) (num_dec' (nth 1 xs))
    else if n = 25 then UpdateCons
    else if n = 26 then FinaliseCons
    else ConfigGC -/
def closLang_mem_op_dec' : num_tree → mem_op
  | num_tree.Tree n xs =>
    if n = 0 then Ref
    else
      if n = 1 then Update
      else
        if n = 2 then El
        else
          if n = 3 then Length
          else
            if n = 4 then LengthByte
            else
              if n = 5 then RefByte (bool_dec' (nth 0 xs))
              else
                if n = 6 then RefArray
                else
                  if n = 7 then ScanByte (bool_dec' (nth 0 xs))
                  else
                    if n = 8 then DerefByte
                    else
                      if n = 9 then UpdateByte
                      else
                        if n = 10 then DerefBit
                        else
                          if n = 11 then UpdateBit
                          else
                            if n = 12 then ConcatByteVec
                            else
                              if n = 13 then CopyWord (bool_dec' (nth 0 xs))
                              else
                                if n = 14 then CopyByte (bool_dec' (nth 0 xs))
                                else
                                  if n = 15 then FromListByte
                                  else
                                    if n = 16 then ToListByte
                                    else
                                      if n = 17 then LengthByteVec
                                      else
                                        if n = 18 then DerefByteVec
                                        else
                                          if n = 19 then StringCmp (bool_dec' (nth 0 xs)) (ast_opb_dec' (nth 1 xs))
                                          else
                                            if n = 20 then XorByte
                                            else
                                              if n = 21 then BoundsCheckArray
                                              else
                                                if n = 22 then BoundsCheckBit
                                                else
                                                  if n = 23 then BoundsCheckByte (bool_dec' (nth 0 xs))
                                                  else
                                                    if n = 24 then MutCons (num_dec' (nth 0 xs)) (num_dec' (nth 1 xs))
                                                    else
                                                      if n = 25 then UpdateCons
                                                      else if n = 26 then FinaliseCons else closLang.ConfigGC

/- HOL4: ∀n xs. ast_shift_dec' (Tree n xs) = if n = 0 then Lsl else if n = 1 then Lsr else if n = 2 then Asr else Ror -/
def ast_shift_dec' : num_tree → shift
  | num_tree.Tree n xs => if n = 0 then Lsl else if n = 1 then Lsr else if n = 2 then Asr else Ror

/- HOL4: ∀n xs. ast_word_size_dec' (Tree n xs) = if n = 0 then W8 else W64 -/
def ast_word_size_dec' : num_tree → word_size
  | num_tree.Tree n xs => if n = 0 then W8 else ast.W64

/- HOL4: ∀n xs.
    backend_common_opw_dec' (Tree n xs) =
    if n = 0 then Andw else if n = 1 then Orw else if n = 2 then Xor else if n = 3 then Add else Sub -/
def backend_common_opw_dec' : num_tree → opw
  | num_tree.Tree n xs =>
    if n = 0 then Andw
    else
      if n = 1 then Orw
      else if n = 2 then backend_common.Xor else if n = 3 then backend_common.Add else backend_common.Sub

/- HOL4: ∀n xs.
    fpSem_fp_bop_dec' (Tree n xs) = if n = 0 then FP_Add else if n = 1 then FP_Sub else if n = 2 then FP_Mul else FP_Div -/
def fpSem_fp_bop_dec' : num_tree → fp_bop
  | num_tree.Tree n xs =>
    if n = 0 then FP_Add else if n = 1 then FP_Sub else if n = 2 then FP_Mul else FP_Div

/- HOL4: ∀n xs.
    fpSem_fp_cmp_dec' (Tree n xs) =
    if n = 0 then FP_Less
    else if n = 1 then FP_LessEqual
    else if n = 2 then FP_Greater
    else if n = 3 then FP_GreaterEqual
    else FP_Equal -/
def fpSem_fp_cmp_dec' : num_tree → fp_cmp_t
  | num_tree.Tree n xs =>
    if n = 0 then FP_Less
    else if n = 1 then FP_LessEqual else if n = 2 then FP_Greater else if n = 3 then FP_GreaterEqual else FP_Equal

/- HOL4: ∀n xs. fpSem_fp_top_dec' (Tree n xs) = FP_Fma -/
def fpSem_fp_top_dec' : num_tree → fp_top
  | num_tree.Tree n xs => FP_Fma

/- HOL4: ∀n xs. fpSem_fp_uop_dec' (Tree n xs) = if n = 0 then FP_Abs else if n = 1 then FP_Neg else FP_Sqrt -/
def fpSem_fp_uop_dec' : num_tree → fp_uop
  | num_tree.Tree n xs => if n = 0 then FP_Abs else if n = 1 then FP_Neg else FP_Sqrt

/- HOL4: ∀n xs.
    closLang_word_op_dec' (Tree n xs) =
    if n = 0 then WordOpw (ast_word_size_dec' (nth 0 xs)) (backend_common_opw_dec' (nth 1 xs))
    else if n = 1 then WordShift (ast_word_size_dec' (nth 0 xs)) (ast_shift_dec' (nth 1 xs)) (num_dec' (nth 2 xs))
    else if n = 2 then WordShiftVar (ast_word_size_dec' (nth 0 xs)) (ast_shift_dec' (nth 1 xs))
    else if n = 3 then WordTest (ast_word_size_dec' (nth 0 xs)) (ast_test_dec' (nth 1 xs))
    else if n = 4 then WordFromInt
    else if n = 5 then WordToInt
    else if n = 6 then WordFromWord (bool_dec' (nth 0 xs))
    else if n = 7 then FP_cmp (fpSem_fp_cmp_dec' (nth 0 xs))
    else if n = 8 then FP_uop (fpSem_fp_uop_dec' (nth 0 xs))
    else if n = 9 then FP_bop (fpSem_fp_bop_dec' (nth 0 xs))
    else FP_top (fpSem_fp_top_dec' (nth 0 xs)) -/
def closLang_word_op_dec' : num_tree → word_op
  | num_tree.Tree n xs =>
    if n = 0 then WordOpw (ast_word_size_dec' (nth 0 xs)) (backend_common_opw_dec' (nth 1 xs))
    else
      if n = 1 then WordShift (ast_word_size_dec' (nth 0 xs)) (ast_shift_dec' (nth 1 xs)) (num_dec' (nth 2 xs))
      else
        if n = 2 then WordShiftVar (ast_word_size_dec' (nth 0 xs)) (ast_shift_dec' (nth 1 xs))
        else
          if n = 3 then WordTest (ast_word_size_dec' (nth 0 xs)) (ast_test_dec' (nth 1 xs))
          else
            if n = 4 then WordFromInt
            else
              if n = 5 then WordToInt
              else
                if n = 6 then WordFromWord (bool_dec' (nth 0 xs))
                else
                  if n = 7 then FP_cmp (fpSem_fp_cmp_dec' (nth 0 xs))
                  else
                    if n = 8 then FP_uop (fpSem_fp_uop_dec' (nth 0 xs))
                    else if n = 9 then FP_bop (fpSem_fp_bop_dec' (nth 0 xs)) else FP_top (fpSem_fp_top_dec' (nth 0 xs))

/- HOL4: ∀n xs.
    closLang_op_dec' (Tree n xs) =
    if n = 0 then Label (num_dec' (nth 0 xs))
    else if n = 1 then FFI (mlstring_dec' (nth 0 xs))
    else if n = 2 then IntOp (closLang_int_op_dec' (nth 0 xs))
    else if n = 3 then WordOp (closLang_word_op_dec' (nth 0 xs))
    else if n = 4 then BlockOp (closLang_block_op_dec' (nth 0 xs))
    else if n = 5 then GlobOp (closLang_glob_op_dec' (nth 0 xs))
    else if n = 6 then MemOp (closLang_mem_op_dec' (nth 0 xs))
    else if n = 7 then Install
    else ThunkOp (ast_thunk_op_dec' (nth 0 xs)) -/
def closLang_op_dec' : num_tree → closLang.op
  | num_tree.Tree n xs =>
    if n = 0 then Label (num_dec' (nth 0 xs))
    else
      if n = 1 then closLang.FFI (mlstring_dec' (nth 0 xs))
      else
        if n = 2 then IntOp (closLang_int_op_dec' (nth 0 xs))
        else
          if n = 3 then WordOp (closLang_word_op_dec' (nth 0 xs))
          else
            if n = 4 then BlockOp (closLang_block_op_dec' (nth 0 xs))
            else
              if n = 5 then GlobOp (closLang_glob_op_dec' (nth 0 xs))
              else
                if n = 6 then MemOp (closLang_mem_op_dec' (nth 0 xs))
                else if n = 7 then Install else closLang.ThunkOp (ast_thunk_op_dec' (nth 0 xs))

/- HOL4: ∀xs n.
    closLang_exp_dec' (Tree n xs) =
    if n = 0 then Var (backend_common_tra_dec' (nth 0 xs)) (num_dec' (nth 1 xs))
    else if n = 1 then
      If (backend_common_tra_dec' (nth 0 xs)) (closLang_exp_dec' (nth 1 xs)) (closLang_exp_dec' (nth 2 xs))
        (closLang_exp_dec' (nth 3 xs))
    else if n = 2 then
      Let (backend_common_tra_dec' (nth 0 xs)) (list_dec' closLang_exp_dec' (nth 1 xs)) (closLang_exp_dec' (nth 2 xs))
    else if n = 3 then Raise (backend_common_tra_dec' (nth 0 xs)) (closLang_exp_dec' (nth 1 xs))
    else if n = 4 then
      Handle (backend_common_tra_dec' (nth 0 xs)) (closLang_exp_dec' (nth 1 xs)) (closLang_exp_dec' (nth 2 xs))
    else if n = 5 then Tick (backend_common_tra_dec' (nth 0 xs)) (closLang_exp_dec' (nth 1 xs))
    else if n = 6 then
      Call (backend_common_tra_dec' (nth 0 xs)) (num_dec' (nth 1 xs)) (num_dec' (nth 2 xs))
        (list_dec' closLang_exp_dec' (nth 3 xs))
    else if n = 7 then
      App (backend_common_tra_dec' (nth 0 xs)) (option_dec' num_dec' (nth 1 xs)) (closLang_exp_dec' (nth 2 xs))
        (list_dec' closLang_exp_dec' (nth 3 xs))
    else if n = 8 then
      Fn (mlstring_dec' (nth 0 xs)) (option_dec' num_dec' (nth 1 xs)) (option_dec' (list_dec' num_dec') (nth 2 xs))
        (num_dec' (nth 3 xs)) (closLang_exp_dec' (nth 4 xs))
    else if n = 9 then
      Letrec (list_dec' mlstring_dec' (nth 0 xs)) (option_dec' num_dec' (nth 1 xs))
        (option_dec' (list_dec' num_dec') (nth 2 xs)) (list_dec' (pair_dec' num_dec' closLang_exp_dec') (nth 3 xs))
        (closLang_exp_dec' (nth 4 xs))
    else Op (backend_common_tra_dec' (nth 0 xs)) (closLang_op_dec' (nth 1 xs)) (list_dec' closLang_exp_dec' (nth 2 xs)) -/
def closLang_exp_dec' : num_tree → closLang.exp
  | num_tree.Tree n xs =>
    if n = 0 then closLang.Var (backend_common_tra_dec' (nth 0 xs)) (num_dec' (nth 1 xs))
    else
      if n = 1 then
        closLang.If (backend_common_tra_dec' (nth 0 xs)) (closLang_exp_dec' (nth 1 xs)) (closLang_exp_dec' (nth 2 xs))
          (closLang_exp_dec' (nth 3 xs))
      else
        if n = 2 then
          closLang.Let (backend_common_tra_dec' (nth 0 xs)) (list_dec' closLang_exp_dec' (nth 1 xs))
            (closLang_exp_dec' (nth 2 xs))
        else
          if n = 3 then closLang.Raise (backend_common_tra_dec' (nth 0 xs)) (closLang_exp_dec' (nth 1 xs))
          else
            if n = 4 then
              closLang.Handle (backend_common_tra_dec' (nth 0 xs)) (closLang_exp_dec' (nth 1 xs))
                (closLang_exp_dec' (nth 2 xs))
            else
              if n = 5 then closLang.Tick (backend_common_tra_dec' (nth 0 xs)) (closLang_exp_dec' (nth 1 xs))
              else
                if n = 6 then
                  closLang.Call (backend_common_tra_dec' (nth 0 xs)) (num_dec' (nth 1 xs)) (num_dec' (nth 2 xs))
                    (list_dec' closLang_exp_dec' (nth 3 xs))
                else
                  if n = 7 then
                    App (backend_common_tra_dec' (nth 0 xs)) (option_dec' num_dec' (nth 1 xs))
                      (closLang_exp_dec' (nth 2 xs)) (list_dec' closLang_exp_dec' (nth 3 xs))
                  else
                    if n = 8 then
                      Fn (mlstring_dec' (nth 0 xs)) (option_dec' num_dec' (nth 1 xs))
                        (option_dec' (list_dec' num_dec') (nth 2 xs)) (num_dec' (nth 3 xs)) (closLang_exp_dec' (nth 4 xs))
                    else
                      if n = 9 then
                        Letrec (list_dec' mlstring_dec' (nth 0 xs)) (option_dec' num_dec' (nth 1 xs))
                          (option_dec' (list_dec' num_dec') (nth 2 xs))
                          (list_dec' (pair_dec' num_dec' closLang_exp_dec') (nth 3 xs)) (closLang_exp_dec' (nth 4 xs))
                      else
                        closLang.Op (backend_common_tra_dec' (nth 0 xs)) (closLang_op_dec' (nth 1 xs))
                          (list_dec' closLang_exp_dec' (nth 2 xs))
  termination_by x => sizeOf x
  decreasing_by all_goals hol_decreasing

/- HOL4: (∀v0. bvl_exp_enc' (Var v0) = Tree 0 [num_enc' v0]) ∧
  (∀v2 v1 v0. bvl_exp_enc' (If v0 v1 v2) = Tree 1 [bvl_exp_enc' v0; bvl_exp_enc' v1; bvl_exp_enc' v2]) ∧
  (∀v1 v0. bvl_exp_enc' (Let v0 v1) = Tree 2 [list_enc' bvl_exp_enc' v0; bvl_exp_enc' v1]) ∧
  (∀v0. bvl_exp_enc' (Raise v0) = Tree 3 [bvl_exp_enc' v0]) ∧
  (∀v1 v0. bvl_exp_enc' (Handle v0 v1) = Tree 4 [bvl_exp_enc' v0; bvl_exp_enc' v1]) ∧
  (∀v0. bvl_exp_enc' (Tick v0) = Tree 5 [bvl_exp_enc' v0]) ∧
  (∀v2 v1 v0. bvl_exp_enc' (Call v0 v1 v2) = Tree 6 [num_enc' v0; option_enc' num_enc' v1; list_enc' bvl_exp_enc' v2]) ∧
  (∀v1 v0. bvl_exp_enc' (Force v0 v1) = Tree 7 [num_enc' v0; num_enc' v1]) ∧
  ∀v1 v0. bvl_exp_enc' (Op v0 v1) = Tree 8 [closLang_op_enc' v0; list_enc' bvl_exp_enc' v1] -/
def bvl_exp_enc' : bvl.exp → num_tree
  | bvl.Var v0 => num_tree.Tree 0 [num_enc' v0]
  | bvl.If v0 v1 v2 => num_tree.Tree 1 [bvl_exp_enc' v0, bvl_exp_enc' v1, bvl_exp_enc' v2]
  | bvl.Let v0 v1 => num_tree.Tree 2 [list_enc' bvl_exp_enc' v0, bvl_exp_enc' v1]
  | bvl.Raise v0 => num_tree.Tree 3 [bvl_exp_enc' v0]
  | bvl.Handle v0 v1 => num_tree.Tree 4 [bvl_exp_enc' v0, bvl_exp_enc' v1]
  | bvl.Tick v0 => num_tree.Tree 5 [bvl_exp_enc' v0]
  | bvl.Call v0 v1 v2 => num_tree.Tree 6 [num_enc' v0, option_enc' num_enc' v1, list_enc' bvl_exp_enc' v2]
  | bvl.Force v0 v1 => num_tree.Tree 7 [num_enc' v0, num_enc' v1]
  | bvl.Op v0 v1 => num_tree.Tree 8 [closLang_op_enc' v0, list_enc' bvl_exp_enc' v1]

/- HOL4: ∀xs n.
    bvl_exp_dec' (Tree n xs) =
    if n = 0 then Var (num_dec' (nth 0 xs))
    else if n = 1 then If (bvl_exp_dec' (nth 0 xs)) (bvl_exp_dec' (nth 1 xs)) (bvl_exp_dec' (nth 2 xs))
    else if n = 2 then Let (list_dec' bvl_exp_dec' (nth 0 xs)) (bvl_exp_dec' (nth 1 xs))
    else if n = 3 then Raise (bvl_exp_dec' (nth 0 xs))
    else if n = 4 then Handle (bvl_exp_dec' (nth 0 xs)) (bvl_exp_dec' (nth 1 xs))
    else if n = 5 then Tick (bvl_exp_dec' (nth 0 xs))
    else if n = 6 then Call (num_dec' (nth 0 xs)) (option_dec' num_dec' (nth 1 xs)) (list_dec' bvl_exp_dec' (nth 2 xs))
    else if n = 7 then Force (num_dec' (nth 0 xs)) (num_dec' (nth 1 xs))
    else Op (closLang_op_dec' (nth 0 xs)) (list_dec' bvl_exp_dec' (nth 1 xs)) -/
def bvl_exp_dec' : num_tree → bvl.exp
  | num_tree.Tree n xs =>
    if n = 0 then bvl.Var (num_dec' (nth 0 xs))
    else
      if n = 1 then bvl.If (bvl_exp_dec' (nth 0 xs)) (bvl_exp_dec' (nth 1 xs)) (bvl_exp_dec' (nth 2 xs))
      else
        if n = 2 then bvl.Let (list_dec' bvl_exp_dec' (nth 0 xs)) (bvl_exp_dec' (nth 1 xs))
        else
          if n = 3 then bvl.Raise (bvl_exp_dec' (nth 0 xs))
          else
            if n = 4 then bvl.Handle (bvl_exp_dec' (nth 0 xs)) (bvl_exp_dec' (nth 1 xs))
            else
              if n = 5 then bvl.Tick (bvl_exp_dec' (nth 0 xs))
              else
                if n = 6 then
                  bvl.Call (num_dec' (nth 0 xs)) (option_dec' num_dec' (nth 1 xs)) (list_dec' bvl_exp_dec' (nth 2 xs))
                else
                  if n = 7 then bvl.Force (num_dec' (nth 0 xs)) (num_dec' (nth 1 xs))
                  else bvl.Op (closLang_op_dec' (nth 0 xs)) (list_dec' bvl_exp_dec' (nth 1 xs))
  termination_by x => sizeOf x
  decreasing_by all_goals hol_decreasing

/- HOL4: (∀v0. bvi_exp_enc' (Var v0) = Tree 0 [num_enc' v0]) ∧
  (∀v2 v1 v0. bvi_exp_enc' (If v0 v1 v2) = Tree 1 [bvi_exp_enc' v0; bvi_exp_enc' v1; bvi_exp_enc' v2]) ∧
  (∀v1 v0. bvi_exp_enc' (Let v0 v1) = Tree 2 [list_enc' bvi_exp_enc' v0; bvi_exp_enc' v1]) ∧
  (∀v0. bvi_exp_enc' (Raise v0) = Tree 3 [bvi_exp_enc' v0]) ∧ (∀v0. bvi_exp_enc' (Tick v0) = Tree 4 [bvi_exp_enc' v0]) ∧
  (∀v3 v2 v1 v0.
     bvi_exp_enc' (Call v0 v1 v2 v3) =
     Tree 5 [num_enc' v0; option_enc' num_enc' v1; list_enc' bvi_exp_enc' v2; option_enc' bvi_exp_enc' v3]) ∧
  (∀v1 v0. bvi_exp_enc' (Force v0 v1) = Tree 6 [num_enc' v0; num_enc' v1]) ∧
  (∀v1 v0. bvi_exp_enc' (Op v0 v1) = Tree 7 [closLang_op_enc' v0; list_enc' bvi_exp_enc' v1]) ∧
  (∀v4 v3 v2 v1 v0.
     bvi_exp_enc' (LetCall v0 v1 v2 v3 v4) =
     Tree 8 [num_enc' v0; num_enc' v1; num_enc' v2; list_enc' bvi_exp_enc' v3; bvi_exp_enc' v4]) ∧
  ∀v0. bvi_exp_enc' (Return v0) = Tree 9 [list_enc' bvi_exp_enc' v0] -/
def bvi_exp_enc' : bvi.exp → num_tree
  | bvi.Var v0 => num_tree.Tree 0 [num_enc' v0]
  | bvi.If v0 v1 v2 => num_tree.Tree 1 [bvi_exp_enc' v0, bvi_exp_enc' v1, bvi_exp_enc' v2]
  | bvi.Let v0 v1 => num_tree.Tree 2 [list_enc' bvi_exp_enc' v0, bvi_exp_enc' v1]
  | bvi.Raise v0 => num_tree.Tree 3 [bvi_exp_enc' v0]
  | bvi.Tick v0 => num_tree.Tree 4 [bvi_exp_enc' v0]
  | bvi.Call v0 v1 v2 v3 =>
    num_tree.Tree 5 [num_enc' v0, option_enc' num_enc' v1, list_enc' bvi_exp_enc' v2, option_enc' bvi_exp_enc' v3]
  | bvi.Force v0 v1 => num_tree.Tree 6 [num_enc' v0, num_enc' v1]
  | bvi.Op v0 v1 => num_tree.Tree 7 [closLang_op_enc' v0, list_enc' bvi_exp_enc' v1]
  | LetCall v0 v1 v2 v3 v4 =>
    num_tree.Tree 8 [num_enc' v0, num_enc' v1, num_enc' v2, list_enc' bvi_exp_enc' v3, bvi_exp_enc' v4]
  | Return v0 => num_tree.Tree 9 [list_enc' bvi_exp_enc' v0]
  termination_by x => sizeOf x
  decreasing_by all_goals hol_decreasing

/- HOL4: ∀xs n.
    bvi_exp_dec' (Tree n xs) =
    if n = 0 then Var (num_dec' (nth 0 xs))
    else if n = 1 then If (bvi_exp_dec' (nth 0 xs)) (bvi_exp_dec' (nth 1 xs)) (bvi_exp_dec' (nth 2 xs))
    else if n = 2 then Let (list_dec' bvi_exp_dec' (nth 0 xs)) (bvi_exp_dec' (nth 1 xs))
    else if n = 3 then Raise (bvi_exp_dec' (nth 0 xs))
    else if n = 4 then Tick (bvi_exp_dec' (nth 0 xs))
    else if n = 5 then
      Call (num_dec' (nth 0 xs)) (option_dec' num_dec' (nth 1 xs)) (list_dec' bvi_exp_dec' (nth 2 xs))
        (option_dec' bvi_exp_dec' (nth 3 xs))
    else if n = 6 then Force (num_dec' (nth 0 xs)) (num_dec' (nth 1 xs))
    else if n = 7 then Op (closLang_op_dec' (nth 0 xs)) (list_dec' bvi_exp_dec' (nth 1 xs))
    else if n = 8 then
      LetCall (num_dec' (nth 0 xs)) (num_dec' (nth 1 xs)) (num_dec' (nth 2 xs)) (list_dec' bvi_exp_dec' (nth 3 xs))
        (bvi_exp_dec' (nth 4 xs))
    else Return (list_dec' bvi_exp_dec' (nth 0 xs)) -/
def bvi_exp_dec' : num_tree → bvi.exp
  | num_tree.Tree n xs =>
    if n = 0 then bvi.Var (num_dec' (nth 0 xs))
    else
      if n = 1 then bvi.If (bvi_exp_dec' (nth 0 xs)) (bvi_exp_dec' (nth 1 xs)) (bvi_exp_dec' (nth 2 xs))
      else
        if n = 2 then bvi.Let (list_dec' bvi_exp_dec' (nth 0 xs)) (bvi_exp_dec' (nth 1 xs))
        else
          if n = 3 then bvi.Raise (bvi_exp_dec' (nth 0 xs))
          else
            if n = 4 then bvi.Tick (bvi_exp_dec' (nth 0 xs))
            else
              if n = 5 then
                bvi.Call (num_dec' (nth 0 xs)) (option_dec' num_dec' (nth 1 xs)) (list_dec' bvi_exp_dec' (nth 2 xs))
                  (option_dec' bvi_exp_dec' (nth 3 xs))
              else
                if n = 6 then bvi.Force (num_dec' (nth 0 xs)) (num_dec' (nth 1 xs))
                else
                  if n = 7 then bvi.Op (closLang_op_dec' (nth 0 xs)) (list_dec' bvi_exp_dec' (nth 1 xs))
                  else
                    if n = 8 then
                      LetCall (num_dec' (nth 0 xs)) (num_dec' (nth 1 xs)) (num_dec' (nth 2 xs))
                        (list_dec' bvi_exp_dec' (nth 3 xs)) (bvi_exp_dec' (nth 4 xs))
                    else Return (list_dec' bvi_exp_dec' (nth 0 xs))
  termination_by x => sizeOf x
  decreasing_by all_goals hol_decreasing

/- HOL4: (∀v1 v0. clos_known_val_approx_enc' (ClosNoInline v0 v1) = Tree 0 [num_enc' v0; num_enc' v1]) ∧
  (∀v3 v2 v1 v0.
     clos_known_val_approx_enc' (Clos v0 v1 v2 v3) =
     Tree 1 [num_enc' v0; num_enc' v1; closLang_exp_enc' v2; num_enc' v3]) ∧
  (∀v1 v0. clos_known_val_approx_enc' (Tuple v0 v1) = Tree 2 [num_enc' v0; list_enc' clos_known_val_approx_enc' v1]) ∧
  (∀v0. clos_known_val_approx_enc' (Int v0) = Tree 3 [int_enc' v0]) ∧ clos_known_val_approx_enc' Other = Tree 4 [] ∧
  clos_known_val_approx_enc' Impossible = Tree 5 [] -/
def clos_known_val_approx_enc' : val_approx → num_tree
  | ClosNoInline v0 v1 => num_tree.Tree 0 [num_enc' v0, num_enc' v1]
  | Clos v0 v1 v2 v3 => num_tree.Tree 1 [num_enc' v0, num_enc' v1, closLang_exp_enc' v2, num_enc' v3]
  | Tuple v0 v1 => num_tree.Tree 2 [num_enc' v0, list_enc' clos_known_val_approx_enc' v1]
  | val_approx.Int v0 => num_tree.Tree 3 [int_enc' v0]
  | Other => num_tree.Tree 4 []
  | Impossible => num_tree.Tree 5 []

/- HOL4: ∀xs n.
    clos_known_val_approx_dec' (Tree n xs) =
    if n = 0 then ClosNoInline (num_dec' (nth 0 xs)) (num_dec' (nth 1 xs))
    else if n = 1 then
      Clos (num_dec' (nth 0 xs)) (num_dec' (nth 1 xs)) (closLang_exp_dec' (nth 2 xs)) (num_dec' (nth 3 xs))
    else if n = 2 then Tuple (num_dec' (nth 0 xs)) (list_dec' clos_known_val_approx_dec' (nth 1 xs))
    else if n = 3 then Int (int_dec' (nth 0 xs))
    else if n = 4 then Other
    else Impossible -/
def clos_known_val_approx_dec' : num_tree → val_approx
  | num_tree.Tree n xs =>
    if n = 0 then ClosNoInline (num_dec' (nth 0 xs)) (num_dec' (nth 1 xs))
    else
      if n = 1 then Clos (num_dec' (nth 0 xs)) (num_dec' (nth 1 xs)) (closLang_exp_dec' (nth 2 xs)) (num_dec' (nth 3 xs))
      else
        if n = 2 then Tuple (num_dec' (nth 0 xs)) (list_dec' clos_known_val_approx_dec' (nth 1 xs))
        else if n = 3 then val_approx.Int (int_dec' (nth 0 xs)) else if n = 4 then Other else Impossible
  termination_by x => sizeOf x
  decreasing_by all_goals hol_decreasing

/- HOL4: bvi_exp_dec = (bvi_exp_dec' ## I) ∘ num_tree_dec -/
def bvi_exp_dec : List Nat → bvi.exp × List Nat := PAIR_MAP bvi_exp_dec' I ∘ num_tree_dec

/- HOL4: bvl_exp_dec = (bvl_exp_dec' ## I) ∘ num_tree_dec -/
def bvl_exp_dec : List Nat → bvl.exp × List Nat := PAIR_MAP bvl_exp_dec' I ∘ num_tree_dec

/- HOL4: bvl_to_bvi_config_dec x =
  ((λ(p1,p1',p1'',p1'³',p1'⁴',p1'⁵',p1'⁶',p1'⁷',p1'⁸',p2). config p1 p1' p1'' p1'³' p1'⁴' p1'⁵' p1'⁶' p1'⁷' p1'⁸' p2) ##
   I)
    (prod_dec num_dec
       (prod_dec num_dec
          (prod_dec bool_dec
             (prod_dec num_dec
                (prod_dec num_dec
                   (prod_dec num_dec
                      (prod_dec bool_dec
                         (prod_dec bool_dec
                            (prod_dec (spt_dec (prod_dec num_dec bvl_exp_dec)) (spt_dec (prod_dec num_dec bvi_exp_dec))))))))))
       x) -/
def bvl_to_bvi_config_dec (x : List Nat) : bvl_to_bvi.config × List Nat :=
  PAIR_MAP
    (fun (p1, (p1', (p1'', (p1''', (p1'''', (p1''''', (p1'''''', (p1''''''', (p1'''''''', p2))))))))) =>
      bvl_to_bvi.recordtype.config p1 p1' p1'' p1''' p1'''' p1''''' p1'''''' p1''''''' p1'''''''' p2)
    I
    (prod_dec num_dec
      (prod_dec num_dec
        (prod_dec bool_dec
          (prod_dec num_dec
            (prod_dec num_dec
              (prod_dec num_dec
                (prod_dec bool_dec
                  (prod_dec bool_dec
                    (prod_dec (spt_dec (prod_dec num_dec bvl_exp_dec)) (spt_dec (prod_dec num_dec bvi_exp_dec))))))))))
      x)

/- HOL4: closLang_exp_dec = (closLang_exp_dec' ## I) ∘ num_tree_dec -/
def closLang_exp_dec : List Nat → closLang.exp × List Nat := PAIR_MAP closLang_exp_dec' I ∘ num_tree_dec

/- HOL4: clos_known_val_approx_dec = (clos_known_val_approx_dec' ## I) ∘ num_tree_dec -/
def clos_known_val_approx_dec : List Nat → val_approx × List Nat :=
  PAIR_MAP clos_known_val_approx_dec' I ∘ num_tree_dec

/- HOL4: clos_known_config_dec x =
  ((λ(p1,p1',p1'',p2). config p1 p1' p1'' p2) ## I)
    (prod_dec num_dec (prod_dec num_dec (prod_dec num_dec (spt_dec clos_known_val_approx_dec))) x) -/
def clos_known_config_dec (x : List Nat) : clos_known.config × List Nat :=
  PAIR_MAP
    (fun (p1, (p1', (p1'', p2))) =>
      { inline_max_body_size := p1, inline_factor := p1', initial_inline_factor := p1'', val_approx_spt := p2 })
    I (prod_dec num_dec (prod_dec num_dec (prod_dec num_dec (spt_dec clos_known_val_approx_dec))) x)

/- HOL4: clos_to_bvl_config_dec x =
  ((λ(p1,p1',p1'',p1'³',p1'⁴',(p1'⁵',p2),p2'). config p1 p1' p1'' p1'³' p1'⁴' (p1'⁵',p2) p2') ## I)
    (prod_dec num_dec
       (prod_dec num_dec
          (prod_dec bool_dec
             (prod_dec (option_dec clos_known_config_dec)
                (prod_dec bool_dec
                   (prod_dec
                      (prod_dec (spt_dec unit_dec) (list_dec (prod_dec num_dec (prod_dec num_dec closLang_exp_dec))))
                      num_dec))))) x) -/
def clos_to_bvl_config_dec (x : List Nat) : clos_to_bvl.config × List Nat :=
  PAIR_MAP
    (fun (p1, (p1', (p1'', (p1''', (p1'''', ((p1''''', p2), p2')))))) =>
      {
        next_loc := p1, start := p1', do_mti := p1'', known_conf := p1''', do_call := p1'''',
        call_state := (p1''''', p2), max_app := p2' })
    I
    (prod_dec num_dec
      (prod_dec num_dec
        (prod_dec bool_dec
          (prod_dec (option_dec clos_known_config_dec)
            (prod_dec bool_dec
              (prod_dec (prod_dec (spt_dec unit_dec) (list_dec (prod_dec num_dec (prod_dec num_dec closLang_exp_dec))))
                num_dec)))))
      x)

/- HOL4: ∀n xs. asm_arch_width_dec' (Tree n xs) = if n = 0 then Arch32 else Arch64 -/
def asm_arch_width_dec' : num_tree → arch_width
  | num_tree.Tree n xs => if n = 0 then Arch32 else Arch64

/- HOL4: asm_arch_width_dec = (asm_arch_width_dec' ## I) ∘ num_tree_dec -/
def asm_arch_width_dec : List Nat → arch_width × List Nat := PAIR_MAP asm_arch_width_dec' I ∘ num_tree_dec

/- HOL4: ∀n xs.
    data_to_word_gc_kind_dec' (Tree n xs) =
    if n = 0 then None else if n = 1 then Simple else Generational (list_dec' num_dec' (nth 0 xs)) -/
def data_to_word_gc_kind_dec' : num_tree → gc_kind
  | num_tree.Tree n xs =>
    if n = 0 then data_to_word.None else if n = 1 then Simple else Generational (list_dec' num_dec' (nth 0 xs))

/- HOL4: data_to_word_gc_kind_dec = (data_to_word_gc_kind_dec' ## I) ∘ num_tree_dec -/
def data_to_word_gc_kind_dec : List Nat → gc_kind × List Nat :=
  PAIR_MAP data_to_word_gc_kind_dec' I ∘ num_tree_dec

/- HOL4: data_to_word_config_dec x =
  ((λ(p1,p1',p1'',p1'³',p1'⁴',p1'⁵',p1'⁶',p1'⁷',p1'⁸',p1'⁹',p1'¹⁰',p1'¹¹',p1'¹²',p2).
      config p1 p1' p1'' p1'³' p1'⁴' p1'⁵' p1'⁶' p1'⁷' p1'⁸' p1'⁹' p1'¹⁰' p1'¹¹' p1'¹²' p2) ## I)
    (prod_dec num_dec
       (prod_dec num_dec
          (prod_dec num_dec
             (prod_dec num_dec
                (prod_dec asm_arch_width_dec
                   (prod_dec bool_dec
                      (prod_dec bool_dec
                         (prod_dec bool_dec
                            (prod_dec bool_dec
                               (prod_dec bool_dec
                                  (prod_dec bool_dec (prod_dec bool_dec (prod_dec bool_dec data_to_word_gc_kind_dec))))))))))))
       x) -/
def data_to_word_config_dec (x : List Nat) : data_to_word.config × List Nat :=
  PAIR_MAP
    (fun
        (p1,
          (p1',
            (p1'',
              (p1''',
                (p1'''',
                  (p1''''',
                    (p1'''''',
                      (p1''''''',
                        (p1'''''''', (p1''''''''', (p1'''''''''', (p1''''''''''', (p1'''''''''''', p2))))))))))))) =>
      {
        tag_bits := p1, len_bits := p1', pad_bits := p1'', len_size := p1''', arch_width := p1'''', has_div := p1''''',
        has_longdiv := p1'''''', has_imul := p1''''''', has_idiv := p1'''''''', has_fp_ops := p1''''''''',
        has_fp_tern := p1'''''''''', be := p1''''''''''', call_empty_ffi := p1'''''''''''', gc_kind := p2 })
    I
    (prod_dec num_dec
      (prod_dec num_dec
        (prod_dec num_dec
          (prod_dec num_dec
            (prod_dec asm_arch_width_dec
              (prod_dec bool_dec
                (prod_dec bool_dec
                  (prod_dec bool_dec
                    (prod_dec bool_dec
                      (prod_dec bool_dec
                        (prod_dec bool_dec (prod_dec bool_dec (prod_dec bool_dec data_to_word_gc_kind_dec))))))))))))
      x)

/- HOL4: ∀n xs. ffi_shmem_op_dec' (Tree n xs) = if n = 0 then MappedRead else MappedWrite -/
def ffi_shmem_op_dec' : num_tree → shmem_op
  | num_tree.Tree n xs => if n = 0 then MappedRead else MappedWrite

/- HOL4: ∀n xs.
    ffi_ffiname_dec' (Tree n xs) =
    if n = 0 then ExtCall (mlstring_dec' (nth 0 xs)) else SharedMem (ffi_shmem_op_dec' (nth 0 xs)) -/
def ffi_ffiname_dec' : num_tree → ffiname
  | num_tree.Tree n xs =>
    if n = 0 then ExtCall (mlstring_dec' (nth 0 xs)) else SharedMem (ffi_shmem_op_dec' (nth 0 xs))

/- HOL4: ffi_ffiname_dec = (ffi_ffiname_dec' ## I) ∘ num_tree_dec -/
def ffi_ffiname_dec : List Nat → ffiname × List Nat := PAIR_MAP ffi_ffiname_dec' I ∘ num_tree_dec

/- HOL4: lab_to_target_shmem_info_num_dec x =
  ((λ(p1,p1',p1'',p1'³',p1'⁴',p2). shmem_info_num p1 p1' p1'' p1'³' p1'⁴' p2) ## I)
    (prod_dec num_dec (prod_dec word_dec (prod_dec num_dec (prod_dec int_dec (prod_dec num_dec num_dec)))) x) -/
def lab_to_target_shmem_info_num_dec (x : List Nat) : shmem_info_num × List Nat :=
  PAIR_MAP
    (fun (p1, (p1', (p1'', (p1''', (p1'''', p2))))) =>
      { entry_pc := p1, nbytes := p1', addr_reg := p1'', addr_off := p1''', reg := p1'''', exit_pc := p2 })
    I (prod_dec num_dec (prod_dec word_dec (prod_dec num_dec (prod_dec int_dec (prod_dec num_dec num_dec)))) x)

/- HOL4: lab_to_target_config_dec x =
  ((λ(p1,p1',p1'',p1'³',p1'⁴',p1'⁵',p2). config p1 p1' p1'' p1'³' p1'⁴' p1'⁵' p2) ## I)
    (prod_dec (spt_dec (spt_dec num_dec))
       (prod_dec (list_dec (prod_dec mlstring_dec (prod_dec num_dec num_dec)))
          (prod_dec num_dec
             (prod_dec num_dec
                (prod_dec (option_dec (list_dec ffi_ffiname_dec))
                   (prod_dec (list_dec lab_to_target_shmem_info_num_dec) num_dec))))) x) -/
def lab_to_target_config_dec (x : List Nat) : lab_to_target.config × List Nat :=
  PAIR_MAP
    (fun (p1, (p1', (p1'', (p1''', (p1'''', (p1''''', p2)))))) =>
      {
        labels := p1, sec_pos_len := p1', pos := p1'', init_clock := p1''', ffi_names := p1'''', shmem_extra := p1''''',
        hash_size := p2 })
    I
    (prod_dec (spt_dec (spt_dec num_dec))
      (prod_dec (list_dec (prod_dec num_list_enc_dec.mlstring_dec (prod_dec num_dec num_dec)))
        (prod_dec num_dec
          (prod_dec num_dec
            (prod_dec (option_dec (list_dec ffi_ffiname_dec))
              (prod_dec (list_dec lab_to_target_shmem_info_num_dec) num_dec)))))
      x)

/- HOL4: ∀n xs. presLang_tap_config_dec' (Tree n xs) = tap_config (bool_dec' (nth 0 xs)) -/
def presLang_tap_config_dec' : num_tree → tap_config
  | num_tree.Tree n xs => { explore_flag := bool_dec' (nth 0 xs) }

/- HOL4: presLang_tap_config_dec = (presLang_tap_config_dec' ## I) ∘ num_tree_dec -/
def presLang_tap_config_dec : List Nat → tap_config × List Nat :=
  PAIR_MAP presLang_tap_config_dec' I ∘ num_tree_dec

/- HOL4: flat_pattern_config_dec x = ((λy. config y) ## I) (num_dec x) -/
def flat_pattern_config_dec (x : List Nat) : flat_pattern.config × List Nat :=
  PAIR_MAP (fun y => { pat_heuristic := y }) I (num_dec x)

/- HOL4: ∀n xs.
    ast_lit_dec' (Tree n xs) =
    if n = 0 then IntLit (int_dec' (nth 0 xs))
    else if n = 1 then Char (chr_dec' (nth 0 xs))
    else if n = 2 then StrLit (mlstring_dec' (nth 0 xs))
    else if n = 3 then Word8 (word8_dec' (nth 0 xs))
    else if n = 4 then Word64 (word64_dec' (nth 0 xs))
    else Float64 (word64_dec' (nth 0 xs)) -/
def ast_lit_dec' : num_tree → ast.lit
  | num_tree.Tree n xs =>
    if n = 0 then IntLit (int_dec' (nth 0 xs))
    else
      if n = 1 then ast.Char (chr_dec' (nth 0 xs))
      else
        if n = 2 then StrLit (mlstring_dec' (nth 0 xs))
        else
          if n = 3 then Word8 (word8_dec' (nth 0 xs))
          else if n = 4 then Word64 (word64_dec' (nth 0 xs)) else Float64 (word64_dec' (nth 0 xs))

/- HOL4: ∀n xs. ast_div_round_dec' (Tree n xs) = if n = 0 then TowardsZero else RoundDown -/
def ast_div_round_dec' : num_tree → div_round
  | num_tree.Tree n xs => if n = 0 then TowardsZero else RoundDown

/- HOL4: ∀n xs.
    ast_arith_dec' (Tree n xs) =
    if n = 0 then Add
    else if n = 1 then Sub
    else if n = 2 then Mul
    else if n = 3 then Div (ast_div_round_dec' (nth 0 xs))
    else if n = 4 then Mod (ast_div_round_dec' (nth 0 xs))
    else if n = 5 then Neg
    else if n = 6 then And
    else if n = 7 then Xor
    else if n = 8 then Or
    else if n = 9 then Not
    else if n = 10 then Absolute
    else if n = 11 then Sqrt
    else if n = 12 then FMA
    else Shift (ast_shift_dec' (nth 0 xs)) -/
def ast_arith_dec' : num_tree → arith
  | num_tree.Tree n xs =>
    if n = 0 then ast.Add
    else
      if n = 1 then ast.Sub
      else
        if n = 2 then ast.Mul
        else
          if n = 3 then ast.Div (ast_div_round_dec' (nth 0 xs))
          else
            if n = 4 then ast.Mod (ast_div_round_dec' (nth 0 xs))
            else
              if n = 5 then ast.Neg
              else
                if n = 6 then ast.And
                else
                  if n = 7 then ast.Xor
                  else
                    if n = 8 then ast.Or
                    else
                      if n = 9 then ast.Not
                      else
                        if n = 10 then Absolute
                        else if n = 11 then Sqrt else if n = 12 then FMA else Shift (ast_shift_dec' (nth 0 xs))

/- HOL4: ∀n xs.
    ast_prim_type_dec' (Tree n xs) =
    if n = 0 then BoolT
    else if n = 1 then IntT
    else if n = 2 then CharT
    else if n = 3 then StrT
    else if n = 4 then WordT (ast_word_size_dec' (nth 0 xs))
    else Float64T -/
def ast_prim_type_dec' : num_tree → prim_type
  | num_tree.Tree n xs =>
    if n = 0 then BoolT
    else
      if n = 1 then IntT
      else
        if n = 2 then CharT else if n = 3 then StrT else if n = 4 then WordT (ast_word_size_dec' (nth 0 xs)) else Float64T

/- HOL4: ∀n xs.
    ast_op_dec' (Tree n xs) =
    if n = 0 then Arith (ast_arith_dec' (nth 0 xs)) (ast_prim_type_dec' (nth 1 xs))
    else if n = 1 then UnsafeIndexArith (ast_arith_dec' (nth 0 xs))
    else if n = 2 then UnsafeIndexTest (ast_test_dec' (nth 0 xs))
    else if n = 3 then FromTo (ast_prim_type_dec' (nth 0 xs)) (ast_prim_type_dec' (nth 1 xs))
    else if n = 4 then Equality
    else if n = 5 then PolyCompare
    else if n = 6 then PtrEq
    else if n = 7 then Test (ast_test_dec' (nth 0 xs)) (ast_prim_type_dec' (nth 1 xs))
    else if n = 8 then Opapp
    else if n = 9 then Opassign
    else if n = 10 then Opref
    else if n = 11 then Opderef
    else if n = 12 then Aw8alloc
    else if n = 13 then Aw8sub
    else if n = 14 then Aw8length
    else if n = 15 then Aw8ScanEq
    else if n = 16 then Aw8ScanNeq
    else if n = 17 then Aw8update
    else if n = 18 then Aw8subBit
    else if n = 19 then Aw8updateBit
    else if n = 20 then CopyStrStr
    else if n = 21 then CopyStrAw8
    else if n = 22 then CopyAw8Str
    else if n = 23 then CopyAw8Aw8
    else if n = 24 then CopyVecVec
    else if n = 25 then CopyVecArr
    else if n = 26 then CopyArrVec
    else if n = 27 then CopyArrArr
    else if n = 28 then XorAw8Str_unsafe
    else if n = 29 then Implode
    else if n = 30 then Explode
    else if n = 31 then Strsub
    else if n = 32 then Strlen
    else if n = 33 then StrScanEq
    else if n = 34 then StrScanNeq
    else if n = 35 then Strcat
    else if n = 36 then VfromList
    else if n = 37 then Vsub
    else if n = 38 then Vlength
    else if n = 39 then Aalloc
    else if n = 40 then AallocEmpty
    else if n = 41 then AallocFixed
    else if n = 42 then Asub
    else if n = 43 then Alength
    else if n = 44 then Aupdate
    else if n = 45 then Strsub_unsafe
    else if n = 46 then Vsub_unsafe
    else if n = 47 then Asub_unsafe
    else if n = 48 then Aupdate_unsafe
    else if n = 49 then Aw8sub_unsafe
    else if n = 50 then Aw8update_unsafe
    else if n = 51 then Aw8subBit_unsafe
    else if n = 52 then Aw8updateBit_unsafe
    else if n = 53 then ThunkOp (ast_thunk_op_dec' (nth 0 xs))
    else if n = 54 then ListAppend
    else if n = 55 then ConfigGC
    else if n = 56 then FFI (mlstring_dec' (nth 0 xs))
    else if n = 57 then Eval
    else Env_id -/
def ast_op_dec' : num_tree → ast.op
  | num_tree.Tree n xs =>
    if n = 0 then Arith (ast_arith_dec' (nth 0 xs)) (ast_prim_type_dec' (nth 1 xs))
    else
      if n = 1 then UnsafeIndexArith (ast_arith_dec' (nth 0 xs))
      else
        if n = 2 then UnsafeIndexTest (ast_test_dec' (nth 0 xs))
        else
          if n = 3 then FromTo (ast_prim_type_dec' (nth 0 xs)) (ast_prim_type_dec' (nth 1 xs))
          else
            if n = 4 then Equality
            else
              if n = 5 then ast.PolyCompare
              else
                if n = 6 then PtrEq
                else
                  if n = 7 then Test (ast_test_dec' (nth 0 xs)) (ast_prim_type_dec' (nth 1 xs))
                  else
                    if n = 8 then Opapp
                    else
                      if n = 9 then Opassign
                      else
                        if n = 10 then Opref
                        else
                          if n = 11 then Opderef
                          else
                            if n = 12 then Aw8alloc
                            else
                              if n = 13 then Aw8sub
                              else
                                if n = 14 then Aw8length
                                else
                                  if n = 15 then Aw8ScanEq
                                  else
                                    if n = 16 then Aw8ScanNeq
                                    else
                                      if n = 17 then Aw8update
                                      else
                                        if n = 18 then Aw8subBit
                                        else
                                          if n = 19 then Aw8updateBit
                                          else
                                            if n = 20 then CopyStrStr
                                            else
                                              if n = 21 then CopyStrAw8
                                              else
                                                if n = 22 then CopyAw8Str
                                                else
                                                  if n = 23 then CopyAw8Aw8
                                                  else
                                                    if n = 24 then CopyVecVec
                                                    else
                                                      if n = 25 then CopyVecArr
                                                      else
                                                        if n = 26 then CopyArrVec
                                                        else
                                                          if n = 27 then CopyArrArr
                                                          else
                                                            if n = 28 then XorAw8Str_unsafe
                                                            else
                                                              if n = 29 then Implode
                                                              else
                                                                if n = 30 then Explode
                                                                else
                                                                  if n = 31 then Strsub
                                                                  else
                                                                    if n = 32 then Strlen
                                                                    else
                                                                      if n = 33 then StrScanEq
                                                                      else
                                                                        if n = 34 then StrScanNeq
                                                                        else
                                                                          if n = 35 then Strcat
                                                                          else
                                                                            if n = 36 then VfromList
                                                                            else
                                                                              if n = 37 then Vsub
                                                                              else
                                                                                if n = 38 then Vlength
                                                                                else
                                                                                  if n = 39 then Aalloc
                                                                                  else
                                                                                    if n = 40 then AallocEmpty
                                                                                    else
                                                                                      if n = 41 then AallocFixed
                                                                                      else
                                                                                        if n = 42 then Asub
                                                                                        else
                                                                                          if n = 43 then Alength
                                                                                          else
                                                                                            if n = 44 then Aupdate
                                                                                            else
                                                                                              if n = 45 then Strsub_unsafe
                                                                                              else
                                                                                                if n = 46 then Vsub_unsafe
                                                                                                else
                                                                                                  if n = 47 then
                                                                                                    Asub_unsafe
                                                                                                  else
                                                                                                    if n = 48 then
                                                                                                      Aupdate_unsafe
                                                                                                    else
                                                                                                      if n = 49 then
                                                                                                        Aw8sub_unsafe
                                                                                                      else
                                                                                                        if n = 50 then
                                                                                                          Aw8update_unsafe
                                                                                                        else
                                                                                                          if n = 51 then
                                                                                                            Aw8subBit_unsafe
                                                                                                          else
                                                                                                            if n = 52 then
                                                                                                              Aw8updateBit_unsafe
                                                                                                            else
                                                                                                              if
                                                                                                                  n =
                                                                                                                    53 then
                                                                                                                ast.ThunkOp
                                                                                                                  (ast_thunk_op_dec'
                                                                                                                    (nth 0
                                                                                                                      xs))
                                                                                                              else
                                                                                                                if
                                                                                                                    n =
                                                                                                                      54 then
                                                                                                                  ast.ListAppend
                                                                                                                else
                                                                                                                  if
                                                                                                                      n =
                                                                                                                        55 then
                                                                                                                    ast.ConfigGC
                                                                                                                  else
                                                                                                                    if
                                                                                                                        n =
                                                                                                                          56 then
                                                                                                                      ast.FFI
                                                                                                                        (mlstring_dec'
                                                                                                                          (nth
                                                                                                                            0
                                                                                                                            xs))
                                                                                                                    else
                                                                                                                      if
                                                                                                                          n =
                                                                                                                            57 then
                                                                                                                        Eval
                                                                                                                      else
                                                                                                                        Env_id

/- HOL4: ∀n xs.
    source_to_flat_glob_info_dec' (Tree n xs) =
    if n = 0 then NoInfo
    else if n = 1 then InfoLit (ast_lit_dec' (nth 0 xs))
    else InfoPrim (num_dec' (nth 0 xs)) (ast_op_dec' (nth 1 xs)) -/
def source_to_flat_glob_info_dec' : num_tree → glob_info
  | num_tree.Tree n xs =>
    if n = 0 then NoInfo
    else if n = 1 then InfoLit (ast_lit_dec' (nth 0 xs)) else InfoPrim (num_dec' (nth 0 xs)) (ast_op_dec' (nth 1 xs))

/- HOL4: ∀n xs.
    source_to_flat_var_name_dec' (Tree n xs) =
    if n = 0 then
      Glob (backend_common_tra_dec' (nth 0 xs)) (num_dec' (nth 1 xs)) (source_to_flat_glob_info_dec' (nth 2 xs))
    else Local (backend_common_tra_dec' (nth 0 xs)) (mlstring_dec' (nth 1 xs)) -/
def source_to_flat_var_name_dec' : num_tree → var_name
  | num_tree.Tree n xs =>
    if n = 0 then
      Glob (backend_common_tra_dec' (nth 0 xs)) (num_dec' (nth 1 xs)) (source_to_flat_glob_info_dec' (nth 2 xs))
    else Local (backend_common_tra_dec' (nth 0 xs)) (mlstring_dec' (nth 1 xs))

/- HOL4: source_to_flat_var_name_dec = (source_to_flat_var_name_dec' ## I) ∘ num_tree_dec -/
def source_to_flat_var_name_dec : List Nat → var_name × List Nat :=
  PAIR_MAP source_to_flat_var_name_dec' I ∘ num_tree_dec

/- HOL4: source_to_flat_environment_dec x =
  ((λ(p1,p2). environment p1 p2) ## I)
    (prod_dec (namespace_dec (prod_dec num_dec (option_dec (prod_dec num_dec (list_dec (prod_dec num_dec num_dec))))))
       (namespace_dec source_to_flat_var_name_dec) x) -/
def source_to_flat_environment_dec (x : List Nat) : environment × List Nat :=
  PAIR_MAP (fun (p1, p2) => { c := p1, v := p2 }) I
    (prod_dec (namespace_dec (prod_dec num_dec (option_dec (prod_dec num_dec (list_dec (prod_dec num_dec num_dec))))))
      (namespace_dec source_to_flat_var_name_dec) x)

/- HOL4: source_to_flat_environment_store_dec x =
  ((λ(p1,p2). environment_store p1 p2) ## I) (prod_dec num_dec (spt_dec (spt_dec source_to_flat_environment_dec)) x) -/
def source_to_flat_environment_store_dec (x : List Nat) : environment_store × List Nat :=
  PAIR_MAP (fun (p1, p2) => { next := p1, env_gens := p2 }) I
    (prod_dec num_dec (spt_dec (spt_dec source_to_flat_environment_dec)) x)

/- HOL4: source_to_flat_next_indices_dec x =
  ((λ(p1,p1',p2). next_indices p1 p1' p2) ## I) (prod_dec num_dec (prod_dec num_dec num_dec) x) -/
def source_to_flat_next_indices_dec (x : List Nat) : next_indices × List Nat :=
  PAIR_MAP (fun (p1, (p1', p2)) => { vidx := p1, tidx := p1', eidx := p2 }) I
    (prod_dec num_dec (prod_dec num_dec num_dec) x)

/- HOL4: source_to_flat_config_dec x =
  ((λ(p1,p1',p1'',p2). config p1 p1' p1'' p2) ## I)
    (prod_dec source_to_flat_next_indices_dec
       (prod_dec source_to_flat_environment_dec (prod_dec flat_pattern_config_dec source_to_flat_environment_store_dec))
       x) -/
def source_to_flat_config_dec (x : List Nat) : source_to_flat.config × List Nat :=
  PAIR_MAP (fun (p1, (p1', (p1'', p2))) => { next := p1, mod_env := p1', pattern_cfg := p1'', envs := p2 }) I
    (prod_dec source_to_flat_next_indices_dec
      (prod_dec source_to_flat_environment_dec (prod_dec flat_pattern_config_dec source_to_flat_environment_store_dec))
      x)

/- HOL4: stack_to_lab_config_dec x =
  ((λ(p1,p1',p2). config p1 p1' p2) ## I) (prod_dec (spt_dec num_dec) (prod_dec bool_dec bool_dec) x) -/
def stack_to_lab_config_dec (x : List Nat) : stack_to_lab.config × List Nat :=
  PAIR_MAP (fun (p1, (p1', p2)) => { reg_names := p1, jump := p1', perf_calls := p2 }) I
    (prod_dec (spt_dec num_dec) (prod_dec bool_dec bool_dec) x)

/- HOL4: word_to_stack_config_dec x = ((λ(p1,p2). config p1 p2) ## I) (prod_dec num_dec (spt_dec num_dec) x) -/
def word_to_stack_config_dec (x : List Nat) : word_to_stack.config × List Nat :=
  PAIR_MAP (fun (p1, p2) => { bitmaps_length := p1, stack_frame_size := p2 }) I (prod_dec num_dec (spt_dec num_dec) x)

/- HOL4: word_to_word_config_dec x =
  ((λ(p1,p2). config p1 p2) ## I) (prod_dec num_dec (list_dec (option_dec (spt_dec num_dec))) x) -/
def word_to_word_config_dec (x : List Nat) : word_to_word.config × List Nat :=
  PAIR_MAP (fun (p1, p2) => { reg_alg := p1, col_oracle := p2 }) I
    (prod_dec num_dec (list_dec (option_dec (spt_dec num_dec))) x)

/- HOL4: backend_config_dec x =
  ((λ(p1,p1',p1'',p1'³',p1'⁴',p1'⁵',p1'⁶',p1'⁷',p1'⁸',p1'⁹',p2).
      config p1 p1' p1'' p1'³' p1'⁴' p1'⁵' p1'⁶' p1'⁷' p1'⁸' p1'⁹' p2) ## I)
    (prod_dec source_to_flat_config_dec
       (prod_dec clos_to_bvl_config_dec
          (prod_dec bvl_to_bvi_config_dec
             (prod_dec data_to_word_config_dec
                (prod_dec word_to_word_config_dec
                   (prod_dec word_to_stack_config_dec
                      (prod_dec stack_to_lab_config_dec
                         (prod_dec lab_to_target_config_dec
                            (prod_dec (list_dec (prod_dec mlstring_dec (prod_dec num_dec num_dec)))
                               (prod_dec presLang_tap_config_dec (list_dec mlstring_dec)))))))))) x) -/
def backend_config_dec (x : List Nat) : backend.config × List Nat :=
  PAIR_MAP
    (fun (p1, (p1', (p1'', (p1''', (p1'''', (p1''''', (p1'''''', (p1''''''', (p1'''''''', (p1''''''''', p2)))))))))) =>
      {
        source_conf := p1, clos_conf := p1', bvl_conf := p1'', data_conf := p1''', word_to_word_conf := p1'''',
        word_conf := p1''''', stack_conf := p1'''''', lab_conf := p1''''''', symbols := p1'''''''',
        tap_conf := p1''''''''', exported := p2 })
    I
    (prod_dec source_to_flat_config_dec
      (prod_dec clos_to_bvl_config_dec
        (prod_dec bvl_to_bvi_config_dec
          (prod_dec data_to_word_config_dec
            (prod_dec word_to_word_config_dec
              (prod_dec word_to_stack_config_dec
                (prod_dec stack_to_lab_config_dec
                  (prod_dec lab_to_target_config_dec
                    (prod_dec (list_dec (prod_dec num_list_enc_dec.mlstring_dec (prod_dec num_dec num_dec)))
                      (prod_dec presLang_tap_config_dec (list_dec num_list_enc_dec.mlstring_dec))))))))))
      x)

/- HOL4: bvi_exp_enc = num_tree_enc ∘ bvi_exp_enc' -/
def bvi_exp_enc : bvi.exp → app_list Nat := num_tree_enc ∘ bvi_exp_enc'

/- HOL4: bvl_exp_enc = num_tree_enc ∘ bvl_exp_enc' -/
def bvl_exp_enc : bvl.exp → app_list Nat := num_tree_enc ∘ bvl_exp_enc'

/- HOL4: bvl_to_bvi_config_enc x =
  Append (num_enc x.inline_size_limit)
    (Append (num_enc x.exp_cut)
       (Append (bool_enc x.split_main_at_seq)
          (Append (num_enc x.next_name1)
             (Append (num_enc x.next_name2)
                (Append (num_enc x.next_name3)
                   (Append (bool_enc x.do_tailrec)
                      (Append (bool_enc x.do_tmc)
                         (Append (spt_enc (prod_enc num_enc bvl_exp_enc) x.inlines)
                            (spt_enc (prod_enc num_enc bvi_exp_enc) x.bvi_inlines))))))))) -/
def bvl_to_bvi_config_enc (x : bvl_to_bvi.config) : app_list Nat :=
  app_list.Append (num_enc (bvl_to_bvi.recordtype.config.seldef.inline_size_limit x))
    (app_list.Append (num_enc (bvl_to_bvi.recordtype.config.seldef.exp_cut x))
      (app_list.Append (bool_enc (bvl_to_bvi.recordtype.config.seldef.split_main_at_seq x))
        (app_list.Append (num_enc (bvl_to_bvi.recordtype.config.seldef.next_name1 x))
          (app_list.Append (num_enc (bvl_to_bvi.recordtype.config.seldef.next_name2 x))
            (app_list.Append (num_enc (bvl_to_bvi.recordtype.config.seldef.next_name3 x))
              (app_list.Append (bool_enc (bvl_to_bvi.recordtype.config.seldef.do_tailrec x))
                (app_list.Append (bool_enc (bvl_to_bvi.recordtype.config.seldef.do_tmc x))
                  (app_list.Append
                    (spt_enc (prod_enc num_enc bvl_exp_enc) (bvl_to_bvi.recordtype.config.seldef.inlines x))
                    (spt_enc (prod_enc num_enc bvi_exp_enc) (bvl_to_bvi.recordtype.config.seldef.bvi_inlines x))))))))))

/- HOL4: closLang_exp_enc = num_tree_enc ∘ closLang_exp_enc' -/
def closLang_exp_enc : closLang.exp → app_list Nat := num_tree_enc ∘ closLang_exp_enc'

/- HOL4: clos_known_val_approx_enc = num_tree_enc ∘ clos_known_val_approx_enc' -/
def clos_known_val_approx_enc : val_approx → app_list Nat := num_tree_enc ∘ clos_known_val_approx_enc'

/- HOL4: clos_known_config_enc x =
  Append (num_enc x.inline_max_body_size)
    (Append (num_enc x.inline_factor)
       (Append (num_enc x.initial_inline_factor) (spt_enc clos_known_val_approx_enc x.val_approx_spt))) -/
def clos_known_config_enc (x : clos_known.config) : app_list Nat :=
  app_list.Append (num_enc (clos_known.config.inline_max_body_size x))
    (app_list.Append (num_enc (clos_known.config.inline_factor x))
      (app_list.Append (num_enc (clos_known.config.initial_inline_factor x))
        (spt_enc clos_known_val_approx_enc (clos_known.config.val_approx_spt x))))

/- HOL4: clos_to_bvl_config_enc x =
  Append (num_enc x.next_loc)
    (Append (num_enc x.start)
       (Append (bool_enc x.do_mti)
          (Append (option_enc clos_known_config_enc x.known_conf)
             (Append (bool_enc x.do_call)
                (Append
                   (prod_enc (spt_enc unit_enc) (list_enc (prod_enc num_enc (prod_enc num_enc closLang_exp_enc)))
                      x.call_state) (num_enc x.max_app)))))) -/
def clos_to_bvl_config_enc (x : clos_to_bvl.config) : app_list Nat :=
  app_list.Append (num_enc (clos_to_bvl.config.next_loc x))
    (app_list.Append (num_enc (clos_to_bvl.config.start x))
      (app_list.Append (bool_enc (clos_to_bvl.config.do_mti x))
        (app_list.Append (option_enc clos_known_config_enc (clos_to_bvl.config.known_conf x))
          (app_list.Append (bool_enc (clos_to_bvl.config.do_call x))
            (app_list.Append
              (prod_enc (spt_enc unit_enc) (list_enc (prod_enc num_enc (prod_enc num_enc closLang_exp_enc)))
                (clos_to_bvl.config.call_state x))
              (num_enc (clos_to_bvl.config.max_app x)))))))

/- HOL4: asm_arch_width_enc' Arch32 = Tree 0 [] ∧ asm_arch_width_enc' Arch64 = Tree 1 [] -/
def asm_arch_width_enc' : arch_width → num_tree
  | Arch32 => num_tree.Tree 0 []
  | Arch64 => num_tree.Tree 1 []

/- HOL4: asm_arch_width_enc = num_tree_enc ∘ asm_arch_width_enc' -/
def asm_arch_width_enc : arch_width → app_list Nat := num_tree_enc ∘ asm_arch_width_enc'

/- HOL4: data_to_word_gc_kind_enc' None = Tree 0 [] ∧ data_to_word_gc_kind_enc' Simple = Tree 1 [] ∧
  ∀v0. data_to_word_gc_kind_enc' (Generational v0) = Tree 2 [list_enc' num_enc' v0] -/
def data_to_word_gc_kind_enc' : gc_kind → num_tree
  | data_to_word.None => num_tree.Tree 0 []
  | Simple => num_tree.Tree 1 []
  | Generational v0 => num_tree.Tree 2 [list_enc' num_enc' v0]

/- HOL4: data_to_word_gc_kind_enc = num_tree_enc ∘ data_to_word_gc_kind_enc' -/
def data_to_word_gc_kind_enc : gc_kind → app_list Nat := num_tree_enc ∘ data_to_word_gc_kind_enc'

/- HOL4: data_to_word_config_enc x =
  Append (num_enc x.tag_bits)
    (Append (num_enc x.len_bits)
       (Append (num_enc x.pad_bits)
          (Append (num_enc x.len_size)
             (Append (asm_arch_width_enc x.arch_width)
                (Append (bool_enc x.has_div)
                   (Append (bool_enc x.has_longdiv)
                      (Append (bool_enc x.has_imul)
                         (Append (bool_enc x.has_idiv)
                            (Append (bool_enc x.has_fp_ops)
                               (Append (bool_enc x.has_fp_tern)
                                  (Append (bool_enc x.be)
                                     (Append (bool_enc x.call_empty_ffi) (data_to_word_gc_kind_enc x.gc_kind))))))))))))) -/
def data_to_word_config_enc (x : data_to_word.config) : app_list Nat :=
  app_list.Append (num_enc (data_to_word.recordtype.config.seldef.tag_bits x))
    (app_list.Append (num_enc (data_to_word.recordtype.config.seldef.len_bits x))
      (app_list.Append (num_enc (data_to_word.recordtype.config.seldef.pad_bits x))
        (app_list.Append (num_enc (data_to_word.recordtype.config.seldef.len_size x))
          (app_list.Append (asm_arch_width_enc (data_to_word.recordtype.config.seldef.arch_width x))
            (app_list.Append (bool_enc (data_to_word.recordtype.config.seldef.has_div x))
              (app_list.Append (bool_enc (data_to_word.recordtype.config.seldef.has_longdiv x))
                (app_list.Append (bool_enc (data_to_word.recordtype.config.seldef.has_imul x))
                  (app_list.Append (bool_enc (data_to_word.recordtype.config.seldef.has_idiv x))
                    (app_list.Append (bool_enc (data_to_word.recordtype.config.seldef.has_fp_ops x))
                      (app_list.Append (bool_enc (data_to_word.recordtype.config.seldef.has_fp_tern x))
                        (app_list.Append (bool_enc (data_to_word.recordtype.config.seldef.be x))
                          (app_list.Append (bool_enc (data_to_word.recordtype.config.seldef.call_empty_ffi x))
                            (data_to_word_gc_kind_enc (data_to_word.recordtype.config.seldef.gc_kind x))))))))))))))

/- HOL4: ffi_shmem_op_enc' MappedRead = Tree 0 [] ∧ ffi_shmem_op_enc' MappedWrite = Tree 1 [] -/
def ffi_shmem_op_enc' : shmem_op → num_tree
  | MappedRead => num_tree.Tree 0 []
  | MappedWrite => num_tree.Tree 1 []

/- HOL4: (∀v0. ffi_ffiname_enc' (ExtCall v0) = Tree 0 [mlstring_enc' v0]) ∧
  ∀v0. ffi_ffiname_enc' (SharedMem v0) = Tree 1 [ffi_shmem_op_enc' v0] -/
def ffi_ffiname_enc' : ffiname → num_tree
  | ExtCall v0 => num_tree.Tree 0 [mlstring_enc' v0]
  | SharedMem v0 => num_tree.Tree 1 [ffi_shmem_op_enc' v0]

/- HOL4: ffi_ffiname_enc = num_tree_enc ∘ ffi_ffiname_enc' -/
def ffi_ffiname_enc : ffiname → app_list Nat := num_tree_enc ∘ ffi_ffiname_enc'

/- HOL4: lab_to_target_shmem_info_num_enc x =
  Append (num_enc x.entry_pc)
    (Append (word_enc x.nbytes)
       (Append (num_enc x.addr_reg) (Append (int_enc x.addr_off) (Append (num_enc x.reg) (num_enc x.exit_pc))))) -/
def lab_to_target_shmem_info_num_enc (x : shmem_info_num) : app_list Nat :=
  app_list.Append (num_enc (shmem_info_num.entry_pc x))
    (app_list.Append (word_enc (shmem_info_num.nbytes x))
      (app_list.Append (num_enc (shmem_info_num.addr_reg x))
        (app_list.Append (int_enc (shmem_info_num.addr_off x))
          (app_list.Append (num_enc (shmem_info_num.reg x)) (num_enc (shmem_info_num.exit_pc x))))))

/- HOL4: lab_to_target_config_enc x =
  Append (spt_enc (spt_enc num_enc) x.labels)
    (Append (list_enc (prod_enc mlstring_enc (prod_enc num_enc num_enc)) x.sec_pos_len)
       (Append (num_enc x.pos)
          (Append (num_enc x.init_clock)
             (Append (option_enc (list_enc ffi_ffiname_enc) x.ffi_names)
                (Append (list_enc lab_to_target_shmem_info_num_enc x.shmem_extra) (num_enc x.hash_size)))))) -/
def lab_to_target_config_enc (x : lab_to_target.config) : app_list Nat :=
  app_list.Append (spt_enc (spt_enc num_enc) (lab_to_target.config.labels x))
    (app_list.Append
      (list_enc (prod_enc num_list_enc_dec.mlstring_enc (prod_enc num_enc num_enc))
        (lab_to_target.config.sec_pos_len x))
      (app_list.Append (num_enc (lab_to_target.config.pos x))
        (app_list.Append (num_enc (lab_to_target.config.init_clock x))
          (app_list.Append (option_enc (list_enc ffi_ffiname_enc) (lab_to_target.config.ffi_names x))
            (app_list.Append (list_enc lab_to_target_shmem_info_num_enc (lab_to_target.config.shmem_extra x))
              (num_enc (lab_to_target.config.hash_size x)))))))

/- HOL4: ∀v0. presLang_tap_config_enc' (tap_config v0) = Tree 0 [bool_enc' v0] -/
def presLang_tap_config_enc' : tap_config → num_tree
  | { explore_flag := v0 } => num_tree.Tree 0 [bool_enc' v0]

/- HOL4: presLang_tap_config_enc = num_tree_enc ∘ presLang_tap_config_enc' -/
def presLang_tap_config_enc : tap_config → app_list Nat := num_tree_enc ∘ presLang_tap_config_enc'

/- HOL4: flat_pattern_config_enc x = num_enc x.pat_heuristic -/
def flat_pattern_config_enc (x : flat_pattern.config) : app_list Nat :=
  num_enc (flat_pattern.config.pat_heuristic x)

/- HOL4: (∀v0. ast_lit_enc' (IntLit v0) = Tree 0 [int_enc' v0]) ∧ (∀v0. ast_lit_enc' (Char v0) = Tree 1 [chr_enc' v0]) ∧
  (∀v0. ast_lit_enc' (StrLit v0) = Tree 2 [mlstring_enc' v0]) ∧
  (∀v0. ast_lit_enc' (Word8 v0) = Tree 3 [word8_enc' v0]) ∧ (∀v0. ast_lit_enc' (Word64 v0) = Tree 4 [word64_enc' v0]) ∧
  ∀v0. ast_lit_enc' (Float64 v0) = Tree 5 [word64_enc' v0] -/
def ast_lit_enc' : ast.lit → num_tree
  | IntLit v0 => num_tree.Tree 0 [int_enc' v0]
  | ast.Char v0 => num_tree.Tree 1 [chr_enc' v0]
  | StrLit v0 => num_tree.Tree 2 [mlstring_enc' v0]
  | Word8 v0 => num_tree.Tree 3 [word8_enc' v0]
  | Word64 v0 => num_tree.Tree 4 [word64_enc' v0]
  | Float64 v0 => num_tree.Tree 5 [word64_enc' v0]

/- HOL4: ast_div_round_enc' TowardsZero = Tree 0 [] ∧ ast_div_round_enc' RoundDown = Tree 1 [] -/
def ast_div_round_enc' : div_round → num_tree
  | TowardsZero => num_tree.Tree 0 []
  | RoundDown => num_tree.Tree 1 []

/- HOL4: ast_arith_enc' Add = Tree 0 [] ∧ ast_arith_enc' Sub = Tree 1 [] ∧ ast_arith_enc' Mul = Tree 2 [] ∧
  (∀v0. ast_arith_enc' (Div v0) = Tree 3 [ast_div_round_enc' v0]) ∧
  (∀v0. ast_arith_enc' (Mod v0) = Tree 4 [ast_div_round_enc' v0]) ∧ ast_arith_enc' Neg = Tree 5 [] ∧
  ast_arith_enc' And = Tree 6 [] ∧ ast_arith_enc' Xor = Tree 7 [] ∧ ast_arith_enc' Or = Tree 8 [] ∧
  ast_arith_enc' Not = Tree 9 [] ∧ ast_arith_enc' Absolute = Tree 10 [] ∧ ast_arith_enc' Sqrt = Tree 11 [] ∧
  ast_arith_enc' FMA = Tree 12 [] ∧ ∀v0. ast_arith_enc' (Shift v0) = Tree 13 [ast_shift_enc' v0] -/
def ast_arith_enc' : arith → num_tree
  | ast.Add => num_tree.Tree 0 []
  | ast.Sub => num_tree.Tree 1 []
  | ast.Mul => num_tree.Tree 2 []
  | ast.Div v0 => num_tree.Tree 3 [ast_div_round_enc' v0]
  | ast.Mod v0 => num_tree.Tree 4 [ast_div_round_enc' v0]
  | ast.Neg => num_tree.Tree 5 []
  | ast.And => num_tree.Tree 6 []
  | ast.Xor => num_tree.Tree 7 []
  | ast.Or => num_tree.Tree 8 []
  | ast.Not => num_tree.Tree 9 []
  | Absolute => num_tree.Tree 10 []
  | Sqrt => num_tree.Tree 11 []
  | FMA => num_tree.Tree 12 []
  | Shift v0 => num_tree.Tree 13 [ast_shift_enc' v0]

/- HOL4: ast_prim_type_enc' BoolT = Tree 0 [] ∧ ast_prim_type_enc' IntT = Tree 1 [] ∧ ast_prim_type_enc' CharT = Tree 2 [] ∧
  ast_prim_type_enc' StrT = Tree 3 [] ∧ (∀v0. ast_prim_type_enc' (WordT v0) = Tree 4 [ast_word_size_enc' v0]) ∧
  ast_prim_type_enc' Float64T = Tree 5 [] -/
def ast_prim_type_enc' : prim_type → num_tree
  | BoolT => num_tree.Tree 0 []
  | IntT => num_tree.Tree 1 []
  | CharT => num_tree.Tree 2 []
  | StrT => num_tree.Tree 3 []
  | WordT v0 => num_tree.Tree 4 [ast_word_size_enc' v0]
  | Float64T => num_tree.Tree 5 []

/- HOL4: (∀v0 v1. ast_op_enc' (Arith v0 v1) = Tree 0 [ast_arith_enc' v0; ast_prim_type_enc' v1]) ∧
  (∀v0. ast_op_enc' (UnsafeIndexArith v0) = Tree 1 [ast_arith_enc' v0]) ∧
  (∀v0. ast_op_enc' (UnsafeIndexTest v0) = Tree 2 [ast_test_enc' v0]) ∧
  (∀v0 v1. ast_op_enc' (FromTo v0 v1) = Tree 3 [ast_prim_type_enc' v0; ast_prim_type_enc' v1]) ∧
  ast_op_enc' Equality = Tree 4 [] ∧ ast_op_enc' PolyCompare = Tree 5 [] ∧ ast_op_enc' PtrEq = Tree 6 [] ∧
  (∀v0 v1. ast_op_enc' (Test v0 v1) = Tree 7 [ast_test_enc' v0; ast_prim_type_enc' v1]) ∧
  ast_op_enc' Opapp = Tree 8 [] ∧ ast_op_enc' Opassign = Tree 9 [] ∧ ast_op_enc' Opref = Tree 10 [] ∧
  ast_op_enc' Opderef = Tree 11 [] ∧ ast_op_enc' Aw8alloc = Tree 12 [] ∧ ast_op_enc' Aw8sub = Tree 13 [] ∧
  ast_op_enc' Aw8length = Tree 14 [] ∧ ast_op_enc' Aw8ScanEq = Tree 15 [] ∧ ast_op_enc' Aw8ScanNeq = Tree 16 [] ∧
  ast_op_enc' Aw8update = Tree 17 [] ∧ ast_op_enc' Aw8subBit = Tree 18 [] ∧ ast_op_enc' Aw8updateBit = Tree 19 [] ∧
  ast_op_enc' CopyStrStr = Tree 20 [] ∧ ast_op_enc' CopyStrAw8 = Tree 21 [] ∧ ast_op_enc' CopyAw8Str = Tree 22 [] ∧
  ast_op_enc' CopyAw8Aw8 = Tree 23 [] ∧ ast_op_enc' CopyVecVec = Tree 24 [] ∧ ast_op_enc' CopyVecArr = Tree 25 [] ∧
  ast_op_enc' CopyArrVec = Tree 26 [] ∧ ast_op_enc' CopyArrArr = Tree 27 [] ∧
  ast_op_enc' XorAw8Str_unsafe = Tree 28 [] ∧ ast_op_enc' Implode = Tree 29 [] ∧ ast_op_enc' Explode = Tree 30 [] ∧
  ast_op_enc' Strsub = Tree 31 [] ∧ ast_op_enc' Strlen = Tree 32 [] ∧ ast_op_enc' StrScanEq = Tree 33 [] ∧
  ast_op_enc' StrScanNeq = Tree 34 [] ∧ ast_op_enc' Strcat = Tree 35 [] ∧ ast_op_enc' VfromList = Tree 36 [] ∧
  ast_op_enc' Vsub = Tree 37 [] ∧ ast_op_enc' Vlength = Tree 38 [] ∧ ast_op_enc' Aalloc = Tree 39 [] ∧
  ast_op_enc' AallocEmpty = Tree 40 [] ∧ ast_op_enc' AallocFixed = Tree 41 [] ∧ ast_op_enc' Asub = Tree 42 [] ∧
  ast_op_enc' Alength = Tree 43 [] ∧ ast_op_enc' Aupdate = Tree 44 [] ∧ ast_op_enc' Strsub_unsafe = Tree 45 [] ∧
  ast_op_enc' Vsub_unsafe = Tree 46 [] ∧ ast_op_enc' Asub_unsafe = Tree 47 [] ∧
  ast_op_enc' Aupdate_unsafe = Tree 48 [] ∧ ast_op_enc' Aw8sub_unsafe = Tree 49 [] ∧
  ast_op_enc' Aw8update_unsafe = Tree 50 [] ∧ ast_op_enc' Aw8subBit_unsafe = Tree 51 [] ∧
  ast_op_enc' Aw8updateBit_unsafe = Tree 52 [] ∧ (∀v0. ast_op_enc' (ThunkOp v0) = Tree 53 [ast_thunk_op_enc' v0]) ∧
  ast_op_enc' ListAppend = Tree 54 [] ∧ ast_op_enc' ConfigGC = Tree 55 [] ∧
  (∀v0. ast_op_enc' (FFI v0) = Tree 56 [mlstring_enc' v0]) ∧ ast_op_enc' Eval = Tree 57 [] ∧
  ast_op_enc' Env_id = Tree 58 [] -/
def ast_op_enc' : ast.op → num_tree
  | Arith v0 v1 => num_tree.Tree 0 [ast_arith_enc' v0, ast_prim_type_enc' v1]
  | UnsafeIndexArith v0 => num_tree.Tree 1 [ast_arith_enc' v0]
  | UnsafeIndexTest v0 => num_tree.Tree 2 [ast_test_enc' v0]
  | FromTo v0 v1 => num_tree.Tree 3 [ast_prim_type_enc' v0, ast_prim_type_enc' v1]
  | Equality => num_tree.Tree 4 []
  | ast.PolyCompare => num_tree.Tree 5 []
  | PtrEq => num_tree.Tree 6 []
  | Test v0 v1 => num_tree.Tree 7 [ast_test_enc' v0, ast_prim_type_enc' v1]
  | Opapp => num_tree.Tree 8 []
  | Opassign => num_tree.Tree 9 []
  | Opref => num_tree.Tree 10 []
  | Opderef => num_tree.Tree 11 []
  | Aw8alloc => num_tree.Tree 12 []
  | Aw8sub => num_tree.Tree 13 []
  | Aw8length => num_tree.Tree 14 []
  | Aw8ScanEq => num_tree.Tree 15 []
  | Aw8ScanNeq => num_tree.Tree 16 []
  | Aw8update => num_tree.Tree 17 []
  | Aw8subBit => num_tree.Tree 18 []
  | Aw8updateBit => num_tree.Tree 19 []
  | CopyStrStr => num_tree.Tree 20 []
  | CopyStrAw8 => num_tree.Tree 21 []
  | CopyAw8Str => num_tree.Tree 22 []
  | CopyAw8Aw8 => num_tree.Tree 23 []
  | CopyVecVec => num_tree.Tree 24 []
  | CopyVecArr => num_tree.Tree 25 []
  | CopyArrVec => num_tree.Tree 26 []
  | CopyArrArr => num_tree.Tree 27 []
  | XorAw8Str_unsafe => num_tree.Tree 28 []
  | Implode => num_tree.Tree 29 []
  | Explode => num_tree.Tree 30 []
  | Strsub => num_tree.Tree 31 []
  | Strlen => num_tree.Tree 32 []
  | StrScanEq => num_tree.Tree 33 []
  | StrScanNeq => num_tree.Tree 34 []
  | Strcat => num_tree.Tree 35 []
  | VfromList => num_tree.Tree 36 []
  | Vsub => num_tree.Tree 37 []
  | Vlength => num_tree.Tree 38 []
  | Aalloc => num_tree.Tree 39 []
  | AallocEmpty => num_tree.Tree 40 []
  | AallocFixed => num_tree.Tree 41 []
  | Asub => num_tree.Tree 42 []
  | Alength => num_tree.Tree 43 []
  | Aupdate => num_tree.Tree 44 []
  | Strsub_unsafe => num_tree.Tree 45 []
  | Vsub_unsafe => num_tree.Tree 46 []
  | Asub_unsafe => num_tree.Tree 47 []
  | Aupdate_unsafe => num_tree.Tree 48 []
  | Aw8sub_unsafe => num_tree.Tree 49 []
  | Aw8update_unsafe => num_tree.Tree 50 []
  | Aw8subBit_unsafe => num_tree.Tree 51 []
  | Aw8updateBit_unsafe => num_tree.Tree 52 []
  | ast.ThunkOp v0 => num_tree.Tree 53 [ast_thunk_op_enc' v0]
  | ast.ListAppend => num_tree.Tree 54 []
  | ast.ConfigGC => num_tree.Tree 55 []
  | ast.FFI v0 => num_tree.Tree 56 [mlstring_enc' v0]
  | Eval => num_tree.Tree 57 []
  | Env_id => num_tree.Tree 58 []

/- HOL4: source_to_flat_glob_info_enc' NoInfo = Tree 0 [] ∧
  (∀v0. source_to_flat_glob_info_enc' (InfoLit v0) = Tree 1 [ast_lit_enc' v0]) ∧
  ∀v0 v1. source_to_flat_glob_info_enc' (InfoPrim v0 v1) = Tree 2 [num_enc' v0; ast_op_enc' v1] -/
def source_to_flat_glob_info_enc' : glob_info → num_tree
  | NoInfo => num_tree.Tree 0 []
  | InfoLit v0 => num_tree.Tree 1 [ast_lit_enc' v0]
  | InfoPrim v0 v1 => num_tree.Tree 2 [num_enc' v0, ast_op_enc' v1]

/- HOL4: (∀v0 v1 v2.
     source_to_flat_var_name_enc' (Glob v0 v1 v2) =
     Tree 0 [backend_common_tra_enc' v0; num_enc' v1; source_to_flat_glob_info_enc' v2]) ∧
  ∀v0 v1. source_to_flat_var_name_enc' (Local v0 v1) = Tree 1 [backend_common_tra_enc' v0; mlstring_enc' v1] -/
def source_to_flat_var_name_enc' : var_name → num_tree
  | Glob v0 v1 v2 =>
    num_tree.Tree 0 [backend_common_tra_enc' v0, num_enc' v1, source_to_flat_glob_info_enc' v2]
  | Local v0 v1 => num_tree.Tree 1 [backend_common_tra_enc' v0, mlstring_enc' v1]

/- HOL4: source_to_flat_var_name_enc = num_tree_enc ∘ source_to_flat_var_name_enc' -/
def source_to_flat_var_name_enc : var_name → app_list Nat := num_tree_enc ∘ source_to_flat_var_name_enc'

/- HOL4: source_to_flat_environment_enc x =
  Append (namespace_enc (prod_enc num_enc (option_enc (prod_enc num_enc (list_enc (prod_enc num_enc num_enc))))) x.c)
    (namespace_enc source_to_flat_var_name_enc x.v) -/
def source_to_flat_environment_enc (x : environment) : app_list Nat :=
  app_list.Append
    (namespace_enc (prod_enc num_enc (option_enc (prod_enc num_enc (list_enc (prod_enc num_enc num_enc)))))
      (environment.c x))
    (namespace_enc source_to_flat_var_name_enc (environment.v x))

/- HOL4: source_to_flat_environment_store_enc x =
  Append (num_enc x.next) (spt_enc (spt_enc source_to_flat_environment_enc) x.env_gens) -/
def source_to_flat_environment_store_enc (x : environment_store) : app_list Nat :=
  app_list.Append (num_enc (environment_store.next x))
    (spt_enc (spt_enc source_to_flat_environment_enc) (environment_store.env_gens x))

/- HOL4: source_to_flat_next_indices_enc x = Append (num_enc x.vidx) (Append (num_enc x.tidx) (num_enc x.eidx)) -/
def source_to_flat_next_indices_enc (x : next_indices) : app_list Nat :=
  app_list.Append (num_enc (next_indices.vidx x))
    (app_list.Append (num_enc (next_indices.tidx x)) (num_enc (next_indices.eidx x)))

/- HOL4: source_to_flat_config_enc x =
  Append (source_to_flat_next_indices_enc x.next)
    (Append (source_to_flat_environment_enc x.mod_env)
       (Append (flat_pattern_config_enc x.pattern_cfg) (source_to_flat_environment_store_enc x.envs))) -/
def source_to_flat_config_enc (x : source_to_flat.config) : app_list Nat :=
  app_list.Append (source_to_flat_next_indices_enc (source_to_flat.config.next x))
    (app_list.Append (source_to_flat_environment_enc (source_to_flat.config.mod_env x))
      (app_list.Append (flat_pattern_config_enc (source_to_flat.config.pattern_cfg x))
        (source_to_flat_environment_store_enc (source_to_flat.config.envs x))))

/- HOL4: stack_to_lab_config_enc x = Append (spt_enc num_enc x.reg_names) (Append (bool_enc x.jump) (bool_enc x.perf_calls)) -/
def stack_to_lab_config_enc (x : stack_to_lab.config) : app_list Nat :=
  app_list.Append (spt_enc num_enc (stack_to_lab.recordtype.config.seldef.reg_names x))
    (app_list.Append (bool_enc (stack_to_lab.recordtype.config.seldef.jump x))
      (bool_enc (stack_to_lab.recordtype.config.seldef.perf_calls x)))

/- HOL4: word_to_stack_config_enc x = Append (num_enc x.bitmaps_length) (spt_enc num_enc x.stack_frame_size) -/
def word_to_stack_config_enc (x : word_to_stack.config) : app_list Nat :=
  app_list.Append (num_enc (word_to_stack.config.bitmaps_length x))
    (spt_enc num_enc (word_to_stack.config.stack_frame_size x))

/- HOL4: word_to_word_config_enc x = Append (num_enc x.reg_alg) (list_enc (option_enc (spt_enc num_enc)) x.col_oracle) -/
def word_to_word_config_enc (x : word_to_word.config) : app_list Nat :=
  app_list.Append (num_enc (word_to_word.recordtype.config.seldef.reg_alg x))
    (list_enc (option_enc (spt_enc num_enc)) (word_to_word.recordtype.config.seldef.col_oracle x))

/- HOL4: backend_config_enc x =
  Append (source_to_flat_config_enc x.source_conf)
    (Append (clos_to_bvl_config_enc x.clos_conf)
       (Append (bvl_to_bvi_config_enc x.bvl_conf)
          (Append (data_to_word_config_enc x.data_conf)
             (Append (word_to_word_config_enc x.word_to_word_conf)
                (Append (word_to_stack_config_enc x.word_conf)
                   (Append (stack_to_lab_config_enc x.stack_conf)
                      (Append (lab_to_target_config_enc x.lab_conf)
                         (Append (list_enc (prod_enc mlstring_enc (prod_enc num_enc num_enc)) x.symbols)
                            (Append (presLang_tap_config_enc x.tap_conf) (list_enc mlstring_enc x.exported)))))))))) -/
def backend_config_enc (x : backend.config) : app_list Nat :=
  app_list.Append (source_to_flat_config_enc (backend.config.source_conf x))
    (app_list.Append (clos_to_bvl_config_enc (backend.config.clos_conf x))
      (app_list.Append (bvl_to_bvi_config_enc (backend.config.bvl_conf x))
        (app_list.Append (data_to_word_config_enc (backend.config.data_conf x))
          (app_list.Append (word_to_word_config_enc (backend.config.word_to_word_conf x))
            (app_list.Append (word_to_stack_config_enc (backend.config.word_conf x))
              (app_list.Append (stack_to_lab_config_enc (backend.config.stack_conf x))
                (app_list.Append (lab_to_target_config_enc (backend.config.lab_conf x))
                  (app_list.Append
                    (list_enc (prod_enc num_list_enc_dec.mlstring_enc (prod_enc num_enc num_enc))
                      (backend.config.symbols x))
                    (app_list.Append (presLang_tap_config_enc (backend.config.tap_conf x))
                      (list_enc num_list_enc_dec.mlstring_enc (backend.config.exported x)))))))))))

/- HOL4: ∀c. encode_backend_config c = rev_nums_to_chars (append_rev (backend_config_enc c) []) "" -/
def encode_backend_config (c : backend.config) : List char :=
  rev_nums_to_chars (append_rev (backend_config_enc c) []) []

/- HOL4: ∀s. decode_backend_config s = FST (backend_config_dec (chars_to_nums s)) -/
def decode_backend_config (s : List char) : backend.config := Prod.fst (backend_config_dec (chars_to_nums s))

/- HOL4: source_to_flat_glob_info_dec = (source_to_flat_glob_info_dec' ## I) ∘ num_tree_dec -/
def source_to_flat_glob_info_dec : List Nat → glob_info × List Nat :=
  PAIR_MAP source_to_flat_glob_info_dec' I ∘ num_tree_dec

/- HOL4: source_to_flat_glob_info_enc = num_tree_enc ∘ source_to_flat_glob_info_enc' -/
def source_to_flat_glob_info_enc : glob_info → app_list Nat := num_tree_enc ∘ source_to_flat_glob_info_enc'

/- HOL4: mlstring_dec = (mlstring_dec' ## I) ∘ num_tree_dec -/
def mlstring_dec : List Nat → mlstring × List Nat := PAIR_MAP mlstring_dec' I ∘ num_tree_dec

/- HOL4: mlstring_enc = num_tree_enc ∘ mlstring_enc' -/
def mlstring_enc : mlstring → app_list Nat := num_tree_enc ∘ mlstring_enc'

/- HOL4: fpSem_fp_uop_dec = (fpSem_fp_uop_dec' ## I) ∘ num_tree_dec -/
def fpSem_fp_uop_dec : List Nat → fp_uop × List Nat := PAIR_MAP fpSem_fp_uop_dec' I ∘ num_tree_dec

/- HOL4: fpSem_fp_uop_enc = num_tree_enc ∘ fpSem_fp_uop_enc' -/
def fpSem_fp_uop_enc : fp_uop → app_list Nat := num_tree_enc ∘ fpSem_fp_uop_enc'

/- HOL4: fpSem_fp_top_dec = (fpSem_fp_top_dec' ## I) ∘ num_tree_dec -/
def fpSem_fp_top_dec : List Nat → fp_top × List Nat := PAIR_MAP fpSem_fp_top_dec' I ∘ num_tree_dec

/- HOL4: fpSem_fp_top_enc = num_tree_enc ∘ fpSem_fp_top_enc' -/
def fpSem_fp_top_enc : fp_top → app_list Nat := num_tree_enc ∘ fpSem_fp_top_enc'

/- HOL4: fpSem_fp_cmp_dec = (fpSem_fp_cmp_dec' ## I) ∘ num_tree_dec -/
def fpSem_fp_cmp_dec : List Nat → fp_cmp_t × List Nat := PAIR_MAP fpSem_fp_cmp_dec' I ∘ num_tree_dec

/- HOL4: fpSem_fp_cmp_enc = num_tree_enc ∘ fpSem_fp_cmp_enc' -/
def fpSem_fp_cmp_enc : fp_cmp_t → app_list Nat := num_tree_enc ∘ fpSem_fp_cmp_enc'

/- HOL4: fpSem_fp_bop_dec = (fpSem_fp_bop_dec' ## I) ∘ num_tree_dec -/
def fpSem_fp_bop_dec : List Nat → fp_bop × List Nat := PAIR_MAP fpSem_fp_bop_dec' I ∘ num_tree_dec

/- HOL4: fpSem_fp_bop_enc = num_tree_enc ∘ fpSem_fp_bop_enc' -/
def fpSem_fp_bop_enc : fp_bop → app_list Nat := num_tree_enc ∘ fpSem_fp_bop_enc'

/- HOL4: ffi_shmem_op_dec = (ffi_shmem_op_dec' ## I) ∘ num_tree_dec -/
def ffi_shmem_op_dec : List Nat → shmem_op × List Nat := PAIR_MAP ffi_shmem_op_dec' I ∘ num_tree_dec

/- HOL4: ffi_shmem_op_enc = num_tree_enc ∘ ffi_shmem_op_enc' -/
def ffi_shmem_op_enc : shmem_op → app_list Nat := num_tree_enc ∘ ffi_shmem_op_enc'

/- HOL4: closLang_word_op_dec = (closLang_word_op_dec' ## I) ∘ num_tree_dec -/
def closLang_word_op_dec : List Nat → word_op × List Nat := PAIR_MAP closLang_word_op_dec' I ∘ num_tree_dec

/- HOL4: closLang_word_op_enc = num_tree_enc ∘ closLang_word_op_enc' -/
def closLang_word_op_enc : word_op → app_list Nat := num_tree_enc ∘ closLang_word_op_enc'

/- HOL4: closLang_op_dec = (closLang_op_dec' ## I) ∘ num_tree_dec -/
def closLang_op_dec : List Nat → closLang.op × List Nat := PAIR_MAP closLang_op_dec' I ∘ num_tree_dec

/- HOL4: closLang_op_enc = num_tree_enc ∘ closLang_op_enc' -/
def closLang_op_enc : closLang.op → app_list Nat := num_tree_enc ∘ closLang_op_enc'

/- HOL4: closLang_mem_op_dec = (closLang_mem_op_dec' ## I) ∘ num_tree_dec -/
def closLang_mem_op_dec : List Nat → mem_op × List Nat := PAIR_MAP closLang_mem_op_dec' I ∘ num_tree_dec

/- HOL4: closLang_mem_op_enc = num_tree_enc ∘ closLang_mem_op_enc' -/
def closLang_mem_op_enc : mem_op → app_list Nat := num_tree_enc ∘ closLang_mem_op_enc'

/- HOL4: closLang_int_op_dec = (closLang_int_op_dec' ## I) ∘ num_tree_dec -/
def closLang_int_op_dec : List Nat → int_op × List Nat := PAIR_MAP closLang_int_op_dec' I ∘ num_tree_dec

/- HOL4: closLang_int_op_enc = num_tree_enc ∘ closLang_int_op_enc' -/
def closLang_int_op_enc : int_op → app_list Nat := num_tree_enc ∘ closLang_int_op_enc'

/- HOL4: closLang_glob_op_dec = (closLang_glob_op_dec' ## I) ∘ num_tree_dec -/
def closLang_glob_op_dec : List Nat → glob_op × List Nat := PAIR_MAP closLang_glob_op_dec' I ∘ num_tree_dec

/- HOL4: closLang_glob_op_enc = num_tree_enc ∘ closLang_glob_op_enc' -/
def closLang_glob_op_enc : glob_op → app_list Nat := num_tree_enc ∘ closLang_glob_op_enc'

/- HOL4: closLang_const_part_dec = (closLang_const_part_dec' ## I) ∘ num_tree_dec -/
def closLang_const_part_dec : List Nat → const_part × List Nat :=
  PAIR_MAP closLang_const_part_dec' I ∘ num_tree_dec

/- HOL4: closLang_const_part_enc = num_tree_enc ∘ closLang_const_part_enc' -/
def closLang_const_part_enc : const_part → app_list Nat := num_tree_enc ∘ closLang_const_part_enc'

/- HOL4: closLang_const_dec = (closLang_const_dec' ## I) ∘ num_tree_dec -/
def closLang_const_dec : List Nat → const × List Nat := PAIR_MAP closLang_const_dec' I ∘ num_tree_dec

/- HOL4: closLang_const_enc = num_tree_enc ∘ closLang_const_enc' -/
def closLang_const_enc : const → app_list Nat := num_tree_enc ∘ closLang_const_enc'

/- HOL4: closLang_block_op_dec = (closLang_block_op_dec' ## I) ∘ num_tree_dec -/
def closLang_block_op_dec : List Nat → block_op × List Nat := PAIR_MAP closLang_block_op_dec' I ∘ num_tree_dec

/- HOL4: closLang_block_op_enc = num_tree_enc ∘ closLang_block_op_enc' -/
def closLang_block_op_enc : block_op → app_list Nat := num_tree_enc ∘ closLang_block_op_enc'

/- HOL4: backend_common_tra_dec = (backend_common_tra_dec' ## I) ∘ num_tree_dec -/
def backend_common_tra_dec : List Nat → tra × List Nat := PAIR_MAP backend_common_tra_dec' I ∘ num_tree_dec

/- HOL4: backend_common_tra_enc = num_tree_enc ∘ backend_common_tra_enc' -/
def backend_common_tra_enc : tra → app_list Nat := num_tree_enc ∘ backend_common_tra_enc'

/- HOL4: backend_common_smallnum_op_dec = (backend_common_smallnum_op_dec' ## I) ∘ num_tree_dec -/
def backend_common_smallnum_op_dec : List Nat → smallnum_op × List Nat :=
  PAIR_MAP backend_common_smallnum_op_dec' I ∘ num_tree_dec

/- HOL4: backend_common_smallnum_op_enc = num_tree_enc ∘ backend_common_smallnum_op_enc' -/
def backend_common_smallnum_op_enc : smallnum_op → app_list Nat :=
  num_tree_enc ∘ backend_common_smallnum_op_enc'

/- HOL4: backend_common_opw_dec = (backend_common_opw_dec' ## I) ∘ num_tree_dec -/
def backend_common_opw_dec : List Nat → opw × List Nat := PAIR_MAP backend_common_opw_dec' I ∘ num_tree_dec

/- HOL4: backend_common_opw_enc = num_tree_enc ∘ backend_common_opw_enc' -/
def backend_common_opw_enc : opw → app_list Nat := num_tree_enc ∘ backend_common_opw_enc'

/- HOL4: ast_word_size_dec = (ast_word_size_dec' ## I) ∘ num_tree_dec -/
def ast_word_size_dec : List Nat → word_size × List Nat := PAIR_MAP ast_word_size_dec' I ∘ num_tree_dec

/- HOL4: ast_word_size_enc = num_tree_enc ∘ ast_word_size_enc' -/
def ast_word_size_enc : word_size → app_list Nat := num_tree_enc ∘ ast_word_size_enc'

/- HOL4: ast_thunk_op_dec = (ast_thunk_op_dec' ## I) ∘ num_tree_dec -/
def ast_thunk_op_dec : List Nat → thunk_op × List Nat := PAIR_MAP ast_thunk_op_dec' I ∘ num_tree_dec

/- HOL4: ast_thunk_op_enc = num_tree_enc ∘ ast_thunk_op_enc' -/
def ast_thunk_op_enc : thunk_op → app_list Nat := num_tree_enc ∘ ast_thunk_op_enc'

/- HOL4: ast_thunk_mode_dec = (ast_thunk_mode_dec' ## I) ∘ num_tree_dec -/
def ast_thunk_mode_dec : List Nat → thunk_mode × List Nat := PAIR_MAP ast_thunk_mode_dec' I ∘ num_tree_dec

/- HOL4: ast_thunk_mode_enc = num_tree_enc ∘ ast_thunk_mode_enc' -/
def ast_thunk_mode_enc : thunk_mode → app_list Nat := num_tree_enc ∘ ast_thunk_mode_enc'

/- HOL4: ast_test_dec = (ast_test_dec' ## I) ∘ num_tree_dec -/
def ast_test_dec : List Nat → test × List Nat := PAIR_MAP ast_test_dec' I ∘ num_tree_dec

/- HOL4: ast_test_enc = num_tree_enc ∘ ast_test_enc' -/
def ast_test_enc : test → app_list Nat := num_tree_enc ∘ ast_test_enc'

/- HOL4: ast_shift_dec = (ast_shift_dec' ## I) ∘ num_tree_dec -/
def ast_shift_dec : List Nat → shift × List Nat := PAIR_MAP ast_shift_dec' I ∘ num_tree_dec

/- HOL4: ast_shift_enc = num_tree_enc ∘ ast_shift_enc' -/
def ast_shift_enc : shift → app_list Nat := num_tree_enc ∘ ast_shift_enc'

/- HOL4: ast_prim_type_dec = (ast_prim_type_dec' ## I) ∘ num_tree_dec -/
def ast_prim_type_dec : List Nat → prim_type × List Nat := PAIR_MAP ast_prim_type_dec' I ∘ num_tree_dec

/- HOL4: ast_prim_type_enc = num_tree_enc ∘ ast_prim_type_enc' -/
def ast_prim_type_enc : prim_type → app_list Nat := num_tree_enc ∘ ast_prim_type_enc'

/- HOL4: ast_opb_dec = (ast_opb_dec' ## I) ∘ num_tree_dec -/
def ast_opb_dec : List Nat → opb × List Nat := PAIR_MAP ast_opb_dec' I ∘ num_tree_dec

/- HOL4: ast_opb_enc = num_tree_enc ∘ ast_opb_enc' -/
def ast_opb_enc : opb → app_list Nat := num_tree_enc ∘ ast_opb_enc'

/- HOL4: ast_op_dec = (ast_op_dec' ## I) ∘ num_tree_dec -/
def ast_op_dec : List Nat → ast.op × List Nat := PAIR_MAP ast_op_dec' I ∘ num_tree_dec

/- HOL4: ast_op_enc = num_tree_enc ∘ ast_op_enc' -/
def ast_op_enc : ast.op → app_list Nat := num_tree_enc ∘ ast_op_enc'

/- HOL4: ast_lit_dec = (ast_lit_dec' ## I) ∘ num_tree_dec -/
def ast_lit_dec : List Nat → ast.lit × List Nat := PAIR_MAP ast_lit_dec' I ∘ num_tree_dec

/- HOL4: ast_lit_enc = num_tree_enc ∘ ast_lit_enc' -/
def ast_lit_enc : ast.lit → app_list Nat := num_tree_enc ∘ ast_lit_enc'

/- HOL4: ast_div_round_dec = (ast_div_round_dec' ## I) ∘ num_tree_dec -/
def ast_div_round_dec : List Nat → div_round × List Nat := PAIR_MAP ast_div_round_dec' I ∘ num_tree_dec

/- HOL4: ast_div_round_enc = num_tree_enc ∘ ast_div_round_enc' -/
def ast_div_round_enc : div_round → app_list Nat := num_tree_enc ∘ ast_div_round_enc'

/- HOL4: ast_arith_dec = (ast_arith_dec' ## I) ∘ num_tree_dec -/
def ast_arith_dec : List Nat → arith × List Nat := PAIR_MAP ast_arith_dec' I ∘ num_tree_dec

/- HOL4: ast_arith_enc = num_tree_enc ∘ ast_arith_enc' -/
def ast_arith_enc : arith → app_list Nat := num_tree_enc ∘ ast_arith_enc'

end backend_enc_dec

namespace backend_enc_dec
open HOL
open asm (arch_width)
open ast (arith div_round opb prim_type shift test thunk_mode thunk_op word_size)
open backend (config)
open backend_common (opw smallnum_op tra)
open closLang (block_op const const_part glob_op int_op mem_op word_op)
open clos_known (val_approx)
open data_to_word (gc_kind)
open ffi (ffiname shmem_op)
open fpSem (fp_bop fp_cmp_t fp_top fp_uop)
open misc (app_list append)
open mlstring (mlstring)
open num_list_enc_dec (enc_dec_ok)
open num_tree_enc_dec (num_tree)
open presLang (tap_config)
open source_to_flat (glob_info var_name)

/- HOL4: backend_common_tra_dec' (backend_common_tra_enc' x) = x -/
theorem backend_common_tra_enc'_thm (x : tra) : backend_common_tra_dec' (backend_common_tra_enc' x) = x := by
  induction x <;> simp [backend_common_tra_enc', backend_common_tra_dec', num_tree_enc_dec.nth, num_tree_enc_dec.num_dec_enc', *]

/- HOL4: closLang_const_dec' (closLang_const_enc' x) = x -/
theorem closLang_const_enc'_thm (x : const) : closLang_const_dec' (closLang_const_enc' x) = x := by
  let rec go : ∀ y : const, closLang_const_dec' (closLang_const_enc' y) = y := fun y => by
    cases y <;> simp [closLang_const_enc', closLang_const_dec', num_tree_enc_dec.nth, num_tree_enc_dec.num_dec_enc', num_tree_enc_dec.int_dec_enc', num_tree_enc_dec.word64_dec_enc']
    · apply num_tree_enc_dec.list_enc'_mem
      intro z hz
      exact go z
    · exact num_tree_enc_dec.mlstring_dec_enc' _
    termination_by y => sizeOf y
    decreasing_by
      have := List.sizeOf_lt_of_mem hz
      simp_wf
      omega
  exact go x

/- HOL4: word8_dec' (word8_enc' n) = n -/
theorem word8_dec_enc' (n : word (Fin 8)) : word8_dec' (word8_enc' n) = n := by
  simp [word8_enc', word8_dec']

/- HOL4: ∀x. closLang_exp_dec' (closLang_exp_enc' x) = x -/
theorem closLang_exp_enc'_thm (x : closLang.exp) : closLang_exp_dec' (closLang_exp_enc' x) = x := by
  open Aux.M16PartC in
  open num_tree_enc_dec (nth list_dec' list_enc' num_dec' num_enc' pair_dec' pair_enc') in
  have hs (s : mlstring) : mlstring_dec' (mlstring_enc' s) = s := by
    cases s with
    | implode cs =>
      exact congrArg mlstring.implode
        (list_roundtrip char_roundtrip cs)
  have htra (t : tra) : backend_common_tra_dec' (backend_common_tra_enc' t) = t := by
    induction t <;> simp [backend_common_tra_enc', backend_common_tra_dec', nth, nat_roundtrip, *]
  have ht (t : test) : ast_test_dec' (ast_test_enc' t) = t := by
    cases t <;> first | rfl | cases ‹opb› <;> rfl
  have hc (c : const) : closLang_const_dec' (closLang_const_enc' c) = c := by
    induction c using closLang.const.rec
        (motive_2 := fun cs => list_dec' closLang_const_dec' (list_enc' closLang_const_enc' cs) = cs) with
    | nil => rfl
    | cons y ys hy hys => exact congr (congrArg List.cons hy) hys
    | _ => simp [closLang_const_enc', closLang_const_dec', nth, nat_roundtrip,
        int_roundtrip, word_roundtrip, *]
  have hp (c : const_part) : closLang_const_part_dec' (closLang_const_part_enc' c) = c := by
    cases c <;> simp [closLang_const_part_enc', closLang_const_part_dec', nth, nat_roundtrip,
      list_roundtrip nat_roundtrip, int_roundtrip, word_roundtrip, hs]
  have hb (b : block_op) : closLang_block_op_dec' (closLang_block_op_enc' b) = b := by
    cases b <;> try rfl
    all_goals simp [closLang_block_op_enc', closLang_block_op_dec', nth,
      ht, hc, hp, list_roundtrip hp]
  have hi (i : int_op) : closLang_int_op_dec' (closLang_int_op_enc' i) = i := by
    cases i <;> first | rfl | cases ‹smallnum_op› <;> rfl |
      simp [closLang_int_op_enc', closLang_int_op_dec', nth, int_roundtrip, prop_roundtrip]
  have hm (m : mem_op) : closLang_mem_op_dec' (closLang_mem_op_enc' m) = m := by
    have ho (o : opb) : ast_opb_dec' (ast_opb_enc' o) = o := by cases o <;> rfl
    cases m <;> try rfl
    all_goals simp [closLang_mem_op_enc', closLang_mem_op_dec', nth, prop_roundtrip, ho]
  have hw (w : word_op) : closLang_word_op_dec' (closLang_word_op_enc' w) = w := by
    have hsz (s : word_size) : ast_word_size_dec' (ast_word_size_enc' s) = s := by cases s <;> rfl
    have hsh (s : shift) : ast_shift_dec' (ast_shift_enc' s) = s := by cases s <;> rfl
    have how (o : opw) : backend_common_opw_dec' (backend_common_opw_enc' o) = o := by cases o <;> rfl
    cases w <;> simp [closLang_word_op_enc', closLang_word_op_dec', nth,
      prop_roundtrip, nat_roundtrip, ht, hsz, hsh, how]
    all_goals first
      | cases ‹fpSem.fp_cmp_t› <;> rfl
      | cases ‹fpSem.fp_uop› <;> rfl
      | cases ‹fpSem.fp_bop› <;> rfl
      | cases ‹fpSem.fp_top› <;> rfl
  have hop (o : closLang.op) : closLang_op_dec' (closLang_op_enc' o) = o := by
    have hth (th : thunk_op) : ast_thunk_op_dec' (ast_thunk_op_enc' th) = th := by
      cases th <;> first | rfl | cases ‹thunk_mode› <;> rfl
    have hg (g : glob_op) : closLang_glob_op_dec' (closLang_glob_op_enc' g) = g := by
      cases g <;> rfl
    cases o <;> simp [closLang_op_enc', closLang_op_dec', nth, nat_roundtrip, hs,
      hi, hw, hb, hg, hm, hth]
  -- Letrec stores a list of numbered bodies, in addition to ordinary expression lists.
  induction x using closLang.exp.rec
      (motive_2 := fun xs => list_dec' closLang_exp_dec' (list_enc' closLang_exp_enc' xs) = xs)
      (motive_3 := fun ps => list_dec' (pair_dec' num_dec' closLang_exp_dec')
        (list_enc' (pair_enc' num_enc' closLang_exp_enc') ps) = ps)
      (motive_4 := fun p => pair_dec' num_dec' closLang_exp_dec'
        (pair_enc' num_enc' closLang_exp_enc' p) = p) with
  | mk n y hy => exact congrArg (Prod.mk n) hy
  | _ =>
    first
    | rfl
    | rename_i y ys hy hys
      exact congr (congrArg List.cons hy) hys
    | simp [closLang_exp_enc', closLang_exp_dec', nth, nat_roundtrip,
        list_roundtrip hs, option_roundtrip nat_roundtrip,
        option_roundtrip (list_roundtrip nat_roundtrip), *]

/- HOL4: ∀x. bvl_exp_dec' (bvl_exp_enc' x) = x -/
theorem bvl_exp_enc'_thm (x : bvl.exp) : bvl_exp_dec' (bvl_exp_enc' x) = x := by
  open Aux.M16PartC in
  open num_tree_enc_dec (nth list_dec' list_enc') in
  -- An Op with no arguments isolates the operation field of the expression codec.
  have hop (o : closLang.op) : closLang_op_dec' (closLang_op_enc' o) = o := by
    have hx := closLang_exp_enc'_thm
      (closLang.Op backend_common.None o [])
    simp [closLang_exp_enc', closLang_exp_dec', nth] at hx
    exact hx.2.1
  induction x using bvl.exp.rec
      (motive_2 := fun xs => list_dec' bvl_exp_dec' (list_enc' bvl_exp_enc' xs) = xs) with
  | nil => rfl
  | cons x xs hx hxs => exact congr (congrArg List.cons hx) hxs
  | _ => simp [bvl_exp_enc', bvl_exp_dec', nth,
      nat_roundtrip, option_roundtrip nat_roundtrip, *]

/- HOL4: ∀x. bvi_exp_dec' (bvi_exp_enc' x) = x -/
theorem bvi_exp_enc'_thm (x : bvi.exp) : bvi_exp_dec' (bvi_exp_enc' x) = x := by
  open Aux.M16PartC in
  open num_tree_enc_dec (nth list_dec' list_enc' option_dec' option_enc') in
  -- An Op with no arguments isolates the operation field of the expression codec.
  have hop (o : closLang.op) : closLang_op_dec' (closLang_op_enc' o) = o := by
    have hx := closLang_exp_enc'_thm
      (closLang.Op backend_common.None o [])
    simp [closLang_exp_enc', closLang_exp_dec', nth] at hx
    exact hx.2.1
  induction x using bvi.exp.rec
      (motive_2 := fun xs => list_dec' bvi_exp_dec' (list_enc' bvi_exp_enc' xs) = xs)
      (motive_3 := fun o => option_dec' bvi_exp_dec' (option_enc' bvi_exp_enc' o) = o) with
  | nil => rfl
  | cons x xs hx hxs => exact congr (congrArg List.cons hx) hxs
  | none => rfl
  | some x hx => exact congrArg some hx
  | _ => simp [bvi_exp_enc', bvi_exp_dec', nth,
      nat_roundtrip, option_roundtrip nat_roundtrip, *]

/- HOL4: ∀x. clos_known_val_approx_dec' (clos_known_val_approx_enc' x) = x -/
theorem clos_known_val_approx_enc'_thm (x : val_approx) :
    clos_known_val_approx_dec' (clos_known_val_approx_enc' x) = x := by
  open Aux.M16PartC in
  open num_tree_enc_dec (nth list_dec' list_enc') in
  have he := closLang_exp_enc'_thm
  induction x using clos_known.val_approx.rec
      (motive_2 := fun xs => list_dec' clos_known_val_approx_dec' (list_enc' clos_known_val_approx_enc' xs) = xs) with
  | nil => rfl
  | cons x xs hx hxs => exact congr (congrArg List.cons hx) hxs
  | _ => simp [clos_known_val_approx_enc', clos_known_val_approx_dec', nth,
      nat_roundtrip, int_roundtrip, *]

/- HOL4: ∀c. backend_config_dec (append (backend_config_enc c)) = (c,[]) -/
theorem config_dec_thm (c : config) : backend_config_dec (append (backend_config_enc c)) = (c, []) := by
  open Aux.M16PartC in
  open num_tree_enc_dec (nth) in
  have hVar : Reads source_to_flat_var_name_enc source_to_flat_var_name_dec := by
    apply reads_of_codec
    have hs (s : mlstring) : mlstring_dec' (mlstring_enc' s) = s := by
      cases s with
      | implode cs => exact congrArg mlstring.implode (list_roundtrip char_roundtrip cs)
    have ht (t : tra) : backend_common_tra_dec' (backend_common_tra_enc' t) = t := by
      induction t <;> simp [backend_common_tra_enc', backend_common_tra_dec', nth, nat_roundtrip, *]
    have hl (l : ast.lit) : ast_lit_dec' (ast_lit_enc' l) = l := by
      cases l <;> simp [ast_lit_enc', ast_lit_dec', nth, int_roundtrip, char_roundtrip,
        hs, word8_dec_enc', word_roundtrip]
    have ho (o : ast.op) : ast_op_dec' (ast_op_enc' o) = o := by
      have ha (a : arith) : ast_arith_dec' (ast_arith_enc' a) = a := by
        cases a <;> first | rfl | cases ‹div_round› <;> rfl | cases ‹shift› <;> rfl
      have htest (t : test) : ast_test_dec' (ast_test_enc' t) = t := by
        cases t <;> first | rfl | cases ‹opb› <;> rfl
      have hp (p : prim_type) : ast_prim_type_dec' (ast_prim_type_enc' p) = p := by
        cases p <;> first | rfl | cases ‹word_size› <;> rfl
      have hth (t : thunk_op) : ast_thunk_op_dec' (ast_thunk_op_enc' t) = t := by
        cases t <;> first | rfl | cases ‹thunk_mode› <;> rfl
      cases o <;> try rfl
      all_goals simp [ast_op_enc', ast_op_dec', nth, hs, ha, htest, hp, hth]
    have hg (g : glob_info) : source_to_flat_glob_info_dec' (source_to_flat_glob_info_enc' g) = g := by
      cases g <;> simp [source_to_flat_glob_info_enc', source_to_flat_glob_info_dec',
        nth, hl, ho, nat_roundtrip]
    apply tree_codec source_to_flat_var_name_enc' source_to_flat_var_name_dec'
    intro x
    cases x <;> simp [source_to_flat_var_name_enc', source_to_flat_var_name_dec',
      nth, ht, hg, hs, nat_roundtrip]
  have hWidth : Reads asm_arch_width_enc asm_arch_width_dec := by
    apply reads_of_codec
    apply tree_codec asm_arch_width_enc' asm_arch_width_dec'
    intro w
    cases w <;> rfl
  have hGC : Reads data_to_word_gc_kind_enc data_to_word_gc_kind_dec := by
    apply reads_of_codec
    apply tree_codec data_to_word_gc_kind_enc' data_to_word_gc_kind_dec'
    intro g
    cases g <;> simp [data_to_word_gc_kind_enc', data_to_word_gc_kind_dec', nth,
      list_roundtrip nat_roundtrip]
  have hFfi : Reads ffi_ffiname_enc ffi_ffiname_dec := by
    apply reads_of_codec
    apply tree_codec ffi_ffiname_enc' ffi_ffiname_dec'
    have hs (s : mlstring) : mlstring_dec' (mlstring_enc' s) = s := by
      cases s with
      | implode cs => exact congrArg mlstring.implode (list_roundtrip char_roundtrip cs)
    intro f
    cases f <;> simp [ffi_ffiname_enc', ffi_ffiname_dec', nth, hs]
    cases ‹shmem_op› <;> rfl
  have hTap : Reads presLang_tap_config_enc presLang_tap_config_dec := by
    apply reads_of_codec
    apply tree_codec presLang_tap_config_enc' presLang_tap_config_dec'
    intro t
    cases t
    simp [presLang_tap_config_enc', presLang_tap_config_dec', nth, prop_roundtrip]
  have hExp : Reads closLang_exp_enc closLang_exp_dec :=
    reads_of_codec (tree_codec closLang_exp_enc' closLang_exp_dec' closLang_exp_enc'_thm)
  have hVal : Reads clos_known_val_approx_enc clos_known_val_approx_dec :=
    reads_of_codec (tree_codec clos_known_val_approx_enc' clos_known_val_approx_dec' clos_known_val_approx_enc'_thm)
  have hBvl : Reads bvl_exp_enc bvl_exp_dec :=
    reads_of_codec (tree_codec bvl_exp_enc' bvl_exp_dec' bvl_exp_enc'_thm)
  have hBvi : Reads bvi_exp_enc bvi_exp_dec :=
    reads_of_codec (tree_codec bvi_exp_enc' bvi_exp_dec' bvi_exp_enc'_thm)
  have hn := readNum
  have hb := readBool
  have hSymbols := list_codec (pair_codec readString (pair_codec hn hn))
  have hIndices : Reads source_to_flat_next_indices_enc source_to_flat_next_indices_dec := by
    refine record_codec (fun x : source_to_flat.next_indices => (x.vidx, x.tidx, x.eidx))
      (pair_codec hn (pair_codec hn hn)) ?_
    intro x
    rfl
  have hEnv : Reads source_to_flat_environment_enc source_to_flat_environment_dec := by
    refine record_codec (fun x : source_to_flat.environment => (x.c, x.v))
      (pair_codec (namespace_codec (pair_codec hn (option_codec (pair_codec hn (list_codec
        (pair_codec hn hn)))))) (namespace_codec hVar)) ?_
    intro x
    rfl
  have hStore : Reads source_to_flat_environment_store_enc source_to_flat_environment_store_dec := by
    refine record_codec (fun x : source_to_flat.environment_store => (x.next, x.env_gens))
      (pair_codec hn (spt_codec (spt_codec hEnv))) ?_
    intro x
    rfl
  have hPat : Reads flat_pattern_config_enc flat_pattern_config_dec := by
    refine record_codec (fun x : flat_pattern.config => x.pat_heuristic)
      hn ?_
    intro x
    rfl
  have hSource : Reads source_to_flat_config_enc source_to_flat_config_dec := by
    refine record_codec (fun x : source_to_flat.config => (x.next, x.mod_env, x.pattern_cfg, x.envs))
      (pair_codec hIndices (pair_codec hEnv (pair_codec hPat hStore))) ?_
    intro x
    rfl
  have hKnown : Reads clos_known_config_enc clos_known_config_dec := by
    refine record_codec (fun x : clos_known.config => (x.inline_max_body_size, x.inline_factor, x.initial_inline_factor,
        x.val_approx_spt))
      (pair_codec hn (pair_codec hn (pair_codec hn (spt_codec hVal)))) ?_
    intro x
    rfl
  have hClos : Reads clos_to_bvl_config_enc clos_to_bvl_config_dec := by
    refine record_codec (fun x : clos_to_bvl.config => (x.next_loc, x.start, x.do_mti, x.known_conf, x.do_call,
        x.call_state, x.max_app))
      (pair_codec hn (pair_codec hn (pair_codec hb (pair_codec (option_codec hKnown) (pair_codec
        hb (pair_codec (pair_codec (spt_codec readUnit) (list_codec (pair_codec hn
        (pair_codec hn hExp)))) hn)))))) ?_
    intro x
    rfl
  have hInline : Reads bvl_to_bvi_config_enc bvl_to_bvi_config_dec := by
    refine record_codec (fun x : bvl_to_bvi.config => (x.inline_size_limit, x.exp_cut, x.split_main_at_seq,
        x.next_name1, x.next_name2, x.next_name3, x.do_tailrec,
        x.do_tmc, x.inlines, x.bvi_inlines))
      (pair_codec hn (pair_codec hn (pair_codec hb (pair_codec hn (pair_codec hn (pair_codec hn
        (pair_codec hb (pair_codec hb (pair_codec (spt_codec (pair_codec hn hBvl))
        (spt_codec (pair_codec hn hBvi))))))))))) ?_
    intro x
    rfl
  have hData : Reads data_to_word_config_enc data_to_word_config_dec := by
    refine record_codec (fun x : data_to_word.config => (x.tag_bits, x.len_bits, x.pad_bits, x.len_size, x.arch_width,
        x.has_div, x.has_longdiv, x.has_imul, x.has_idiv,
        x.has_fp_ops, x.has_fp_tern, x.be, x.call_empty_ffi,
        x.gc_kind))
      (pair_codec hn (pair_codec hn (pair_codec hn (pair_codec hn (pair_codec hWidth (pair_codec
        hb (pair_codec hb (pair_codec hb (pair_codec hb (pair_codec hb (pair_codec hb
        (pair_codec hb (pair_codec hb hGC))))))))))))) ?_
    intro x
    rfl
  have hWord : Reads word_to_word_config_enc word_to_word_config_dec := by
    refine record_codec (fun x : word_to_word.config => (x.reg_alg, x.col_oracle))
      (pair_codec hn (list_codec (option_codec (spt_codec hn)))) ?_
    intro x
    rfl
  have hStack : Reads word_to_stack_config_enc word_to_stack_config_dec := by
    refine record_codec (fun x : word_to_stack.config => (x.bitmaps_length, x.stack_frame_size))
      (pair_codec hn (spt_codec hn)) ?_
    intro x
    rfl
  have hLab : Reads stack_to_lab_config_enc stack_to_lab_config_dec := by
    refine record_codec (fun x : stack_to_lab.config => (x.reg_names, x.jump, x.perf_calls))
      (pair_codec (spt_codec hn) (pair_codec hb hb)) ?_
    intro x
    rfl
  have hMem : Reads lab_to_target_shmem_info_num_enc lab_to_target_shmem_info_num_dec := by
    refine record_codec (fun x : lab_to_target.shmem_info_num => (x.entry_pc, x.nbytes, x.addr_reg, x.addr_off, x.reg, x.exit_pc))
      (pair_codec hn (pair_codec readWord (pair_codec hn (pair_codec readInt
        (pair_codec hn hn))))) ?_
    intro x
    rfl
  have hTarget : Reads lab_to_target_config_enc lab_to_target_config_dec := by
    refine record_codec (fun x : lab_to_target.config => (x.labels, x.sec_pos_len, x.pos, x.init_clock, x.ffi_names,
        x.shmem_extra, x.hash_size))
      (pair_codec (spt_codec (spt_codec hn)) (pair_codec hSymbols (pair_codec hn (pair_codec hn
        (pair_codec (option_codec (list_codec hFfi)) (pair_codec (list_codec hMem) hn)))))) ?_
    intro x
    rfl
  have hBackend : Reads backend_config_enc backend_config_dec := by
    refine record_codec (fun x : backend.config => (x.source_conf, x.clos_conf, x.bvl_conf, x.data_conf,
        x.word_to_word_conf, x.word_conf, x.stack_conf,
        x.lab_conf, x.symbols, x.tap_conf, x.exported))
      (pair_codec hSource (pair_codec hClos (pair_codec hInline (pair_codec hData (pair_codec
        hWord (pair_codec hStack (pair_codec hLab (pair_codec hTarget (pair_codec hSymbols
        (pair_codec hTap (list_codec readString))))))))))) ?_
    intro x
    rfl
  exact hBackend c []

/- HOL4: decode_backend_config (encode_backend_config c) = c -/
theorem encode_backend_config_thm (c : config) : decode_backend_config (encode_backend_config c) = c := by
  simp [decode_backend_config, encode_backend_config, num_list_enc_dec.rev_nums_to_chars_thm,
    num_list_enc_dec.append_rev_thm, num_list_enc_dec.chars_to_nums_nums_to_chars,
    List.reverse_reverse, config_dec_thm]

/- HOL4: enc_dec_ok source_to_flat_var_name_enc source_to_flat_var_name_dec -/
theorem source_to_flat_var_name_enc_dec_ok :
    enc_dec_ok source_to_flat_var_name_enc source_to_flat_var_name_dec := by
  open Aux.M16PartC in
  open num_tree_enc_dec (nth) in
  have hs (s : mlstring) : mlstring_dec' (mlstring_enc' s) = s := by
    cases s with
    | implode cs => exact congrArg mlstring.implode (list_roundtrip char_roundtrip cs)
  have ht (t : tra) : backend_common_tra_dec' (backend_common_tra_enc' t) = t := by
    induction t <;> simp [backend_common_tra_enc', backend_common_tra_dec', nth, nat_roundtrip, *]
  have hl (l : ast.lit) : ast_lit_dec' (ast_lit_enc' l) = l := by
    cases l <;> simp [ast_lit_enc', ast_lit_dec', nth, int_roundtrip, char_roundtrip,
      hs, word8_dec_enc', word_roundtrip]
  have ho (o : ast.op) : ast_op_dec' (ast_op_enc' o) = o := by
    have ha (a : arith) : ast_arith_dec' (ast_arith_enc' a) = a := by
      cases a <;> first | rfl | cases ‹div_round› <;> rfl | cases ‹shift› <;> rfl
    have htest (t : test) : ast_test_dec' (ast_test_enc' t) = t := by
      cases t <;> first | rfl | cases ‹opb› <;> rfl
    have hp (p : prim_type) : ast_prim_type_dec' (ast_prim_type_enc' p) = p := by
      cases p <;> first | rfl | cases ‹word_size› <;> rfl
    have hth (t : thunk_op) : ast_thunk_op_dec' (ast_thunk_op_enc' t) = t := by
      cases t <;> first | rfl | cases ‹thunk_mode› <;> rfl
    cases o <;> try rfl
    all_goals simp [ast_op_enc', ast_op_dec', nth, hs, ha, htest, hp, hth]
  have hg (g : glob_info) : source_to_flat_glob_info_dec' (source_to_flat_glob_info_enc' g) = g := by
    cases g <;> simp [source_to_flat_glob_info_enc', source_to_flat_glob_info_dec',
      nth, hl, ho, nat_roundtrip]
  apply tree_codec source_to_flat_var_name_enc' source_to_flat_var_name_dec'
  intro x
  cases x <;> simp [source_to_flat_var_name_enc', source_to_flat_var_name_dec',
    nth, ht, hg, hs, nat_roundtrip]

/- HOL4: ∀x. source_to_flat_var_name_dec' (source_to_flat_var_name_enc' x) = x -/
theorem source_to_flat_var_name_enc'_thm (x : var_name) :
    source_to_flat_var_name_dec' (source_to_flat_var_name_enc' x) = x := by
  exact Aux.M16PartC.tree_inverse source_to_flat_var_name_enc' source_to_flat_var_name_dec'
    source_to_flat_var_name_enc_dec_ok x

/- HOL4: enc_dec_ok source_to_flat_glob_info_enc source_to_flat_glob_info_dec -/
theorem source_to_flat_glob_info_enc_dec_ok :
    enc_dec_ok source_to_flat_glob_info_enc source_to_flat_glob_info_dec := by
  apply Aux.M16PartC.tree_codec source_to_flat_glob_info_enc' source_to_flat_glob_info_dec'
  intro g
  have h := source_to_flat_var_name_enc'_thm (source_to_flat.Glob backend_common.None 0 g)
  simp [source_to_flat_var_name_dec', source_to_flat_var_name_enc', num_tree_enc_dec.nth] at h
  exact h.2.2

/- HOL4: ∀x. source_to_flat_glob_info_dec' (source_to_flat_glob_info_enc' x) = x -/
theorem source_to_flat_glob_info_enc'_thm (x : glob_info) :
    source_to_flat_glob_info_dec' (source_to_flat_glob_info_enc' x) = x := by
  exact Aux.M16PartC.tree_inverse source_to_flat_glob_info_enc' source_to_flat_glob_info_dec'
    source_to_flat_glob_info_enc_dec_ok x

/- HOL4: enc_dec_ok presLang_tap_config_enc presLang_tap_config_dec -/
theorem presLang_tap_config_enc_dec_ok : enc_dec_ok presLang_tap_config_enc presLang_tap_config_dec := by
  apply num_tree_enc_dec.imp_enc_dec_ok
  intro x
  cases x
  simp [presLang_tap_config_enc', presLang_tap_config_dec', num_tree_enc_dec.nth, num_tree_enc_dec.bool_dec_enc']

/- HOL4: ∀x. presLang_tap_config_dec' (presLang_tap_config_enc' x) = x -/
theorem presLang_tap_config_enc'_thm (x : tap_config) :
    presLang_tap_config_dec' (presLang_tap_config_enc' x) = x := by
  cases x
  simp [presLang_tap_config_enc', presLang_tap_config_dec', num_tree_enc_dec.nth, num_tree_enc_dec.bool_dec_enc']

/- HOL4: enc_dec_ok mlstring_enc mlstring_dec -/
theorem mlstring_enc_dec_ok : enc_dec_ok mlstring_enc mlstring_dec := by
  apply num_tree_enc_dec.imp_enc_dec_ok
  exact num_tree_enc_dec.mlstring_dec_enc'

/- HOL4: ∀x. mlstring_dec' (mlstring_enc' x) = x -/
theorem mlstring_enc'_thm (x : mlstring) : mlstring_dec' (mlstring_enc' x) = x := by
  exact num_tree_enc_dec.mlstring_dec_enc' x

/- HOL4: enc_dec_ok fpSem_fp_uop_enc fpSem_fp_uop_dec -/
theorem fpSem_fp_uop_enc_dec_ok : enc_dec_ok fpSem_fp_uop_enc fpSem_fp_uop_dec := by
  apply num_tree_enc_dec.imp_enc_dec_ok
  intro x
  cases x <;> simp [fpSem_fp_uop_enc', fpSem_fp_uop_dec']

/- HOL4: ∀x. fpSem_fp_uop_dec' (fpSem_fp_uop_enc' x) = x -/
theorem fpSem_fp_uop_enc'_thm (x : fp_uop) : fpSem_fp_uop_dec' (fpSem_fp_uop_enc' x) = x := by
  cases x <;> simp [fpSem_fp_uop_enc', fpSem_fp_uop_dec']

/- HOL4: enc_dec_ok fpSem_fp_top_enc fpSem_fp_top_dec -/
theorem fpSem_fp_top_enc_dec_ok : enc_dec_ok fpSem_fp_top_enc fpSem_fp_top_dec := by
  apply num_tree_enc_dec.imp_enc_dec_ok
  intro x
  cases x <;> simp [fpSem_fp_top_enc', fpSem_fp_top_dec']

/- HOL4: ∀x. fpSem_fp_top_dec' (fpSem_fp_top_enc' x) = x -/
theorem fpSem_fp_top_enc'_thm (x : fp_top) : fpSem_fp_top_dec' (fpSem_fp_top_enc' x) = x := by
  cases x <;> simp [fpSem_fp_top_enc', fpSem_fp_top_dec']

/- HOL4: enc_dec_ok fpSem_fp_cmp_enc fpSem_fp_cmp_dec -/
theorem fpSem_fp_cmp_enc_dec_ok : enc_dec_ok fpSem_fp_cmp_enc fpSem_fp_cmp_dec := by
  apply num_tree_enc_dec.imp_enc_dec_ok
  intro x
  cases x <;> simp [fpSem_fp_cmp_enc', fpSem_fp_cmp_dec']

/- HOL4: ∀x. fpSem_fp_cmp_dec' (fpSem_fp_cmp_enc' x) = x -/
theorem fpSem_fp_cmp_enc'_thm (x : fp_cmp_t) : fpSem_fp_cmp_dec' (fpSem_fp_cmp_enc' x) = x := by
  cases x <;> simp [fpSem_fp_cmp_enc', fpSem_fp_cmp_dec']

/- HOL4: enc_dec_ok fpSem_fp_bop_enc fpSem_fp_bop_dec -/
theorem fpSem_fp_bop_enc_dec_ok : enc_dec_ok fpSem_fp_bop_enc fpSem_fp_bop_dec := by
  apply num_tree_enc_dec.imp_enc_dec_ok
  intro x
  cases x <;> simp [fpSem_fp_bop_enc', fpSem_fp_bop_dec']

/- HOL4: ∀x. fpSem_fp_bop_dec' (fpSem_fp_bop_enc' x) = x -/
theorem fpSem_fp_bop_enc'_thm (x : fp_bop) : fpSem_fp_bop_dec' (fpSem_fp_bop_enc' x) = x := by
  cases x <;> simp [fpSem_fp_bop_enc', fpSem_fp_bop_dec']

/- HOL4: enc_dec_ok ffi_shmem_op_enc ffi_shmem_op_dec -/
theorem ffi_shmem_op_enc_dec_ok : enc_dec_ok ffi_shmem_op_enc ffi_shmem_op_dec := by
  apply num_tree_enc_dec.imp_enc_dec_ok
  intro x
  cases x <;> simp [ffi_shmem_op_enc', ffi_shmem_op_dec']

/- HOL4: ∀x. ffi_shmem_op_dec' (ffi_shmem_op_enc' x) = x -/
theorem ffi_shmem_op_enc'_thm (x : shmem_op) : ffi_shmem_op_dec' (ffi_shmem_op_enc' x) = x := by
  cases x <;> simp [ffi_shmem_op_enc', ffi_shmem_op_dec']

/- HOL4: enc_dec_ok ffi_ffiname_enc ffi_ffiname_dec -/
theorem ffi_ffiname_enc_dec_ok : enc_dec_ok ffi_ffiname_enc ffi_ffiname_dec := by
  apply num_tree_enc_dec.imp_enc_dec_ok
  intro x
  cases x <;> simp [ffi_ffiname_enc', ffi_ffiname_dec', num_tree_enc_dec.nth]
  · exact num_tree_enc_dec.mlstring_dec_enc' _
  · cases ‹shmem_op› <;> simp [ffi_shmem_op_enc', ffi_shmem_op_dec']

/- HOL4: ∀x. ffi_ffiname_dec' (ffi_ffiname_enc' x) = x -/
theorem ffi_ffiname_enc'_thm (x : ffiname) : ffi_ffiname_dec' (ffi_ffiname_enc' x) = x := by
  cases x <;> simp [ffi_ffiname_enc', ffi_ffiname_dec', num_tree_enc_dec.nth]
  · exact num_tree_enc_dec.mlstring_dec_enc' _
  · cases ‹shmem_op› <;> simp [ffi_shmem_op_enc', ffi_shmem_op_dec']

/- HOL4: enc_dec_ok data_to_word_gc_kind_enc data_to_word_gc_kind_dec -/
theorem data_to_word_gc_kind_enc_dec_ok : enc_dec_ok data_to_word_gc_kind_enc data_to_word_gc_kind_dec := by
  apply num_tree_enc_dec.imp_enc_dec_ok
  intro x
  cases x <;> simp [data_to_word_gc_kind_enc', data_to_word_gc_kind_dec', num_tree_enc_dec.nth]
  apply num_tree_enc_dec.list_enc'_thm
  intro x
  exact num_tree_enc_dec.num_dec_enc' x

/- HOL4: ∀x. data_to_word_gc_kind_dec' (data_to_word_gc_kind_enc' x) = x -/
theorem data_to_word_gc_kind_enc'_thm (x : gc_kind) :
    data_to_word_gc_kind_dec' (data_to_word_gc_kind_enc' x) = x := by
  cases x <;> simp [data_to_word_gc_kind_enc', data_to_word_gc_kind_dec', num_tree_enc_dec.nth]
  apply num_tree_enc_dec.list_enc'_thm
  intro x
  exact num_tree_enc_dec.num_dec_enc' x

/- HOL4: enc_dec_ok closLang_word_op_enc closLang_word_op_dec -/
theorem closLang_word_op_enc_dec_ok : enc_dec_ok closLang_word_op_enc closLang_word_op_dec := by
  apply num_tree_enc_dec.imp_enc_dec_ok
  intro x
  have hws : ∀ ws : word_size, ast_word_size_dec' (ast_word_size_enc' ws) = ws := by intro ws; cases ws <;> simp [ast_word_size_enc', ast_word_size_dec']
  have hopw : ∀ o : opw, backend_common_opw_dec' (backend_common_opw_enc' o) = o := by intro o; cases o <;> simp [backend_common_opw_enc', backend_common_opw_dec']
  have hsh : ∀ s : shift, ast_shift_dec' (ast_shift_enc' s) = s := by intro s; cases s <;> simp [ast_shift_enc', ast_shift_dec']
  have hopb : ∀ o : opb, ast_opb_dec' (ast_opb_enc' o) = o := by intro o; cases o <;> simp [ast_opb_enc', ast_opb_dec']
  have htest : ∀ t : test, ast_test_dec' (ast_test_enc' t) = t := by intro t; cases t <;> simp [ast_test_enc', ast_test_dec', num_tree_enc_dec.nth, hopb]
  have hcmp : ∀ c : fp_cmp_t, fpSem_fp_cmp_dec' (fpSem_fp_cmp_enc' c) = c := by intro c; cases c <;> simp [fpSem_fp_cmp_enc', fpSem_fp_cmp_dec']
  have huop : ∀ u : fp_uop, fpSem_fp_uop_dec' (fpSem_fp_uop_enc' u) = u := by intro u; cases u <;> simp [fpSem_fp_uop_enc', fpSem_fp_uop_dec']
  have hbop : ∀ b : fp_bop, fpSem_fp_bop_dec' (fpSem_fp_bop_enc' b) = b := by intro b; cases b <;> simp [fpSem_fp_bop_enc', fpSem_fp_bop_dec']
  have htop : ∀ t : fp_top, fpSem_fp_top_dec' (fpSem_fp_top_enc' t) = t := by intro t; cases t <;> simp [fpSem_fp_top_enc', fpSem_fp_top_dec']
  cases x <;> simp [closLang_word_op_enc', closLang_word_op_dec', num_tree_enc_dec.nth, hws, hopw, hsh, htest, hcmp, huop, hbop, htop, num_tree_enc_dec.bool_dec_enc', num_tree_enc_dec.num_dec_enc']

/- HOL4: ∀x. closLang_word_op_dec' (closLang_word_op_enc' x) = x -/
theorem closLang_word_op_enc'_thm (x : word_op) : closLang_word_op_dec' (closLang_word_op_enc' x) = x := by
  have hws : ∀ ws : word_size, ast_word_size_dec' (ast_word_size_enc' ws) = ws := by intro ws; cases ws <;> simp [ast_word_size_enc', ast_word_size_dec']
  have hopw : ∀ o : opw, backend_common_opw_dec' (backend_common_opw_enc' o) = o := by intro o; cases o <;> simp [backend_common_opw_enc', backend_common_opw_dec']
  have hsh : ∀ s : shift, ast_shift_dec' (ast_shift_enc' s) = s := by intro s; cases s <;> simp [ast_shift_enc', ast_shift_dec']
  have hopb : ∀ o : opb, ast_opb_dec' (ast_opb_enc' o) = o := by intro o; cases o <;> simp [ast_opb_enc', ast_opb_dec']
  have htest : ∀ t : test, ast_test_dec' (ast_test_enc' t) = t := by intro t; cases t <;> simp [ast_test_enc', ast_test_dec', num_tree_enc_dec.nth, hopb]
  have hcmp : ∀ c : fp_cmp_t, fpSem_fp_cmp_dec' (fpSem_fp_cmp_enc' c) = c := by intro c; cases c <;> simp [fpSem_fp_cmp_enc', fpSem_fp_cmp_dec']
  have huop : ∀ u : fp_uop, fpSem_fp_uop_dec' (fpSem_fp_uop_enc' u) = u := by intro u; cases u <;> simp [fpSem_fp_uop_enc', fpSem_fp_uop_dec']
  have hbop : ∀ b : fp_bop, fpSem_fp_bop_dec' (fpSem_fp_bop_enc' b) = b := by intro b; cases b <;> simp [fpSem_fp_bop_enc', fpSem_fp_bop_dec']
  have htop : ∀ t : fp_top, fpSem_fp_top_dec' (fpSem_fp_top_enc' t) = t := by intro t; cases t <;> simp [fpSem_fp_top_enc', fpSem_fp_top_dec']
  cases x <;> simp [closLang_word_op_enc', closLang_word_op_dec', num_tree_enc_dec.nth, hws, hopw, hsh, htest, hcmp, huop, hbop, htop, num_tree_enc_dec.bool_dec_enc', num_tree_enc_dec.num_dec_enc']

/- HOL4: enc_dec_ok closLang_op_enc closLang_op_dec -/
theorem closLang_op_enc_dec_ok : enc_dec_ok closLang_op_enc closLang_op_dec := by
  apply num_tree_enc_dec.imp_enc_dec_ok
  intro x
  have hws : ∀ ws : word_size, ast_word_size_dec' (ast_word_size_enc' ws) = ws := by intro ws; cases ws <;> simp [ast_word_size_enc', ast_word_size_dec']
  have hopw : ∀ o : opw, backend_common_opw_dec' (backend_common_opw_enc' o) = o := by intro o; cases o <;> simp [backend_common_opw_enc', backend_common_opw_dec']
  have hsh : ∀ s : shift, ast_shift_dec' (ast_shift_enc' s) = s := by intro s; cases s <;> simp [ast_shift_enc', ast_shift_dec']
  have hopb : ∀ o : opb, ast_opb_dec' (ast_opb_enc' o) = o := by intro o; cases o <;> simp [ast_opb_enc', ast_opb_dec']
  have htest : ∀ t : test, ast_test_dec' (ast_test_enc' t) = t := by intro t; cases t <;> simp [ast_test_enc', ast_test_dec', num_tree_enc_dec.nth, hopb]
  have hthm : ∀ m : thunk_mode, ast_thunk_mode_dec' (ast_thunk_mode_enc' m) = m := by intro m; cases m <;> simp [ast_thunk_mode_enc', ast_thunk_mode_dec']
  have htho : ∀ o : thunk_op, ast_thunk_op_dec' (ast_thunk_op_enc' o) = o := by intro o; cases o <;> simp [ast_thunk_op_enc', ast_thunk_op_dec', num_tree_enc_dec.nth, hthm]
  have hcp : ∀ c : const_part, closLang_const_part_dec' (closLang_const_part_enc' c) = c := by
    intro c
    cases c <;> simp [closLang_const_part_enc', closLang_const_part_dec', num_tree_enc_dec.nth, num_tree_enc_dec.num_dec_enc', num_tree_enc_dec.int_dec_enc', num_tree_enc_dec.word64_dec_enc']
    · apply num_tree_enc_dec.list_enc'_thm
      intro n
      exact num_tree_enc_dec.num_dec_enc' n
    · exact num_tree_enc_dec.mlstring_dec_enc' _
  have hbo : ∀ b : block_op, closLang_block_op_dec' (closLang_block_op_enc' b) = b := by
    intro b
    cases b <;> simp [closLang_block_op_enc', closLang_block_op_dec', num_tree_enc_dec.nth, num_tree_enc_dec.num_dec_enc', htest, hcp, closLang_const_enc'_thm]
    · apply num_tree_enc_dec.list_enc'_thm
      intro c
      exact hcp c
  have hcmp : ∀ c : fp_cmp_t, fpSem_fp_cmp_dec' (fpSem_fp_cmp_enc' c) = c := by intro c; cases c <;> simp [fpSem_fp_cmp_enc', fpSem_fp_cmp_dec']
  have huop : ∀ u : fp_uop, fpSem_fp_uop_dec' (fpSem_fp_uop_enc' u) = u := by intro u; cases u <;> simp [fpSem_fp_uop_enc', fpSem_fp_uop_dec']
  have hbop : ∀ b : fp_bop, fpSem_fp_bop_dec' (fpSem_fp_bop_enc' b) = b := by intro b; cases b <;> simp [fpSem_fp_bop_enc', fpSem_fp_bop_dec']
  have htop : ∀ t : fp_top, fpSem_fp_top_dec' (fpSem_fp_top_enc' t) = t := by intro t; cases t <;> simp [fpSem_fp_top_enc', fpSem_fp_top_dec']
  have hwo : ∀ o : word_op, closLang_word_op_dec' (closLang_word_op_enc' o) = o := by
    intro o
    cases o <;> simp [closLang_word_op_enc', closLang_word_op_dec', num_tree_enc_dec.nth, hws, hopw, hsh, htest, hcmp, huop, hbop, htop, num_tree_enc_dec.bool_dec_enc', num_tree_enc_dec.num_dec_enc']
  have hgo : ∀ o : glob_op, closLang_glob_op_dec' (closLang_glob_op_enc' o) = o := by intro o; cases o <;> simp [closLang_glob_op_enc', closLang_glob_op_dec', num_tree_enc_dec.nth, num_tree_enc_dec.num_dec_enc']
  have hio : ∀ o : int_op, closLang_int_op_dec' (closLang_int_op_enc' o) = o := by
    intro o
    cases o <;> simp [closLang_int_op_enc', closLang_int_op_dec', num_tree_enc_dec.nth, num_tree_enc_dec.int_dec_enc', num_tree_enc_dec.bool_dec_enc']
    · cases ‹backend_common.smallnum_op› <;> simp [backend_common_smallnum_op_enc', backend_common_smallnum_op_dec']
  have hmo : ∀ o : mem_op, closLang_mem_op_dec' (closLang_mem_op_enc' o) = o := by
    intro o
    cases o <;> simp [closLang_mem_op_enc', closLang_mem_op_dec', num_tree_enc_dec.nth, num_tree_enc_dec.bool_dec_enc', num_tree_enc_dec.num_dec_enc']
    · cases ‹opb› <;> simp [ast_opb_enc', ast_opb_dec']
  cases x <;> simp [closLang_op_enc', closLang_op_dec', num_tree_enc_dec.nth, num_tree_enc_dec.num_dec_enc', hio, hwo, hbo, hgo, hmo, htho]
  · exact num_tree_enc_dec.mlstring_dec_enc' _

/- HOL4: ∀x. closLang_op_dec' (closLang_op_enc' x) = x -/
theorem closLang_op_enc'_thm (x : closLang.op) : closLang_op_dec' (closLang_op_enc' x) = x := by
  have hws : ∀ ws : word_size, ast_word_size_dec' (ast_word_size_enc' ws) = ws := by intro ws; cases ws <;> simp [ast_word_size_enc', ast_word_size_dec']
  have hopw : ∀ o : opw, backend_common_opw_dec' (backend_common_opw_enc' o) = o := by intro o; cases o <;> simp [backend_common_opw_enc', backend_common_opw_dec']
  have hsh : ∀ s : shift, ast_shift_dec' (ast_shift_enc' s) = s := by intro s; cases s <;> simp [ast_shift_enc', ast_shift_dec']
  have hopb : ∀ o : opb, ast_opb_dec' (ast_opb_enc' o) = o := by intro o; cases o <;> simp [ast_opb_enc', ast_opb_dec']
  have htest : ∀ t : test, ast_test_dec' (ast_test_enc' t) = t := by intro t; cases t <;> simp [ast_test_enc', ast_test_dec', num_tree_enc_dec.nth, hopb]
  have hthm : ∀ m : thunk_mode, ast_thunk_mode_dec' (ast_thunk_mode_enc' m) = m := by intro m; cases m <;> simp [ast_thunk_mode_enc', ast_thunk_mode_dec']
  have htho : ∀ o : thunk_op, ast_thunk_op_dec' (ast_thunk_op_enc' o) = o := by intro o; cases o <;> simp [ast_thunk_op_enc', ast_thunk_op_dec', num_tree_enc_dec.nth, hthm]
  have hcp : ∀ c : const_part, closLang_const_part_dec' (closLang_const_part_enc' c) = c := by
    intro c
    cases c <;> simp [closLang_const_part_enc', closLang_const_part_dec', num_tree_enc_dec.nth, num_tree_enc_dec.num_dec_enc', num_tree_enc_dec.int_dec_enc', num_tree_enc_dec.word64_dec_enc']
    · apply num_tree_enc_dec.list_enc'_thm
      intro n
      exact num_tree_enc_dec.num_dec_enc' n
    · exact num_tree_enc_dec.mlstring_dec_enc' _
  have hbo : ∀ b : block_op, closLang_block_op_dec' (closLang_block_op_enc' b) = b := by
    intro b
    cases b <;> simp [closLang_block_op_enc', closLang_block_op_dec', num_tree_enc_dec.nth, num_tree_enc_dec.num_dec_enc', htest, hcp, closLang_const_enc'_thm]
    · apply num_tree_enc_dec.list_enc'_thm
      intro c
      exact hcp c
  have hcmp : ∀ c : fp_cmp_t, fpSem_fp_cmp_dec' (fpSem_fp_cmp_enc' c) = c := by intro c; cases c <;> simp [fpSem_fp_cmp_enc', fpSem_fp_cmp_dec']
  have huop : ∀ u : fp_uop, fpSem_fp_uop_dec' (fpSem_fp_uop_enc' u) = u := by intro u; cases u <;> simp [fpSem_fp_uop_enc', fpSem_fp_uop_dec']
  have hbop : ∀ b : fp_bop, fpSem_fp_bop_dec' (fpSem_fp_bop_enc' b) = b := by intro b; cases b <;> simp [fpSem_fp_bop_enc', fpSem_fp_bop_dec']
  have htop : ∀ t : fp_top, fpSem_fp_top_dec' (fpSem_fp_top_enc' t) = t := by intro t; cases t <;> simp [fpSem_fp_top_enc', fpSem_fp_top_dec']
  have hwo : ∀ o : word_op, closLang_word_op_dec' (closLang_word_op_enc' o) = o := by
    intro o
    cases o <;> simp [closLang_word_op_enc', closLang_word_op_dec', num_tree_enc_dec.nth, hws, hopw, hsh, htest, hcmp, huop, hbop, htop, num_tree_enc_dec.bool_dec_enc', num_tree_enc_dec.num_dec_enc']
  have hgo : ∀ o : glob_op, closLang_glob_op_dec' (closLang_glob_op_enc' o) = o := by
    intro o
    cases o <;> simp [closLang_glob_op_enc', closLang_glob_op_dec', num_tree_enc_dec.nth, num_tree_enc_dec.num_dec_enc']
  have hio : ∀ o : int_op, closLang_int_op_dec' (closLang_int_op_enc' o) = o := by
    intro o
    cases o <;> simp [closLang_int_op_enc', closLang_int_op_dec', num_tree_enc_dec.nth, num_tree_enc_dec.int_dec_enc', num_tree_enc_dec.bool_dec_enc']
    · cases ‹backend_common.smallnum_op› <;> simp [backend_common_smallnum_op_enc', backend_common_smallnum_op_dec']
  have hmo : ∀ o : mem_op, closLang_mem_op_dec' (closLang_mem_op_enc' o) = o := by
    intro o
    cases o <;> simp [closLang_mem_op_enc', closLang_mem_op_dec', num_tree_enc_dec.nth, num_tree_enc_dec.bool_dec_enc', num_tree_enc_dec.num_dec_enc']
    · cases ‹opb› <;> simp [ast_opb_enc', ast_opb_dec']
  cases x <;> simp [closLang_op_enc', closLang_op_dec', num_tree_enc_dec.nth, num_tree_enc_dec.num_dec_enc', hio, hwo, hbo, hgo, hmo, htho]
  · exact num_tree_enc_dec.mlstring_dec_enc' _

/- HOL4: enc_dec_ok closLang_mem_op_enc closLang_mem_op_dec -/
theorem closLang_mem_op_enc_dec_ok : enc_dec_ok closLang_mem_op_enc closLang_mem_op_dec := by
  apply num_tree_enc_dec.imp_enc_dec_ok
  intro x
  cases x <;> simp [closLang_mem_op_enc', closLang_mem_op_dec', num_tree_enc_dec.nth, num_tree_enc_dec.bool_dec_enc', num_tree_enc_dec.num_dec_enc']
  · cases ‹opb› <;> simp [ast_opb_enc', ast_opb_dec']

/- HOL4: ∀x. closLang_mem_op_dec' (closLang_mem_op_enc' x) = x -/
theorem closLang_mem_op_enc'_thm (x : mem_op) : closLang_mem_op_dec' (closLang_mem_op_enc' x) = x := by
  cases x <;> simp [closLang_mem_op_enc', closLang_mem_op_dec', num_tree_enc_dec.nth, num_tree_enc_dec.bool_dec_enc', num_tree_enc_dec.num_dec_enc']
  · cases ‹opb› <;> simp [ast_opb_enc', ast_opb_dec']

/- HOL4: enc_dec_ok closLang_int_op_enc closLang_int_op_dec -/
theorem closLang_int_op_enc_dec_ok : enc_dec_ok closLang_int_op_enc closLang_int_op_dec := by
  apply num_tree_enc_dec.imp_enc_dec_ok
  intro x
  cases x <;> simp [closLang_int_op_enc', closLang_int_op_dec', num_tree_enc_dec.nth, num_tree_enc_dec.int_dec_enc', num_tree_enc_dec.bool_dec_enc']
  · cases ‹backend_common.smallnum_op› <;> simp [backend_common_smallnum_op_enc', backend_common_smallnum_op_dec']

/- HOL4: ∀x. closLang_int_op_dec' (closLang_int_op_enc' x) = x -/
theorem closLang_int_op_enc'_thm (x : int_op) : closLang_int_op_dec' (closLang_int_op_enc' x) = x := by
  cases x <;> simp [closLang_int_op_enc', closLang_int_op_dec', num_tree_enc_dec.nth, num_tree_enc_dec.int_dec_enc', num_tree_enc_dec.bool_dec_enc']
  · cases ‹backend_common.smallnum_op› <;> simp [backend_common_smallnum_op_enc', backend_common_smallnum_op_dec']

/- HOL4: enc_dec_ok closLang_glob_op_enc closLang_glob_op_dec -/
theorem closLang_glob_op_enc_dec_ok : enc_dec_ok closLang_glob_op_enc closLang_glob_op_dec := by
  apply num_tree_enc_dec.imp_enc_dec_ok
  intro x
  cases x <;> simp [closLang_glob_op_enc', closLang_glob_op_dec', num_tree_enc_dec.nth, num_tree_enc_dec.num_dec_enc']

/- HOL4: ∀x. closLang_glob_op_dec' (closLang_glob_op_enc' x) = x -/
theorem closLang_glob_op_enc'_thm (x : glob_op) : closLang_glob_op_dec' (closLang_glob_op_enc' x) = x := by
  cases x <;> rfl

/- HOL4: enc_dec_ok closLang_exp_enc closLang_exp_dec -/
theorem closLang_exp_enc_dec_ok : enc_dec_ok closLang_exp_enc closLang_exp_dec := by
  open Aux.M16PartD in
  open num_tree_enc_dec (nth list_dec' list_enc' num_dec' num_enc' pair_dec' pair_enc') in
  apply tree_codec closLang_exp_enc' closLang_exp_dec'
  intro x
  have hs (s : mlstring) : mlstring_dec' (mlstring_enc' s) = s := by
    cases s with
    | implode cs =>
      exact congrArg mlstring.implode
        (list_roundtrip char_roundtrip cs)
  have htra (t : tra) : backend_common_tra_dec' (backend_common_tra_enc' t) = t := by
    induction t <;> simp [backend_common_tra_enc', backend_common_tra_dec', nth, nat_roundtrip, *]
  have ht (t : test) : ast_test_dec' (ast_test_enc' t) = t := by
    cases t <;> first | rfl | cases ‹opb› <;> rfl
  have hc (c : const) : closLang_const_dec' (closLang_const_enc' c) = c := by
    induction c using closLang.const.rec
        (motive_2 := fun cs => list_dec' closLang_const_dec' (list_enc' closLang_const_enc' cs) = cs) with
    | nil => rfl
    | cons y ys hy hys => exact congr (congrArg List.cons hy) hys
    | _ => simp [closLang_const_enc', closLang_const_dec', nth, nat_roundtrip,
        int_roundtrip, word_roundtrip, *]
  have hp (c : const_part) : closLang_const_part_dec' (closLang_const_part_enc' c) = c := by
    cases c <;> simp [closLang_const_part_enc', closLang_const_part_dec', nth, nat_roundtrip,
      list_roundtrip nat_roundtrip, int_roundtrip, word_roundtrip, hs]
  have hb (b : block_op) : closLang_block_op_dec' (closLang_block_op_enc' b) = b := by
    cases b <;> try rfl
    all_goals simp [closLang_block_op_enc', closLang_block_op_dec', nth,
      ht, hc, hp, list_roundtrip hp]
  have hi (i : int_op) : closLang_int_op_dec' (closLang_int_op_enc' i) = i := by
    cases i <;> first | rfl | cases ‹smallnum_op› <;> rfl |
      simp [closLang_int_op_enc', closLang_int_op_dec', nth, int_roundtrip, prop_roundtrip]
  have hm (m : mem_op) : closLang_mem_op_dec' (closLang_mem_op_enc' m) = m := by
    have ho (o : opb) : ast_opb_dec' (ast_opb_enc' o) = o := by cases o <;> rfl
    cases m <;> try rfl
    all_goals simp [closLang_mem_op_enc', closLang_mem_op_dec', nth, prop_roundtrip, ho]
  have hw (w : word_op) : closLang_word_op_dec' (closLang_word_op_enc' w) = w := by
    have hsz (s : word_size) : ast_word_size_dec' (ast_word_size_enc' s) = s := by cases s <;> rfl
    have hsh (s : shift) : ast_shift_dec' (ast_shift_enc' s) = s := by cases s <;> rfl
    have how (o : opw) : backend_common_opw_dec' (backend_common_opw_enc' o) = o := by cases o <;> rfl
    cases w <;> simp [closLang_word_op_enc', closLang_word_op_dec', nth,
      prop_roundtrip, nat_roundtrip, ht, hsz, hsh, how]
    all_goals first
      | cases ‹fpSem.fp_cmp_t› <;> rfl
      | cases ‹fpSem.fp_uop› <;> rfl
      | cases ‹fpSem.fp_bop› <;> rfl
      | cases ‹fpSem.fp_top› <;> rfl
  have hop (o : closLang.op) : closLang_op_dec' (closLang_op_enc' o) = o := by
    have hth (th : thunk_op) : ast_thunk_op_dec' (ast_thunk_op_enc' th) = th := by
      cases th <;> first | rfl | cases ‹thunk_mode› <;> rfl
    cases o <;> simp [closLang_op_enc', closLang_op_dec', nth, nat_roundtrip, hs,
      hi, hw, hb, closLang_glob_op_enc'_thm, hm, hth]
  -- Letrec stores a list of numbered bodies, in addition to ordinary expression lists.
  induction x using closLang.exp.rec
      (motive_2 := fun xs => list_dec' closLang_exp_dec' (list_enc' closLang_exp_enc' xs) = xs)
      (motive_3 := fun ps => list_dec' (pair_dec' num_dec' closLang_exp_dec')
        (list_enc' (pair_enc' num_enc' closLang_exp_enc') ps) = ps)
      (motive_4 := fun p => pair_dec' num_dec' closLang_exp_dec'
        (pair_enc' num_enc' closLang_exp_enc' p) = p) with
  | mk n y hy => exact congrArg (Prod.mk n) hy
  | _ =>
    first
    | rfl
    | rename_i y ys hy hys
      exact congr (congrArg List.cons hy) hys
    | simp [closLang_exp_enc', closLang_exp_dec', nth, nat_roundtrip,
        list_roundtrip hs, option_roundtrip nat_roundtrip,
        option_roundtrip (list_roundtrip nat_roundtrip), *]

/- HOL4: enc_dec_ok closLang_const_part_enc closLang_const_part_dec -/
theorem closLang_const_part_enc_dec_ok : enc_dec_ok closLang_const_part_enc closLang_const_part_dec := by
  apply Aux.M16PartD.tree_codec closLang_const_part_enc' closLang_const_part_dec'
  intro x
  have hs (s : mlstring) : mlstring_dec' (mlstring_enc' s) = s := by
    cases s with
    | implode cs =>
      exact congrArg mlstring.implode
        (Aux.M16PartD.list_roundtrip Aux.M16PartD.char_roundtrip cs)
  have hn (n : Nat) : num_tree_enc_dec.num_dec' (num_tree_enc_dec.num_enc' n) = n := rfl
  cases x <;> simp [closLang_const_part_enc', closLang_const_part_dec', num_tree_enc_dec.nth,
    hn, Aux.M16PartD.list_roundtrip hn, Aux.M16PartD.int_roundtrip, hs, Aux.M16PartD.word_roundtrip]

/- HOL4: ∀x. closLang_const_part_dec' (closLang_const_part_enc' x) = x -/
theorem closLang_const_part_enc'_thm (x : const_part) :
    closLang_const_part_dec' (closLang_const_part_enc' x) = x := by
  exact Aux.M16PartD.tree_inverse closLang_const_part_enc' closLang_const_part_dec' closLang_const_part_enc_dec_ok x

/- HOL4: enc_dec_ok closLang_const_enc closLang_const_dec -/
theorem closLang_const_enc_dec_ok : enc_dec_ok closLang_const_enc closLang_const_dec := by
  apply Aux.M16PartD.tree_codec closLang_const_enc' closLang_const_dec'
  intro x
  have hs (s : mlstring) : mlstring_dec' (mlstring_enc' s) = s := by
    cases s with
    | implode cs =>
      exact congrArg mlstring.implode
        (Aux.M16PartD.list_roundtrip Aux.M16PartD.char_roundtrip cs)
  induction x using closLang.const.rec
      (motive_2 := fun xs => num_tree_enc_dec.list_dec' closLang_const_dec'
        (num_tree_enc_dec.list_enc' closLang_const_enc' xs) = xs) with
  | nil => rfl
  | cons x xs hx hxs => exact congr (congrArg List.cons hx) hxs
  | _ => simp [closLang_const_enc', closLang_const_dec', num_tree_enc_dec.nth,
      num_tree_enc_dec.num_enc', num_tree_enc_dec.num_dec', Aux.M16PartD.int_roundtrip,
      Aux.M16PartD.word_roundtrip, *]

/- HOL4: enc_dec_ok closLang_block_op_enc closLang_block_op_dec -/
theorem closLang_block_op_enc_dec_ok : enc_dec_ok closLang_block_op_enc closLang_block_op_dec := by
  apply Aux.M16PartD.tree_codec closLang_block_op_enc' closLang_block_op_dec'
  intro x
  have ht (t : test) : ast_test_dec' (ast_test_enc' t) = t := by
    cases t <;> first | rfl | cases ‹opb› <;> rfl
  have hc := Aux.M16PartD.tree_inverse closLang_const_enc' closLang_const_dec' closLang_const_enc_dec_ok
  cases x <;> try rfl
  all_goals simp [closLang_block_op_enc', closLang_block_op_dec', num_tree_enc_dec.nth,
    ht, hc, closLang_const_part_enc'_thm, Aux.M16PartD.list_roundtrip closLang_const_part_enc'_thm]

/- HOL4: ∀x. closLang_block_op_dec' (closLang_block_op_enc' x) = x -/
theorem closLang_block_op_enc'_thm (x : block_op) : closLang_block_op_dec' (closLang_block_op_enc' x) = x := by
  exact Aux.M16PartD.tree_inverse closLang_block_op_enc' closLang_block_op_dec' closLang_block_op_enc_dec_ok x

/- HOL4: enc_dec_ok clos_known_val_approx_enc clos_known_val_approx_dec -/
theorem clos_known_val_approx_enc_dec_ok : enc_dec_ok clos_known_val_approx_enc clos_known_val_approx_dec := by
  open Aux.M16PartD in
  open num_tree_enc_dec (nth list_dec' list_enc') in
  apply tree_codec clos_known_val_approx_enc' clos_known_val_approx_dec'
  intro x
  have he := tree_inverse closLang_exp_enc' closLang_exp_dec' closLang_exp_enc_dec_ok
  induction x using clos_known.val_approx.rec
      (motive_2 := fun xs => list_dec' clos_known_val_approx_dec' (list_enc' clos_known_val_approx_enc' xs) = xs) with
  | nil => rfl
  | cons x xs hx hxs => exact congr (congrArg List.cons hx) hxs
  | _ => simp [clos_known_val_approx_enc', clos_known_val_approx_dec', nth,
      nat_roundtrip, int_roundtrip, *]

/- HOL4: enc_dec_ok bvl_exp_enc bvl_exp_dec -/
theorem bvl_exp_enc_dec_ok : enc_dec_ok bvl_exp_enc bvl_exp_dec := by
  open Aux.M16PartD in
  open num_tree_enc_dec (nth list_dec' list_enc') in
  apply tree_codec bvl_exp_enc' bvl_exp_dec'
  intro x
  -- An Op with no arguments isolates the operation field of the expression codec.
  have hop (o : closLang.op) : closLang_op_dec' (closLang_op_enc' o) = o := by
    have hx := tree_inverse closLang_exp_enc' closLang_exp_dec' closLang_exp_enc_dec_ok
      (closLang.Op backend_common.None o [])
    simp [closLang_exp_enc', closLang_exp_dec', nth] at hx
    exact hx.2.1
  induction x using bvl.exp.rec
      (motive_2 := fun xs => list_dec' bvl_exp_dec' (list_enc' bvl_exp_enc' xs) = xs) with
  | nil => rfl
  | cons x xs hx hxs => exact congr (congrArg List.cons hx) hxs
  | _ => simp [bvl_exp_enc', bvl_exp_dec', nth,
      nat_roundtrip, option_roundtrip nat_roundtrip, *]

/- HOL4: enc_dec_ok bvi_exp_enc bvi_exp_dec -/
theorem bvi_exp_enc_dec_ok : enc_dec_ok bvi_exp_enc bvi_exp_dec := by
  open Aux.M16PartD in
  open num_tree_enc_dec (nth list_dec' list_enc' option_dec' option_enc') in
  apply tree_codec bvi_exp_enc' bvi_exp_dec'
  intro x
  -- An Op with no arguments isolates the operation field of the expression codec.
  have hop (o : closLang.op) : closLang_op_dec' (closLang_op_enc' o) = o := by
    have hx := tree_inverse closLang_exp_enc' closLang_exp_dec' closLang_exp_enc_dec_ok
      (closLang.Op backend_common.None o [])
    simp [closLang_exp_enc', closLang_exp_dec', nth] at hx
    exact hx.2.1
  induction x using bvi.exp.rec
      (motive_2 := fun xs => list_dec' bvi_exp_dec' (list_enc' bvi_exp_enc' xs) = xs)
      (motive_3 := fun o => option_dec' bvi_exp_dec' (option_enc' bvi_exp_enc' o) = o) with
  | nil => rfl
  | cons x xs hx hxs => exact congr (congrArg List.cons hx) hxs
  | none => rfl
  | some x hx => exact congrArg some hx
  | _ => simp [bvi_exp_enc', bvi_exp_dec', nth,
      nat_roundtrip, option_roundtrip nat_roundtrip, *]

/- HOL4: enc_dec_ok backend_common_tra_enc backend_common_tra_dec -/
theorem backend_common_tra_enc_dec_ok : enc_dec_ok backend_common_tra_enc backend_common_tra_dec := by
  apply Aux.M16PartD.tree_codec backend_common_tra_enc' backend_common_tra_dec'
  intro x
  induction x <;> simp [backend_common_tra_enc', backend_common_tra_dec',
    num_tree_enc_dec.nth, num_tree_enc_dec.num_dec', num_tree_enc_dec.num_enc', *]

/- HOL4: enc_dec_ok backend_common_smallnum_op_enc backend_common_smallnum_op_dec -/
theorem backend_common_smallnum_op_enc_dec_ok :
    enc_dec_ok backend_common_smallnum_op_enc backend_common_smallnum_op_dec := by
  apply Aux.M16PartD.tree_codec backend_common_smallnum_op_enc' backend_common_smallnum_op_dec'
  intro x
  cases x <;> rfl

/- HOL4: ∀x. backend_common_smallnum_op_dec' (backend_common_smallnum_op_enc' x) = x -/
theorem backend_common_smallnum_op_enc'_thm (x : smallnum_op) :
    backend_common_smallnum_op_dec' (backend_common_smallnum_op_enc' x) = x := by
  cases x <;> rfl

/- HOL4: enc_dec_ok backend_common_opw_enc backend_common_opw_dec -/
theorem backend_common_opw_enc_dec_ok : enc_dec_ok backend_common_opw_enc backend_common_opw_dec := by
  apply Aux.M16PartD.tree_codec backend_common_opw_enc' backend_common_opw_dec'
  intro x
  cases x <;> rfl

/- HOL4: ∀x. backend_common_opw_dec' (backend_common_opw_enc' x) = x -/
theorem backend_common_opw_enc'_thm (x : opw) : backend_common_opw_dec' (backend_common_opw_enc' x) = x := by
  cases x <;> rfl

/- HOL4: enc_dec_ok ast_word_size_enc ast_word_size_dec -/
theorem ast_word_size_enc_dec_ok : enc_dec_ok ast_word_size_enc ast_word_size_dec := by
  apply Aux.M16PartD.tree_codec ast_word_size_enc' ast_word_size_dec'
  intro x
  cases x <;> rfl

/- HOL4: ∀x. ast_word_size_dec' (ast_word_size_enc' x) = x -/
theorem ast_word_size_enc'_thm (x : word_size) : ast_word_size_dec' (ast_word_size_enc' x) = x := by
  cases x <;> rfl

/- HOL4: enc_dec_ok ast_thunk_op_enc ast_thunk_op_dec -/
theorem ast_thunk_op_enc_dec_ok : enc_dec_ok ast_thunk_op_enc ast_thunk_op_dec := by
  apply Aux.M16PartD.tree_codec ast_thunk_op_enc' ast_thunk_op_dec'
  intro x
  cases x <;> first | rfl | cases ‹thunk_mode› <;> rfl

/- HOL4: ∀x. ast_thunk_op_dec' (ast_thunk_op_enc' x) = x -/
theorem ast_thunk_op_enc'_thm (x : thunk_op) : ast_thunk_op_dec' (ast_thunk_op_enc' x) = x := by
  exact Aux.M16PartD.tree_inverse ast_thunk_op_enc' ast_thunk_op_dec' ast_thunk_op_enc_dec_ok x

/- HOL4: enc_dec_ok ast_thunk_mode_enc ast_thunk_mode_dec -/
theorem ast_thunk_mode_enc_dec_ok : enc_dec_ok ast_thunk_mode_enc ast_thunk_mode_dec := by
  apply Aux.M16PartD.tree_codec ast_thunk_mode_enc' ast_thunk_mode_dec'
  intro x
  cases x <;> rfl

/- HOL4: ∀x. ast_thunk_mode_dec' (ast_thunk_mode_enc' x) = x -/
theorem ast_thunk_mode_enc'_thm (x : thunk_mode) : ast_thunk_mode_dec' (ast_thunk_mode_enc' x) = x := by
  cases x <;> rfl

/- HOL4: enc_dec_ok ast_test_enc ast_test_dec -/
theorem ast_test_enc_dec_ok : enc_dec_ok ast_test_enc ast_test_dec := by
  apply Aux.M16PartD.tree_codec ast_test_enc' ast_test_dec'
  intro x
  cases x <;> first | rfl | cases ‹opb› <;> rfl

/- HOL4: ∀x. ast_test_dec' (ast_test_enc' x) = x -/
theorem ast_test_enc'_thm (x : test) : ast_test_dec' (ast_test_enc' x) = x := by
  exact Aux.M16PartD.tree_inverse ast_test_enc' ast_test_dec' ast_test_enc_dec_ok x

/- HOL4: enc_dec_ok ast_shift_enc ast_shift_dec -/
theorem ast_shift_enc_dec_ok : enc_dec_ok ast_shift_enc ast_shift_dec := by
  apply Aux.M16PartD.tree_codec ast_shift_enc' ast_shift_dec'
  intro x
  cases x <;> rfl

/- HOL4: ∀x. ast_shift_dec' (ast_shift_enc' x) = x -/
theorem ast_shift_enc'_thm (x : shift) : ast_shift_dec' (ast_shift_enc' x) = x := by
  cases x <;> rfl

/- HOL4: enc_dec_ok ast_prim_type_enc ast_prim_type_dec -/
theorem ast_prim_type_enc_dec_ok : enc_dec_ok ast_prim_type_enc ast_prim_type_dec := by
  apply Aux.M16PartD.tree_codec ast_prim_type_enc' ast_prim_type_dec'
  intro x
  cases x <;> first | rfl | cases ‹word_size› <;> rfl

/- HOL4: ∀x. ast_prim_type_dec' (ast_prim_type_enc' x) = x -/
theorem ast_prim_type_enc'_thm (x : prim_type) : ast_prim_type_dec' (ast_prim_type_enc' x) = x := by
  exact Aux.M16PartD.tree_inverse ast_prim_type_enc' ast_prim_type_dec' ast_prim_type_enc_dec_ok x

/- HOL4: enc_dec_ok ast_opb_enc ast_opb_dec -/
theorem ast_opb_enc_dec_ok : enc_dec_ok ast_opb_enc ast_opb_dec := by
  apply Aux.M16PartD.tree_codec ast_opb_enc' ast_opb_dec'
  intro x
  cases x <;> rfl

/- HOL4: ∀x. ast_opb_dec' (ast_opb_enc' x) = x -/
theorem ast_opb_enc'_thm (x : opb) : ast_opb_dec' (ast_opb_enc' x) = x := by
  cases x <;> rfl

/- HOL4: enc_dec_ok ast_op_enc ast_op_dec -/
theorem ast_op_enc_dec_ok : enc_dec_ok ast_op_enc ast_op_dec := by
  apply Aux.M16PartD.tree_codec ast_op_enc' ast_op_dec'
  intro x
  have hs (s : mlstring) : mlstring_dec' (mlstring_enc' s) = s := by
    cases s with
    | implode cs =>
      exact congrArg mlstring.implode
        (Aux.M16PartD.list_roundtrip Aux.M16PartD.char_roundtrip cs)
  have ha (a : arith) : ast_arith_dec' (ast_arith_enc' a) = a := by
    cases a <;> first | rfl | cases ‹div_round› <;> rfl | cases ‹shift› <;> rfl
  cases x <;> try rfl
  all_goals simp [ast_op_enc', ast_op_dec', num_tree_enc_dec.nth, hs,
    ha, ast_test_enc'_thm, ast_prim_type_enc'_thm, ast_thunk_op_enc'_thm]

/- HOL4: ∀x. ast_op_dec' (ast_op_enc' x) = x -/
theorem ast_op_enc'_thm (x : ast.op) : ast_op_dec' (ast_op_enc' x) = x := by
  exact Aux.M16PartD.tree_inverse ast_op_enc' ast_op_dec' ast_op_enc_dec_ok x

/- HOL4: enc_dec_ok ast_lit_enc ast_lit_dec -/
theorem ast_lit_enc_dec_ok : enc_dec_ok ast_lit_enc ast_lit_dec := by
  apply Aux.M16PartD.tree_codec ast_lit_enc' ast_lit_dec'
  intro x
  have hs (s : mlstring) : mlstring_dec' (mlstring_enc' s) = s := by
    cases s with
    | implode cs =>
      exact congrArg mlstring.implode
        (Aux.M16PartD.list_roundtrip Aux.M16PartD.char_roundtrip cs)
  cases x <;> simp [ast_lit_enc', ast_lit_dec', num_tree_enc_dec.nth,
    Aux.M16PartD.int_roundtrip, Aux.M16PartD.char_roundtrip, hs,
    word8_enc', word8_dec', n2w, w2n, Aux.M16PartD.word_roundtrip]

/- HOL4: ∀x. ast_lit_dec' (ast_lit_enc' x) = x -/
theorem ast_lit_enc'_thm (x : ast.lit) : ast_lit_dec' (ast_lit_enc' x) = x := by
  exact Aux.M16PartD.tree_inverse ast_lit_enc' ast_lit_dec' ast_lit_enc_dec_ok x

/- HOL4: enc_dec_ok ast_div_round_enc ast_div_round_dec -/
theorem ast_div_round_enc_dec_ok : enc_dec_ok ast_div_round_enc ast_div_round_dec := by
  apply Aux.M16PartD.tree_codec ast_div_round_enc' ast_div_round_dec'
  intro x
  cases x <;> rfl

/- HOL4: ∀x. ast_div_round_dec' (ast_div_round_enc' x) = x -/
theorem ast_div_round_enc'_thm (x : div_round) : ast_div_round_dec' (ast_div_round_enc' x) = x := by
  cases x <;> rfl

/- HOL4: enc_dec_ok ast_arith_enc ast_arith_dec -/
theorem ast_arith_enc_dec_ok : enc_dec_ok ast_arith_enc ast_arith_dec := by
  apply Aux.M16PartD.tree_codec ast_arith_enc' ast_arith_dec'
  intro x
  cases x <;> first | rfl | cases ‹div_round› <;> rfl | cases ‹shift› <;> rfl

/- HOL4: ∀x. ast_arith_dec' (ast_arith_enc' x) = x -/
theorem ast_arith_enc'_thm (x : arith) : ast_arith_dec' (ast_arith_enc' x) = x := by
  exact Aux.M16PartD.tree_inverse ast_arith_enc' ast_arith_dec' ast_arith_enc_dec_ok x

/- HOL4: enc_dec_ok asm_arch_width_enc asm_arch_width_dec -/
theorem asm_arch_width_enc_dec_ok : enc_dec_ok asm_arch_width_enc asm_arch_width_dec := by
  apply Aux.M16PartD.tree_codec asm_arch_width_enc' asm_arch_width_dec'
  intro x
  cases x <;> rfl

/- HOL4: ∀x. asm_arch_width_dec' (asm_arch_width_enc' x) = x -/
theorem asm_arch_width_enc'_thm (x : arch_width) : asm_arch_width_dec' (asm_arch_width_enc' x) = x := by
  cases x <;> rfl

end backend_enc_dec
