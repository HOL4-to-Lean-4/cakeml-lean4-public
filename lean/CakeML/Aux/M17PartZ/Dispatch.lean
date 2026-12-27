import CakeML.Aux.M17PartZ.Alloc
import CakeML.Aux.M17PartZ.Access
import CakeML.Aux.M17PartZ.Copy
import CakeML.Aux.M17PartZ.Block
import CakeML.Aux.M17PartZ.Compare
import CakeML.Aux.M17PartZ.Word
import CakeML.Aux.M17PartZ.Integer

noncomputable section
namespace Aux.M17PartZ
open HOL Classical sptree semanticPrimitives

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

variable {α β : Type} {f : dataSem.v → bvlSem.v} [Laws f]
  {r : bviSem.state α β} {t : dataSem.state α β}

variable [Facts f]

theorem mem (h : Rel f r t) (op : closLang.mem_op) (hc : op ≠ .CopyByte False) :
    Sim f r t (.MemOp op) := by
  cases op with
  | Ref => exact mRef h
  | Update => exact mUpdate h
  | El => exact mEl h
  | Length => exact mLength h
  | LengthByte => exact mLengthByte h
  | RefByte b => exact mRefByte h b
  | RefArray => exact mRefArray h
  | ScanByte b => exact mScanByte h b
  | DerefByte => exact mDerefByte h
  | UpdateByte => exact mUpdateByte h
  | DerefBit => exact mDerefBit h
  | UpdateBit => exact mUpdateBit h
  | CopyWord b => exact mCopyWord h b
  | StringCmp b cmp => exact mStringCmp h b cmp
  | XorByte => exact mXorByte h
  | BoundsCheckArray => exact mBoundsCheckArray h
  | BoundsCheckBit => exact mBoundsCheckBit h
  | BoundsCheckByte b => exact mBoundsCheckByte h b
  | MutCons tag i => exact mMutCons h tag i
  | UpdateCons => exact mUpdateCons h
  | FinaliseCons => exact mFinaliseCons h
  | ConfigGC => exact mConfigGC h
  | CopyByte b =>
    have hb : b := Classical.byContradiction fun hn => hc (by rw [eq_false hn])
    rw [eq_true hb]
    exact mCopyByte h
  | ConcatByteVec | FromListByte | ToListByte =>
    intro z res s e
    simp [bviSem.do_app, bviSem.do_app_aux] at e
  | LengthByteVec | DerefByteVec =>
    intro z res s e
    obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
    exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')

theorem blocks (h : Rel f r t) (op : closLang.block_op) : Sim f r t (.BlockOp op) := by
  cases op with
  | Cons n => exact bCons h n
  | ElemAt n => exact bElemAt h n
  | TagLenEq n m => exact bTagLenEq h n m
  | LenEq n => exact bLenEq h n
  | TagEq n => exact bTagEq h n
  | LengthBlock => exact bLengthBlock h
  | BoolTest a => exact bBoolTest h a
  | BoolNot => exact bBoolNot h
  | BoundsCheckBlock => exact bBoundsCheckBlock h
  | ConsExtend n => exact bConsExtend h n
  | FromList n => exact bFromList h n
  | ListAppend => exact bListAppend h
  | Constant c => exact bConstant h c
  | Equal => exact bEqual h
  | PolyCompare => exact bPolyCompare h
  | PtrEqual => exact bPtrEqual h
  | EqualConst c => exact bEqualConst h c
  | Build ps => exact bBuild h ps

theorem simulate (h : Rel f r t) (op : closLang.op)
    (hi : op ≠ .Install) (hg : op ≠ .IntOp .Greater) (he : op ≠ .IntOp .GreaterEq)
    (ht : op ≠ .WordOp (.WordTest .W8 (.Compare .Gt)))
    (hl : op ≠ .WordOp (.WordTest .W8 (.Compare .Geq)))
    (hc : op ≠ .MemOp (.CopyByte False)) (hf : op ≠ .ThunkOp .ForceThunk) :
    Sim f r t op := by
  cases op with
  | Label n => exact label h n
  | FFI n => exact ffiCall h n
  | IntOp i => exact ints h i (fun e => hg (by rw [e])) (fun e => he (by rw [e]))
  | WordOp w => exact words h w (fun e => ht (by rw [e])) (fun e => hl (by rw [e]))
  | BlockOp b => exact blocks h b
  | GlobOp g => exact globals h g
  | MemOp m => exact mem h m (fun e => hc (by rw [e]))
  | Install => contradiction
  | ThunkOp a =>
    cases a with
    | AllocThunk m => exact allocThunk h m
    | UpdateThunk m => exact updateThunk h m
    | ForceThunk => contradiction

end Aux.M17PartZ
