import CakeML.Prelude.Hol.Bitstring
import CakeML.Prelude.Hol.MachineIeee
import CakeML.Prelude.Hol.StateTransformer
import CakeML.Prelude.Hol.Words
import CakeML.Prelude.WordDivision

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace arm8
open HOL

structure ProcState where
  C : Prop
  EL : word (Fin 2)
  N : Prop
  SPS : Prop
  V : Prop
  Z : Prop
  deriving Inhabited

structure SCTLRType where
  A : Prop
  E0E : Prop
  EE : Prop
  SA : Prop
  SA0 : Prop
  sctlrtype'rst : word (Fin 27)
  deriving Inhabited

structure TCR_EL1 where
  TBI0 : Prop
  TBI1 : Prop
  tcr_el1'rst : word (Fin 62)
  deriving Inhabited

structure TCR_EL2_EL3 where
  TBI : Prop
  tcr_el2_el3'rst : word (Fin 31)
  deriving Inhabited

inductive BranchType where | BranchType_CALL | BranchType_ERET | BranchType_DBGEXIT | BranchType_RET | BranchType_JMP | BranchType_EXCEPTION | BranchType_UNKNOWN
  deriving Inhabited

inductive exception where
  | ALIGNMENT_FAULT
  | ASSERT (_ : List char)
  | NoException
  | UNDEFINED_FAULT (_ : List char)
  deriving Inhabited

structure arm8_state where
  FPCR : word (Fin 32)
  FPSR : word (Fin 32)
  FP_REG : word (Fin 5) → word (Fin 64)
  MEM : word (Fin 64) → word (Fin 8)
  PC : word (Fin 64)
  PSTATE : ProcState
  REG : word (Fin 5) → word (Fin 64)
  SCTLR_EL1 : SCTLRType
  SCTLR_EL2 : SCTLRType
  SCTLR_EL3 : SCTLRType
  SP_EL0 : word (Fin 64)
  SP_EL1 : word (Fin 64)
  SP_EL2 : word (Fin 64)
  SP_EL3 : word (Fin 64)
  TCR_EL1 : TCR_EL1
  TCR_EL2 : TCR_EL2_EL3
  TCR_EL3 : TCR_EL2_EL3
  branch_hint : Option BranchType
  exception : exception
  deriving Inhabited

inductive Branch where
  | BranchConditional (_ : word (Fin 64) × word (Fin 4))
  | BranchImmediate (_ : word (Fin 64) × BranchType)
  | BranchRegister (_ : word (Fin 5) × BranchType)
  | «CompareAndBranch@32» (_ : word (Fin 32) × Prop × word (Fin 64) × word (Fin 5))
  | «CompareAndBranch@64» (_ : word (Fin 64) × Prop × word (Fin 64) × word (Fin 5))
  | «TestBitAndBranch@32» (_ : word (Fin 32) × word (Fin 6) × Prop × word (Fin 64) × word (Fin 5))
  | «TestBitAndBranch@64» (_ : word (Fin 64) × word (Fin 6) × Prop × word (Fin 64) × word (Fin 5))
  deriving Inhabited

inductive CRCExt where
  | «CRC@16» (_ : word (Fin 16) × Prop × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | «CRC@32» (_ : word (Fin 32) × Prop × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | «CRC@64» (_ : word (Fin 64) × Prop × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | «CRC@8» (_ : word (Fin 8) × Prop × word (Fin 5) × word (Fin 5) × word (Fin 5))
  deriving Inhabited

inductive ExtendType where | ExtendType_UXTB | ExtendType_UXTH | ExtendType_UXTW | ExtendType_UXTX | ExtendType_SXTB | ExtendType_SXTH | ExtendType_SXTW | ExtendType_SXTX
  deriving Inhabited

inductive ShiftType where | ShiftType_LSL | ShiftType_LSR | ShiftType_ASR | ShiftType_ROR
  deriving Inhabited

inductive LogicalOp where | LogicalOp_AND | LogicalOp_ORR | LogicalOp_EOR
  deriving Inhabited

inductive MoveWideOp where | MoveWideOp_N | MoveWideOp_Z | MoveWideOp_K
  deriving Inhabited

inductive RevOp where | RevOp_RBIT | RevOp_REV16 | RevOp_REV32 | RevOp_REV64
  deriving Inhabited

inductive Data where
  | «AddSubCarry@32» (_ : word (Fin 32) × Prop × Prop × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | «AddSubCarry@64» (_ : word (Fin 64) × Prop × Prop × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | «AddSubExtendRegister@32» (_ : word (Fin 32) × Prop × Prop × word (Fin 5) × ExtendType × word (Fin 3) × word (Fin 5) × word (Fin 5))
  | «AddSubExtendRegister@64» (_ : word (Fin 64) × Prop × Prop × word (Fin 5) × ExtendType × word (Fin 3) × word (Fin 5) × word (Fin 5))
  | «AddSubImmediate@32» (_ : word (Fin 32) × Prop × Prop × word (Fin 32) × word (Fin 5) × word (Fin 5))
  | «AddSubImmediate@64» (_ : word (Fin 64) × Prop × Prop × word (Fin 64) × word (Fin 5) × word (Fin 5))
  | «AddSubShiftedRegister@32» (_ : word (Fin 32) × Prop × Prop × ShiftType × word (Fin 5) × word (Fin 6) × word (Fin 5) × word (Fin 5))
  | «AddSubShiftedRegister@64» (_ : word (Fin 64) × Prop × Prop × ShiftType × word (Fin 5) × word (Fin 6) × word (Fin 5) × word (Fin 5))
  | «BitfieldMove@32» (_ : word (Fin 32) × Prop × Prop × word (Fin 32) × word (Fin 32) × Nat × Nat × word (Fin 5) × word (Fin 5))
  | «BitfieldMove@64» (_ : word (Fin 64) × Prop × Prop × word (Fin 64) × word (Fin 64) × Nat × Nat × word (Fin 5) × word (Fin 5))
  | «ConditionalCompareImmediate@32» (_ : word (Fin 32) × Prop × word (Fin 32) × word (Fin 4) × (Prop × Prop × Prop × Prop) × word (Fin 5))
  | «ConditionalCompareImmediate@64» (_ : word (Fin 64) × Prop × word (Fin 64) × word (Fin 4) × (Prop × Prop × Prop × Prop) × word (Fin 5))
  | «ConditionalCompareRegister@32» (_ : word (Fin 32) × Prop × word (Fin 4) × (Prop × Prop × Prop × Prop) × word (Fin 5) × word (Fin 5))
  | «ConditionalCompareRegister@64» (_ : word (Fin 64) × Prop × word (Fin 4) × (Prop × Prop × Prop × Prop) × word (Fin 5) × word (Fin 5))
  | «ConditionalSelect@32» (_ : word (Fin 32) × Prop × Prop × word (Fin 4) × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | «ConditionalSelect@64» (_ : word (Fin 64) × Prop × Prop × word (Fin 4) × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | «CountLeading@32» (_ : word (Fin 32) × Prop × word (Fin 5) × word (Fin 5))
  | «CountLeading@64» (_ : word (Fin 64) × Prop × word (Fin 5) × word (Fin 5))
  | «Division@32» (_ : word (Fin 32) × Prop × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | «Division@64» (_ : word (Fin 64) × Prop × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | «ExtractRegister@32» (_ : word (Fin 32) × word (Fin 6) × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | «ExtractRegister@64» (_ : word (Fin 64) × word (Fin 6) × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | «LogicalImmediate@32» (_ : word (Fin 32) × LogicalOp × Prop × word (Fin 32) × word (Fin 5) × word (Fin 5))
  | «LogicalImmediate@64» (_ : word (Fin 64) × LogicalOp × Prop × word (Fin 64) × word (Fin 5) × word (Fin 5))
  | «LogicalShiftedRegister@32» (_ : word (Fin 32) × LogicalOp × Prop × Prop × ShiftType × Nat × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | «LogicalShiftedRegister@64» (_ : word (Fin 64) × LogicalOp × Prop × Prop × ShiftType × Nat × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | «MoveWide@32» (_ : word (Fin 32) × MoveWideOp × word (Fin 2) × word (Fin 16) × word (Fin 5))
  | «MoveWide@64» (_ : word (Fin 64) × MoveWideOp × word (Fin 2) × word (Fin 16) × word (Fin 5))
  | «MultiplyAddSub@32» (_ : word (Fin 32) × Prop × word (Fin 5) × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | «MultiplyAddSub@64» (_ : word (Fin 64) × Prop × word (Fin 5) × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | MultiplyAddSubLong (_ : Prop × Prop × word (Fin 5) × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | MultiplyHigh (_ : Prop × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | «Reverse@32» (_ : word (Fin 32) × RevOp × word (Fin 5) × word (Fin 5))
  | «Reverse@64» (_ : word (Fin 64) × RevOp × word (Fin 5) × word (Fin 5))
  | «Shift@32» (_ : word (Fin 32) × ShiftType × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | «Shift@64» (_ : word (Fin 64) × ShiftType × word (Fin 5) × word (Fin 5) × word (Fin 5))
  deriving Inhabited

inductive Debug where
  | Breakpoint (_ : word (Fin 16))
  | DebugRestore
  | DebugSwitch (_ : word (Fin 2))
  | Halt (_ : word (Fin 16))
  deriving Inhabited

inductive FloatingPoint where
  | FAbs (_ : word (Fin 5) × word (Fin 5))
  | FAdd (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | FCompare (_ : word (Fin 5) × word (Fin 5))
  | FDiv (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | FFromInt32 (_ : word (Fin 5) × word (Fin 5))
  | FMAdd (_ : word (Fin 5) × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | FMov (_ : word (Fin 5) × word (Fin 5))
  | «FMovFromGeneral@32» (_ : word (Fin 32) × word (Fin 5) × word (Fin 5))
  | «FMovFromGeneral@64» (_ : word (Fin 64) × word (Fin 5) × word (Fin 5))
  | «FMovToGeneral@32» (_ : word (Fin 32) × word (Fin 5) × word (Fin 5))
  | «FMovToGeneral@64» (_ : word (Fin 64) × word (Fin 5) × word (Fin 5))
  | FMul (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | FNeg (_ : word (Fin 5) × word (Fin 5))
  | FSqrt (_ : word (Fin 5) × word (Fin 5))
  | FSub (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | FToInt32 (_ : word (Fin 5) × word (Fin 5))
  deriving Inhabited

inductive SystemHintOp where | SystemHintOp_NOP | SystemHintOp_YIELD | SystemHintOp_WFE | SystemHintOp_WFI | SystemHintOp_SEV | SystemHintOp_SEVL
  deriving Inhabited

inductive MemOp where | MemOp_LOAD | MemOp_STORE | MemOp_PREFETCH
  deriving Inhabited

inductive AccType where | AccType_NORMAL | AccType_VEC | AccType_STREAM | AccType_VECSTREAM | AccType_ATOMIC | AccType_ORDERED | AccType_UNPRIV | AccType_IFETCH | AccType_PTW | AccType_DC | AccType_IC | AccType_AT
  deriving Inhabited

inductive LoadStore where
  | «LoadLiteral@32» (_ : word (Fin 32) × MemOp × Prop × word (Fin 64) × word (Fin 5))
  | «LoadLiteral@64» (_ : word (Fin 64) × MemOp × Prop × word (Fin 64) × word (Fin 5))
  | «LoadStoreAcquire@16» (_ : word (Fin 16) × MemOp × AccType × Prop × Prop × Prop × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | «LoadStoreAcquire@32» (_ : word (Fin 32) × MemOp × AccType × Prop × Prop × Prop × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | «LoadStoreAcquire@64» (_ : word (Fin 64) × MemOp × AccType × Prop × Prop × Prop × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | «LoadStoreAcquire@8» (_ : word (Fin 8) × MemOp × AccType × Prop × Prop × Prop × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | «LoadStoreAcquirePair@128» (_ : word (Fin 128) × MemOp × AccType × Prop × Prop × word (Fin 5) × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | «LoadStoreAcquirePair@64» (_ : word (Fin 64) × MemOp × AccType × Prop × Prop × word (Fin 5) × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | «LoadStoreImmediate@16» (_ : word (Fin 16) ×
  Prop × MemOp × AccType × Prop × Prop × Prop × Prop × Prop × Prop × word (Fin 64) × word (Fin 5) × word (Fin 5))
  | «LoadStoreImmediate@32» (_ : word (Fin 32) ×
  Prop × MemOp × AccType × Prop × Prop × Prop × Prop × Prop × Prop × word (Fin 64) × word (Fin 5) × word (Fin 5))
  | «LoadStoreImmediate@64» (_ : word (Fin 64) ×
  Prop × MemOp × AccType × Prop × Prop × Prop × Prop × Prop × Prop × word (Fin 64) × word (Fin 5) × word (Fin 5))
  | «LoadStoreImmediate@8» (_ : word (Fin 8) ×
  Prop × MemOp × AccType × Prop × Prop × Prop × Prop × Prop × Prop × word (Fin 64) × word (Fin 5) × word (Fin 5))
  | «LoadStorePair@32» (_ : word (Fin 32) ×
  MemOp × AccType × Prop × Prop × Prop × Prop × Prop × word (Fin 64) × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | «LoadStorePair@64» (_ : word (Fin 64) ×
  MemOp × AccType × Prop × Prop × Prop × Prop × Prop × word (Fin 64) × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | «LoadStoreRegister@16» (_ : word (Fin 16) × Prop × MemOp × Prop × word (Fin 5) × ExtendType × Nat × word (Fin 5) × word (Fin 5))
  | «LoadStoreRegister@32» (_ : word (Fin 32) × Prop × MemOp × Prop × word (Fin 5) × ExtendType × Nat × word (Fin 5) × word (Fin 5))
  | «LoadStoreRegister@64» (_ : word (Fin 64) × Prop × MemOp × Prop × word (Fin 5) × ExtendType × Nat × word (Fin 5) × word (Fin 5))
  | «LoadStoreRegister@8» (_ : word (Fin 8) × Prop × MemOp × Prop × word (Fin 5) × ExtendType × Nat × word (Fin 5) × word (Fin 5))
  deriving Inhabited

inductive MemBarrierOp where | MemBarrierOp_DSB | MemBarrierOp_DMB | MemBarrierOp_ISB
  deriving Inhabited

inductive PSTATEField where | PSTATEField_DAIFSet | PSTATEField_DAIFClr | PSTATEField_SP
  deriving Inhabited

inductive System where
  | ExceptionReturn
  | HypervisorCall (_ : word (Fin 16))
  | MoveImmediateProcState (_ : PSTATEField × word (Fin 4))
  | MoveSystemRegister (_ : Prop × word (Fin 3) × word (Fin 3) × word (Fin 3) × word (Fin 4) × word (Fin 4) × word (Fin 5))
  | SecureMonitorCall (_ : word (Fin 16))
  | SupervisorCall (_ : word (Fin 16))
  | SystemInstruction (_ : word (Fin 3) × word (Fin 3) × word (Fin 4) × word (Fin 4) × Prop × word (Fin 5))
  deriving Inhabited

inductive instruction where
  | Address (_ : Prop × word (Fin 64) × word (Fin 5))
  | Branch (_ : Branch)
  | CRCExt (_ : CRCExt)
  | ClearExclusive (_ : word (Fin 4))
  | Data (_ : Data)
  | Debug (_ : Debug)
  | FloatingPoint (_ : FloatingPoint)
  | Hint (_ : SystemHintOp)
  | LoadStore (_ : LoadStore)
  | MemoryBarrier (_ : MemBarrierOp × word (Fin 4))
  | Reserved
  | System (_ : System)
  | Unallocated
  deriving Inhabited

/- HOL4: ∀w. HighestSetBit w = if w = 0w then -1 else w2i (word_log2 w) -/
def HighestSetBit {N : Type} (w : word N) : Int := if w = n2w 0 then -int_of_num 1 else w2i (word_log2 w)

/- HOL4: ∀n. Ones n = PAD_LEFT T n [] -/
def Ones (n : Nat) : List Prop := PAD_LEFT True n []

/- HOL4: ∀l. Replicate l = v2w (replicate l (word_len 0w DIV LENGTH l)) -/
def Replicate {N : Type} (l : List Prop) : word N := v2w (replicate l (word_len (n2w 0 : word N) / LENGTH l))

/- HOL4: ∀immN imms immr immediate.
    DecodeBitMasks (immN,imms,immr,immediate) =
    (let
       len = HighestSetBit (immN @@ ¬imms)
     in
       if len < 1 then NONE
       else
         (let
            len = Num len;
            levels = v2w (Ones len);
            S = imms && levels;
            R = immr && levels
          in
            if immediate ∧ S = levels then NONE
            else
              (let
                 esize = 2 ** len
               in
                 SOME
                   (Replicate (rotate (PAD_LEFT F esize (Ones (w2n S + 1))) (w2n R)),
                    Replicate (PAD_LEFT F esize (Ones (v2n (field (len − 1) 0 (w2v (S − R))) + 1))))))) -/
def DecodeBitMasks {M : Type} : word (Fin 1) × word (Fin 6) × word (Fin 6) × Prop → Option (word M × word M)
  | (immN, imms, immr, immediate) =>
    let len := HighestSetBit (word_concat immN (word_1comp imms) : word (Fin 7));
    if len < int_of_num 1 then none
    else
      let len := Num len;
      let levels := (v2w (Ones len) : word (Fin 6));
      let S := word_and imms levels;
      let R := word_and immr levels;
      if immediate ∧ S = levels then none
      else
        let esize := (2 : Nat) ^ len;
        some
          (Replicate (rotate (PAD_LEFT False esize (Ones (w2n S + (1 : Nat)))) (w2n R)),
            Replicate (PAD_LEFT False esize (Ones (v2n (field (len - (1 : Nat)) 0 (w2v (word_sub S R))) + (1 : Nat)))))

/- HOL4: ∀opc.
    DecodeLogicalOp opc =
    case opc of
      0w => (LogicalOp_AND,F)
    | 1w => (LogicalOp_ORR,F)
    | 2w => (LogicalOp_EOR,F)
    | 3w => (LogicalOp_AND,T)
    | v => ARB -/
def DecodeLogicalOp (opc : word (Fin 2)) : LogicalOp × Prop :=
  if opc = n2w 0 then (LogicalOp.LogicalOp_AND, False)
  else
    if opc = n2w 1 then (LogicalOp.LogicalOp_ORR, False)
    else
      if opc = n2w 2 then (LogicalOp.LogicalOp_EOR, False)
      else if opc = n2w 3 then (LogicalOp.LogicalOp_AND, True) else ARB

/- HOL4: num2ExtendType 0 = ExtendType_UXTB ∧ num2ExtendType 1 = ExtendType_UXTH ∧ num2ExtendType 2 = ExtendType_UXTW ∧
  num2ExtendType 3 = ExtendType_UXTX ∧ num2ExtendType 4 = ExtendType_SXTB ∧ num2ExtendType 5 = ExtendType_SXTH ∧
  num2ExtendType 6 = ExtendType_SXTW ∧ num2ExtendType 7 = ExtendType_SXTX -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque num2ExtendType_unspecified : Nat → ExtendType
def num2ExtendType : Nat → ExtendType
  | 0 => ExtendType.ExtendType_UXTB
  | 1 => ExtendType.ExtendType_UXTH
  | 2 => ExtendType.ExtendType_UXTW
  | 3 => ExtendType.ExtendType_UXTX
  | 4 => ExtendType.ExtendType_SXTB
  | 5 => ExtendType.ExtendType_SXTH
  | 6 => ExtendType.ExtendType_SXTW
  | 7 => ExtendType.ExtendType_SXTX
  | x1 => num2ExtendType_unspecified x1

/- HOL4: ∀ext. DecodeRegExtend ext = num2ExtendType (w2n ext) -/
def DecodeRegExtend (ext : word (Fin 3)) : ExtendType := num2ExtendType (w2n ext)

/- HOL4: num2ShiftType 0 = ShiftType_LSL ∧ num2ShiftType 1 = ShiftType_LSR ∧ num2ShiftType 2 = ShiftType_ASR ∧
  num2ShiftType 3 = ShiftType_ROR -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque num2ShiftType_unspecified : Nat → ShiftType
def num2ShiftType : Nat → ShiftType
  | 0 => ShiftType.ShiftType_LSL
  | 1 => ShiftType.ShiftType_LSR
  | 2 => ShiftType.ShiftType_ASR
  | 3 => ShiftType.ShiftType_ROR
  | x1 => num2ShiftType_unspecified x1

/- HOL4: ∀sh. DecodeShift sh = num2ShiftType (w2n sh) -/
def DecodeShift (sh : word (Fin 2)) : ShiftType := num2ShiftType (w2n sh)

/- HOL4: ∀size memop acctype excl pair rn_unknown rt_unknown s n t t2.
    LoadStoreAcquireN (size,memop,acctype,excl,pair,rn_unknown,rt_unknown,s,n,t,t2) =
    if pair then
      if size = 2w then LoadStore (LoadStoreAcquirePair@64 (2w,memop,acctype,rn_unknown,rt_unknown,s,n,t,t2))
      else LoadStore (LoadStoreAcquirePair@128 (3w,memop,acctype,rn_unknown,rt_unknown,s,n,t,t2))
    else
      case size of
        0w => LoadStore (LoadStoreAcquire@8 (0w,memop,acctype,excl,rn_unknown,rt_unknown,s,n,t))
      | 1w => LoadStore (LoadStoreAcquire@16 (1w,memop,acctype,excl,rn_unknown,rt_unknown,s,n,t))
      | 2w => LoadStore (LoadStoreAcquire@32 (2w,memop,acctype,excl,rn_unknown,rt_unknown,s,n,t))
      | 3w => LoadStore (LoadStoreAcquire@64 (3w,memop,acctype,excl,rn_unknown,rt_unknown,s,n,t))
      | v => ARB -/
def LoadStoreAcquireN : word (Fin 2) × MemOp × AccType × Prop × Prop × Prop × Prop × word (Fin 5) × word (Fin 5) × word (Fin 5) × word (Fin 5) → instruction
  | (size, memop, acctype, excl, pair, rn_unknown, rt_unknown, s, n, t, t2) =>
    if pair then
      if size = n2w 2 then
        instruction.LoadStore
          (LoadStore.«LoadStoreAcquirePair@64» (n2w 2, memop, acctype, rn_unknown, rt_unknown, s, n, t, t2))
      else
        instruction.LoadStore
          (LoadStore.«LoadStoreAcquirePair@128» (n2w 3, memop, acctype, rn_unknown, rt_unknown, s, n, t, t2))
    else
      if size = n2w 0 then
        instruction.LoadStore
          (LoadStore.«LoadStoreAcquire@8» (n2w 0, memop, acctype, excl, rn_unknown, rt_unknown, s, n, t))
      else
        if size = n2w 1 then
          instruction.LoadStore
            (LoadStore.«LoadStoreAcquire@16» (n2w 1, memop, acctype, excl, rn_unknown, rt_unknown, s, n, t))
        else
          if size = n2w 2 then
            instruction.LoadStore
              (LoadStore.«LoadStoreAcquire@32» (n2w 2, memop, acctype, excl, rn_unknown, rt_unknown, s, n, t))
          else
            if size = n2w 3 then
              instruction.LoadStore
                (LoadStore.«LoadStoreAcquire@64» (n2w 3, memop, acctype, excl, rn_unknown, rt_unknown, s, n, t))
            else ARB

/- HOL4: NoOperation = Hint SystemHintOp_NOP -/
def NoOperation : instruction := instruction.Hint SystemHintOp.SystemHintOp_NOP

/- HOL4: ∀size memop acctype excl pair Rs Rn Rt Rt2.
    LoadStoreAcquire (size,memop,acctype,excl,pair,Rs,Rn,Rt,Rt2) =
    (let
       (rt_unknown,rn_unknown,ast) =
         if memop = MemOp_LOAD ∧ pair ∧ Rt = Rt2 then
           case ARB "LoadAcquire unpredictable" of
             0w => (T,F,NONE)
           | 1w => (F,F,SOME Unallocated)
           | v => (F,F,SOME NoOperation)
         else (F,F,NONE);
       (rt_unknown,rn_unknown,ast) =
         if memop = MemOp_STORE ∧ excl ∧ Rs = Rt ∨ pair ∧ Rs = Rt2 then
           case ARB "StoreAcquire Rs = Rt unpredictable" of
             0w => (T,rn_unknown,ast)
           | 1w => (rt_unknown,rn_unknown,ast)
           | 2w => (rt_unknown,rn_unknown,SOME Unallocated)
           | 3w => (rt_unknown,rn_unknown,SOME NoOperation)
           | v => ARB
         else (rt_unknown,rn_unknown,ast);
       (rt_unknown,rn_unknown,ast) =
         if memop = MemOp_STORE ∧ excl ∧ Rs = Rn ∧ Rn ≠ 31w then
           case ARB "StoreAcquire Rs = Rn unpredictable" of
             0w => (rt_unknown,T,ast)
           | 1w => (rt_unknown,rn_unknown,ast)
           | 2w => (rt_unknown,rn_unknown,SOME Unallocated)
           | 3w => (rt_unknown,rn_unknown,SOME NoOperation)
           | v => ARB
         else (rt_unknown,rn_unknown,ast)
     in
       case ast of
         NONE => LoadStoreAcquireN (size,memop,acctype,excl,pair,rn_unknown,rt_unknown,Rs,Rn,Rt,Rt2)
       | SOME i => i) -/
def LoadStoreAcquire : word (Fin 2) × MemOp × AccType × Prop × Prop × word (Fin 5) × word (Fin 5) × word (Fin 5) × word (Fin 5) → instruction
  | (size, memop, acctype, excl, pair, Rs, Rn, Rt, Rt2) =>
    let (rt_unknown, (rn_unknown, ast)) :=
      if memop = MemOp.MemOp_LOAD ∧ pair ∧ Rt = Rt2 then
        if (ARB : List char → word (Fin 2)) (lit "LoadAcquire unpredictable") = n2w 0 then (True, False, none)
        else
          if (ARB : List char → word (Fin 2)) (lit "LoadAcquire unpredictable") = n2w 1 then
            (False, False, some instruction.Unallocated)
          else (False, False, some NoOperation)
      else (False, False, none);
    let (rt_unknown, (rn_unknown, ast)) :=
      if memop = MemOp.MemOp_STORE ∧ excl ∧ Rs = Rt ∨ pair ∧ Rs = Rt2 then
        if (ARB : List char → word (Fin 2)) (lit "StoreAcquire Rs = Rt unpredictable") = n2w 0 then
          (True, rn_unknown, ast)
        else
          if (ARB : List char → word (Fin 2)) (lit "StoreAcquire Rs = Rt unpredictable") = n2w 1 then
            (rt_unknown, rn_unknown, ast)
          else
            if (ARB : List char → word (Fin 2)) (lit "StoreAcquire Rs = Rt unpredictable") = n2w 2 then
              (rt_unknown, rn_unknown, some instruction.Unallocated)
            else
              if (ARB : List char → word (Fin 2)) (lit "StoreAcquire Rs = Rt unpredictable") = n2w 3 then
                (rt_unknown, rn_unknown, some NoOperation)
              else ARB
      else (rt_unknown, rn_unknown, ast);
    let (rt_unknown, (rn_unknown, ast)) :=
      if memop = MemOp.MemOp_STORE ∧ excl ∧ Rs = Rn ∧ ¬Rn = n2w 31 then
        if (ARB : List char → word (Fin 2)) (lit "StoreAcquire Rs = Rn unpredictable") = n2w 0 then
          (rt_unknown, True, ast)
        else
          if (ARB : List char → word (Fin 2)) (lit "StoreAcquire Rs = Rn unpredictable") = n2w 1 then
            (rt_unknown, rn_unknown, ast)
          else
            if (ARB : List char → word (Fin 2)) (lit "StoreAcquire Rs = Rn unpredictable") = n2w 2 then
              (rt_unknown, rn_unknown, some instruction.Unallocated)
            else
              if (ARB : List char → word (Fin 2)) (lit "StoreAcquire Rs = Rn unpredictable") = n2w 3 then
                (rt_unknown, rn_unknown, some NoOperation)
              else ARB
      else (rt_unknown, rn_unknown, ast);
    match ast with
    | none => LoadStoreAcquireN (size, memop, acctype, excl, pair, rn_unknown, rt_unknown, Rs, Rn, Rt, Rt2)
    | some i => i

/- HOL4: ∀size regsize_word memop acctype signed wb_unknown rt_unknown wback postindex unsigned_offset offset n t.
    LoadStoreImmediateN
      (size,regsize_word,memop,acctype,signed,wb_unknown,rt_unknown,wback,postindex,unsigned_offset,offset,n,t) =
    case size of
      0w =>
        LoadStore
          (LoadStoreImmediate@8
             (0w,regsize_word,memop,acctype,signed,wb_unknown,rt_unknown,wback,postindex,unsigned_offset,offset,n,t))
    | 1w =>
      LoadStore
        (LoadStoreImmediate@16
           (1w,regsize_word,memop,acctype,signed,wb_unknown,rt_unknown,wback,postindex,unsigned_offset,offset,n,t))
    | 2w =>
      LoadStore
        (LoadStoreImmediate@32
           (2w,regsize_word,memop,acctype,signed,wb_unknown,rt_unknown,wback,postindex,unsigned_offset,offset,n,t))
    | 3w =>
      LoadStore
        (LoadStoreImmediate@64
           (3w,regsize_word,memop,acctype,signed,wb_unknown,rt_unknown,wback,postindex,unsigned_offset,offset,n,t))
    | v => ARB -/
def LoadStoreImmediateN : word (Fin 2) ×
  Prop × MemOp × AccType × Prop × Prop × Prop × Prop × Prop × Prop × word (Fin 64) × word (Fin 5) × word (Fin 5) → instruction
  | (size, regsize_word, memop, acctype, signed, wb_unknown, rt_unknown, wback, postindex, unsigned_offset, offset, n, t) =>
    if size = n2w 0 then
      instruction.LoadStore
        (LoadStore.«LoadStoreImmediate@8»
          (n2w 0, regsize_word, memop, acctype, signed, wb_unknown, rt_unknown, wback, postindex, unsigned_offset, offset,
            n, t))
    else
      if size = n2w 1 then
        instruction.LoadStore
          (LoadStore.«LoadStoreImmediate@16»
            (n2w 1, regsize_word, memop, acctype, signed, wb_unknown, rt_unknown, wback, postindex, unsigned_offset,
              offset, n, t))
      else
        if size = n2w 2 then
          instruction.LoadStore
            (LoadStore.«LoadStoreImmediate@32»
              (n2w 2, regsize_word, memop, acctype, signed, wb_unknown, rt_unknown, wback, postindex, unsigned_offset,
                offset, n, t))
        else
          if size = n2w 3 then
            instruction.LoadStore
              (LoadStore.«LoadStoreImmediate@64»
                (n2w 3, regsize_word, memop, acctype, signed, wb_unknown, rt_unknown, wback, postindex, unsigned_offset,
                  offset, n, t))
          else ARB

/- HOL4: ∀size opc acctype wback postindex unsigned_offset offset Rn Rt.
    LoadStoreImmediate (size,opc,acctype,wback,postindex,unsigned_offset,offset,Rn,Rt) =
    (let
       (memop,regsize_word,signed) =
         if ¬word_bit 1 opc then (if word_bit 0 opc then MemOp_LOAD else MemOp_STORE,size ≠ 3w,F)
         else if size = 3w then (MemOp_PREFETCH,ARB,ARB)
         else (MemOp_LOAD,word_bit 0 opc,T)
     in
       if memop = MemOp_LOAD ∧ wback ∧ Rn = Rt ∧ Rn ≠ 31w then
         case ARB "LoadImmediate unpredictable" of
           0w =>
             LoadStoreImmediateN (size,regsize_word,memop,acctype,signed,F,F,F,postindex,unsigned_offset,offset,Rn,Rt)
         | 1w =>
           LoadStoreImmediateN (size,regsize_word,memop,acctype,signed,T,F,wback,postindex,unsigned_offset,offset,Rn,Rt)
         | 2w => Unallocated
         | 3w => NoOperation
         | v => ARB
       else if memop = MemOp_STORE ∧ wback ∧ Rn = Rt ∧ Rn ≠ 31w then
         case ARB "StoreImmediate unpredictable" of
           0w =>
             LoadStoreImmediateN
               (size,regsize_word,memop,acctype,signed,F,F,wback,postindex,unsigned_offset,offset,Rn,Rt)
         | 1w =>
           LoadStoreImmediateN (size,regsize_word,memop,acctype,signed,F,T,wback,postindex,unsigned_offset,offset,Rn,Rt)
         | 2w => Unallocated
         | 3w => NoOperation
         | v => ARB
       else
         LoadStoreImmediateN (size,regsize_word,memop,acctype,signed,F,F,wback,postindex,unsigned_offset,offset,Rn,Rt)) -/
def LoadStoreImmediate : word (Fin 2) × word (Fin 2) × AccType × Prop × Prop × Prop × word (Fin 64) × word (Fin 5) × word (Fin 5) → instruction
  | (size, opc, acctype, wback, postindex, unsigned_offset, offset, Rn, Rt) =>
    let (memop, (regsize_word, signed)) :=
      if ¬word_bit 1 opc then (if word_bit 0 opc then MemOp.MemOp_LOAD else MemOp.MemOp_STORE, ¬size = n2w 3, False)
      else if size = n2w 3 then (MemOp.MemOp_PREFETCH, ARB, ARB) else (MemOp.MemOp_LOAD, word_bit 0 opc, True);
    if memop = MemOp.MemOp_LOAD ∧ wback ∧ Rn = Rt ∧ ¬Rn = n2w 31 then
      if (ARB : List char → word (Fin 2)) (lit "LoadImmediate unpredictable") = n2w 0 then
        LoadStoreImmediateN
          (size, regsize_word, memop, acctype, signed, False, False, False, postindex, unsigned_offset, offset, Rn, Rt)
      else
        if (ARB : List char → word (Fin 2)) (lit "LoadImmediate unpredictable") = n2w 1 then
          LoadStoreImmediateN
            (size, regsize_word, memop, acctype, signed, True, False, wback, postindex, unsigned_offset, offset, Rn, Rt)
        else
          if (ARB : List char → word (Fin 2)) (lit "LoadImmediate unpredictable") = n2w 2 then instruction.Unallocated
          else if (ARB : List char → word (Fin 2)) (lit "LoadImmediate unpredictable") = n2w 3 then NoOperation else ARB
    else
      if memop = MemOp.MemOp_STORE ∧ wback ∧ Rn = Rt ∧ ¬Rn = n2w 31 then
        if (ARB : List char → word (Fin 2)) (lit "StoreImmediate unpredictable") = n2w 0 then
          LoadStoreImmediateN
            (size, regsize_word, memop, acctype, signed, False, False, wback, postindex, unsigned_offset, offset, Rn, Rt)
        else
          if (ARB : List char → word (Fin 2)) (lit "StoreImmediate unpredictable") = n2w 1 then
            LoadStoreImmediateN
              (size, regsize_word, memop, acctype, signed, False, True, wback, postindex, unsigned_offset, offset, Rn, Rt)
          else
            if (ARB : List char → word (Fin 2)) (lit "StoreImmediate unpredictable") = n2w 2 then instruction.Unallocated
            else
              if (ARB : List char → word (Fin 2)) (lit "StoreImmediate unpredictable") = n2w 3 then NoOperation else ARB
      else
        LoadStoreImmediateN
          (size, regsize_word, memop, acctype, signed, False, False, wback, postindex, unsigned_offset, offset, Rn, Rt)

/- HOL4: ∀sf memop acctype signed wb_unknown rt_unknown wback postindex offset n t t2.
    LoadStorePairN (sf,memop,acctype,signed,wb_unknown,rt_unknown,wback,postindex,offset,n,t,t2) =
    if sf = 1w then
      LoadStore (LoadStorePair@64 (1w,memop,acctype,signed,wb_unknown,rt_unknown,wback,postindex,offset,n,t,t2))
    else LoadStore (LoadStorePair@32 (0w,memop,acctype,signed,wb_unknown,rt_unknown,wback,postindex,offset,n,t,t2)) -/
def LoadStorePairN : word (Fin 1) ×
  MemOp × AccType × Prop × Prop × Prop × Prop × Prop × word (Fin 64) × word (Fin 5) × word (Fin 5) × word (Fin 5) → instruction
  | (sf, memop, acctype, signed, wb_unknown, rt_unknown, wback, postindex, offset, n, t, t2) =>
    if sf = n2w 1 then
      instruction.LoadStore
        (LoadStore.«LoadStorePair@64»
          (n2w 1, memop, acctype, signed, wb_unknown, rt_unknown, wback, postindex, offset, n, t, t2))
    else
      instruction.LoadStore
        (LoadStore.«LoadStorePair@32»
          (n2w 0, memop, acctype, signed, wb_unknown, rt_unknown, wback, postindex, offset, n, t, t2))

/- HOL4: ∀sf memop acctype signed wback postindex offset Rn Rt Rt2.
    LoadStorePair (sf,memop,acctype,signed,wback,postindex,offset,Rn,Rt,Rt2) =
    if memop = MemOp_LOAD ∧ wback ∧ (Rn = Rt ∨ Rn = Rt2) ∧ Rn ≠ 31w then
      case ARB "LoadPair unpredictable" of
        0w => LoadStorePairN (sf,memop,acctype,signed,F,F,F,postindex,offset,Rn,Rt,Rt2)
      | 1w => LoadStorePairN (sf,memop,acctype,signed,T,F,wback,postindex,offset,Rn,Rt,Rt2)
      | 2w => Unallocated
      | 3w => NoOperation
      | v => ARB
    else if memop = MemOp_STORE ∧ wback ∧ (Rn = Rt ∨ Rn = Rt2) ∧ Rn ≠ 31w then
      case ARB "StorePair unpredictable" of
        0w => LoadStorePairN (sf,memop,acctype,signed,F,F,wback,postindex,offset,Rn,Rt,Rt2)
      | 1w => LoadStorePairN (sf,memop,acctype,signed,F,T,wback,postindex,offset,Rn,Rt,Rt2)
      | 2w => Unallocated
      | 3w => NoOperation
      | v => ARB
    else if memop = MemOp_LOAD ∧ Rt = Rt2 then
      case ARB "LoadPair Rt = Rt2 unpredictable" of
        0w => LoadStorePairN (sf,memop,acctype,signed,F,T,wback,postindex,offset,Rn,Rt,Rt2)
      | 1w => Unallocated
      | v => NoOperation
    else LoadStorePairN (sf,memop,acctype,signed,F,F,wback,postindex,offset,Rn,Rt,Rt2) -/
def LoadStorePair : word (Fin 1) × MemOp × AccType × Prop × Prop × Prop × word (Fin 64) × word (Fin 5) × word (Fin 5) × word (Fin 5) → instruction
  | (sf, memop, acctype, signed, wback, postindex, offset, Rn, Rt, Rt2) =>
    if memop = MemOp.MemOp_LOAD ∧ wback ∧ (Rn = Rt ∨ Rn = Rt2) ∧ ¬Rn = n2w 31 then
      if (ARB : List char → word (Fin 2)) (lit "LoadPair unpredictable") = n2w 0 then
        LoadStorePairN (sf, memop, acctype, signed, False, False, False, postindex, offset, Rn, Rt, Rt2)
      else
        if (ARB : List char → word (Fin 2)) (lit "LoadPair unpredictable") = n2w 1 then
          LoadStorePairN (sf, memop, acctype, signed, True, False, wback, postindex, offset, Rn, Rt, Rt2)
        else
          if (ARB : List char → word (Fin 2)) (lit "LoadPair unpredictable") = n2w 2 then instruction.Unallocated
          else if (ARB : List char → word (Fin 2)) (lit "LoadPair unpredictable") = n2w 3 then NoOperation else ARB
    else
      if memop = MemOp.MemOp_STORE ∧ wback ∧ (Rn = Rt ∨ Rn = Rt2) ∧ ¬Rn = n2w 31 then
        if (ARB : List char → word (Fin 2)) (lit "StorePair unpredictable") = n2w 0 then
          LoadStorePairN (sf, memop, acctype, signed, False, False, wback, postindex, offset, Rn, Rt, Rt2)
        else
          if (ARB : List char → word (Fin 2)) (lit "StorePair unpredictable") = n2w 1 then
            LoadStorePairN (sf, memop, acctype, signed, False, True, wback, postindex, offset, Rn, Rt, Rt2)
          else
            if (ARB : List char → word (Fin 2)) (lit "StorePair unpredictable") = n2w 2 then instruction.Unallocated
            else if (ARB : List char → word (Fin 2)) (lit "StorePair unpredictable") = n2w 3 then NoOperation else ARB
      else
        if memop = MemOp.MemOp_LOAD ∧ Rt = Rt2 then
          if (ARB : List char → word (Fin 2)) (lit "LoadPair Rt = Rt2 unpredictable") = n2w 0 then
            LoadStorePairN (sf, memop, acctype, signed, False, True, wback, postindex, offset, Rn, Rt, Rt2)
          else
            if (ARB : List char → word (Fin 2)) (lit "LoadPair Rt = Rt2 unpredictable") = n2w 1 then
              instruction.Unallocated
            else NoOperation
        else LoadStorePairN (sf, memop, acctype, signed, False, False, wback, postindex, offset, Rn, Rt, Rt2)

/- HOL4: ∀size regsize_word memop signed m extend_type shift n t.
    LoadStoreRegister (size,regsize_word,memop,signed,m,extend_type,shift,n,t) =
    case size of
      0w => LoadStore (LoadStoreRegister@8 (0w,regsize_word,memop,signed,m,extend_type,shift,n,t))
    | 1w => LoadStore (LoadStoreRegister@16 (1w,regsize_word,memop,signed,m,extend_type,shift,n,t))
    | 2w => LoadStore (LoadStoreRegister@32 (2w,regsize_word,memop,signed,m,extend_type,shift,n,t))
    | 3w => LoadStore (LoadStoreRegister@64 (3w,regsize_word,memop,signed,m,extend_type,shift,n,t))
    | v => ARB -/
def LoadStoreRegister : word (Fin 2) × Prop × MemOp × Prop × word (Fin 5) × ExtendType × Nat × word (Fin 5) × word (Fin 5) → instruction
  | (size, regsize_word, memop, signed, m, extend_type, shift, n, t) =>
    if size = n2w 0 then
      instruction.LoadStore
        (LoadStore.«LoadStoreRegister@8» (n2w 0, regsize_word, memop, signed, m, extend_type, shift, n, t))
    else
      if size = n2w 1 then
        instruction.LoadStore
          (LoadStore.«LoadStoreRegister@16» (n2w 1, regsize_word, memop, signed, m, extend_type, shift, n, t))
      else
        if size = n2w 2 then
          instruction.LoadStore
            (LoadStore.«LoadStoreRegister@32» (n2w 2, regsize_word, memop, signed, m, extend_type, shift, n, t))
        else
          if size = n2w 3 then
            instruction.LoadStore
              (LoadStore.«LoadStoreRegister@64» (n2w 3, regsize_word, memop, signed, m, extend_type, shift, n, t))
          else ARB

/- HOL4: ∀w. boolify32 w =
      (word_bit 31 w,word_bit 30 w,word_bit 29 w,word_bit 28 w,word_bit 27 w,word_bit 26 w,word_bit 25 w,word_bit 24 w,
       word_bit 23 w,word_bit 22 w,word_bit 21 w,word_bit 20 w,word_bit 19 w,word_bit 18 w,word_bit 17 w,word_bit 16 w,
       word_bit 15 w,word_bit 14 w,word_bit 13 w,word_bit 12 w,word_bit 11 w,word_bit 10 w,word_bit 9 w,word_bit 8 w,
       word_bit 7 w,word_bit 6 w,word_bit 5 w,word_bit 4 w,word_bit 3 w,word_bit 2 w,word_bit 1 w,word_bit 0 w) -/
def boolify32 (w : word (Fin 32)) : Prop ×
  Prop ×
    Prop ×
      Prop ×
        Prop ×
          Prop ×
            Prop ×
              Prop ×
                Prop ×
                  Prop ×
                    Prop ×
                      Prop ×
                        Prop ×
                          Prop ×
                            Prop ×
                              Prop ×
                                Prop ×
                                  Prop ×
                                    Prop ×
                                      Prop ×
                                        Prop ×
                                          Prop × Prop × Prop × Prop × Prop × Prop × Prop × Prop × Prop × Prop × Prop :=
  (word_bit 31 w, word_bit 30 w, word_bit 29 w, word_bit 28 w, word_bit 27 w, word_bit 26 w, word_bit 25 w,
    word_bit 24 w, word_bit 23 w, word_bit 22 w, word_bit 21 w, word_bit 20 w, word_bit 19 w, word_bit 18 w,
    word_bit 17 w, word_bit 16 w, word_bit 15 w, word_bit 14 w, word_bit 13 w, word_bit 12 w, word_bit 11 w,
    word_bit 10 w, word_bit 9 w, word_bit 8 w, word_bit 7 w, word_bit 6 w, word_bit 5 w, word_bit 4 w, word_bit 3 w,
    word_bit 2 w, word_bit 1 w, word_bit 0 w)

/- HOL4: num2MemBarrierOp 0 = MemBarrierOp_DSB ∧ num2MemBarrierOp 1 = MemBarrierOp_DMB ∧ num2MemBarrierOp 2 = MemBarrierOp_ISB -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque num2MemBarrierOp_unspecified : Nat → MemBarrierOp
def num2MemBarrierOp : Nat → MemBarrierOp
  | 0 => MemBarrierOp.MemBarrierOp_DSB
  | 1 => MemBarrierOp.MemBarrierOp_DMB
  | 2 => MemBarrierOp.MemBarrierOp_ISB
  | x1 => num2MemBarrierOp_unspecified x1

/- HOL4: num2RevOp 0 = RevOp_RBIT ∧ num2RevOp 1 = RevOp_REV16 ∧ num2RevOp 2 = RevOp_REV32 ∧ num2RevOp 3 = RevOp_REV64 -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque num2RevOp_unspecified : Nat → RevOp
def num2RevOp : Nat → RevOp
  | 0 => RevOp.RevOp_RBIT
  | 1 => RevOp.RevOp_REV16
  | 2 => RevOp.RevOp_REV32
  | 3 => RevOp.RevOp_REV64
  | x1 => num2RevOp_unspecified x1

/- HOL4: num2SystemHintOp 0 = SystemHintOp_NOP ∧ num2SystemHintOp 1 = SystemHintOp_YIELD ∧
  num2SystemHintOp 2 = SystemHintOp_WFE ∧ num2SystemHintOp 3 = SystemHintOp_WFI ∧
  num2SystemHintOp 4 = SystemHintOp_SEV ∧ num2SystemHintOp 5 = SystemHintOp_SEVL -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque num2SystemHintOp_unspecified : Nat → SystemHintOp
def num2SystemHintOp : Nat → SystemHintOp
  | 0 => SystemHintOp.SystemHintOp_NOP
  | 1 => SystemHintOp.SystemHintOp_YIELD
  | 2 => SystemHintOp.SystemHintOp_WFE
  | 3 => SystemHintOp.SystemHintOp_WFI
  | 4 => SystemHintOp.SystemHintOp_SEV
  | 5 => SystemHintOp.SystemHintOp_SEVL
  | x1 => num2SystemHintOp_unspecified x1

/- HOL4: ∀w. Decode w =
      (let
         (b'31,b'30,b'29,b'28,b'27,b'26,b'25,b'24,b'23,b'22,b'21,b'20,b'19,b'18,b'17,b'16,b'15,b'14,b'13,b'12,b'11,b'10,
            b'9,b'8,b'7,b'6,b'5,b'4,b'3,b'2,b'1,b'0) = boolify32 w
       in
         if
           ¬b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ b'22 ∧ b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧
           ¬b'17 ∧ ¬b'16 ∧ ¬b'15 ∧ b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10
         then
           FloatingPoint (FMov (v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0]))
         else if
           ¬b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ b'22 ∧ b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧
           ¬b'17 ∧ ¬b'16 ∧ b'15 ∧ b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10
         then
           FloatingPoint (FAbs (v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0]))
         else if
           ¬b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ b'22 ∧ b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧
           ¬b'17 ∧ b'16 ∧ ¬b'15 ∧ b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10
         then
           FloatingPoint (FNeg (v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0]))
         else if
           ¬b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ b'22 ∧ b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧
           ¬b'17 ∧ b'16 ∧ b'15 ∧ b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10
         then
           FloatingPoint (FSqrt (v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0]))
         else if
           ¬b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ b'22 ∧ b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧
           ¬b'17 ∧ ¬b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10
         then
           FloatingPoint (FToInt32 (v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0]))
         else if
           ¬b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ b'22 ∧ b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧
           b'17 ∧ ¬b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10
         then
           FloatingPoint (FFromInt32 (v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0]))
         else if
           ¬b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ b'22 ∧ b'21 ∧ ¬b'15 ∧ ¬b'14 ∧ b'13 ∧
           ¬b'12 ∧ b'11 ∧ ¬b'10
         then
           FloatingPoint
             (FAdd (v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0]))
         else if
           ¬b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ b'22 ∧ b'21 ∧ ¬b'15 ∧ ¬b'14 ∧ b'13 ∧
           b'12 ∧ b'11 ∧ ¬b'10
         then
           FloatingPoint
             (FSub (v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0]))
         else if
           ¬b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ b'22 ∧ b'21 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧
           ¬b'12 ∧ b'11 ∧ ¬b'10
         then
           FloatingPoint
             (FMul (v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0]))
         else if
           ¬b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ b'22 ∧ b'21 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧
           b'12 ∧ b'11 ∧ ¬b'10
         then
           FloatingPoint
             (FDiv (v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0]))
         else if
           ¬b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ b'18 ∧
           b'17 ∧ ¬b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10
         then
           FloatingPoint (FMovToGeneral@32 (0w,v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0]))
         else if
           b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ b'22 ∧ b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ b'18 ∧
           b'17 ∧ ¬b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10
         then
           FloatingPoint (FMovToGeneral@64 (1w,v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0]))
         else if
           ¬b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ b'18 ∧
           b'17 ∧ b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10
         then
           FloatingPoint (FMovFromGeneral@32 (0w,v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0]))
         else if
           b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ b'22 ∧ b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ b'18 ∧
           b'17 ∧ b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10
         then
           FloatingPoint (FMovFromGeneral@64 (1w,v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0]))
         else if
           ¬b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ b'22 ∧ b'21 ∧ ¬b'15 ∧ ¬b'14 ∧ b'13 ∧
           ¬b'12 ∧ ¬b'11 ∧ ¬b'10 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0
         then
           FloatingPoint (FCompare (v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'20; b'19; b'18; b'17; b'16]))
         else if ¬b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ b'26 ∧ b'25 ∧ b'24 ∧ ¬b'23 ∧ b'22 ∧ ¬b'21 ∧ ¬b'15 then
           FloatingPoint
             (FMAdd
                (v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'14; b'13; b'12; b'11; b'10],v2w [b'9; b'8; b'7; b'6; b'5],
                 v2w [b'4; b'3; b'2; b'1; b'0]))
         else if b'28 ∧ ¬b'27 ∧ ¬b'26 ∧ ¬b'25 ∧ ¬b'24 then
           (let
              immhi =
                v2w
                  [b'23; b'22; b'21; b'20; b'19; b'18; b'17; b'16; b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7;
                   b'6; b'5];
              immlo = v2w [b'30; b'29];
              page = (v2w [b'31] ≠ 0w)
            in
              Address
                (page,if page then sw2sw (immhi @@ immlo @@ 0w) else sw2sw (immhi @@ immlo),
                 v2w [b'4; b'3; b'2; b'1; b'0]))
         else if ¬b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ b'24 ∧ b'23 ∧ b'22 ∧ ¬b'21 then Reserved
         else if ¬b'31 ∧ ¬b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ b'24 ∧ ¬b'21 then
           (let
              imm6 = v2w [b'15; b'14; b'13; b'12; b'11; b'10]
            in
              if word_bit 5 imm6 then Reserved
              else
                Data
                  (AddSubShiftedRegister@32
                     (0w,v2w [b'30] ≠ 0w,v2w [b'29] ≠ 0w,DecodeShift (v2w [b'23; b'22]),
                      v2w [b'20; b'19; b'18; b'17; b'16],imm6,v2w [b'9; b'8; b'7; b'6; b'5],
                      v2w [b'4; b'3; b'2; b'1; b'0])))
         else if b'31 ∧ ¬b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ b'24 ∧ ¬b'21 then
           Data
             (AddSubShiftedRegister@64
                (1w,v2w [b'30] ≠ 0w,v2w [b'29] ≠ 0w,DecodeShift (v2w [b'23; b'22]),v2w [b'20; b'19; b'18; b'17; b'16],
                 v2w [b'15; b'14; b'13; b'12; b'11; b'10],v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0]))
         else if ¬b'31 ∧ ¬b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ b'21 then
           (let
              imm3 = v2w [b'12; b'11; b'10]
            in
              if imm3 >₊ 4w then Reserved
              else
                Data
                  (AddSubExtendRegister@32
                     (0w,v2w [b'30] ≠ 0w,v2w [b'29] ≠ 0w,v2w [b'20; b'19; b'18; b'17; b'16],
                      DecodeRegExtend (v2w [b'15; b'14; b'13]),imm3,v2w [b'9; b'8; b'7; b'6; b'5],
                      v2w [b'4; b'3; b'2; b'1; b'0])))
         else if b'31 ∧ ¬b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ b'21 then
           (let
              imm3 = v2w [b'12; b'11; b'10]
            in
              if imm3 >₊ 4w then Reserved
              else
                Data
                  (AddSubExtendRegister@64
                     (1w,v2w [b'30] ≠ 0w,v2w [b'29] ≠ 0w,v2w [b'20; b'19; b'18; b'17; b'16],
                      DecodeRegExtend (v2w [b'15; b'14; b'13]),imm3,v2w [b'9; b'8; b'7; b'6; b'5],
                      v2w [b'4; b'3; b'2; b'1; b'0])))
         else if b'28 ∧ ¬b'27 ∧ ¬b'26 ∧ ¬b'25 ∧ b'24 ∧ b'23 then Reserved
         else if ¬b'31 ∧ b'28 ∧ ¬b'27 ∧ ¬b'26 ∧ ¬b'25 ∧ b'24 then
           (let
              imm12 = v2w [b'21; b'20; b'19; b'18; b'17; b'16; b'15; b'14; b'13; b'12; b'11; b'10]
            in
              Data
                (AddSubImmediate@32
                   (0w,v2w [b'30] ≠ 0w,v2w [b'29] ≠ 0w,if v2w [b'23; b'22] = 0w then w2w imm12 else w2w imm12 ≪ 12,
                    v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0])))
         else if b'31 ∧ b'28 ∧ ¬b'27 ∧ ¬b'26 ∧ ¬b'25 ∧ b'24 then
           (let
              imm12 = v2w [b'21; b'20; b'19; b'18; b'17; b'16; b'15; b'14; b'13; b'12; b'11; b'10]
            in
              Data
                (AddSubImmediate@64
                   (1w,v2w [b'30] ≠ 0w,v2w [b'29] ≠ 0w,if v2w [b'23; b'22] = 0w then w2w imm12 else w2w imm12 ≪ 12,
                    v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0])))
         else if
           ¬b'31 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧
           ¬b'10
         then
           Data
             (AddSubCarry@32
                (0w,v2w [b'30] ≠ 0w,v2w [b'29] ≠ 0w,v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'9; b'8; b'7; b'6; b'5],
                 v2w [b'4; b'3; b'2; b'1; b'0]))
         else if
           b'31 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧
           ¬b'10
         then
           Data
             (AddSubCarry@64
                (1w,v2w [b'30] ≠ 0w,v2w [b'29] ≠ 0w,v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'9; b'8; b'7; b'6; b'5],
                 v2w [b'4; b'3; b'2; b'1; b'0]))
         else if ¬b'31 ∧ ¬b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 then
           (let
              imm6 = v2w [b'15; b'14; b'13; b'12; b'11; b'10]
            in
              if word_bit 5 imm6 then Reserved
              else
                (let
                   (opc,setflags) = DecodeLogicalOp (v2w [b'30; b'29])
                 in
                   Data
                     (LogicalShiftedRegister@32
                        (0w,opc,v2w [b'21] = 1w,setflags,DecodeShift (v2w [b'23; b'22]),w2n imm6,
                         v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0]))))
         else if b'31 ∧ ¬b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 then
           (let
              (opc,setflags) = DecodeLogicalOp (v2w [b'30; b'29])
            in
              Data
                (LogicalShiftedRegister@64
                   (1w,opc,v2w [b'21] = 1w,setflags,DecodeShift (v2w [b'23; b'22]),
                    w2n (v2w [b'15; b'14; b'13; b'12; b'11; b'10]),v2w [b'20; b'19; b'18; b'17; b'16],
                    v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0])))
         else if ¬b'31 ∧ b'28 ∧ ¬b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ b'22 then Reserved
         else if ¬b'31 ∧ b'28 ∧ ¬b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 then
           case
             DecodeBitMasks
               (v2w [b'22],v2w [b'15; b'14; b'13; b'12; b'11; b'10],v2w [b'21; b'20; b'19; b'18; b'17; b'16],T)
           of
             NONE => Reserved
           | SOME (imm,v2) =>
             (let
                (opc,setflags) = DecodeLogicalOp (v2w [b'30; b'29])
              in
                Data
                  (LogicalImmediate@32 (0w,opc,setflags,imm,v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0])))
         else if b'31 ∧ b'28 ∧ ¬b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 then
           case
             DecodeBitMasks
               (v2w [b'22],v2w [b'15; b'14; b'13; b'12; b'11; b'10],v2w [b'21; b'20; b'19; b'18; b'17; b'16],T)
           of
             NONE => Reserved
           | SOME (imm,v2) =>
             (let
                (opc,setflags) = DecodeLogicalOp (v2w [b'30; b'29])
              in
                Data
                  (LogicalImmediate@64 (1w,opc,setflags,imm,v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0])))
         else if
           ¬b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ b'23 ∧ b'22 ∧ ¬b'21 ∧ ¬b'15 ∧ ¬b'14 ∧ b'13 ∧
           ¬b'12
         then
           Data
             (Shift@32
                (0w,DecodeShift (v2w [b'11; b'10]),v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'9; b'8; b'7; b'6; b'5],
                 v2w [b'4; b'3; b'2; b'1; b'0]))
         else if
           b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ b'23 ∧ b'22 ∧ ¬b'21 ∧ ¬b'15 ∧ ¬b'14 ∧ b'13 ∧
           ¬b'12
         then
           Data
             (Shift@64
                (1w,DecodeShift (v2w [b'11; b'10]),v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'9; b'8; b'7; b'6; b'5],
                 v2w [b'4; b'3; b'2; b'1; b'0]))
         else if ¬b'31 ∧ b'28 ∧ ¬b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ b'23 ∧ b'22 then Unallocated
         else if ¬b'30 ∧ b'29 ∧ b'28 ∧ ¬b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ b'23 then Unallocated
         else if b'28 ∧ ¬b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ b'23 then
           (let
              Rd = v2w [b'4; b'3; b'2; b'1; b'0];
              imm16 = v2w [b'20; b'19; b'18; b'17; b'16; b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5];
              hw = v2w [b'22; b'21];
              opcode =
                case v2w [b'30; b'29] of
                  0w => MoveWideOp_N
                | 2w => MoveWideOp_Z
                | 3w => MoveWideOp_K
                | 1w => ARB
                | v => ARB
            in
              if v2w [b'31] = 1w then Data (MoveWide@64 (1w,opcode,hw,imm16,Rd))
              else Data (MoveWide@32 (0w,opcode,hw,imm16,Rd)))
         else if b'30 ∧ b'29 ∧ b'28 ∧ ¬b'27 ∧ ¬b'26 ∧ b'25 ∧ b'24 ∧ ¬b'23 then Unallocated
         else if ¬b'31 ∧ b'28 ∧ ¬b'27 ∧ ¬b'26 ∧ b'25 ∧ b'24 ∧ ¬b'23 then
           (let
              imms = v2w [b'15; b'14; b'13; b'12; b'11; b'10];
              immr = v2w [b'21; b'20; b'19; b'18; b'17; b'16];
              N = v2w [b'22]
            in
              if N = 1w ∨ word_bit 5 immr ∨ word_bit 5 imms then Reserved
              else
                (let
                   (inzero,extend) = case v2w [b'30; b'29] of 0w => (T,T) | 1w => (F,F) | 2w => (T,F) | v => ARB
                 in
                   case DecodeBitMasks (N,imms,immr,F) of
                     NONE => Reserved
                   | SOME (wmask,tmask) =>
                     Data
                       (BitfieldMove@32
                          (0w,inzero,extend,wmask,tmask,w2n immr,w2n imms,v2w [b'9; b'8; b'7; b'6; b'5],
                           v2w [b'4; b'3; b'2; b'1; b'0]))))
         else if b'31 ∧ b'28 ∧ ¬b'27 ∧ ¬b'26 ∧ b'25 ∧ b'24 ∧ ¬b'23 then
           (let
              imms = v2w [b'15; b'14; b'13; b'12; b'11; b'10];
              immr = v2w [b'21; b'20; b'19; b'18; b'17; b'16];
              N = v2w [b'22]
            in
              if N = 0w then Reserved
              else
                (let
                   (inzero,extend) = case v2w [b'30; b'29] of 0w => (T,T) | 1w => (F,F) | 2w => (T,F) | v => ARB
                 in
                   case DecodeBitMasks (N,imms,immr,F) of
                     NONE => Reserved
                   | SOME (wmask,tmask) =>
                     Data
                       (BitfieldMove@64
                          (1w,inzero,extend,wmask,tmask,w2n immr,w2n imms,v2w [b'9; b'8; b'7; b'6; b'5],
                           v2w [b'4; b'3; b'2; b'1; b'0]))))
         else if ¬b'31 ∧ b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ b'22 ∧ ¬b'21 ∧ b'11 ∧ ¬b'10 ∧ ¬b'4 then
           Data
             (ConditionalCompareImmediate@32
                (0w,v2w [b'30] ≠ 0w,w2w (v2w [b'20; b'19; b'18; b'17; b'16]),v2w [b'15; b'14; b'13; b'12],
                 (v2w [b'3] ≠ 0w,v2w [b'2] ≠ 0w,v2w [b'1] ≠ 0w,v2w [b'0] ≠ 0w),v2w [b'9; b'8; b'7; b'6; b'5]))
         else if b'31 ∧ b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ b'22 ∧ ¬b'21 ∧ b'11 ∧ ¬b'10 ∧ ¬b'4 then
           Data
             (ConditionalCompareImmediate@64
                (1w,v2w [b'30] ≠ 0w,w2w (v2w [b'20; b'19; b'18; b'17; b'16]),v2w [b'15; b'14; b'13; b'12],
                 (v2w [b'3] ≠ 0w,v2w [b'2] ≠ 0w,v2w [b'1] ≠ 0w,v2w [b'0] ≠ 0w),v2w [b'9; b'8; b'7; b'6; b'5]))
         else if ¬b'31 ∧ b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ b'22 ∧ ¬b'21 ∧ ¬b'11 ∧ ¬b'10 ∧ ¬b'4 then
           Data
             (ConditionalCompareRegister@32
                (0w,v2w [b'30] ≠ 0w,v2w [b'15; b'14; b'13; b'12],
                 (v2w [b'3] ≠ 0w,v2w [b'2] ≠ 0w,v2w [b'1] ≠ 0w,v2w [b'0] ≠ 0w),v2w [b'20; b'19; b'18; b'17; b'16],
                 v2w [b'9; b'8; b'7; b'6; b'5]))
         else if b'31 ∧ b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ b'22 ∧ ¬b'21 ∧ ¬b'11 ∧ ¬b'10 ∧ ¬b'4 then
           Data
             (ConditionalCompareRegister@64
                (1w,v2w [b'30] ≠ 0w,v2w [b'15; b'14; b'13; b'12],
                 (v2w [b'3] ≠ 0w,v2w [b'2] ≠ 0w,v2w [b'1] ≠ 0w,v2w [b'0] ≠ 0w),v2w [b'20; b'19; b'18; b'17; b'16],
                 v2w [b'9; b'8; b'7; b'6; b'5]))
         else if ¬b'31 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'11 then
           Data
             (ConditionalSelect@32
                (0w,v2w [b'30] ≠ 0w,v2w [b'10] ≠ 0w,v2w [b'15; b'14; b'13; b'12],v2w [b'20; b'19; b'18; b'17; b'16],
                 v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0]))
         else if b'31 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'11 then
           Data
             (ConditionalSelect@64
                (1w,v2w [b'30] ≠ 0w,v2w [b'10] ≠ 0w,v2w [b'15; b'14; b'13; b'12],v2w [b'20; b'19; b'18; b'17; b'16],
                 v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0]))
         else if
           ¬b'31 ∧ b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ b'23 ∧ b'22 ∧ ¬b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧
           ¬b'17 ∧ ¬b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ b'12 ∧ ¬b'11
         then
           Data (CountLeading@32 (0w,v2w [b'10] ≠ 0w,v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0]))
         else if
           b'31 ∧ b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ b'23 ∧ b'22 ∧ ¬b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧
           ¬b'17 ∧ ¬b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ b'12 ∧ ¬b'11
         then
           Data (CountLeading@64 (1w,v2w [b'10] ≠ 0w,v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0]))
         else if ¬b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ ¬b'27 ∧ ¬b'26 ∧ b'25 ∧ b'24 ∧ b'23 ∧ ¬b'21 then
           (let
              imms = v2w [b'15; b'14; b'13; b'12; b'11; b'10]
            in
              if v2w [b'22] ≠ 0w then Unallocated
              else if word_bit 5 imms then Reserved
              else
                Data
                  (ExtractRegister@32
                     (0w,imms,v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'9; b'8; b'7; b'6; b'5],
                      v2w [b'4; b'3; b'2; b'1; b'0])))
         else if b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ ¬b'27 ∧ ¬b'26 ∧ b'25 ∧ b'24 ∧ b'23 ∧ ¬b'21 then
           if v2w [b'22] ≠ 1w then Unallocated
           else
             Data
               (ExtractRegister@64
                  (1w,v2w [b'15; b'14; b'13; b'12; b'11; b'10],v2w [b'20; b'19; b'18; b'17; b'16],
                   v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0]))
         else if
           ¬b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ b'23 ∧ b'22 ∧ ¬b'21 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧
           ¬b'12 ∧ b'11
         then
           Data
             (Division@32
                (0w,v2w [b'10] = 0w,v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'9; b'8; b'7; b'6; b'5],
                 v2w [b'4; b'3; b'2; b'1; b'0]))
         else if
           b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ b'23 ∧ b'22 ∧ ¬b'21 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧
           ¬b'12 ∧ b'11
         then
           Data
             (Division@64
                (1w,v2w [b'10] = 0w,v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'9; b'8; b'7; b'6; b'5],
                 v2w [b'4; b'3; b'2; b'1; b'0]))
         else if ¬b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 then
           Data
             (MultiplyAddSub@32
                (0w,v2w [b'15] = 1w,v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'14; b'13; b'12; b'11; b'10],
                 v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0]))
         else if b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 then
           Data
             (MultiplyAddSub@64
                (1w,v2w [b'15] = 1w,v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'14; b'13; b'12; b'11; b'10],
                 v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0]))
         else if b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ b'24 ∧ ¬b'22 ∧ b'21 then
           Data
             (MultiplyAddSubLong
                (v2w [b'15] ≠ 0w,v2w [b'23] = 0w,v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'14; b'13; b'12; b'11; b'10],
                 v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0]))
         else if b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ b'24 ∧ b'22 ∧ ¬b'21 ∧ ¬b'15 then
           Data
             (MultiplyHigh
                (v2w [b'23] = 0w,v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'9; b'8; b'7; b'6; b'5],
                 v2w [b'4; b'3; b'2; b'1; b'0]))
         else if
           ¬b'31 ∧ b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ b'23 ∧ b'22 ∧ ¬b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧
           ¬b'17 ∧ ¬b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ b'11 ∧ b'10
         then
           Unallocated
         else if
           ¬b'31 ∧ b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ b'23 ∧ b'22 ∧ ¬b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧
           ¬b'17 ∧ ¬b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12
         then
           Data
             (Reverse@32
                (0w,num2RevOp (w2n (v2w [b'11; b'10])),v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0]))
         else if
           b'31 ∧ b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ b'23 ∧ b'22 ∧ ¬b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧
           ¬b'17 ∧ ¬b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12
         then
           Data
             (Reverse@64
                (1w,num2RevOp (w2n (v2w [b'11; b'10])),v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0]))
         else if
           ¬b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ b'23 ∧ b'22 ∧ ¬b'21 ∧ ¬b'15 ∧ b'14 ∧ ¬b'13 ∧
           ¬b'11 ∧ ¬b'10
         then
           CRCExt
             (CRC@8
                (0w,v2w [b'12] ≠ 0w,v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'9; b'8; b'7; b'6; b'5],
                 v2w [b'4; b'3; b'2; b'1; b'0]))
         else if
           ¬b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ b'23 ∧ b'22 ∧ ¬b'21 ∧ ¬b'15 ∧ b'14 ∧ ¬b'13 ∧
           ¬b'11 ∧ b'10
         then
           CRCExt
             (CRC@16
                (1w,v2w [b'12] ≠ 0w,v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'9; b'8; b'7; b'6; b'5],
                 v2w [b'4; b'3; b'2; b'1; b'0]))
         else if
           ¬b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ b'23 ∧ b'22 ∧ ¬b'21 ∧ ¬b'15 ∧ b'14 ∧ ¬b'13 ∧
           b'11 ∧ ¬b'10
         then
           CRCExt
             (CRC@32
                (2w,v2w [b'12] ≠ 0w,v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'9; b'8; b'7; b'6; b'5],
                 v2w [b'4; b'3; b'2; b'1; b'0]))
         else if
           b'31 ∧ ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ b'23 ∧ b'22 ∧ ¬b'21 ∧ ¬b'15 ∧ b'14 ∧ ¬b'13 ∧
           b'11 ∧ b'10
         then
           CRCExt
             (CRC@64
                (3w,v2w [b'12] ≠ 0w,v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'9; b'8; b'7; b'6; b'5],
                 v2w [b'4; b'3; b'2; b'1; b'0]))
         else if ¬b'31 ∧ b'30 ∧ ¬b'29 ∧ b'28 ∧ ¬b'27 ∧ b'26 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'4 then
           Branch
             (BranchConditional
                (sw2sw
                   (v2w
                      [b'23; b'22; b'21; b'20; b'19; b'18; b'17; b'16; b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8;
                       b'7; b'6; b'5] @@ 0w),v2w [b'3; b'2; b'1; b'0]))
         else if ¬b'30 ∧ ¬b'29 ∧ b'28 ∧ ¬b'27 ∧ b'26 then
           Branch
             (BranchImmediate
                (sw2sw
                   (v2w
                      [b'25; b'24; b'23; b'22; b'21; b'20; b'19; b'18; b'17; b'16; b'15; b'14; b'13; b'12; b'11; b'10;
                       b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0] @@ 0w),
                 if v2w [b'31] = 1w then BranchType_CALL else BranchType_JMP))
         else if
           b'31 ∧ b'30 ∧ ¬b'29 ∧ b'28 ∧ ¬b'27 ∧ b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ b'20 ∧ b'19 ∧ b'18 ∧
           b'17 ∧ b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0
         then
           Branch (BranchRegister (v2w [b'9; b'8; b'7; b'6; b'5],BranchType_JMP))
         else if
           b'31 ∧ b'30 ∧ ¬b'29 ∧ b'28 ∧ ¬b'27 ∧ b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ b'21 ∧ b'20 ∧ b'19 ∧ b'18 ∧ b'17 ∧
           b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0
         then
           Branch (BranchRegister (v2w [b'9; b'8; b'7; b'6; b'5],BranchType_CALL))
         else if
           b'31 ∧ b'30 ∧ ¬b'29 ∧ b'28 ∧ ¬b'27 ∧ b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ b'22 ∧ ¬b'21 ∧ b'20 ∧ b'19 ∧ b'18 ∧ b'17 ∧
           b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0
         then
           Branch (BranchRegister (v2w [b'9; b'8; b'7; b'6; b'5],BranchType_RET))
         else if
           b'31 ∧ b'30 ∧ ¬b'29 ∧ b'28 ∧ ¬b'27 ∧ b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ b'20 ∧ b'19 ∧ b'18 ∧ b'17 ∧ b'16 ∧ ¬b'15 ∧
           ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0
         then
           Unallocated
         else if ¬b'30 ∧ b'29 ∧ b'28 ∧ ¬b'27 ∧ b'26 ∧ ¬b'25 then
           (let
              Rt = v2w [b'4; b'3; b'2; b'1; b'0];
              iszero = (v2w [b'24] = 0w);
              offset =
                sw2sw
                  (v2w
                     [b'23; b'22; b'21; b'20; b'19; b'18; b'17; b'16; b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7;
                      b'6; b'5] @@ 0w)
            in
              if v2w [b'31] = 1w then Branch (CompareAndBranch@64 (1w,iszero,offset,Rt))
              else Branch (CompareAndBranch@32 (0w,iszero,offset,Rt)))
         else if ¬b'30 ∧ b'29 ∧ b'28 ∧ ¬b'27 ∧ b'26 ∧ b'25 then
           (let
              Rt = v2w [b'4; b'3; b'2; b'1; b'0];
              sf = v2w [b'31];
              bit_pos = sf @@ v2w [b'23; b'22; b'21; b'20; b'19];
              bit_val = (v2w [b'24] ≠ 0w);
              offset = sw2sw (v2w [b'18; b'17; b'16; b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5] @@ 0w)
            in
              if sf = 1w then Branch (TestBitAndBranch@64 (1w,bit_pos,bit_val,offset,Rt))
              else Branch (TestBitAndBranch@32 (0w,bit_pos,bit_val,offset,Rt)))
         else if b'31 ∧ ¬b'30 ∧ b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ ¬b'25 ∧ ¬b'24 ∧ b'23 ∧ b'22 ∧ ¬b'21 then Unallocated
         else if b'31 ∧ ¬b'30 ∧ b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ ¬b'25 ∧ b'24 ∧ b'23 ∧ b'22 then Unallocated
         else if b'31 ∧ b'30 ∧ b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ ¬b'25 ∧ ¬b'24 ∧ b'23 ∧ b'22 ∧ ¬b'21 then Unallocated
         else if b'31 ∧ b'30 ∧ b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ ¬b'25 ∧ ¬b'24 ∧ b'23 ∧ ¬b'21 ∧ b'11 ∧ ¬b'10 then Unallocated
         else if b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'21 ∧ b'10 then
           LoadStoreImmediate
             (v2w [b'31; b'30],v2w [b'23; b'22],AccType_NORMAL,T,v2w [b'11] = 0w,F,
              sw2sw (v2w [b'20; b'19; b'18; b'17; b'16; b'15; b'14; b'13; b'12]),v2w [b'9; b'8; b'7; b'6; b'5],
              v2w [b'4; b'3; b'2; b'1; b'0])
         else if b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'21 ∧ ¬b'10 then
           LoadStoreImmediate
             (v2w [b'31; b'30],v2w [b'23; b'22],if v2w [b'11] = 1w then AccType_UNPRIV else AccType_NORMAL,F,F,F,
              sw2sw (v2w [b'20; b'19; b'18; b'17; b'16; b'15; b'14; b'13; b'12]),v2w [b'9; b'8; b'7; b'6; b'5],
              v2w [b'4; b'3; b'2; b'1; b'0])
         else if b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ ¬b'25 ∧ b'24 then
           (let
              size = v2w [b'31; b'30]
            in
              LoadStoreImmediate
                (size,v2w [b'23; b'22],AccType_NORMAL,F,F,T,
                 w2w (v2w [b'21; b'20; b'19; b'18; b'17; b'16; b'15; b'14; b'13; b'12; b'11; b'10]) ≪ w2n size,
                 v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0]))
         else if b'31 ∧ b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ ¬b'25 ∧ ¬b'24 ∧ b'23 ∧ b'22 ∧ b'21 ∧ b'11 ∧ ¬b'10 then Unallocated
         else if b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ ¬b'25 ∧ ¬b'24 ∧ b'21 ∧ ¬b'15 ∧ ¬b'14 ∧ b'11 ∧ ¬b'10 then Reserved
         else if b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ ¬b'25 ∧ ¬b'24 ∧ b'21 ∧ b'15 ∧ ¬b'14 ∧ b'11 ∧ ¬b'10 then Reserved
         else if b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ ¬b'25 ∧ ¬b'24 ∧ b'21 ∧ b'11 ∧ ¬b'10 then
           (let
              opc = v2w [b'23; b'22];
              size = v2w [b'31; b'30];
              (memop,regsize_word,signed) =
                if ¬word_bit 1 opc then (if word_bit 0 opc then MemOp_LOAD else MemOp_STORE,size ≠ 3w,F)
                else if size = 3w then (MemOp_PREFETCH,ARB,ARB)
                else (MemOp_LOAD,word_bit 0 opc,T)
            in
              LoadStoreRegister
                (size,regsize_word,memop,signed,v2w [b'20; b'19; b'18; b'17; b'16],
                 DecodeRegExtend (v2w [b'15; b'14; b'13]),if v2w [b'12] = 1w then w2n size else 0,
                 v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0]))
         else if ¬b'29 ∧ b'28 ∧ b'27 ∧ ¬b'26 ∧ ¬b'25 ∧ ¬b'24 then
           (let
              Rt = v2w [b'4; b'3; b'2; b'1; b'0];
              offset =
                sw2sw
                  (v2w
                     [b'23; b'22; b'21; b'20; b'19; b'18; b'17; b'16; b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7;
                      b'6; b'5] @@ 0w)
            in
              case v2w [b'31; b'30] of
                0w => LoadStore (LoadLiteral@32 (0w,MemOp_LOAD,F,offset,Rt))
              | 1w => LoadStore (LoadLiteral@64 (1w,MemOp_LOAD,F,offset,Rt))
              | 2w => LoadStore (LoadLiteral@32 (2w,MemOp_LOAD,T,offset,Rt))
              | 3w => LoadStore (LoadLiteral@32 (3w,MemOp_PREFETCH,F,offset,Rt))
              | v => ARB)
         else if b'30 ∧ b'29 ∧ ¬b'28 ∧ b'27 ∧ ¬b'26 ∧ ¬b'25 ∧ ¬b'22 then Unallocated
         else if b'31 ∧ b'30 ∧ b'29 ∧ ¬b'28 ∧ b'27 ∧ ¬b'26 ∧ ¬b'25 then Unallocated
         else if b'29 ∧ ¬b'28 ∧ b'27 ∧ ¬b'26 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'23 then Unallocated
         else if b'29 ∧ ¬b'28 ∧ b'27 ∧ ¬b'26 ∧ ¬b'25 then
           (let
              sf = v2w [b'31];
              wback = (v2w [b'23] = 1w);
              signed = (v2w [b'30] = 1w);
              postindex = (v2w [b'24] = 0w);
              nontemporal = (¬(wback ∨ signed) ∧ postindex)
            in
              LoadStorePair
                (sf,if v2w [b'22] = 1w then MemOp_LOAD else MemOp_STORE,
                 if nontemporal then AccType_STREAM else AccType_NORMAL,signed,wback,¬nontemporal ∧ postindex,
                 sw2sw (v2w [b'21; b'20; b'19; b'18; b'17; b'16; b'15]) ≪ (2 + w2n sf),v2w [b'9; b'8; b'7; b'6; b'5],
                 v2w [b'4; b'3; b'2; b'1; b'0],v2w [b'14; b'13; b'12; b'11; b'10]))
         else if ¬b'29 ∧ ¬b'28 ∧ b'27 ∧ ¬b'26 ∧ ¬b'25 ∧ ¬b'24 ∧ b'23 ∧ ¬b'21 ∧ ¬b'15 then Unallocated
         else if ¬b'29 ∧ ¬b'28 ∧ b'27 ∧ ¬b'26 ∧ ¬b'25 ∧ ¬b'24 ∧ b'23 ∧ b'21 then Unallocated
         else if ¬b'31 ∧ ¬b'29 ∧ ¬b'28 ∧ b'27 ∧ ¬b'26 ∧ ¬b'25 ∧ ¬b'24 ∧ b'21 then Unallocated
         else if ¬b'29 ∧ ¬b'28 ∧ b'27 ∧ ¬b'26 ∧ ¬b'25 ∧ ¬b'24 then
           LoadStoreAcquire
             (v2w [b'31; b'30],if v2w [b'22] = 1w then MemOp_LOAD else MemOp_STORE,
              if v2w [b'15] = 1w then AccType_ORDERED else AccType_ATOMIC,v2w [b'23] = 0w,v2w [b'21] = 1w,
              v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'9; b'8; b'7; b'6; b'5],v2w [b'4; b'3; b'2; b'1; b'0],
              v2w [b'14; b'13; b'12; b'11; b'10])
         else if b'31 ∧ b'30 ∧ ¬b'29 ∧ b'28 ∧ ¬b'27 ∧ b'26 ∧ ¬b'25 ∧ b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ b'20 then
           System
             (MoveSystemRegister
                (v2w [b'21] ≠ 0w,2w + w2w (v2w [b'19]),v2w [b'18; b'17; b'16],v2w [b'7; b'6; b'5],
                 v2w [b'15; b'14; b'13; b'12],v2w [b'11; b'10; b'9; b'8],v2w [b'4; b'3; b'2; b'1; b'0]))
         else if
           b'31 ∧ b'30 ∧ ¬b'29 ∧ b'28 ∧ ¬b'27 ∧ b'26 ∧ ¬b'25 ∧ b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧
           ¬b'17 ∧ ¬b'16 ∧ ¬b'15 ∧ b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ b'7 ∧ ¬b'6 ∧ b'5 ∧ b'4 ∧ b'3 ∧ b'2 ∧ b'1 ∧ b'0
         then
           System (MoveImmediateProcState (PSTATEField_SP,v2w [b'11; b'10; b'9; b'8]))
         else if
           b'31 ∧ b'30 ∧ ¬b'29 ∧ b'28 ∧ ¬b'27 ∧ b'26 ∧ ¬b'25 ∧ b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧
           b'17 ∧ b'16 ∧ ¬b'15 ∧ b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ b'7 ∧ b'6 ∧ ¬b'5 ∧ b'4 ∧ b'3 ∧ b'2 ∧ b'1 ∧ b'0
         then
           System (MoveImmediateProcState (PSTATEField_DAIFSet,v2w [b'11; b'10; b'9; b'8]))
         else if
           b'31 ∧ b'30 ∧ ¬b'29 ∧ b'28 ∧ ¬b'27 ∧ b'26 ∧ ¬b'25 ∧ b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧
           b'17 ∧ b'16 ∧ ¬b'15 ∧ b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ b'7 ∧ b'6 ∧ b'5 ∧ b'4 ∧ b'3 ∧ b'2 ∧ b'1 ∧ b'0
         then
           System (MoveImmediateProcState (PSTATEField_DAIFClr,v2w [b'11; b'10; b'9; b'8]))
         else if
           b'31 ∧ b'30 ∧ ¬b'29 ∧ b'28 ∧ ¬b'27 ∧ b'26 ∧ ¬b'25 ∧ b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧
           b'17 ∧ b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ b'13 ∧ b'12 ∧ b'7 ∧ b'6 ∧ b'5 ∧ b'4 ∧ b'3 ∧ b'2 ∧ b'1 ∧ b'0
         then
           Unallocated
         else if
           b'31 ∧ b'30 ∧ ¬b'29 ∧ b'28 ∧ ¬b'27 ∧ b'26 ∧ ¬b'25 ∧ b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧
           b'17 ∧ b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ b'13 ∧ b'12 ∧ b'7 ∧ b'4 ∧ b'3 ∧ b'2 ∧ b'1 ∧ b'0
         then
           MemoryBarrier (num2MemBarrierOp (w2n (v2w [b'6; b'5])),v2w [b'11; b'10; b'9; b'8])
         else if
           b'31 ∧ b'30 ∧ ¬b'29 ∧ b'28 ∧ ¬b'27 ∧ b'26 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ b'21 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧
           ¬b'1 ∧ ¬b'0
         then
           Debug
             (Breakpoint
                (v2w [b'20; b'19; b'18; b'17; b'16; b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5]))
         else if
           b'31 ∧ b'30 ∧ ¬b'29 ∧ b'28 ∧ ¬b'27 ∧ b'26 ∧ ¬b'25 ∧ b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧
           b'17 ∧ b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ b'13 ∧ ¬b'12 ∧ b'4 ∧ b'3 ∧ b'2 ∧ b'1 ∧ b'0
         then
           (let
              op2 = v2w [b'7; b'6; b'5]
            in
              Hint
                (if v2w [b'11; b'10; b'9; b'8] = 0w ∧ op2 <₊ 6w then num2SystemHintOp (w2n op2) else SystemHintOp_NOP))
         else if
           b'31 ∧ b'30 ∧ ¬b'29 ∧ b'28 ∧ ¬b'27 ∧ b'26 ∧ ¬b'25 ∧ b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧
           b'17 ∧ b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ b'13 ∧ b'12 ∧ ¬b'7 ∧ b'6 ∧ ¬b'5 ∧ b'4 ∧ b'3 ∧ b'2 ∧ b'1 ∧ b'0
         then
           ClearExclusive (v2w [b'11; b'10; b'9; b'8])
         else if
           b'31 ∧ b'30 ∧ ¬b'29 ∧ b'28 ∧ ¬b'27 ∧ b'26 ∧ b'25 ∧ ¬b'24 ∧ b'23 ∧ ¬b'22 ∧ b'21 ∧ b'20 ∧ b'19 ∧ b'18 ∧ b'17 ∧
           b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 ∧ b'9 ∧ b'8 ∧ b'7 ∧ b'6 ∧ b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧
           ¬b'1 ∧ ¬b'0
         then
           Debug DebugRestore
         else if
           b'31 ∧ b'30 ∧ ¬b'29 ∧ b'28 ∧ ¬b'27 ∧ b'26 ∧ ¬b'25 ∧ ¬b'24 ∧ b'23 ∧ ¬b'22 ∧ b'21 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2
         then
           Debug (DebugSwitch (v2w [b'1; b'0]))
         else if
           b'31 ∧ b'30 ∧ ¬b'29 ∧ b'28 ∧ ¬b'27 ∧ b'26 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ b'22 ∧ ¬b'21 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧
           ¬b'1 ∧ ¬b'0
         then
           Debug
             (Halt (v2w [b'20; b'19; b'18; b'17; b'16; b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5]))
         else if
           b'31 ∧ b'30 ∧ ¬b'29 ∧ b'28 ∧ ¬b'27 ∧ b'26 ∧ b'25 ∧ ¬b'24 ∧ b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ b'20 ∧ b'19 ∧ b'18 ∧ b'17 ∧
           b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 ∧ b'9 ∧ b'8 ∧ b'7 ∧ b'6 ∧ b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧
           ¬b'1 ∧ ¬b'0
         then
           System ExceptionReturn
         else if
           b'31 ∧ b'30 ∧ ¬b'29 ∧ b'28 ∧ ¬b'27 ∧ b'26 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧
           ¬b'1 ∧ b'0
         then
           System
             (SupervisorCall
                (v2w [b'20; b'19; b'18; b'17; b'16; b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5]))
         else if
           b'31 ∧ b'30 ∧ ¬b'29 ∧ b'28 ∧ ¬b'27 ∧ b'26 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧
           b'1 ∧ ¬b'0
         then
           System
             (HypervisorCall
                (v2w [b'20; b'19; b'18; b'17; b'16; b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5]))
         else if
           b'31 ∧ b'30 ∧ ¬b'29 ∧ b'28 ∧ ¬b'27 ∧ b'26 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧
           b'1 ∧ b'0
         then
           System
             (SecureMonitorCall
                (v2w [b'20; b'19; b'18; b'17; b'16; b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5]))
         else if b'31 ∧ b'30 ∧ ¬b'29 ∧ b'28 ∧ ¬b'27 ∧ b'26 ∧ ¬b'25 ∧ b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'20 ∧ b'19 then
           System
             (SystemInstruction
                (v2w [b'18; b'17; b'16],v2w [b'7; b'6; b'5],v2w [b'15; b'14; b'13; b'12],v2w [b'11; b'10; b'9; b'8],
                 v2w [b'21] ≠ 0w,v2w [b'4; b'3; b'2; b'1; b'0]))
         else Unallocated) -/
def Decode (w : word (Fin 32)) : instruction :=
  let
    (b'31,
      (b'30,
        (b'29,
          (b'28,
            (b'27,
              (b'26,
                (b'25,
                  (b'24,
                    (b'23,
                      (b'22,
                        (b'21,
                          (b'20,
                            (b'19,
                              (b'18,
                                (b'17,
                                  (b'16,
                                    (b'15,
                                      (b'14,
                                        (b'13,
                                          (b'12,
                                            (b'11,
                                              (b'10,
                                                (b'9,
                                                  (b'8,
                                                    (b'7,
                                                      (b'6,
                                                        (b'5,
                                                          (b'4, (b'3, (b'2, (b'1, b'0))))))))))))))))))))))))))))))) :=
    boolify32 w;
  if
      ¬b'31 ∧
        ¬b'30 ∧
          ¬b'29 ∧
            b'28 ∧
              b'27 ∧
                b'26 ∧
                  b'25 ∧
                    ¬b'24 ∧
                      ¬b'23 ∧
                        b'22 ∧
                          b'21 ∧
                            ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'15 ∧ b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 then
    instruction.FloatingPoint (FloatingPoint.FMov (v2w [b'9, b'8, b'7, b'6, b'5], v2w [b'4, b'3, b'2, b'1, b'0]))
  else
    if
        ¬b'31 ∧
          ¬b'30 ∧
            ¬b'29 ∧
              b'28 ∧
                b'27 ∧
                  b'26 ∧
                    b'25 ∧
                      ¬b'24 ∧
                        ¬b'23 ∧
                          b'22 ∧
                            b'21 ∧
                              ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ b'15 ∧ b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 then
      instruction.FloatingPoint (FloatingPoint.FAbs (v2w [b'9, b'8, b'7, b'6, b'5], v2w [b'4, b'3, b'2, b'1, b'0]))
    else
      if
          ¬b'31 ∧
            ¬b'30 ∧
              ¬b'29 ∧
                b'28 ∧
                  b'27 ∧
                    b'26 ∧
                      b'25 ∧
                        ¬b'24 ∧
                          ¬b'23 ∧
                            b'22 ∧
                              b'21 ∧
                                ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ b'16 ∧ ¬b'15 ∧ b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 then
        instruction.FloatingPoint (FloatingPoint.FNeg (v2w [b'9, b'8, b'7, b'6, b'5], v2w [b'4, b'3, b'2, b'1, b'0]))
      else
        if
            ¬b'31 ∧
              ¬b'30 ∧
                ¬b'29 ∧
                  b'28 ∧
                    b'27 ∧
                      b'26 ∧
                        b'25 ∧
                          ¬b'24 ∧
                            ¬b'23 ∧
                              b'22 ∧
                                b'21 ∧
                                  ¬b'20 ∧
                                    ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ b'16 ∧ b'15 ∧ b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 then
          instruction.FloatingPoint (FloatingPoint.FSqrt (v2w [b'9, b'8, b'7, b'6, b'5], v2w [b'4, b'3, b'2, b'1, b'0]))
        else
          if
              ¬b'31 ∧
                ¬b'30 ∧
                  ¬b'29 ∧
                    b'28 ∧
                      b'27 ∧
                        b'26 ∧
                          b'25 ∧
                            ¬b'24 ∧
                              ¬b'23 ∧
                                b'22 ∧
                                  b'21 ∧
                                    ¬b'20 ∧
                                      ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 then
            instruction.FloatingPoint
              (FloatingPoint.FToInt32 (v2w [b'9, b'8, b'7, b'6, b'5], v2w [b'4, b'3, b'2, b'1, b'0]))
          else
            if
                ¬b'31 ∧
                  ¬b'30 ∧
                    ¬b'29 ∧
                      b'28 ∧
                        b'27 ∧
                          b'26 ∧
                            b'25 ∧
                              ¬b'24 ∧
                                ¬b'23 ∧
                                  b'22 ∧
                                    b'21 ∧
                                      ¬b'20 ∧
                                        ¬b'19 ∧
                                          ¬b'18 ∧ b'17 ∧ ¬b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 then
              instruction.FloatingPoint
                (FloatingPoint.FFromInt32 (v2w [b'9, b'8, b'7, b'6, b'5], v2w [b'4, b'3, b'2, b'1, b'0]))
            else
              if
                  ¬b'31 ∧
                    ¬b'30 ∧
                      ¬b'29 ∧
                        b'28 ∧
                          b'27 ∧
                            b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ b'22 ∧ b'21 ∧ ¬b'15 ∧ ¬b'14 ∧ b'13 ∧ ¬b'12 ∧ b'11 ∧ ¬b'10 then
                instruction.FloatingPoint
                  (FloatingPoint.FAdd
                    (v2w [b'20, b'19, b'18, b'17, b'16], v2w [b'9, b'8, b'7, b'6, b'5], v2w [b'4, b'3, b'2, b'1, b'0]))
              else
                if
                    ¬b'31 ∧
                      ¬b'30 ∧
                        ¬b'29 ∧
                          b'28 ∧
                            b'27 ∧
                              b'26 ∧
                                b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ b'22 ∧ b'21 ∧ ¬b'15 ∧ ¬b'14 ∧ b'13 ∧ b'12 ∧ b'11 ∧ ¬b'10 then
                  instruction.FloatingPoint
                    (FloatingPoint.FSub
                      (v2w [b'20, b'19, b'18, b'17, b'16], v2w [b'9, b'8, b'7, b'6, b'5],
                        v2w [b'4, b'3, b'2, b'1, b'0]))
                else
                  if
                      ¬b'31 ∧
                        ¬b'30 ∧
                          ¬b'29 ∧
                            b'28 ∧
                              b'27 ∧
                                b'26 ∧
                                  b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ b'22 ∧ b'21 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ b'11 ∧ ¬b'10 then
                    instruction.FloatingPoint
                      (FloatingPoint.FMul
                        (v2w [b'20, b'19, b'18, b'17, b'16], v2w [b'9, b'8, b'7, b'6, b'5],
                          v2w [b'4, b'3, b'2, b'1, b'0]))
                  else
                    if
                        ¬b'31 ∧
                          ¬b'30 ∧
                            ¬b'29 ∧
                              b'28 ∧
                                b'27 ∧
                                  b'26 ∧
                                    b'25 ∧
                                      ¬b'24 ∧ ¬b'23 ∧ b'22 ∧ b'21 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ b'12 ∧ b'11 ∧ ¬b'10 then
                      instruction.FloatingPoint
                        (FloatingPoint.FDiv
                          (v2w [b'20, b'19, b'18, b'17, b'16], v2w [b'9, b'8, b'7, b'6, b'5],
                            v2w [b'4, b'3, b'2, b'1, b'0]))
                    else
                      if
                          ¬b'31 ∧
                            ¬b'30 ∧
                              ¬b'29 ∧
                                b'28 ∧
                                  b'27 ∧
                                    b'26 ∧
                                      b'25 ∧
                                        ¬b'24 ∧
                                          ¬b'23 ∧
                                            ¬b'22 ∧
                                              b'21 ∧
                                                ¬b'20 ∧
                                                  ¬b'19 ∧
                                                    b'18 ∧
                                                      b'17 ∧ ¬b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 then
                        instruction.FloatingPoint
                          (FloatingPoint.«FMovToGeneral@32»
                            (n2w 0, v2w [b'9, b'8, b'7, b'6, b'5], v2w [b'4, b'3, b'2, b'1, b'0]))
                      else
                        if
                            b'31 ∧
                              ¬b'30 ∧
                                ¬b'29 ∧
                                  b'28 ∧
                                    b'27 ∧
                                      b'26 ∧
                                        b'25 ∧
                                          ¬b'24 ∧
                                            ¬b'23 ∧
                                              b'22 ∧
                                                b'21 ∧
                                                  ¬b'20 ∧
                                                    ¬b'19 ∧
                                                      b'18 ∧
                                                        b'17 ∧
                                                          ¬b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 then
                          instruction.FloatingPoint
                            (FloatingPoint.«FMovToGeneral@64»
                              (n2w 1, v2w [b'9, b'8, b'7, b'6, b'5], v2w [b'4, b'3, b'2, b'1, b'0]))
                        else
                          if
                              ¬b'31 ∧
                                ¬b'30 ∧
                                  ¬b'29 ∧
                                    b'28 ∧
                                      b'27 ∧
                                        b'26 ∧
                                          b'25 ∧
                                            ¬b'24 ∧
                                              ¬b'23 ∧
                                                ¬b'22 ∧
                                                  b'21 ∧
                                                    ¬b'20 ∧
                                                      ¬b'19 ∧
                                                        b'18 ∧
                                                          b'17 ∧
                                                            b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 then
                            instruction.FloatingPoint
                              (FloatingPoint.«FMovFromGeneral@32»
                                (n2w 0, v2w [b'9, b'8, b'7, b'6, b'5], v2w [b'4, b'3, b'2, b'1, b'0]))
                          else
                            if
                                b'31 ∧
                                  ¬b'30 ∧
                                    ¬b'29 ∧
                                      b'28 ∧
                                        b'27 ∧
                                          b'26 ∧
                                            b'25 ∧
                                              ¬b'24 ∧
                                                ¬b'23 ∧
                                                  b'22 ∧
                                                    b'21 ∧
                                                      ¬b'20 ∧
                                                        ¬b'19 ∧
                                                          b'18 ∧
                                                            b'17 ∧
                                                              b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 then
                              instruction.FloatingPoint
                                (FloatingPoint.«FMovFromGeneral@64»
                                  (n2w 1, v2w [b'9, b'8, b'7, b'6, b'5], v2w [b'4, b'3, b'2, b'1, b'0]))
                            else
                              if
                                  ¬b'31 ∧
                                    ¬b'30 ∧
                                      ¬b'29 ∧
                                        b'28 ∧
                                          b'27 ∧
                                            b'26 ∧
                                              b'25 ∧
                                                ¬b'24 ∧
                                                  ¬b'23 ∧
                                                    b'22 ∧
                                                      b'21 ∧
                                                        ¬b'15 ∧
                                                          ¬b'14 ∧
                                                            b'13 ∧
                                                              ¬b'12 ∧
                                                                ¬b'11 ∧ ¬b'10 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0 then
                                instruction.FloatingPoint
                                  (FloatingPoint.FCompare
                                    (v2w [b'9, b'8, b'7, b'6, b'5], v2w [b'20, b'19, b'18, b'17, b'16]))
                              else
                                if
                                    ¬b'31 ∧
                                      ¬b'30 ∧
                                        ¬b'29 ∧ b'28 ∧ b'27 ∧ b'26 ∧ b'25 ∧ b'24 ∧ ¬b'23 ∧ b'22 ∧ ¬b'21 ∧ ¬b'15 then
                                  instruction.FloatingPoint
                                    (FloatingPoint.FMAdd
                                      (v2w [b'20, b'19, b'18, b'17, b'16], v2w [b'14, b'13, b'12, b'11, b'10],
                                        v2w [b'9, b'8, b'7, b'6, b'5], v2w [b'4, b'3, b'2, b'1, b'0]))
                                else
                                  if b'28 ∧ ¬b'27 ∧ ¬b'26 ∧ ¬b'25 ∧ ¬b'24 then
                                    let immhi :=
                                      (v2w
                                          [b'23, b'22, b'21, b'20, b'19, b'18, b'17, b'16, b'15, b'14, b'13, b'12, b'11,
                                            b'10, b'9, b'8, b'7, b'6, b'5] :
                                        word (Fin 19));
                                    let immlo := (v2w [b'30, b'29] : word (Fin 2));
                                    let page := ¬(v2w [b'31] : word (Fin 1)) = n2w 0;
                                    instruction.Address
                                      (page,
                                        if page then
                                          sw2sw
                                            (word_concat immhi
                                                (word_concat immlo (n2w 0 : word (Fin 12)) : word (Fin 14)) :
                                              word (Fin 33))
                                        else sw2sw (word_concat immhi immlo : word (Fin 21)),
                                        v2w [b'4, b'3, b'2, b'1, b'0])
                                  else
                                    if ¬b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ b'24 ∧ b'23 ∧ b'22 ∧ ¬b'21 then
                                      instruction.Reserved
                                    else
                                      if ¬b'31 ∧ ¬b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ b'24 ∧ ¬b'21 then
                                        let imm6 := (v2w [b'15, b'14, b'13, b'12, b'11, b'10] : word (Fin 6));
                                        if word_bit 5 imm6 then instruction.Reserved
                                        else
                                          instruction.Data
                                            (Data.«AddSubShiftedRegister@32»
                                              (n2w 0, ¬(v2w [b'30] : word (Fin 1)) = n2w 0,
                                                ¬(v2w [b'29] : word (Fin 1)) = n2w 0, DecodeShift (v2w [b'23, b'22]),
                                                v2w [b'20, b'19, b'18, b'17, b'16], imm6, v2w [b'9, b'8, b'7, b'6, b'5],
                                                v2w [b'4, b'3, b'2, b'1, b'0]))
                                      else
                                        if b'31 ∧ ¬b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ b'24 ∧ ¬b'21 then
                                          instruction.Data
                                            (Data.«AddSubShiftedRegister@64»
                                              (n2w 1, ¬(v2w [b'30] : word (Fin 1)) = n2w 0,
                                                ¬(v2w [b'29] : word (Fin 1)) = n2w 0, DecodeShift (v2w [b'23, b'22]),
                                                v2w [b'20, b'19, b'18, b'17, b'16],
                                                v2w [b'15, b'14, b'13, b'12, b'11, b'10], v2w [b'9, b'8, b'7, b'6, b'5],
                                                v2w [b'4, b'3, b'2, b'1, b'0]))
                                        else
                                          if ¬b'31 ∧ ¬b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ b'21 then
                                            let imm3 := (v2w [b'12, b'11, b'10] : word (Fin 3));
                                            if word_hi imm3 (n2w 4) then instruction.Reserved
                                            else
                                              instruction.Data
                                                (Data.«AddSubExtendRegister@32»
                                                  (n2w 0, ¬(v2w [b'30] : word (Fin 1)) = n2w 0,
                                                    ¬(v2w [b'29] : word (Fin 1)) = n2w 0,
                                                    v2w [b'20, b'19, b'18, b'17, b'16],
                                                    DecodeRegExtend (v2w [b'15, b'14, b'13]), imm3,
                                                    v2w [b'9, b'8, b'7, b'6, b'5], v2w [b'4, b'3, b'2, b'1, b'0]))
                                          else
                                            if b'31 ∧ ¬b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ b'21 then
                                              let imm3 := (v2w [b'12, b'11, b'10] : word (Fin 3));
                                              if word_hi imm3 (n2w 4) then instruction.Reserved
                                              else
                                                instruction.Data
                                                  (Data.«AddSubExtendRegister@64»
                                                    (n2w 1, ¬(v2w [b'30] : word (Fin 1)) = n2w 0,
                                                      ¬(v2w [b'29] : word (Fin 1)) = n2w 0,
                                                      v2w [b'20, b'19, b'18, b'17, b'16],
                                                      DecodeRegExtend (v2w [b'15, b'14, b'13]), imm3,
                                                      v2w [b'9, b'8, b'7, b'6, b'5], v2w [b'4, b'3, b'2, b'1, b'0]))
                                            else
                                              if b'28 ∧ ¬b'27 ∧ ¬b'26 ∧ ¬b'25 ∧ b'24 ∧ b'23 then instruction.Reserved
                                              else
                                                if ¬b'31 ∧ b'28 ∧ ¬b'27 ∧ ¬b'26 ∧ ¬b'25 ∧ b'24 then
                                                  let imm12 :=
                                                    (v2w
                                                        [b'21, b'20, b'19, b'18, b'17, b'16, b'15, b'14, b'13, b'12,
                                                          b'11, b'10] :
                                                      word (Fin 12));
                                                  instruction.Data
                                                    (Data.«AddSubImmediate@32»
                                                      (n2w 0, ¬(v2w [b'30] : word (Fin 1)) = n2w 0,
                                                        ¬(v2w [b'29] : word (Fin 1)) = n2w 0,
                                                        if (v2w [b'23, b'22] : word (Fin 2)) = n2w 0 then w2w imm12
                                                        else word_lsl (w2w imm12) 12,
                                                        v2w [b'9, b'8, b'7, b'6, b'5], v2w [b'4, b'3, b'2, b'1, b'0]))
                                                else
                                                  if b'31 ∧ b'28 ∧ ¬b'27 ∧ ¬b'26 ∧ ¬b'25 ∧ b'24 then
                                                    let imm12 :=
                                                      (v2w
                                                          [b'21, b'20, b'19, b'18, b'17, b'16, b'15, b'14, b'13, b'12,
                                                            b'11, b'10] :
                                                        word (Fin 12));
                                                    instruction.Data
                                                      (Data.«AddSubImmediate@64»
                                                        (n2w 1, ¬(v2w [b'30] : word (Fin 1)) = n2w 0,
                                                          ¬(v2w [b'29] : word (Fin 1)) = n2w 0,
                                                          if (v2w [b'23, b'22] : word (Fin 2)) = n2w 0 then w2w imm12
                                                          else word_lsl (w2w imm12) 12,
                                                          v2w [b'9, b'8, b'7, b'6, b'5], v2w [b'4, b'3, b'2, b'1, b'0]))
                                                  else
                                                    if
                                                        ¬b'31 ∧
                                                          b'28 ∧
                                                            b'27 ∧
                                                              ¬b'26 ∧
                                                                b'25 ∧
                                                                  ¬b'24 ∧
                                                                    ¬b'23 ∧
                                                                      ¬b'22 ∧
                                                                        ¬b'21 ∧
                                                                          ¬b'15 ∧
                                                                            ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 then
                                                      instruction.Data
                                                        (Data.«AddSubCarry@32»
                                                          (n2w 0, ¬(v2w [b'30] : word (Fin 1)) = n2w 0,
                                                            ¬(v2w [b'29] : word (Fin 1)) = n2w 0,
                                                            v2w [b'20, b'19, b'18, b'17, b'16],
                                                            v2w [b'9, b'8, b'7, b'6, b'5],
                                                            v2w [b'4, b'3, b'2, b'1, b'0]))
                                                    else
                                                      if
                                                          b'31 ∧
                                                            b'28 ∧
                                                              b'27 ∧
                                                                ¬b'26 ∧
                                                                  b'25 ∧
                                                                    ¬b'24 ∧
                                                                      ¬b'23 ∧
                                                                        ¬b'22 ∧
                                                                          ¬b'21 ∧
                                                                            ¬b'15 ∧
                                                                              ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 then
                                                        instruction.Data
                                                          (Data.«AddSubCarry@64»
                                                            (n2w 1, ¬(v2w [b'30] : word (Fin 1)) = n2w 0,
                                                              ¬(v2w [b'29] : word (Fin 1)) = n2w 0,
                                                              v2w [b'20, b'19, b'18, b'17, b'16],
                                                              v2w [b'9, b'8, b'7, b'6, b'5],
                                                              v2w [b'4, b'3, b'2, b'1, b'0]))
                                                      else
                                                        if ¬b'31 ∧ ¬b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 then
                                                          let imm6 :=
                                                            (v2w [b'15, b'14, b'13, b'12, b'11, b'10] : word (Fin 6));
                                                          if word_bit 5 imm6 then instruction.Reserved
                                                          else
                                                            let (opc, setflags) := DecodeLogicalOp (v2w [b'30, b'29]);
                                                            instruction.Data
                                                              (Data.«LogicalShiftedRegister@32»
                                                                (n2w 0, opc, (v2w [b'21] : word (Fin 1)) = n2w 1,
                                                                  setflags, DecodeShift (v2w [b'23, b'22]), w2n imm6,
                                                                  v2w [b'20, b'19, b'18, b'17, b'16],
                                                                  v2w [b'9, b'8, b'7, b'6, b'5],
                                                                  v2w [b'4, b'3, b'2, b'1, b'0]))
                                                        else
                                                          if b'31 ∧ ¬b'28 ∧ b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 then
                                                            let (opc, setflags) := DecodeLogicalOp (v2w [b'30, b'29]);
                                                            instruction.Data
                                                              (Data.«LogicalShiftedRegister@64»
                                                                (n2w 1, opc, (v2w [b'21] : word (Fin 1)) = n2w 1,
                                                                  setflags, DecodeShift (v2w [b'23, b'22]),
                                                                  w2n
                                                                    (v2w [b'15, b'14, b'13, b'12, b'11, b'10] :
                                                                      word (Fin 6)),
                                                                  v2w [b'20, b'19, b'18, b'17, b'16],
                                                                  v2w [b'9, b'8, b'7, b'6, b'5],
                                                                  v2w [b'4, b'3, b'2, b'1, b'0]))
                                                          else
                                                            if
                                                                ¬b'31 ∧
                                                                  b'28 ∧
                                                                    ¬b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ b'22 then
                                                              instruction.Reserved
                                                            else
                                                              if
                                                                  ¬b'31 ∧
                                                                    b'28 ∧ ¬b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 then
                                                                match
                                                                  (DecodeBitMasks
                                                                      (v2w [b'22],
                                                                        v2w [b'15, b'14, b'13, b'12, b'11, b'10],
                                                                        v2w [b'21, b'20, b'19, b'18, b'17, b'16],
                                                                        True) :
                                                                    Option (word (Fin 32) × word (Fin 32))) with
                                                                | none => instruction.Reserved
                                                                | some v =>
                                                                  match v with
                                                                  | (imm, _) =>
                                                                    let (opc, setflags) :=
                                                                      DecodeLogicalOp (v2w [b'30, b'29]);
                                                                    instruction.Data
                                                                      (Data.«LogicalImmediate@32»
                                                                        (n2w 0, opc, setflags, imm,
                                                                          v2w [b'9, b'8, b'7, b'6, b'5],
                                                                          v2w [b'4, b'3, b'2, b'1, b'0]))
                                                              else
                                                                if
                                                                    b'31 ∧
                                                                      b'28 ∧ ¬b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 then
                                                                  match
                                                                    (DecodeBitMasks
                                                                        (v2w [b'22],
                                                                          v2w [b'15, b'14, b'13, b'12, b'11, b'10],
                                                                          v2w [b'21, b'20, b'19, b'18, b'17, b'16],
                                                                          True) :
                                                                      Option (word (Fin 64) × word (Fin 64))) with
                                                                  | none => instruction.Reserved
                                                                  | some v =>
                                                                    match v with
                                                                    | (imm, _) =>
                                                                      let (opc, setflags) :=
                                                                        DecodeLogicalOp (v2w [b'30, b'29]);
                                                                      instruction.Data
                                                                        (Data.«LogicalImmediate@64»
                                                                          (n2w 1, opc, setflags, imm,
                                                                            v2w [b'9, b'8, b'7, b'6, b'5],
                                                                            v2w [b'4, b'3, b'2, b'1, b'0]))
                                                                else
                                                                  if
                                                                      ¬b'31 ∧
                                                                        ¬b'30 ∧
                                                                          ¬b'29 ∧
                                                                            b'28 ∧
                                                                              b'27 ∧
                                                                                ¬b'26 ∧
                                                                                  b'25 ∧
                                                                                    ¬b'24 ∧
                                                                                      b'23 ∧
                                                                                        b'22 ∧
                                                                                          ¬b'21 ∧
                                                                                            ¬b'15 ∧
                                                                                              ¬b'14 ∧ b'13 ∧ ¬b'12 then
                                                                    instruction.Data
                                                                      (Data.«Shift@32»
                                                                        (n2w 0, DecodeShift (v2w [b'11, b'10]),
                                                                          v2w [b'20, b'19, b'18, b'17, b'16],
                                                                          v2w [b'9, b'8, b'7, b'6, b'5],
                                                                          v2w [b'4, b'3, b'2, b'1, b'0]))
                                                                  else
                                                                    if
                                                                        b'31 ∧
                                                                          ¬b'30 ∧
                                                                            ¬b'29 ∧
                                                                              b'28 ∧
                                                                                b'27 ∧
                                                                                  ¬b'26 ∧
                                                                                    b'25 ∧
                                                                                      ¬b'24 ∧
                                                                                        b'23 ∧
                                                                                          b'22 ∧
                                                                                            ¬b'21 ∧
                                                                                              ¬b'15 ∧
                                                                                                ¬b'14 ∧
                                                                                                  b'13 ∧ ¬b'12 then
                                                                      instruction.Data
                                                                        (Data.«Shift@64»
                                                                          (n2w 1, DecodeShift (v2w [b'11, b'10]),
                                                                            v2w [b'20, b'19, b'18, b'17, b'16],
                                                                            v2w [b'9, b'8, b'7, b'6, b'5],
                                                                            v2w [b'4, b'3, b'2, b'1, b'0]))
                                                                    else
                                                                      if
                                                                          ¬b'31 ∧
                                                                            b'28 ∧
                                                                              ¬b'27 ∧
                                                                                ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ b'23 ∧ b'22 then
                                                                        instruction.Unallocated
                                                                      else
                                                                        if
                                                                            ¬b'30 ∧
                                                                              b'29 ∧
                                                                                b'28 ∧
                                                                                  ¬b'27 ∧
                                                                                    ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ b'23 then
                                                                          instruction.Unallocated
                                                                        else
                                                                          if
                                                                              b'28 ∧
                                                                                ¬b'27 ∧ ¬b'26 ∧ b'25 ∧ ¬b'24 ∧ b'23 then
                                                                            let Rd :=
                                                                              (v2w [b'4, b'3, b'2, b'1, b'0] :
                                                                                word (Fin 5));
                                                                            let imm16 :=
                                                                              (v2w
                                                                                  [b'20, b'19, b'18, b'17, b'16, b'15,
                                                                                    b'14, b'13, b'12, b'11, b'10, b'9,
                                                                                    b'8, b'7, b'6, b'5] :
                                                                                word (Fin 16));
                                                                            let hw := (v2w [b'22, b'21] : word (Fin 2));
                                                                            let opcode :=
                                                                              if
                                                                                  (v2w [b'30, b'29] : word (Fin 2)) =
                                                                                    n2w 0 then
                                                                                MoveWideOp.MoveWideOp_N
                                                                              else
                                                                                if
                                                                                    (v2w [b'30, b'29] : word (Fin 2)) =
                                                                                      n2w 2 then
                                                                                  MoveWideOp.MoveWideOp_Z
                                                                                else
                                                                                  if
                                                                                      (v2w [b'30, b'29] :
                                                                                          word (Fin 2)) =
                                                                                        n2w 3 then
                                                                                    MoveWideOp.MoveWideOp_K
                                                                                  else
                                                                                    if
                                                                                        (v2w [b'30, b'29] :
                                                                                            word (Fin 2)) =
                                                                                          n2w 1 then
                                                                                      ARB
                                                                                    else ARB;
                                                                            if (v2w [b'31] : word (Fin 1)) = n2w 1 then
                                                                              instruction.Data
                                                                                (Data.«MoveWide@64»
                                                                                  (n2w 1, opcode, hw, imm16, Rd))
                                                                            else
                                                                              instruction.Data
                                                                                (Data.«MoveWide@32»
                                                                                  (n2w 0, opcode, hw, imm16, Rd))
                                                                          else
                                                                            if
                                                                                b'30 ∧
                                                                                  b'29 ∧
                                                                                    b'28 ∧
                                                                                      ¬b'27 ∧
                                                                                        ¬b'26 ∧ b'25 ∧ b'24 ∧ ¬b'23 then
                                                                              instruction.Unallocated
                                                                            else
                                                                              if
                                                                                  ¬b'31 ∧
                                                                                    b'28 ∧
                                                                                      ¬b'27 ∧
                                                                                        ¬b'26 ∧ b'25 ∧ b'24 ∧ ¬b'23 then
                                                                                let imms :=
                                                                                  (v2w
                                                                                      [b'15, b'14, b'13, b'12, b'11,
                                                                                        b'10] :
                                                                                    word (Fin 6));
                                                                                let immr :=
                                                                                  (v2w
                                                                                      [b'21, b'20, b'19, b'18, b'17,
                                                                                        b'16] :
                                                                                    word (Fin 6));
                                                                                let N := (v2w [b'22] : word (Fin 1));
                                                                                if
                                                                                    N = n2w 1 ∨
                                                                                      word_bit 5 immr ∨
                                                                                        word_bit 5 imms then
                                                                                  instruction.Reserved
                                                                                else
                                                                                  let (inzero, extend) :=
                                                                                    if
                                                                                        (v2w [b'30, b'29] :
                                                                                            word (Fin 2)) =
                                                                                          n2w 0 then
                                                                                      (True, True)
                                                                                    else
                                                                                      if
                                                                                          (v2w [b'30, b'29] :
                                                                                              word (Fin 2)) =
                                                                                            n2w 1 then
                                                                                        (False, False)
                                                                                      else
                                                                                        if
                                                                                            (v2w [b'30, b'29] :
                                                                                                word (Fin 2)) =
                                                                                              n2w 2 then
                                                                                          (True, False)
                                                                                        else ARB;
                                                                                  match
                                                                                    (DecodeBitMasks
                                                                                        (N, imms, immr, False) :
                                                                                      Option
                                                                                        (word (Fin 32) ×
                                                                                          word (Fin 32))) with
                                                                                  | none => instruction.Reserved
                                                                                  | some v =>
                                                                                    match v with
                                                                                    | (wmask, tmask) =>
                                                                                      instruction.Data
                                                                                        (Data.«BitfieldMove@32»
                                                                                          (n2w 0, inzero, extend, wmask,
                                                                                            tmask, w2n immr, w2n imms,
                                                                                            v2w
                                                                                              [b'9, b'8, b'7, b'6, b'5],
                                                                                            v2w
                                                                                              [b'4, b'3, b'2, b'1,
                                                                                                b'0]))
                                                                              else
                                                                                if
                                                                                    b'31 ∧
                                                                                      b'28 ∧
                                                                                        ¬b'27 ∧
                                                                                          ¬b'26 ∧
                                                                                            b'25 ∧ b'24 ∧ ¬b'23 then
                                                                                  let imms :=
                                                                                    (v2w
                                                                                        [b'15, b'14, b'13, b'12, b'11,
                                                                                          b'10] :
                                                                                      word (Fin 6));
                                                                                  let immr :=
                                                                                    (v2w
                                                                                        [b'21, b'20, b'19, b'18, b'17,
                                                                                          b'16] :
                                                                                      word (Fin 6));
                                                                                  let N := (v2w [b'22] : word (Fin 1));
                                                                                  if N = n2w 0 then instruction.Reserved
                                                                                  else
                                                                                    let (inzero, extend) :=
                                                                                      if
                                                                                          (v2w [b'30, b'29] :
                                                                                              word (Fin 2)) =
                                                                                            n2w 0 then
                                                                                        (True, True)
                                                                                      else
                                                                                        if
                                                                                            (v2w [b'30, b'29] :
                                                                                                word (Fin 2)) =
                                                                                              n2w 1 then
                                                                                          (False, False)
                                                                                        else
                                                                                          if
                                                                                              (v2w [b'30, b'29] :
                                                                                                  word (Fin 2)) =
                                                                                                n2w 2 then
                                                                                            (True, False)
                                                                                          else ARB;
                                                                                    match
                                                                                      (DecodeBitMasks
                                                                                          (N, imms, immr, False) :
                                                                                        Option
                                                                                          (word (Fin 64) ×
                                                                                            word (Fin 64))) with
                                                                                    | none => instruction.Reserved
                                                                                    | some v =>
                                                                                      match v with
                                                                                      | (wmask, tmask) =>
                                                                                        instruction.Data
                                                                                          (Data.«BitfieldMove@64»
                                                                                            (n2w 1, inzero, extend,
                                                                                              wmask, tmask, w2n immr,
                                                                                              w2n imms,
                                                                                              v2w
                                                                                                [b'9, b'8, b'7, b'6,
                                                                                                  b'5],
                                                                                              v2w
                                                                                                [b'4, b'3, b'2, b'1,
                                                                                                  b'0]))
                                                                                else
                                                                                  if
                                                                                      ¬b'31 ∧
                                                                                        b'29 ∧
                                                                                          b'28 ∧
                                                                                            b'27 ∧
                                                                                              ¬b'26 ∧
                                                                                                b'25 ∧
                                                                                                  ¬b'24 ∧
                                                                                                    ¬b'23 ∧
                                                                                                      b'22 ∧
                                                                                                        ¬b'21 ∧
                                                                                                          b'11 ∧
                                                                                                            ¬b'10 ∧
                                                                                                              ¬b'4 then
                                                                                    instruction.Data
                                                                                      (Data.«ConditionalCompareImmediate@32»
                                                                                        (n2w 0,
                                                                                          ¬(v2w [b'30] : word (Fin 1)) =
                                                                                              n2w 0,
                                                                                          w2w
                                                                                            (v2w
                                                                                                [b'20, b'19, b'18, b'17,
                                                                                                  b'16] :
                                                                                              word (Fin 5)),
                                                                                          v2w [b'15, b'14, b'13, b'12],
                                                                                          (¬(v2w [b'3] : word (Fin 1)) =
                                                                                                n2w 0,
                                                                                            ¬(v2w [b'2] :
                                                                                                  word (Fin 1)) =
                                                                                                n2w 0,
                                                                                            ¬(v2w [b'1] :
                                                                                                  word (Fin 1)) =
                                                                                                n2w 0,
                                                                                            ¬(v2w [b'0] :
                                                                                                  word (Fin 1)) =
                                                                                                n2w 0),
                                                                                          v2w
                                                                                            [b'9, b'8, b'7, b'6, b'5]))
                                                                                  else
                                                                                    if
                                                                                        b'31 ∧
                                                                                          b'29 ∧
                                                                                            b'28 ∧
                                                                                              b'27 ∧
                                                                                                ¬b'26 ∧
                                                                                                  b'25 ∧
                                                                                                    ¬b'24 ∧
                                                                                                      ¬b'23 ∧
                                                                                                        b'22 ∧
                                                                                                          ¬b'21 ∧
                                                                                                            b'11 ∧
                                                                                                              ¬b'10 ∧
                                                                                                                ¬b'4 then
                                                                                      instruction.Data
                                                                                        (Data.«ConditionalCompareImmediate@64»
                                                                                          (n2w 1,
                                                                                            ¬(v2w [b'30] :
                                                                                                  word (Fin 1)) =
                                                                                                n2w 0,
                                                                                            w2w
                                                                                              (v2w
                                                                                                  [b'20, b'19, b'18,
                                                                                                    b'17, b'16] :
                                                                                                word (Fin 5)),
                                                                                            v2w
                                                                                              [b'15, b'14, b'13, b'12],
                                                                                            (¬(v2w [b'3] :
                                                                                                    word (Fin 1)) =
                                                                                                  n2w 0,
                                                                                              ¬(v2w [b'2] :
                                                                                                    word (Fin 1)) =
                                                                                                  n2w 0,
                                                                                              ¬(v2w [b'1] :
                                                                                                    word (Fin 1)) =
                                                                                                  n2w 0,
                                                                                              ¬(v2w [b'0] :
                                                                                                    word (Fin 1)) =
                                                                                                  n2w 0),
                                                                                            v2w
                                                                                              [b'9, b'8, b'7, b'6,
                                                                                                b'5]))
                                                                                    else
                                                                                      if
                                                                                          ¬b'31 ∧
                                                                                            b'29 ∧
                                                                                              b'28 ∧
                                                                                                b'27 ∧
                                                                                                  ¬b'26 ∧
                                                                                                    b'25 ∧
                                                                                                      ¬b'24 ∧
                                                                                                        ¬b'23 ∧
                                                                                                          b'22 ∧
                                                                                                            ¬b'21 ∧
                                                                                                              ¬b'11 ∧
                                                                                                                ¬b'10 ∧
                                                                                                                  ¬b'4 then
                                                                                        instruction.Data
                                                                                          (Data.«ConditionalCompareRegister@32»
                                                                                            (n2w 0,
                                                                                              ¬(v2w [b'30] :
                                                                                                    word (Fin 1)) =
                                                                                                  n2w 0,
                                                                                              v2w
                                                                                                [b'15, b'14, b'13,
                                                                                                  b'12],
                                                                                              (¬(v2w [b'3] :
                                                                                                      word (Fin 1)) =
                                                                                                    n2w 0,
                                                                                                ¬(v2w [b'2] :
                                                                                                      word (Fin 1)) =
                                                                                                    n2w 0,
                                                                                                ¬(v2w [b'1] :
                                                                                                      word (Fin 1)) =
                                                                                                    n2w 0,
                                                                                                ¬(v2w [b'0] :
                                                                                                      word (Fin 1)) =
                                                                                                    n2w 0),
                                                                                              v2w
                                                                                                [b'20, b'19, b'18, b'17,
                                                                                                  b'16],
                                                                                              v2w
                                                                                                [b'9, b'8, b'7, b'6,
                                                                                                  b'5]))
                                                                                      else
                                                                                        if
                                                                                            b'31 ∧
                                                                                              b'29 ∧
                                                                                                b'28 ∧
                                                                                                  b'27 ∧
                                                                                                    ¬b'26 ∧
                                                                                                      b'25 ∧
                                                                                                        ¬b'24 ∧
                                                                                                          ¬b'23 ∧
                                                                                                            b'22 ∧
                                                                                                              ¬b'21 ∧
                                                                                                                ¬b'11 ∧
                                                                                                                  ¬b'10 ∧
                                                                                                                    ¬b'4 then
                                                                                          instruction.Data
                                                                                            (Data.«ConditionalCompareRegister@64»
                                                                                              (n2w 1,
                                                                                                ¬(v2w [b'30] :
                                                                                                      word (Fin 1)) =
                                                                                                    n2w 0,
                                                                                                v2w
                                                                                                  [b'15, b'14, b'13,
                                                                                                    b'12],
                                                                                                (¬(v2w [b'3] :
                                                                                                        word (Fin 1)) =
                                                                                                      n2w 0,
                                                                                                  ¬(v2w [b'2] :
                                                                                                        word (Fin 1)) =
                                                                                                      n2w 0,
                                                                                                  ¬(v2w [b'1] :
                                                                                                        word (Fin 1)) =
                                                                                                      n2w 0,
                                                                                                  ¬(v2w [b'0] :
                                                                                                        word (Fin 1)) =
                                                                                                      n2w 0),
                                                                                                v2w
                                                                                                  [b'20, b'19, b'18,
                                                                                                    b'17, b'16],
                                                                                                v2w
                                                                                                  [b'9, b'8, b'7, b'6,
                                                                                                    b'5]))
                                                                                        else
                                                                                          if
                                                                                              ¬b'31 ∧
                                                                                                ¬b'29 ∧
                                                                                                  b'28 ∧
                                                                                                    b'27 ∧
                                                                                                      ¬b'26 ∧
                                                                                                        b'25 ∧
                                                                                                          ¬b'24 ∧
                                                                                                            b'23 ∧
                                                                                                              ¬b'22 ∧
                                                                                                                ¬b'21 ∧
                                                                                                                  ¬b'11 then
                                                                                            instruction.Data
                                                                                              (Data.«ConditionalSelect@32»
                                                                                                (n2w 0,
                                                                                                  ¬(v2w [b'30] :
                                                                                                        word (Fin 1)) =
                                                                                                      n2w 0,
                                                                                                  ¬(v2w [b'10] :
                                                                                                        word (Fin 1)) =
                                                                                                      n2w 0,
                                                                                                  v2w
                                                                                                    [b'15, b'14, b'13,
                                                                                                      b'12],
                                                                                                  v2w
                                                                                                    [b'20, b'19, b'18,
                                                                                                      b'17, b'16],
                                                                                                  v2w
                                                                                                    [b'9, b'8, b'7, b'6,
                                                                                                      b'5],
                                                                                                  v2w
                                                                                                    [b'4, b'3, b'2, b'1,
                                                                                                      b'0]))
                                                                                          else
                                                                                            if
                                                                                                b'31 ∧
                                                                                                  ¬b'29 ∧
                                                                                                    b'28 ∧
                                                                                                      b'27 ∧
                                                                                                        ¬b'26 ∧
                                                                                                          b'25 ∧
                                                                                                            ¬b'24 ∧
                                                                                                              b'23 ∧
                                                                                                                ¬b'22 ∧
                                                                                                                  ¬b'21 ∧
                                                                                                                    ¬b'11 then
                                                                                              instruction.Data
                                                                                                (Data.«ConditionalSelect@64»
                                                                                                  (n2w 1,
                                                                                                    ¬(v2w [b'30] :
                                                                                                          word
                                                                                                            (Fin 1)) =
                                                                                                        n2w 0,
                                                                                                    ¬(v2w [b'10] :
                                                                                                          word
                                                                                                            (Fin 1)) =
                                                                                                        n2w 0,
                                                                                                    v2w
                                                                                                      [b'15, b'14, b'13,
                                                                                                        b'12],
                                                                                                    v2w
                                                                                                      [b'20, b'19, b'18,
                                                                                                        b'17, b'16],
                                                                                                    v2w
                                                                                                      [b'9, b'8, b'7,
                                                                                                        b'6, b'5],
                                                                                                    v2w
                                                                                                      [b'4, b'3, b'2,
                                                                                                        b'1, b'0]))
                                                                                            else
                                                                                              if
                                                                                                  ¬b'31 ∧
                                                                                                    b'30 ∧
                                                                                                      ¬b'29 ∧
                                                                                                        b'28 ∧
                                                                                                          b'27 ∧
                                                                                                            ¬b'26 ∧
                                                                                                              b'25 ∧
                                                                                                                ¬b'24 ∧
                                                                                                                  b'23 ∧
                                                                                                                    b'22 ∧
                                                                                                                      ¬b'21 ∧
                                                                                                                        ¬b'20 ∧
                                                                                                                          ¬b'19 ∧
                                                                                                                            ¬b'18 ∧
                                                                                                                              ¬b'17 ∧
                                                                                                                                ¬b'16 ∧
                                                                                                                                  ¬b'15 ∧
                                                                                                                                    ¬b'14 ∧
                                                                                                                                      ¬b'13 ∧
                                                                                                                                        b'12 ∧
                                                                                                                                          ¬b'11 then
                                                                                                instruction.Data
                                                                                                  (Data.«CountLeading@32»
                                                                                                    (n2w 0,
                                                                                                      ¬(v2w [b'10] :
                                                                                                            word
                                                                                                              (Fin 1)) =
                                                                                                          n2w 0,
                                                                                                      v2w
                                                                                                        [b'9, b'8, b'7,
                                                                                                          b'6, b'5],
                                                                                                      v2w
                                                                                                        [b'4, b'3, b'2,
                                                                                                          b'1, b'0]))
                                                                                              else
                                                                                                if
                                                                                                    b'31 ∧
                                                                                                      b'30 ∧
                                                                                                        ¬b'29 ∧
                                                                                                          b'28 ∧
                                                                                                            b'27 ∧
                                                                                                              ¬b'26 ∧
                                                                                                                b'25 ∧
                                                                                                                  ¬b'24 ∧
                                                                                                                    b'23 ∧
                                                                                                                      b'22 ∧
                                                                                                                        ¬b'21 ∧
                                                                                                                          ¬b'20 ∧
                                                                                                                            ¬b'19 ∧
                                                                                                                              ¬b'18 ∧
                                                                                                                                ¬b'17 ∧
                                                                                                                                  ¬b'16 ∧
                                                                                                                                    ¬b'15 ∧
                                                                                                                                      ¬b'14 ∧
                                                                                                                                        ¬b'13 ∧
                                                                                                                                          b'12 ∧
                                                                                                                                            ¬b'11 then
                                                                                                  instruction.Data
                                                                                                    (Data.«CountLeading@64»
                                                                                                      (n2w 1,
                                                                                                        ¬(v2w [b'10] :
                                                                                                              word
                                                                                                                (Fin
                                                                                                                  1)) =
                                                                                                            n2w 0,
                                                                                                        v2w
                                                                                                          [b'9, b'8,
                                                                                                            b'7, b'6,
                                                                                                            b'5],
                                                                                                        v2w
                                                                                                          [b'4, b'3,
                                                                                                            b'2, b'1,
                                                                                                            b'0]))
                                                                                                else
                                                                                                  if
                                                                                                      ¬b'31 ∧
                                                                                                        ¬b'30 ∧
                                                                                                          ¬b'29 ∧
                                                                                                            b'28 ∧
                                                                                                              ¬b'27 ∧
                                                                                                                ¬b'26 ∧
                                                                                                                  b'25 ∧
                                                                                                                    b'24 ∧
                                                                                                                      b'23 ∧
                                                                                                                        ¬b'21 then
                                                                                                    let imms :=
                                                                                                      (v2w
                                                                                                          [b'15, b'14,
                                                                                                            b'13, b'12,
                                                                                                            b'11,
                                                                                                            b'10] :
                                                                                                        word (Fin 6));
                                                                                                    if
                                                                                                        ¬(v2w [b'22] :
                                                                                                              word
                                                                                                                (Fin
                                                                                                                  1)) =
                                                                                                            n2w 0 then
                                                                                                      instruction.Unallocated
                                                                                                    else
                                                                                                      if
                                                                                                          word_bit 5
                                                                                                            imms then
                                                                                                        instruction.Reserved
                                                                                                      else
                                                                                                        instruction.Data
                                                                                                          (Data.«ExtractRegister@32»
                                                                                                            (n2w 0,
                                                                                                              imms,
                                                                                                              v2w
                                                                                                                [b'20,
                                                                                                                  b'19,
                                                                                                                  b'18,
                                                                                                                  b'17,
                                                                                                                  b'16],
                                                                                                              v2w
                                                                                                                [b'9,
                                                                                                                  b'8,
                                                                                                                  b'7,
                                                                                                                  b'6,
                                                                                                                  b'5],
                                                                                                              v2w
                                                                                                                [b'4,
                                                                                                                  b'3,
                                                                                                                  b'2,
                                                                                                                  b'1,
                                                                                                                  b'0]))
                                                                                                  else
                                                                                                    if
                                                                                                        b'31 ∧
                                                                                                          ¬b'30 ∧
                                                                                                            ¬b'29 ∧
                                                                                                              b'28 ∧
                                                                                                                ¬b'27 ∧
                                                                                                                  ¬b'26 ∧
                                                                                                                    b'25 ∧
                                                                                                                      b'24 ∧
                                                                                                                        b'23 ∧
                                                                                                                          ¬b'21 then
                                                                                                      if
                                                                                                          ¬(v2w [b'22] :
                                                                                                                word
                                                                                                                  (Fin
                                                                                                                    1)) =
                                                                                                              n2w 1 then
                                                                                                        instruction.Unallocated
                                                                                                      else
                                                                                                        instruction.Data
                                                                                                          (Data.«ExtractRegister@64»
                                                                                                            (n2w 1,
                                                                                                              v2w
                                                                                                                [b'15,
                                                                                                                  b'14,
                                                                                                                  b'13,
                                                                                                                  b'12,
                                                                                                                  b'11,
                                                                                                                  b'10],
                                                                                                              v2w
                                                                                                                [b'20,
                                                                                                                  b'19,
                                                                                                                  b'18,
                                                                                                                  b'17,
                                                                                                                  b'16],
                                                                                                              v2w
                                                                                                                [b'9,
                                                                                                                  b'8,
                                                                                                                  b'7,
                                                                                                                  b'6,
                                                                                                                  b'5],
                                                                                                              v2w
                                                                                                                [b'4,
                                                                                                                  b'3,
                                                                                                                  b'2,
                                                                                                                  b'1,
                                                                                                                  b'0]))
                                                                                                    else
                                                                                                      if
                                                                                                          ¬b'31 ∧
                                                                                                            ¬b'30 ∧
                                                                                                              ¬b'29 ∧
                                                                                                                b'28 ∧
                                                                                                                  b'27 ∧
                                                                                                                    ¬b'26 ∧
                                                                                                                      b'25 ∧
                                                                                                                        ¬b'24 ∧
                                                                                                                          b'23 ∧
                                                                                                                            b'22 ∧
                                                                                                                              ¬b'21 ∧
                                                                                                                                ¬b'15 ∧
                                                                                                                                  ¬b'14 ∧
                                                                                                                                    ¬b'13 ∧
                                                                                                                                      ¬b'12 ∧
                                                                                                                                        b'11 then
                                                                                                        instruction.Data
                                                                                                          (Data.«Division@32»
                                                                                                            (n2w 0,
                                                                                                              (v2w
                                                                                                                    [b'10] :
                                                                                                                  word
                                                                                                                    (Fin
                                                                                                                      1)) =
                                                                                                                n2w 0,
                                                                                                              v2w
                                                                                                                [b'20,
                                                                                                                  b'19,
                                                                                                                  b'18,
                                                                                                                  b'17,
                                                                                                                  b'16],
                                                                                                              v2w
                                                                                                                [b'9,
                                                                                                                  b'8,
                                                                                                                  b'7,
                                                                                                                  b'6,
                                                                                                                  b'5],
                                                                                                              v2w
                                                                                                                [b'4,
                                                                                                                  b'3,
                                                                                                                  b'2,
                                                                                                                  b'1,
                                                                                                                  b'0]))
                                                                                                      else
                                                                                                        if
                                                                                                            b'31 ∧
                                                                                                              ¬b'30 ∧
                                                                                                                ¬b'29 ∧
                                                                                                                  b'28 ∧
                                                                                                                    b'27 ∧
                                                                                                                      ¬b'26 ∧
                                                                                                                        b'25 ∧
                                                                                                                          ¬b'24 ∧
                                                                                                                            b'23 ∧
                                                                                                                              b'22 ∧
                                                                                                                                ¬b'21 ∧
                                                                                                                                  ¬b'15 ∧
                                                                                                                                    ¬b'14 ∧
                                                                                                                                      ¬b'13 ∧
                                                                                                                                        ¬b'12 ∧
                                                                                                                                          b'11 then
                                                                                                          instruction.Data
                                                                                                            (Data.«Division@64»
                                                                                                              (n2w 1,
                                                                                                                (v2w
                                                                                                                      [b'10] :
                                                                                                                    word
                                                                                                                      (Fin
                                                                                                                        1)) =
                                                                                                                  n2w 0,
                                                                                                                v2w
                                                                                                                  [b'20,
                                                                                                                    b'19,
                                                                                                                    b'18,
                                                                                                                    b'17,
                                                                                                                    b'16],
                                                                                                                v2w
                                                                                                                  [b'9,
                                                                                                                    b'8,
                                                                                                                    b'7,
                                                                                                                    b'6,
                                                                                                                    b'5],
                                                                                                                v2w
                                                                                                                  [b'4,
                                                                                                                    b'3,
                                                                                                                    b'2,
                                                                                                                    b'1,
                                                                                                                    b'0]))
                                                                                                        else
                                                                                                          if
                                                                                                              ¬b'31 ∧
                                                                                                                ¬b'30 ∧
                                                                                                                  ¬b'29 ∧
                                                                                                                    b'28 ∧
                                                                                                                      b'27 ∧
                                                                                                                        ¬b'26 ∧
                                                                                                                          b'25 ∧
                                                                                                                            b'24 ∧
                                                                                                                              ¬b'23 ∧
                                                                                                                                ¬b'22 ∧
                                                                                                                                  ¬b'21 then
                                                                                                            instruction.Data
                                                                                                              (Data.«MultiplyAddSub@32»
                                                                                                                (n2w 0,
                                                                                                                  (v2w
                                                                                                                        [b'15] :
                                                                                                                      word
                                                                                                                        (Fin
                                                                                                                          1)) =
                                                                                                                    n2w
                                                                                                                      1,
                                                                                                                  v2w
                                                                                                                    [b'20,
                                                                                                                      b'19,
                                                                                                                      b'18,
                                                                                                                      b'17,
                                                                                                                      b'16],
                                                                                                                  v2w
                                                                                                                    [b'14,
                                                                                                                      b'13,
                                                                                                                      b'12,
                                                                                                                      b'11,
                                                                                                                      b'10],
                                                                                                                  v2w
                                                                                                                    [b'9,
                                                                                                                      b'8,
                                                                                                                      b'7,
                                                                                                                      b'6,
                                                                                                                      b'5],
                                                                                                                  v2w
                                                                                                                    [b'4,
                                                                                                                      b'3,
                                                                                                                      b'2,
                                                                                                                      b'1,
                                                                                                                      b'0]))
                                                                                                          else
                                                                                                            if
                                                                                                                b'31 ∧
                                                                                                                  ¬b'30 ∧
                                                                                                                    ¬b'29 ∧
                                                                                                                      b'28 ∧
                                                                                                                        b'27 ∧
                                                                                                                          ¬b'26 ∧
                                                                                                                            b'25 ∧
                                                                                                                              b'24 ∧
                                                                                                                                ¬b'23 ∧
                                                                                                                                  ¬b'22 ∧
                                                                                                                                    ¬b'21 then
                                                                                                              instruction.Data
                                                                                                                (Data.«MultiplyAddSub@64»
                                                                                                                  (n2w
                                                                                                                      1,
                                                                                                                    (v2w
                                                                                                                          [b'15] :
                                                                                                                        word
                                                                                                                          (Fin
                                                                                                                            1)) =
                                                                                                                      n2w
                                                                                                                        1,
                                                                                                                    v2w
                                                                                                                      [b'20,
                                                                                                                        b'19,
                                                                                                                        b'18,
                                                                                                                        b'17,
                                                                                                                        b'16],
                                                                                                                    v2w
                                                                                                                      [b'14,
                                                                                                                        b'13,
                                                                                                                        b'12,
                                                                                                                        b'11,
                                                                                                                        b'10],
                                                                                                                    v2w
                                                                                                                      [b'9,
                                                                                                                        b'8,
                                                                                                                        b'7,
                                                                                                                        b'6,
                                                                                                                        b'5],
                                                                                                                    v2w
                                                                                                                      [b'4,
                                                                                                                        b'3,
                                                                                                                        b'2,
                                                                                                                        b'1,
                                                                                                                        b'0]))
                                                                                                            else
                                                                                                              if
                                                                                                                  b'31 ∧
                                                                                                                    ¬b'30 ∧
                                                                                                                      ¬b'29 ∧
                                                                                                                        b'28 ∧
                                                                                                                          b'27 ∧
                                                                                                                            ¬b'26 ∧
                                                                                                                              b'25 ∧
                                                                                                                                b'24 ∧
                                                                                                                                  ¬b'22 ∧
                                                                                                                                    b'21 then
                                                                                                                instruction.Data
                                                                                                                  (Data.MultiplyAddSubLong
                                                                                                                    (¬(v2w
                                                                                                                              [b'15] :
                                                                                                                            word
                                                                                                                              (Fin
                                                                                                                                1)) =
                                                                                                                          n2w
                                                                                                                            0,
                                                                                                                      (v2w
                                                                                                                            [b'23] :
                                                                                                                          word
                                                                                                                            (Fin
                                                                                                                              1)) =
                                                                                                                        n2w
                                                                                                                          0,
                                                                                                                      v2w
                                                                                                                        [b'20,
                                                                                                                          b'19,
                                                                                                                          b'18,
                                                                                                                          b'17,
                                                                                                                          b'16],
                                                                                                                      v2w
                                                                                                                        [b'14,
                                                                                                                          b'13,
                                                                                                                          b'12,
                                                                                                                          b'11,
                                                                                                                          b'10],
                                                                                                                      v2w
                                                                                                                        [b'9,
                                                                                                                          b'8,
                                                                                                                          b'7,
                                                                                                                          b'6,
                                                                                                                          b'5],
                                                                                                                      v2w
                                                                                                                        [b'4,
                                                                                                                          b'3,
                                                                                                                          b'2,
                                                                                                                          b'1,
                                                                                                                          b'0]))
                                                                                                              else
                                                                                                                if
                                                                                                                    b'31 ∧
                                                                                                                      ¬b'30 ∧
                                                                                                                        ¬b'29 ∧
                                                                                                                          b'28 ∧
                                                                                                                            b'27 ∧
                                                                                                                              ¬b'26 ∧
                                                                                                                                b'25 ∧
                                                                                                                                  b'24 ∧
                                                                                                                                    b'22 ∧
                                                                                                                                      ¬b'21 ∧
                                                                                                                                        ¬b'15 then
                                                                                                                  instruction.Data
                                                                                                                    (Data.MultiplyHigh
                                                                                                                      ((v2w
                                                                                                                              [b'23] :
                                                                                                                            word
                                                                                                                              (Fin
                                                                                                                                1)) =
                                                                                                                          n2w
                                                                                                                            0,
                                                                                                                        v2w
                                                                                                                          [b'20,
                                                                                                                            b'19,
                                                                                                                            b'18,
                                                                                                                            b'17,
                                                                                                                            b'16],
                                                                                                                        v2w
                                                                                                                          [b'9,
                                                                                                                            b'8,
                                                                                                                            b'7,
                                                                                                                            b'6,
                                                                                                                            b'5],
                                                                                                                        v2w
                                                                                                                          [b'4,
                                                                                                                            b'3,
                                                                                                                            b'2,
                                                                                                                            b'1,
                                                                                                                            b'0]))
                                                                                                                else
                                                                                                                  if
                                                                                                                      ¬b'31 ∧
                                                                                                                        b'30 ∧
                                                                                                                          ¬b'29 ∧
                                                                                                                            b'28 ∧
                                                                                                                              b'27 ∧
                                                                                                                                ¬b'26 ∧
                                                                                                                                  b'25 ∧
                                                                                                                                    ¬b'24 ∧
                                                                                                                                      b'23 ∧
                                                                                                                                        b'22 ∧
                                                                                                                                          ¬b'21 ∧
                                                                                                                                            ¬b'20 ∧
                                                                                                                                              ¬b'19 ∧
                                                                                                                                                ¬b'18 ∧
                                                                                                                                                  ¬b'17 ∧
                                                                                                                                                    ¬b'16 ∧
                                                                                                                                                      ¬b'15 ∧
                                                                                                                                                        ¬b'14 ∧
                                                                                                                                                          ¬b'13 ∧
                                                                                                                                                            ¬b'12 ∧
                                                                                                                                                              b'11 ∧
                                                                                                                                                                b'10 then
                                                                                                                    instruction.Unallocated
                                                                                                                  else
                                                                                                                    if
                                                                                                                        ¬b'31 ∧
                                                                                                                          b'30 ∧
                                                                                                                            ¬b'29 ∧
                                                                                                                              b'28 ∧
                                                                                                                                b'27 ∧
                                                                                                                                  ¬b'26 ∧
                                                                                                                                    b'25 ∧
                                                                                                                                      ¬b'24 ∧
                                                                                                                                        b'23 ∧
                                                                                                                                          b'22 ∧
                                                                                                                                            ¬b'21 ∧
                                                                                                                                              ¬b'20 ∧
                                                                                                                                                ¬b'19 ∧
                                                                                                                                                  ¬b'18 ∧
                                                                                                                                                    ¬b'17 ∧
                                                                                                                                                      ¬b'16 ∧
                                                                                                                                                        ¬b'15 ∧
                                                                                                                                                          ¬b'14 ∧
                                                                                                                                                            ¬b'13 ∧
                                                                                                                                                              ¬b'12 then
                                                                                                                      instruction.Data
                                                                                                                        (Data.«Reverse@32»
                                                                                                                          (n2w
                                                                                                                              0,
                                                                                                                            num2RevOp
                                                                                                                              (w2n
                                                                                                                                (v2w
                                                                                                                                    [b'11,
                                                                                                                                      b'10] :
                                                                                                                                  word
                                                                                                                                    (Fin
                                                                                                                                      2))),
                                                                                                                            v2w
                                                                                                                              [b'9,
                                                                                                                                b'8,
                                                                                                                                b'7,
                                                                                                                                b'6,
                                                                                                                                b'5],
                                                                                                                            v2w
                                                                                                                              [b'4,
                                                                                                                                b'3,
                                                                                                                                b'2,
                                                                                                                                b'1,
                                                                                                                                b'0]))
                                                                                                                    else
                                                                                                                      if
                                                                                                                          b'31 ∧
                                                                                                                            b'30 ∧
                                                                                                                              ¬b'29 ∧
                                                                                                                                b'28 ∧
                                                                                                                                  b'27 ∧
                                                                                                                                    ¬b'26 ∧
                                                                                                                                      b'25 ∧
                                                                                                                                        ¬b'24 ∧
                                                                                                                                          b'23 ∧
                                                                                                                                            b'22 ∧
                                                                                                                                              ¬b'21 ∧
                                                                                                                                                ¬b'20 ∧
                                                                                                                                                  ¬b'19 ∧
                                                                                                                                                    ¬b'18 ∧
                                                                                                                                                      ¬b'17 ∧
                                                                                                                                                        ¬b'16 ∧
                                                                                                                                                          ¬b'15 ∧
                                                                                                                                                            ¬b'14 ∧
                                                                                                                                                              ¬b'13 ∧
                                                                                                                                                                ¬b'12 then
                                                                                                                        instruction.Data
                                                                                                                          (Data.«Reverse@64»
                                                                                                                            (n2w
                                                                                                                                1,
                                                                                                                              num2RevOp
                                                                                                                                (w2n
                                                                                                                                  (v2w
                                                                                                                                      [b'11,
                                                                                                                                        b'10] :
                                                                                                                                    word
                                                                                                                                      (Fin
                                                                                                                                        2))),
                                                                                                                              v2w
                                                                                                                                [b'9,
                                                                                                                                  b'8,
                                                                                                                                  b'7,
                                                                                                                                  b'6,
                                                                                                                                  b'5],
                                                                                                                              v2w
                                                                                                                                [b'4,
                                                                                                                                  b'3,
                                                                                                                                  b'2,
                                                                                                                                  b'1,
                                                                                                                                  b'0]))
                                                                                                                      else
                                                                                                                        if
                                                                                                                            ¬b'31 ∧
                                                                                                                              ¬b'30 ∧
                                                                                                                                ¬b'29 ∧
                                                                                                                                  b'28 ∧
                                                                                                                                    b'27 ∧
                                                                                                                                      ¬b'26 ∧
                                                                                                                                        b'25 ∧
                                                                                                                                          ¬b'24 ∧
                                                                                                                                            b'23 ∧
                                                                                                                                              b'22 ∧
                                                                                                                                                ¬b'21 ∧
                                                                                                                                                  ¬b'15 ∧
                                                                                                                                                    b'14 ∧
                                                                                                                                                      ¬b'13 ∧
                                                                                                                                                        ¬b'11 ∧
                                                                                                                                                          ¬b'10 then
                                                                                                                          instruction.CRCExt
                                                                                                                            (CRCExt.«CRC@8»
                                                                                                                              (n2w
                                                                                                                                  0,
                                                                                                                                ¬(v2w
                                                                                                                                        [b'12] :
                                                                                                                                      word
                                                                                                                                        (Fin
                                                                                                                                          1)) =
                                                                                                                                    n2w
                                                                                                                                      0,
                                                                                                                                v2w
                                                                                                                                  [b'20,
                                                                                                                                    b'19,
                                                                                                                                    b'18,
                                                                                                                                    b'17,
                                                                                                                                    b'16],
                                                                                                                                v2w
                                                                                                                                  [b'9,
                                                                                                                                    b'8,
                                                                                                                                    b'7,
                                                                                                                                    b'6,
                                                                                                                                    b'5],
                                                                                                                                v2w
                                                                                                                                  [b'4,
                                                                                                                                    b'3,
                                                                                                                                    b'2,
                                                                                                                                    b'1,
                                                                                                                                    b'0]))
                                                                                                                        else
                                                                                                                          if
                                                                                                                              ¬b'31 ∧
                                                                                                                                ¬b'30 ∧
                                                                                                                                  ¬b'29 ∧
                                                                                                                                    b'28 ∧
                                                                                                                                      b'27 ∧
                                                                                                                                        ¬b'26 ∧
                                                                                                                                          b'25 ∧
                                                                                                                                            ¬b'24 ∧
                                                                                                                                              b'23 ∧
                                                                                                                                                b'22 ∧
                                                                                                                                                  ¬b'21 ∧
                                                                                                                                                    ¬b'15 ∧
                                                                                                                                                      b'14 ∧
                                                                                                                                                        ¬b'13 ∧
                                                                                                                                                          ¬b'11 ∧
                                                                                                                                                            b'10 then
                                                                                                                            instruction.CRCExt
                                                                                                                              (CRCExt.«CRC@16»
                                                                                                                                (n2w
                                                                                                                                    1,
                                                                                                                                  ¬(v2w
                                                                                                                                          [b'12] :
                                                                                                                                        word
                                                                                                                                          (Fin
                                                                                                                                            1)) =
                                                                                                                                      n2w
                                                                                                                                        0,
                                                                                                                                  v2w
                                                                                                                                    [b'20,
                                                                                                                                      b'19,
                                                                                                                                      b'18,
                                                                                                                                      b'17,
                                                                                                                                      b'16],
                                                                                                                                  v2w
                                                                                                                                    [b'9,
                                                                                                                                      b'8,
                                                                                                                                      b'7,
                                                                                                                                      b'6,
                                                                                                                                      b'5],
                                                                                                                                  v2w
                                                                                                                                    [b'4,
                                                                                                                                      b'3,
                                                                                                                                      b'2,
                                                                                                                                      b'1,
                                                                                                                                      b'0]))
                                                                                                                          else
                                                                                                                            if
                                                                                                                                ¬b'31 ∧
                                                                                                                                  ¬b'30 ∧
                                                                                                                                    ¬b'29 ∧
                                                                                                                                      b'28 ∧
                                                                                                                                        b'27 ∧
                                                                                                                                          ¬b'26 ∧
                                                                                                                                            b'25 ∧
                                                                                                                                              ¬b'24 ∧
                                                                                                                                                b'23 ∧
                                                                                                                                                  b'22 ∧
                                                                                                                                                    ¬b'21 ∧
                                                                                                                                                      ¬b'15 ∧
                                                                                                                                                        b'14 ∧
                                                                                                                                                          ¬b'13 ∧
                                                                                                                                                            b'11 ∧
                                                                                                                                                              ¬b'10 then
                                                                                                                              instruction.CRCExt
                                                                                                                                (CRCExt.«CRC@32»
                                                                                                                                  (n2w
                                                                                                                                      2,
                                                                                                                                    ¬(v2w
                                                                                                                                            [b'12] :
                                                                                                                                          word
                                                                                                                                            (Fin
                                                                                                                                              1)) =
                                                                                                                                        n2w
                                                                                                                                          0,
                                                                                                                                    v2w
                                                                                                                                      [b'20,
                                                                                                                                        b'19,
                                                                                                                                        b'18,
                                                                                                                                        b'17,
                                                                                                                                        b'16],
                                                                                                                                    v2w
                                                                                                                                      [b'9,
                                                                                                                                        b'8,
                                                                                                                                        b'7,
                                                                                                                                        b'6,
                                                                                                                                        b'5],
                                                                                                                                    v2w
                                                                                                                                      [b'4,
                                                                                                                                        b'3,
                                                                                                                                        b'2,
                                                                                                                                        b'1,
                                                                                                                                        b'0]))
                                                                                                                            else
                                                                                                                              if
                                                                                                                                  b'31 ∧
                                                                                                                                    ¬b'30 ∧
                                                                                                                                      ¬b'29 ∧
                                                                                                                                        b'28 ∧
                                                                                                                                          b'27 ∧
                                                                                                                                            ¬b'26 ∧
                                                                                                                                              b'25 ∧
                                                                                                                                                ¬b'24 ∧
                                                                                                                                                  b'23 ∧
                                                                                                                                                    b'22 ∧
                                                                                                                                                      ¬b'21 ∧
                                                                                                                                                        ¬b'15 ∧
                                                                                                                                                          b'14 ∧
                                                                                                                                                            ¬b'13 ∧
                                                                                                                                                              b'11 ∧
                                                                                                                                                                b'10 then
                                                                                                                                instruction.CRCExt
                                                                                                                                  (CRCExt.«CRC@64»
                                                                                                                                    (n2w
                                                                                                                                        3,
                                                                                                                                      ¬(v2w
                                                                                                                                              [b'12] :
                                                                                                                                            word
                                                                                                                                              (Fin
                                                                                                                                                1)) =
                                                                                                                                          n2w
                                                                                                                                            0,
                                                                                                                                      v2w
                                                                                                                                        [b'20,
                                                                                                                                          b'19,
                                                                                                                                          b'18,
                                                                                                                                          b'17,
                                                                                                                                          b'16],
                                                                                                                                      v2w
                                                                                                                                        [b'9,
                                                                                                                                          b'8,
                                                                                                                                          b'7,
                                                                                                                                          b'6,
                                                                                                                                          b'5],
                                                                                                                                      v2w
                                                                                                                                        [b'4,
                                                                                                                                          b'3,
                                                                                                                                          b'2,
                                                                                                                                          b'1,
                                                                                                                                          b'0]))
                                                                                                                              else
                                                                                                                                if
                                                                                                                                    ¬b'31 ∧
                                                                                                                                      b'30 ∧
                                                                                                                                        ¬b'29 ∧
                                                                                                                                          b'28 ∧
                                                                                                                                            ¬b'27 ∧
                                                                                                                                              b'26 ∧
                                                                                                                                                ¬b'25 ∧
                                                                                                                                                  ¬b'24 ∧
                                                                                                                                                    ¬b'4 then
                                                                                                                                  instruction.Branch
                                                                                                                                    (Branch.BranchConditional
                                                                                                                                      (sw2sw
                                                                                                                                          (word_concat
                                                                                                                                              (v2w
                                                                                                                                                  [b'23,
                                                                                                                                                    b'22,
                                                                                                                                                    b'21,
                                                                                                                                                    b'20,
                                                                                                                                                    b'19,
                                                                                                                                                    b'18,
                                                                                                                                                    b'17,
                                                                                                                                                    b'16,
                                                                                                                                                    b'15,
                                                                                                                                                    b'14,
                                                                                                                                                    b'13,
                                                                                                                                                    b'12,
                                                                                                                                                    b'11,
                                                                                                                                                    b'10,
                                                                                                                                                    b'9,
                                                                                                                                                    b'8,
                                                                                                                                                    b'7,
                                                                                                                                                    b'6,
                                                                                                                                                    b'5] :
                                                                                                                                                word
                                                                                                                                                  (Fin
                                                                                                                                                    19))
                                                                                                                                              (n2w
                                                                                                                                                  0 :
                                                                                                                                                word
                                                                                                                                                  (Fin
                                                                                                                                                    2)) :
                                                                                                                                            word
                                                                                                                                              (Fin
                                                                                                                                                21)),
                                                                                                                                        v2w
                                                                                                                                          [b'3,
                                                                                                                                            b'2,
                                                                                                                                            b'1,
                                                                                                                                            b'0]))
                                                                                                                                else
                                                                                                                                  if
                                                                                                                                      ¬b'30 ∧
                                                                                                                                        ¬b'29 ∧
                                                                                                                                          b'28 ∧
                                                                                                                                            ¬b'27 ∧
                                                                                                                                              b'26 then
                                                                                                                                    instruction.Branch
                                                                                                                                      (Branch.BranchImmediate
                                                                                                                                        (sw2sw
                                                                                                                                            (word_concat
                                                                                                                                                (v2w
                                                                                                                                                    [b'25,
                                                                                                                                                      b'24,
                                                                                                                                                      b'23,
                                                                                                                                                      b'22,
                                                                                                                                                      b'21,
                                                                                                                                                      b'20,
                                                                                                                                                      b'19,
                                                                                                                                                      b'18,
                                                                                                                                                      b'17,
                                                                                                                                                      b'16,
                                                                                                                                                      b'15,
                                                                                                                                                      b'14,
                                                                                                                                                      b'13,
                                                                                                                                                      b'12,
                                                                                                                                                      b'11,
                                                                                                                                                      b'10,
                                                                                                                                                      b'9,
                                                                                                                                                      b'8,
                                                                                                                                                      b'7,
                                                                                                                                                      b'6,
                                                                                                                                                      b'5,
                                                                                                                                                      b'4,
                                                                                                                                                      b'3,
                                                                                                                                                      b'2,
                                                                                                                                                      b'1,
                                                                                                                                                      b'0] :
                                                                                                                                                  word
                                                                                                                                                    (Fin
                                                                                                                                                      26))
                                                                                                                                                (n2w
                                                                                                                                                    0 :
                                                                                                                                                  word
                                                                                                                                                    (Fin
                                                                                                                                                      2)) :
                                                                                                                                              word
                                                                                                                                                (Fin
                                                                                                                                                  28)),
                                                                                                                                          if
                                                                                                                                              (v2w
                                                                                                                                                    [b'31] :
                                                                                                                                                  word
                                                                                                                                                    (Fin
                                                                                                                                                      1)) =
                                                                                                                                                n2w
                                                                                                                                                  1 then
                                                                                                                                            BranchType.BranchType_CALL
                                                                                                                                          else
                                                                                                                                            BranchType.BranchType_JMP))
                                                                                                                                  else
                                                                                                                                    if
                                                                                                                                        b'31 ∧
                                                                                                                                          b'30 ∧
                                                                                                                                            ¬b'29 ∧
                                                                                                                                              b'28 ∧
                                                                                                                                                ¬b'27 ∧
                                                                                                                                                  b'26 ∧
                                                                                                                                                    b'25 ∧
                                                                                                                                                      ¬b'24 ∧
                                                                                                                                                        ¬b'23 ∧
                                                                                                                                                          ¬b'22 ∧
                                                                                                                                                            ¬b'21 ∧
                                                                                                                                                              b'20 ∧
                                                                                                                                                                b'19 ∧
                                                                                                                                                                  b'18 ∧
                                                                                                                                                                    b'17 ∧
                                                                                                                                                                      b'16 ∧
                                                                                                                                                                        ¬b'15 ∧
                                                                                                                                                                          ¬b'14 ∧
                                                                                                                                                                            ¬b'13 ∧
                                                                                                                                                                              ¬b'12 ∧
                                                                                                                                                                                ¬b'11 ∧
                                                                                                                                                                                  ¬b'10 ∧
                                                                                                                                                                                    ¬b'4 ∧
                                                                                                                                                                                      ¬b'3 ∧
                                                                                                                                                                                        ¬b'2 ∧
                                                                                                                                                                                          ¬b'1 ∧
                                                                                                                                                                                            ¬b'0 then
                                                                                                                                      instruction.Branch
                                                                                                                                        (Branch.BranchRegister
                                                                                                                                          (v2w
                                                                                                                                              [b'9,
                                                                                                                                                b'8,
                                                                                                                                                b'7,
                                                                                                                                                b'6,
                                                                                                                                                b'5],
                                                                                                                                            BranchType.BranchType_JMP))
                                                                                                                                    else
                                                                                                                                      if
                                                                                                                                          b'31 ∧
                                                                                                                                            b'30 ∧
                                                                                                                                              ¬b'29 ∧
                                                                                                                                                b'28 ∧
                                                                                                                                                  ¬b'27 ∧
                                                                                                                                                    b'26 ∧
                                                                                                                                                      b'25 ∧
                                                                                                                                                        ¬b'24 ∧
                                                                                                                                                          ¬b'23 ∧
                                                                                                                                                            ¬b'22 ∧
                                                                                                                                                              b'21 ∧
                                                                                                                                                                b'20 ∧
                                                                                                                                                                  b'19 ∧
                                                                                                                                                                    b'18 ∧
                                                                                                                                                                      b'17 ∧
                                                                                                                                                                        b'16 ∧
                                                                                                                                                                          ¬b'15 ∧
                                                                                                                                                                            ¬b'14 ∧
                                                                                                                                                                              ¬b'13 ∧
                                                                                                                                                                                ¬b'12 ∧
                                                                                                                                                                                  ¬b'11 ∧
                                                                                                                                                                                    ¬b'10 ∧
                                                                                                                                                                                      ¬b'4 ∧
                                                                                                                                                                                        ¬b'3 ∧
                                                                                                                                                                                          ¬b'2 ∧
                                                                                                                                                                                            ¬b'1 ∧
                                                                                                                                                                                              ¬b'0 then
                                                                                                                                        instruction.Branch
                                                                                                                                          (Branch.BranchRegister
                                                                                                                                            (v2w
                                                                                                                                                [b'9,
                                                                                                                                                  b'8,
                                                                                                                                                  b'7,
                                                                                                                                                  b'6,
                                                                                                                                                  b'5],
                                                                                                                                              BranchType.BranchType_CALL))
                                                                                                                                      else
                                                                                                                                        if
                                                                                                                                            b'31 ∧
                                                                                                                                              b'30 ∧
                                                                                                                                                ¬b'29 ∧
                                                                                                                                                  b'28 ∧
                                                                                                                                                    ¬b'27 ∧
                                                                                                                                                      b'26 ∧
                                                                                                                                                        b'25 ∧
                                                                                                                                                          ¬b'24 ∧
                                                                                                                                                            ¬b'23 ∧
                                                                                                                                                              b'22 ∧
                                                                                                                                                                ¬b'21 ∧
                                                                                                                                                                  b'20 ∧
                                                                                                                                                                    b'19 ∧
                                                                                                                                                                      b'18 ∧
                                                                                                                                                                        b'17 ∧
                                                                                                                                                                          b'16 ∧
                                                                                                                                                                            ¬b'15 ∧
                                                                                                                                                                              ¬b'14 ∧
                                                                                                                                                                                ¬b'13 ∧
                                                                                                                                                                                  ¬b'12 ∧
                                                                                                                                                                                    ¬b'11 ∧
                                                                                                                                                                                      ¬b'10 ∧
                                                                                                                                                                                        ¬b'4 ∧
                                                                                                                                                                                          ¬b'3 ∧
                                                                                                                                                                                            ¬b'2 ∧
                                                                                                                                                                                              ¬b'1 ∧
                                                                                                                                                                                                ¬b'0 then
                                                                                                                                          instruction.Branch
                                                                                                                                            (Branch.BranchRegister
                                                                                                                                              (v2w
                                                                                                                                                  [b'9,
                                                                                                                                                    b'8,
                                                                                                                                                    b'7,
                                                                                                                                                    b'6,
                                                                                                                                                    b'5],
                                                                                                                                                BranchType.BranchType_RET))
                                                                                                                                        else
                                                                                                                                          if
                                                                                                                                              b'31 ∧
                                                                                                                                                b'30 ∧
                                                                                                                                                  ¬b'29 ∧
                                                                                                                                                    b'28 ∧
                                                                                                                                                      ¬b'27 ∧
                                                                                                                                                        b'26 ∧
                                                                                                                                                          b'25 ∧
                                                                                                                                                            ¬b'24 ∧
                                                                                                                                                              ¬b'23 ∧
                                                                                                                                                                b'20 ∧
                                                                                                                                                                  b'19 ∧
                                                                                                                                                                    b'18 ∧
                                                                                                                                                                      b'17 ∧
                                                                                                                                                                        b'16 ∧
                                                                                                                                                                          ¬b'15 ∧
                                                                                                                                                                            ¬b'14 ∧
                                                                                                                                                                              ¬b'13 ∧
                                                                                                                                                                                ¬b'12 ∧
                                                                                                                                                                                  ¬b'11 ∧
                                                                                                                                                                                    ¬b'10 ∧
                                                                                                                                                                                      ¬b'4 ∧
                                                                                                                                                                                        ¬b'3 ∧
                                                                                                                                                                                          ¬b'2 ∧
                                                                                                                                                                                            ¬b'1 ∧
                                                                                                                                                                                              ¬b'0 then
                                                                                                                                            instruction.Unallocated
                                                                                                                                          else
                                                                                                                                            if
                                                                                                                                                ¬b'30 ∧
                                                                                                                                                  b'29 ∧
                                                                                                                                                    b'28 ∧
                                                                                                                                                      ¬b'27 ∧
                                                                                                                                                        b'26 ∧
                                                                                                                                                          ¬b'25 then
                                                                                                                                              let
                                                                                                                                                Rt :=
                                                                                                                                                (v2w
                                                                                                                                                    [b'4,
                                                                                                                                                      b'3,
                                                                                                                                                      b'2,
                                                                                                                                                      b'1,
                                                                                                                                                      b'0] :
                                                                                                                                                  word
                                                                                                                                                    (Fin
                                                                                                                                                      5));
                                                                                                                                              let
                                                                                                                                                iszero :=
                                                                                                                                                (v2w
                                                                                                                                                      [b'24] :
                                                                                                                                                    word
                                                                                                                                                      (Fin
                                                                                                                                                        1)) =
                                                                                                                                                  n2w
                                                                                                                                                    0;
                                                                                                                                              let
                                                                                                                                                offset :=
                                                                                                                                                (sw2sw
                                                                                                                                                    (word_concat
                                                                                                                                                        (v2w
                                                                                                                                                            [b'23,
                                                                                                                                                              b'22,
                                                                                                                                                              b'21,
                                                                                                                                                              b'20,
                                                                                                                                                              b'19,
                                                                                                                                                              b'18,
                                                                                                                                                              b'17,
                                                                                                                                                              b'16,
                                                                                                                                                              b'15,
                                                                                                                                                              b'14,
                                                                                                                                                              b'13,
                                                                                                                                                              b'12,
                                                                                                                                                              b'11,
                                                                                                                                                              b'10,
                                                                                                                                                              b'9,
                                                                                                                                                              b'8,
                                                                                                                                                              b'7,
                                                                                                                                                              b'6,
                                                                                                                                                              b'5] :
                                                                                                                                                          word
                                                                                                                                                            (Fin
                                                                                                                                                              19))
                                                                                                                                                        (n2w
                                                                                                                                                            0 :
                                                                                                                                                          word
                                                                                                                                                            (Fin
                                                                                                                                                              2)) :
                                                                                                                                                      word
                                                                                                                                                        (Fin
                                                                                                                                                          21)) :
                                                                                                                                                  word
                                                                                                                                                    (Fin
                                                                                                                                                      64));
                                                                                                                                              if
                                                                                                                                                  (v2w
                                                                                                                                                        [b'31] :
                                                                                                                                                      word
                                                                                                                                                        (Fin
                                                                                                                                                          1)) =
                                                                                                                                                    n2w
                                                                                                                                                      1 then
                                                                                                                                                instruction.Branch
                                                                                                                                                  (Branch.«CompareAndBranch@64»
                                                                                                                                                    (n2w
                                                                                                                                                        1,
                                                                                                                                                      iszero,
                                                                                                                                                      offset,
                                                                                                                                                      Rt))
                                                                                                                                              else
                                                                                                                                                instruction.Branch
                                                                                                                                                  (Branch.«CompareAndBranch@32»
                                                                                                                                                    (n2w
                                                                                                                                                        0,
                                                                                                                                                      iszero,
                                                                                                                                                      offset,
                                                                                                                                                      Rt))
                                                                                                                                            else
                                                                                                                                              if
                                                                                                                                                  ¬b'30 ∧
                                                                                                                                                    b'29 ∧
                                                                                                                                                      b'28 ∧
                                                                                                                                                        ¬b'27 ∧
                                                                                                                                                          b'26 ∧
                                                                                                                                                            b'25 then
                                                                                                                                                let
                                                                                                                                                  Rt :=
                                                                                                                                                  (v2w
                                                                                                                                                      [b'4,
                                                                                                                                                        b'3,
                                                                                                                                                        b'2,
                                                                                                                                                        b'1,
                                                                                                                                                        b'0] :
                                                                                                                                                    word
                                                                                                                                                      (Fin
                                                                                                                                                        5));
                                                                                                                                                let
                                                                                                                                                  sf :=
                                                                                                                                                  (v2w
                                                                                                                                                      [b'31] :
                                                                                                                                                    word
                                                                                                                                                      (Fin
                                                                                                                                                        1));
                                                                                                                                                let
                                                                                                                                                  bit_pos :=
                                                                                                                                                  (word_concat
                                                                                                                                                      sf
                                                                                                                                                      (v2w
                                                                                                                                                          [b'23,
                                                                                                                                                            b'22,
                                                                                                                                                            b'21,
                                                                                                                                                            b'20,
                                                                                                                                                            b'19] :
                                                                                                                                                        word
                                                                                                                                                          (Fin
                                                                                                                                                            5)) :
                                                                                                                                                    word
                                                                                                                                                      (Fin
                                                                                                                                                        6));
                                                                                                                                                let
                                                                                                                                                  bit_val :=
                                                                                                                                                  ¬(v2w
                                                                                                                                                          [b'24] :
                                                                                                                                                        word
                                                                                                                                                          (Fin
                                                                                                                                                            1)) =
                                                                                                                                                      n2w
                                                                                                                                                        0;
                                                                                                                                                let
                                                                                                                                                  offset :=
                                                                                                                                                  (sw2sw
                                                                                                                                                      (word_concat
                                                                                                                                                          (v2w
                                                                                                                                                              [b'18,
                                                                                                                                                                b'17,
                                                                                                                                                                b'16,
                                                                                                                                                                b'15,
                                                                                                                                                                b'14,
                                                                                                                                                                b'13,
                                                                                                                                                                b'12,
                                                                                                                                                                b'11,
                                                                                                                                                                b'10,
                                                                                                                                                                b'9,
                                                                                                                                                                b'8,
                                                                                                                                                                b'7,
                                                                                                                                                                b'6,
                                                                                                                                                                b'5] :
                                                                                                                                                            word
                                                                                                                                                              (Fin
                                                                                                                                                                14))
                                                                                                                                                          (n2w
                                                                                                                                                              0 :
                                                                                                                                                            word
                                                                                                                                                              (Fin
                                                                                                                                                                2)) :
                                                                                                                                                        word
                                                                                                                                                          (Fin
                                                                                                                                                            16)) :
                                                                                                                                                    word
                                                                                                                                                      (Fin
                                                                                                                                                        64));
                                                                                                                                                if
                                                                                                                                                    sf =
                                                                                                                                                      n2w
                                                                                                                                                        1 then
                                                                                                                                                  instruction.Branch
                                                                                                                                                    (Branch.«TestBitAndBranch@64»
                                                                                                                                                      (n2w
                                                                                                                                                          1,
                                                                                                                                                        bit_pos,
                                                                                                                                                        bit_val,
                                                                                                                                                        offset,
                                                                                                                                                        Rt))
                                                                                                                                                else
                                                                                                                                                  instruction.Branch
                                                                                                                                                    (Branch.«TestBitAndBranch@32»
                                                                                                                                                      (n2w
                                                                                                                                                          0,
                                                                                                                                                        bit_pos,
                                                                                                                                                        bit_val,
                                                                                                                                                        offset,
                                                                                                                                                        Rt))
                                                                                                                                              else
                                                                                                                                                if
                                                                                                                                                    b'31 ∧
                                                                                                                                                      ¬b'30 ∧
                                                                                                                                                        b'29 ∧
                                                                                                                                                          b'28 ∧
                                                                                                                                                            b'27 ∧
                                                                                                                                                              ¬b'26 ∧
                                                                                                                                                                ¬b'25 ∧
                                                                                                                                                                  ¬b'24 ∧
                                                                                                                                                                    b'23 ∧
                                                                                                                                                                      b'22 ∧
                                                                                                                                                                        ¬b'21 then
                                                                                                                                                  instruction.Unallocated
                                                                                                                                                else
                                                                                                                                                  if
                                                                                                                                                      b'31 ∧
                                                                                                                                                        ¬b'30 ∧
                                                                                                                                                          b'29 ∧
                                                                                                                                                            b'28 ∧
                                                                                                                                                              b'27 ∧
                                                                                                                                                                ¬b'26 ∧
                                                                                                                                                                  ¬b'25 ∧
                                                                                                                                                                    b'24 ∧
                                                                                                                                                                      b'23 ∧
                                                                                                                                                                        b'22 then
                                                                                                                                                    instruction.Unallocated
                                                                                                                                                  else
                                                                                                                                                    if
                                                                                                                                                        b'31 ∧
                                                                                                                                                          b'30 ∧
                                                                                                                                                            b'29 ∧
                                                                                                                                                              b'28 ∧
                                                                                                                                                                b'27 ∧
                                                                                                                                                                  ¬b'26 ∧
                                                                                                                                                                    ¬b'25 ∧
                                                                                                                                                                      ¬b'24 ∧
                                                                                                                                                                        b'23 ∧
                                                                                                                                                                          b'22 ∧
                                                                                                                                                                            ¬b'21 then
                                                                                                                                                      instruction.Unallocated
                                                                                                                                                    else
                                                                                                                                                      if
                                                                                                                                                          b'31 ∧
                                                                                                                                                            b'30 ∧
                                                                                                                                                              b'29 ∧
                                                                                                                                                                b'28 ∧
                                                                                                                                                                  b'27 ∧
                                                                                                                                                                    ¬b'26 ∧
                                                                                                                                                                      ¬b'25 ∧
                                                                                                                                                                        ¬b'24 ∧
                                                                                                                                                                          b'23 ∧
                                                                                                                                                                            ¬b'21 ∧
                                                                                                                                                                              b'11 ∧
                                                                                                                                                                                ¬b'10 then
                                                                                                                                                        instruction.Unallocated
                                                                                                                                                      else
                                                                                                                                                        if
                                                                                                                                                            b'29 ∧
                                                                                                                                                              b'28 ∧
                                                                                                                                                                b'27 ∧
                                                                                                                                                                  ¬b'26 ∧
                                                                                                                                                                    ¬b'25 ∧
                                                                                                                                                                      ¬b'24 ∧
                                                                                                                                                                        ¬b'21 ∧
                                                                                                                                                                          b'10 then
                                                                                                                                                          LoadStoreImmediate
                                                                                                                                                            (v2w
                                                                                                                                                                [b'31,
                                                                                                                                                                  b'30],
                                                                                                                                                              v2w
                                                                                                                                                                [b'23,
                                                                                                                                                                  b'22],
                                                                                                                                                              AccType.AccType_NORMAL,
                                                                                                                                                              True,
                                                                                                                                                              (v2w
                                                                                                                                                                    [b'11] :
                                                                                                                                                                  word
                                                                                                                                                                    (Fin
                                                                                                                                                                      1)) =
                                                                                                                                                                n2w
                                                                                                                                                                  0,
                                                                                                                                                              False,
                                                                                                                                                              sw2sw
                                                                                                                                                                (v2w
                                                                                                                                                                    [b'20,
                                                                                                                                                                      b'19,
                                                                                                                                                                      b'18,
                                                                                                                                                                      b'17,
                                                                                                                                                                      b'16,
                                                                                                                                                                      b'15,
                                                                                                                                                                      b'14,
                                                                                                                                                                      b'13,
                                                                                                                                                                      b'12] :
                                                                                                                                                                  word
                                                                                                                                                                    (Fin
                                                                                                                                                                      9)),
                                                                                                                                                              v2w
                                                                                                                                                                [b'9,
                                                                                                                                                                  b'8,
                                                                                                                                                                  b'7,
                                                                                                                                                                  b'6,
                                                                                                                                                                  b'5],
                                                                                                                                                              v2w
                                                                                                                                                                [b'4,
                                                                                                                                                                  b'3,
                                                                                                                                                                  b'2,
                                                                                                                                                                  b'1,
                                                                                                                                                                  b'0])
                                                                                                                                                        else
                                                                                                                                                          if
                                                                                                                                                              b'29 ∧
                                                                                                                                                                b'28 ∧
                                                                                                                                                                  b'27 ∧
                                                                                                                                                                    ¬b'26 ∧
                                                                                                                                                                      ¬b'25 ∧
                                                                                                                                                                        ¬b'24 ∧
                                                                                                                                                                          ¬b'21 ∧
                                                                                                                                                                            ¬b'10 then
                                                                                                                                                            LoadStoreImmediate
                                                                                                                                                              (v2w
                                                                                                                                                                  [b'31,
                                                                                                                                                                    b'30],
                                                                                                                                                                v2w
                                                                                                                                                                  [b'23,
                                                                                                                                                                    b'22],
                                                                                                                                                                if
                                                                                                                                                                    (v2w
                                                                                                                                                                          [b'11] :
                                                                                                                                                                        word
                                                                                                                                                                          (Fin
                                                                                                                                                                            1)) =
                                                                                                                                                                      n2w
                                                                                                                                                                        1 then
                                                                                                                                                                  AccType.AccType_UNPRIV
                                                                                                                                                                else
                                                                                                                                                                  AccType.AccType_NORMAL,
                                                                                                                                                                False,
                                                                                                                                                                False,
                                                                                                                                                                False,
                                                                                                                                                                sw2sw
                                                                                                                                                                  (v2w
                                                                                                                                                                      [b'20,
                                                                                                                                                                        b'19,
                                                                                                                                                                        b'18,
                                                                                                                                                                        b'17,
                                                                                                                                                                        b'16,
                                                                                                                                                                        b'15,
                                                                                                                                                                        b'14,
                                                                                                                                                                        b'13,
                                                                                                                                                                        b'12] :
                                                                                                                                                                    word
                                                                                                                                                                      (Fin
                                                                                                                                                                        9)),
                                                                                                                                                                v2w
                                                                                                                                                                  [b'9,
                                                                                                                                                                    b'8,
                                                                                                                                                                    b'7,
                                                                                                                                                                    b'6,
                                                                                                                                                                    b'5],
                                                                                                                                                                v2w
                                                                                                                                                                  [b'4,
                                                                                                                                                                    b'3,
                                                                                                                                                                    b'2,
                                                                                                                                                                    b'1,
                                                                                                                                                                    b'0])
                                                                                                                                                          else
                                                                                                                                                            if
                                                                                                                                                                b'29 ∧
                                                                                                                                                                  b'28 ∧
                                                                                                                                                                    b'27 ∧
                                                                                                                                                                      ¬b'26 ∧
                                                                                                                                                                        ¬b'25 ∧
                                                                                                                                                                          b'24 then
                                                                                                                                                              let
                                                                                                                                                                size :=
                                                                                                                                                                (v2w
                                                                                                                                                                    [b'31,
                                                                                                                                                                      b'30] :
                                                                                                                                                                  word
                                                                                                                                                                    (Fin
                                                                                                                                                                      2));
                                                                                                                                                              LoadStoreImmediate
                                                                                                                                                                (size,
                                                                                                                                                                  v2w
                                                                                                                                                                    [b'23,
                                                                                                                                                                      b'22],
                                                                                                                                                                  AccType.AccType_NORMAL,
                                                                                                                                                                  False,
                                                                                                                                                                  False,
                                                                                                                                                                  True,
                                                                                                                                                                  word_lsl
                                                                                                                                                                    (w2w
                                                                                                                                                                      (v2w
                                                                                                                                                                          [b'21,
                                                                                                                                                                            b'20,
                                                                                                                                                                            b'19,
                                                                                                                                                                            b'18,
                                                                                                                                                                            b'17,
                                                                                                                                                                            b'16,
                                                                                                                                                                            b'15,
                                                                                                                                                                            b'14,
                                                                                                                                                                            b'13,
                                                                                                                                                                            b'12,
                                                                                                                                                                            b'11,
                                                                                                                                                                            b'10] :
                                                                                                                                                                        word
                                                                                                                                                                          (Fin
                                                                                                                                                                            12)))
                                                                                                                                                                    (w2n
                                                                                                                                                                      size),
                                                                                                                                                                  v2w
                                                                                                                                                                    [b'9,
                                                                                                                                                                      b'8,
                                                                                                                                                                      b'7,
                                                                                                                                                                      b'6,
                                                                                                                                                                      b'5],
                                                                                                                                                                  v2w
                                                                                                                                                                    [b'4,
                                                                                                                                                                      b'3,
                                                                                                                                                                      b'2,
                                                                                                                                                                      b'1,
                                                                                                                                                                      b'0])
                                                                                                                                                            else
                                                                                                                                                              if
                                                                                                                                                                  b'31 ∧
                                                                                                                                                                    b'29 ∧
                                                                                                                                                                      b'28 ∧
                                                                                                                                                                        b'27 ∧
                                                                                                                                                                          ¬b'26 ∧
                                                                                                                                                                            ¬b'25 ∧
                                                                                                                                                                              ¬b'24 ∧
                                                                                                                                                                                b'23 ∧
                                                                                                                                                                                  b'22 ∧
                                                                                                                                                                                    b'21 ∧
                                                                                                                                                                                      b'11 ∧
                                                                                                                                                                                        ¬b'10 then
                                                                                                                                                                instruction.Unallocated
                                                                                                                                                              else
                                                                                                                                                                if
                                                                                                                                                                    b'29 ∧
                                                                                                                                                                      b'28 ∧
                                                                                                                                                                        b'27 ∧
                                                                                                                                                                          ¬b'26 ∧
                                                                                                                                                                            ¬b'25 ∧
                                                                                                                                                                              ¬b'24 ∧
                                                                                                                                                                                b'21 ∧
                                                                                                                                                                                  ¬b'15 ∧
                                                                                                                                                                                    ¬b'14 ∧
                                                                                                                                                                                      b'11 ∧
                                                                                                                                                                                        ¬b'10 then
                                                                                                                                                                  instruction.Reserved
                                                                                                                                                                else
                                                                                                                                                                  if
                                                                                                                                                                      b'29 ∧
                                                                                                                                                                        b'28 ∧
                                                                                                                                                                          b'27 ∧
                                                                                                                                                                            ¬b'26 ∧
                                                                                                                                                                              ¬b'25 ∧
                                                                                                                                                                                ¬b'24 ∧
                                                                                                                                                                                  b'21 ∧
                                                                                                                                                                                    b'15 ∧
                                                                                                                                                                                      ¬b'14 ∧
                                                                                                                                                                                        b'11 ∧
                                                                                                                                                                                          ¬b'10 then
                                                                                                                                                                    instruction.Reserved
                                                                                                                                                                  else
                                                                                                                                                                    if
                                                                                                                                                                        b'29 ∧
                                                                                                                                                                          b'28 ∧
                                                                                                                                                                            b'27 ∧
                                                                                                                                                                              ¬b'26 ∧
                                                                                                                                                                                ¬b'25 ∧
                                                                                                                                                                                  ¬b'24 ∧
                                                                                                                                                                                    b'21 ∧
                                                                                                                                                                                      b'11 ∧
                                                                                                                                                                                        ¬b'10 then
                                                                                                                                                                      let
                                                                                                                                                                        opc :=
                                                                                                                                                                        (v2w
                                                                                                                                                                            [b'23,
                                                                                                                                                                              b'22] :
                                                                                                                                                                          word
                                                                                                                                                                            (Fin
                                                                                                                                                                              2));
                                                                                                                                                                      let
                                                                                                                                                                        size :=
                                                                                                                                                                        (v2w
                                                                                                                                                                            [b'31,
                                                                                                                                                                              b'30] :
                                                                                                                                                                          word
                                                                                                                                                                            (Fin
                                                                                                                                                                              2));
                                                                                                                                                                      let
                                                                                                                                                                        (memop,
                                                                                                                                                                          (regsize_word,
                                                                                                                                                                            signed)) :=
                                                                                                                                                                        if
                                                                                                                                                                            ¬word_bit
                                                                                                                                                                                1
                                                                                                                                                                                opc then
                                                                                                                                                                          (if
                                                                                                                                                                                word_bit
                                                                                                                                                                                  0
                                                                                                                                                                                  opc then
                                                                                                                                                                              MemOp.MemOp_LOAD
                                                                                                                                                                            else
                                                                                                                                                                              MemOp.MemOp_STORE,
                                                                                                                                                                            ¬size =
                                                                                                                                                                                n2w
                                                                                                                                                                                  3,
                                                                                                                                                                            False)
                                                                                                                                                                        else
                                                                                                                                                                          if
                                                                                                                                                                              size =
                                                                                                                                                                                n2w
                                                                                                                                                                                  3 then
                                                                                                                                                                            (MemOp.MemOp_PREFETCH,
                                                                                                                                                                              ARB,
                                                                                                                                                                              ARB)
                                                                                                                                                                          else
                                                                                                                                                                            (MemOp.MemOp_LOAD,
                                                                                                                                                                              word_bit
                                                                                                                                                                                0
                                                                                                                                                                                opc,
                                                                                                                                                                              True);
                                                                                                                                                                      LoadStoreRegister
                                                                                                                                                                        (size,
                                                                                                                                                                          regsize_word,
                                                                                                                                                                          memop,
                                                                                                                                                                          signed,
                                                                                                                                                                          v2w
                                                                                                                                                                            [b'20,
                                                                                                                                                                              b'19,
                                                                                                                                                                              b'18,
                                                                                                                                                                              b'17,
                                                                                                                                                                              b'16],
                                                                                                                                                                          DecodeRegExtend
                                                                                                                                                                            (v2w
                                                                                                                                                                              [b'15,
                                                                                                                                                                                b'14,
                                                                                                                                                                                b'13]),
                                                                                                                                                                          if
                                                                                                                                                                              (v2w
                                                                                                                                                                                    [b'12] :
                                                                                                                                                                                  word
                                                                                                                                                                                    (Fin
                                                                                                                                                                                      1)) =
                                                                                                                                                                                n2w
                                                                                                                                                                                  1 then
                                                                                                                                                                            w2n
                                                                                                                                                                              size
                                                                                                                                                                          else
                                                                                                                                                                            0,
                                                                                                                                                                          v2w
                                                                                                                                                                            [b'9,
                                                                                                                                                                              b'8,
                                                                                                                                                                              b'7,
                                                                                                                                                                              b'6,
                                                                                                                                                                              b'5],
                                                                                                                                                                          v2w
                                                                                                                                                                            [b'4,
                                                                                                                                                                              b'3,
                                                                                                                                                                              b'2,
                                                                                                                                                                              b'1,
                                                                                                                                                                              b'0])
                                                                                                                                                                    else
                                                                                                                                                                      if
                                                                                                                                                                          ¬b'29 ∧
                                                                                                                                                                            b'28 ∧
                                                                                                                                                                              b'27 ∧
                                                                                                                                                                                ¬b'26 ∧
                                                                                                                                                                                  ¬b'25 ∧
                                                                                                                                                                                    ¬b'24 then
                                                                                                                                                                        let
                                                                                                                                                                          Rt :=
                                                                                                                                                                          (v2w
                                                                                                                                                                              [b'4,
                                                                                                                                                                                b'3,
                                                                                                                                                                                b'2,
                                                                                                                                                                                b'1,
                                                                                                                                                                                b'0] :
                                                                                                                                                                            word
                                                                                                                                                                              (Fin
                                                                                                                                                                                5));
                                                                                                                                                                        let
                                                                                                                                                                          offset :=
                                                                                                                                                                          (sw2sw
                                                                                                                                                                              (word_concat
                                                                                                                                                                                  (v2w
                                                                                                                                                                                      [b'23,
                                                                                                                                                                                        b'22,
                                                                                                                                                                                        b'21,
                                                                                                                                                                                        b'20,
                                                                                                                                                                                        b'19,
                                                                                                                                                                                        b'18,
                                                                                                                                                                                        b'17,
                                                                                                                                                                                        b'16,
                                                                                                                                                                                        b'15,
                                                                                                                                                                                        b'14,
                                                                                                                                                                                        b'13,
                                                                                                                                                                                        b'12,
                                                                                                                                                                                        b'11,
                                                                                                                                                                                        b'10,
                                                                                                                                                                                        b'9,
                                                                                                                                                                                        b'8,
                                                                                                                                                                                        b'7,
                                                                                                                                                                                        b'6,
                                                                                                                                                                                        b'5] :
                                                                                                                                                                                    word
                                                                                                                                                                                      (Fin
                                                                                                                                                                                        19))
                                                                                                                                                                                  (n2w
                                                                                                                                                                                      0 :
                                                                                                                                                                                    word
                                                                                                                                                                                      (Fin
                                                                                                                                                                                        2)) :
                                                                                                                                                                                word
                                                                                                                                                                                  (Fin
                                                                                                                                                                                    21)) :
                                                                                                                                                                            word
                                                                                                                                                                              (Fin
                                                                                                                                                                                64));
                                                                                                                                                                        if
                                                                                                                                                                            (v2w
                                                                                                                                                                                  [b'31,
                                                                                                                                                                                    b'30] :
                                                                                                                                                                                word
                                                                                                                                                                                  (Fin
                                                                                                                                                                                    2)) =
                                                                                                                                                                              n2w
                                                                                                                                                                                0 then
                                                                                                                                                                          instruction.LoadStore
                                                                                                                                                                            (LoadStore.«LoadLiteral@32»
                                                                                                                                                                              (n2w
                                                                                                                                                                                  0,
                                                                                                                                                                                MemOp.MemOp_LOAD,
                                                                                                                                                                                False,
                                                                                                                                                                                offset,
                                                                                                                                                                                Rt))
                                                                                                                                                                        else
                                                                                                                                                                          if
                                                                                                                                                                              (v2w
                                                                                                                                                                                    [b'31,
                                                                                                                                                                                      b'30] :
                                                                                                                                                                                  word
                                                                                                                                                                                    (Fin
                                                                                                                                                                                      2)) =
                                                                                                                                                                                n2w
                                                                                                                                                                                  1 then
                                                                                                                                                                            instruction.LoadStore
                                                                                                                                                                              (LoadStore.«LoadLiteral@64»
                                                                                                                                                                                (n2w
                                                                                                                                                                                    1,
                                                                                                                                                                                  MemOp.MemOp_LOAD,
                                                                                                                                                                                  False,
                                                                                                                                                                                  offset,
                                                                                                                                                                                  Rt))
                                                                                                                                                                          else
                                                                                                                                                                            if
                                                                                                                                                                                (v2w
                                                                                                                                                                                      [b'31,
                                                                                                                                                                                        b'30] :
                                                                                                                                                                                    word
                                                                                                                                                                                      (Fin
                                                                                                                                                                                        2)) =
                                                                                                                                                                                  n2w
                                                                                                                                                                                    2 then
                                                                                                                                                                              instruction.LoadStore
                                                                                                                                                                                (LoadStore.«LoadLiteral@32»
                                                                                                                                                                                  (n2w
                                                                                                                                                                                      2,
                                                                                                                                                                                    MemOp.MemOp_LOAD,
                                                                                                                                                                                    True,
                                                                                                                                                                                    offset,
                                                                                                                                                                                    Rt))
                                                                                                                                                                            else
                                                                                                                                                                              if
                                                                                                                                                                                  (v2w
                                                                                                                                                                                        [b'31,
                                                                                                                                                                                          b'30] :
                                                                                                                                                                                      word
                                                                                                                                                                                        (Fin
                                                                                                                                                                                          2)) =
                                                                                                                                                                                    n2w
                                                                                                                                                                                      3 then
                                                                                                                                                                                instruction.LoadStore
                                                                                                                                                                                  (LoadStore.«LoadLiteral@32»
                                                                                                                                                                                    (n2w
                                                                                                                                                                                        3,
                                                                                                                                                                                      MemOp.MemOp_PREFETCH,
                                                                                                                                                                                      False,
                                                                                                                                                                                      offset,
                                                                                                                                                                                      Rt))
                                                                                                                                                                              else
                                                                                                                                                                                ARB
                                                                                                                                                                      else
                                                                                                                                                                        if
                                                                                                                                                                            b'30 ∧
                                                                                                                                                                              b'29 ∧
                                                                                                                                                                                ¬b'28 ∧
                                                                                                                                                                                  b'27 ∧
                                                                                                                                                                                    ¬b'26 ∧
                                                                                                                                                                                      ¬b'25 ∧
                                                                                                                                                                                        ¬b'22 then
                                                                                                                                                                          instruction.Unallocated
                                                                                                                                                                        else
                                                                                                                                                                          if
                                                                                                                                                                              b'31 ∧
                                                                                                                                                                                b'30 ∧
                                                                                                                                                                                  b'29 ∧
                                                                                                                                                                                    ¬b'28 ∧
                                                                                                                                                                                      b'27 ∧
                                                                                                                                                                                        ¬b'26 ∧
                                                                                                                                                                                          ¬b'25 then
                                                                                                                                                                            instruction.Unallocated
                                                                                                                                                                          else
                                                                                                                                                                            if
                                                                                                                                                                                b'29 ∧
                                                                                                                                                                                  ¬b'28 ∧
                                                                                                                                                                                    b'27 ∧
                                                                                                                                                                                      ¬b'26 ∧
                                                                                                                                                                                        ¬b'25 ∧
                                                                                                                                                                                          ¬b'24 ∧
                                                                                                                                                                                            ¬b'23 then
                                                                                                                                                                              instruction.Unallocated
                                                                                                                                                                            else
                                                                                                                                                                              if
                                                                                                                                                                                  b'29 ∧
                                                                                                                                                                                    ¬b'28 ∧
                                                                                                                                                                                      b'27 ∧
                                                                                                                                                                                        ¬b'26 ∧
                                                                                                                                                                                          ¬b'25 then
                                                                                                                                                                                let
                                                                                                                                                                                  sf :=
                                                                                                                                                                                  (v2w
                                                                                                                                                                                      [b'31] :
                                                                                                                                                                                    word
                                                                                                                                                                                      (Fin
                                                                                                                                                                                        1));
                                                                                                                                                                                let
                                                                                                                                                                                  wback :=
                                                                                                                                                                                  (v2w
                                                                                                                                                                                        [b'23] :
                                                                                                                                                                                      word
                                                                                                                                                                                        (Fin
                                                                                                                                                                                          1)) =
                                                                                                                                                                                    n2w
                                                                                                                                                                                      1;
                                                                                                                                                                                let
                                                                                                                                                                                  signed :=
                                                                                                                                                                                  (v2w
                                                                                                                                                                                        [b'30] :
                                                                                                                                                                                      word
                                                                                                                                                                                        (Fin
                                                                                                                                                                                          1)) =
                                                                                                                                                                                    n2w
                                                                                                                                                                                      1;
                                                                                                                                                                                let
                                                                                                                                                                                  postindex :=
                                                                                                                                                                                  (v2w
                                                                                                                                                                                        [b'24] :
                                                                                                                                                                                      word
                                                                                                                                                                                        (Fin
                                                                                                                                                                                          1)) =
                                                                                                                                                                                    n2w
                                                                                                                                                                                      0;
                                                                                                                                                                                let
                                                                                                                                                                                  nontemporal :=
                                                                                                                                                                                  ¬(wback ∨
                                                                                                                                                                                        signed) ∧
                                                                                                                                                                                    postindex;
                                                                                                                                                                                LoadStorePair
                                                                                                                                                                                  (sf,
                                                                                                                                                                                    if
                                                                                                                                                                                        (v2w
                                                                                                                                                                                              [b'22] :
                                                                                                                                                                                            word
                                                                                                                                                                                              (Fin
                                                                                                                                                                                                1)) =
                                                                                                                                                                                          n2w
                                                                                                                                                                                            1 then
                                                                                                                                                                                      MemOp.MemOp_LOAD
                                                                                                                                                                                    else
                                                                                                                                                                                      MemOp.MemOp_STORE,
                                                                                                                                                                                    if
                                                                                                                                                                                        nontemporal then
                                                                                                                                                                                      AccType.AccType_STREAM
                                                                                                                                                                                    else
                                                                                                                                                                                      AccType.AccType_NORMAL,
                                                                                                                                                                                    signed,
                                                                                                                                                                                    wback,
                                                                                                                                                                                    ¬nontemporal ∧
                                                                                                                                                                                      postindex,
                                                                                                                                                                                    word_lsl
                                                                                                                                                                                      (sw2sw
                                                                                                                                                                                        (v2w
                                                                                                                                                                                            [b'21,
                                                                                                                                                                                              b'20,
                                                                                                                                                                                              b'19,
                                                                                                                                                                                              b'18,
                                                                                                                                                                                              b'17,
                                                                                                                                                                                              b'16,
                                                                                                                                                                                              b'15] :
                                                                                                                                                                                          word
                                                                                                                                                                                            (Fin
                                                                                                                                                                                              7)))
                                                                                                                                                                                      ((2 :
                                                                                                                                                                                          Nat) +
                                                                                                                                                                                        w2n
                                                                                                                                                                                          sf),
                                                                                                                                                                                    v2w
                                                                                                                                                                                      [b'9,
                                                                                                                                                                                        b'8,
                                                                                                                                                                                        b'7,
                                                                                                                                                                                        b'6,
                                                                                                                                                                                        b'5],
                                                                                                                                                                                    v2w
                                                                                                                                                                                      [b'4,
                                                                                                                                                                                        b'3,
                                                                                                                                                                                        b'2,
                                                                                                                                                                                        b'1,
                                                                                                                                                                                        b'0],
                                                                                                                                                                                    v2w
                                                                                                                                                                                      [b'14,
                                                                                                                                                                                        b'13,
                                                                                                                                                                                        b'12,
                                                                                                                                                                                        b'11,
                                                                                                                                                                                        b'10])
                                                                                                                                                                              else
                                                                                                                                                                                if
                                                                                                                                                                                    ¬b'29 ∧
                                                                                                                                                                                      ¬b'28 ∧
                                                                                                                                                                                        b'27 ∧
                                                                                                                                                                                          ¬b'26 ∧
                                                                                                                                                                                            ¬b'25 ∧
                                                                                                                                                                                              ¬b'24 ∧
                                                                                                                                                                                                b'23 ∧
                                                                                                                                                                                                  ¬b'21 ∧
                                                                                                                                                                                                    ¬b'15 then
                                                                                                                                                                                  instruction.Unallocated
                                                                                                                                                                                else
                                                                                                                                                                                  if
                                                                                                                                                                                      ¬b'29 ∧
                                                                                                                                                                                        ¬b'28 ∧
                                                                                                                                                                                          b'27 ∧
                                                                                                                                                                                            ¬b'26 ∧
                                                                                                                                                                                              ¬b'25 ∧
                                                                                                                                                                                                ¬b'24 ∧
                                                                                                                                                                                                  b'23 ∧
                                                                                                                                                                                                    b'21 then
                                                                                                                                                                                    instruction.Unallocated
                                                                                                                                                                                  else
                                                                                                                                                                                    if
                                                                                                                                                                                        ¬b'31 ∧
                                                                                                                                                                                          ¬b'29 ∧
                                                                                                                                                                                            ¬b'28 ∧
                                                                                                                                                                                              b'27 ∧
                                                                                                                                                                                                ¬b'26 ∧
                                                                                                                                                                                                  ¬b'25 ∧
                                                                                                                                                                                                    ¬b'24 ∧
                                                                                                                                                                                                      b'21 then
                                                                                                                                                                                      instruction.Unallocated
                                                                                                                                                                                    else
                                                                                                                                                                                      if
                                                                                                                                                                                          ¬b'29 ∧
                                                                                                                                                                                            ¬b'28 ∧
                                                                                                                                                                                              b'27 ∧
                                                                                                                                                                                                ¬b'26 ∧
                                                                                                                                                                                                  ¬b'25 ∧
                                                                                                                                                                                                    ¬b'24 then
                                                                                                                                                                                        LoadStoreAcquire
                                                                                                                                                                                          (v2w
                                                                                                                                                                                              [b'31,
                                                                                                                                                                                                b'30],
                                                                                                                                                                                            if
                                                                                                                                                                                                (v2w
                                                                                                                                                                                                      [b'22] :
                                                                                                                                                                                                    word
                                                                                                                                                                                                      (Fin
                                                                                                                                                                                                        1)) =
                                                                                                                                                                                                  n2w
                                                                                                                                                                                                    1 then
                                                                                                                                                                                              MemOp.MemOp_LOAD
                                                                                                                                                                                            else
                                                                                                                                                                                              MemOp.MemOp_STORE,
                                                                                                                                                                                            if
                                                                                                                                                                                                (v2w
                                                                                                                                                                                                      [b'15] :
                                                                                                                                                                                                    word
                                                                                                                                                                                                      (Fin
                                                                                                                                                                                                        1)) =
                                                                                                                                                                                                  n2w
                                                                                                                                                                                                    1 then
                                                                                                                                                                                              AccType.AccType_ORDERED
                                                                                                                                                                                            else
                                                                                                                                                                                              AccType.AccType_ATOMIC,
                                                                                                                                                                                            (v2w
                                                                                                                                                                                                  [b'23] :
                                                                                                                                                                                                word
                                                                                                                                                                                                  (Fin
                                                                                                                                                                                                    1)) =
                                                                                                                                                                                              n2w
                                                                                                                                                                                                0,
                                                                                                                                                                                            (v2w
                                                                                                                                                                                                  [b'21] :
                                                                                                                                                                                                word
                                                                                                                                                                                                  (Fin
                                                                                                                                                                                                    1)) =
                                                                                                                                                                                              n2w
                                                                                                                                                                                                1,
                                                                                                                                                                                            v2w
                                                                                                                                                                                              [b'20,
                                                                                                                                                                                                b'19,
                                                                                                                                                                                                b'18,
                                                                                                                                                                                                b'17,
                                                                                                                                                                                                b'16],
                                                                                                                                                                                            v2w
                                                                                                                                                                                              [b'9,
                                                                                                                                                                                                b'8,
                                                                                                                                                                                                b'7,
                                                                                                                                                                                                b'6,
                                                                                                                                                                                                b'5],
                                                                                                                                                                                            v2w
                                                                                                                                                                                              [b'4,
                                                                                                                                                                                                b'3,
                                                                                                                                                                                                b'2,
                                                                                                                                                                                                b'1,
                                                                                                                                                                                                b'0],
                                                                                                                                                                                            v2w
                                                                                                                                                                                              [b'14,
                                                                                                                                                                                                b'13,
                                                                                                                                                                                                b'12,
                                                                                                                                                                                                b'11,
                                                                                                                                                                                                b'10])
                                                                                                                                                                                      else
                                                                                                                                                                                        if
                                                                                                                                                                                            b'31 ∧
                                                                                                                                                                                              b'30 ∧
                                                                                                                                                                                                ¬b'29 ∧
                                                                                                                                                                                                  b'28 ∧
                                                                                                                                                                                                    ¬b'27 ∧
                                                                                                                                                                                                      b'26 ∧
                                                                                                                                                                                                        ¬b'25 ∧
                                                                                                                                                                                                          b'24 ∧
                                                                                                                                                                                                            ¬b'23 ∧
                                                                                                                                                                                                              ¬b'22 ∧
                                                                                                                                                                                                                b'20 then
                                                                                                                                                                                          instruction.System
                                                                                                                                                                                            (System.MoveSystemRegister
                                                                                                                                                                                              (¬(v2w
                                                                                                                                                                                                        [b'21] :
                                                                                                                                                                                                      word
                                                                                                                                                                                                        (Fin
                                                                                                                                                                                                          1)) =
                                                                                                                                                                                                    n2w
                                                                                                                                                                                                      0,
                                                                                                                                                                                                word_add
                                                                                                                                                                                                  (n2w
                                                                                                                                                                                                    2)
                                                                                                                                                                                                  (w2w
                                                                                                                                                                                                    (v2w
                                                                                                                                                                                                        [b'19] :
                                                                                                                                                                                                      word
                                                                                                                                                                                                        (Fin
                                                                                                                                                                                                          1))),
                                                                                                                                                                                                v2w
                                                                                                                                                                                                  [b'18,
                                                                                                                                                                                                    b'17,
                                                                                                                                                                                                    b'16],
                                                                                                                                                                                                v2w
                                                                                                                                                                                                  [b'7,
                                                                                                                                                                                                    b'6,
                                                                                                                                                                                                    b'5],
                                                                                                                                                                                                v2w
                                                                                                                                                                                                  [b'15,
                                                                                                                                                                                                    b'14,
                                                                                                                                                                                                    b'13,
                                                                                                                                                                                                    b'12],
                                                                                                                                                                                                v2w
                                                                                                                                                                                                  [b'11,
                                                                                                                                                                                                    b'10,
                                                                                                                                                                                                    b'9,
                                                                                                                                                                                                    b'8],
                                                                                                                                                                                                v2w
                                                                                                                                                                                                  [b'4,
                                                                                                                                                                                                    b'3,
                                                                                                                                                                                                    b'2,
                                                                                                                                                                                                    b'1,
                                                                                                                                                                                                    b'0]))
                                                                                                                                                                                        else
                                                                                                                                                                                          if
                                                                                                                                                                                              b'31 ∧
                                                                                                                                                                                                b'30 ∧
                                                                                                                                                                                                  ¬b'29 ∧
                                                                                                                                                                                                    b'28 ∧
                                                                                                                                                                                                      ¬b'27 ∧
                                                                                                                                                                                                        b'26 ∧
                                                                                                                                                                                                          ¬b'25 ∧
                                                                                                                                                                                                            b'24 ∧
                                                                                                                                                                                                              ¬b'23 ∧
                                                                                                                                                                                                                ¬b'22 ∧
                                                                                                                                                                                                                  ¬b'21 ∧
                                                                                                                                                                                                                    ¬b'20 ∧
                                                                                                                                                                                                                      ¬b'19 ∧
                                                                                                                                                                                                                        ¬b'18 ∧
                                                                                                                                                                                                                          ¬b'17 ∧
                                                                                                                                                                                                                            ¬b'16 ∧
                                                                                                                                                                                                                              ¬b'15 ∧
                                                                                                                                                                                                                                b'14 ∧
                                                                                                                                                                                                                                  ¬b'13 ∧
                                                                                                                                                                                                                                    ¬b'12 ∧
                                                                                                                                                                                                                                      b'7 ∧
                                                                                                                                                                                                                                        ¬b'6 ∧
                                                                                                                                                                                                                                          b'5 ∧
                                                                                                                                                                                                                                            b'4 ∧
                                                                                                                                                                                                                                              b'3 ∧
                                                                                                                                                                                                                                                b'2 ∧
                                                                                                                                                                                                                                                  b'1 ∧
                                                                                                                                                                                                                                                    b'0 then
                                                                                                                                                                                            instruction.System
                                                                                                                                                                                              (System.MoveImmediateProcState
                                                                                                                                                                                                (PSTATEField.PSTATEField_SP,
                                                                                                                                                                                                  v2w
                                                                                                                                                                                                    [b'11,
                                                                                                                                                                                                      b'10,
                                                                                                                                                                                                      b'9,
                                                                                                                                                                                                      b'8]))
                                                                                                                                                                                          else
                                                                                                                                                                                            if
                                                                                                                                                                                                b'31 ∧
                                                                                                                                                                                                  b'30 ∧
                                                                                                                                                                                                    ¬b'29 ∧
                                                                                                                                                                                                      b'28 ∧
                                                                                                                                                                                                        ¬b'27 ∧
                                                                                                                                                                                                          b'26 ∧
                                                                                                                                                                                                            ¬b'25 ∧
                                                                                                                                                                                                              b'24 ∧
                                                                                                                                                                                                                ¬b'23 ∧
                                                                                                                                                                                                                  ¬b'22 ∧
                                                                                                                                                                                                                    ¬b'21 ∧
                                                                                                                                                                                                                      ¬b'20 ∧
                                                                                                                                                                                                                        ¬b'19 ∧
                                                                                                                                                                                                                          ¬b'18 ∧
                                                                                                                                                                                                                            b'17 ∧
                                                                                                                                                                                                                              b'16 ∧
                                                                                                                                                                                                                                ¬b'15 ∧
                                                                                                                                                                                                                                  b'14 ∧
                                                                                                                                                                                                                                    ¬b'13 ∧
                                                                                                                                                                                                                                      ¬b'12 ∧
                                                                                                                                                                                                                                        b'7 ∧
                                                                                                                                                                                                                                          b'6 ∧
                                                                                                                                                                                                                                            ¬b'5 ∧
                                                                                                                                                                                                                                              b'4 ∧
                                                                                                                                                                                                                                                b'3 ∧
                                                                                                                                                                                                                                                  b'2 ∧
                                                                                                                                                                                                                                                    b'1 ∧
                                                                                                                                                                                                                                                      b'0 then
                                                                                                                                                                                              instruction.System
                                                                                                                                                                                                (System.MoveImmediateProcState
                                                                                                                                                                                                  (PSTATEField.PSTATEField_DAIFSet,
                                                                                                                                                                                                    v2w
                                                                                                                                                                                                      [b'11,
                                                                                                                                                                                                        b'10,
                                                                                                                                                                                                        b'9,
                                                                                                                                                                                                        b'8]))
                                                                                                                                                                                            else
                                                                                                                                                                                              if
                                                                                                                                                                                                  b'31 ∧
                                                                                                                                                                                                    b'30 ∧
                                                                                                                                                                                                      ¬b'29 ∧
                                                                                                                                                                                                        b'28 ∧
                                                                                                                                                                                                          ¬b'27 ∧
                                                                                                                                                                                                            b'26 ∧
                                                                                                                                                                                                              ¬b'25 ∧
                                                                                                                                                                                                                b'24 ∧
                                                                                                                                                                                                                  ¬b'23 ∧
                                                                                                                                                                                                                    ¬b'22 ∧
                                                                                                                                                                                                                      ¬b'21 ∧
                                                                                                                                                                                                                        ¬b'20 ∧
                                                                                                                                                                                                                          ¬b'19 ∧
                                                                                                                                                                                                                            ¬b'18 ∧
                                                                                                                                                                                                                              b'17 ∧
                                                                                                                                                                                                                                b'16 ∧
                                                                                                                                                                                                                                  ¬b'15 ∧
                                                                                                                                                                                                                                    b'14 ∧
                                                                                                                                                                                                                                      ¬b'13 ∧
                                                                                                                                                                                                                                        ¬b'12 ∧
                                                                                                                                                                                                                                          b'7 ∧
                                                                                                                                                                                                                                            b'6 ∧
                                                                                                                                                                                                                                              b'5 ∧
                                                                                                                                                                                                                                                b'4 ∧
                                                                                                                                                                                                                                                  b'3 ∧
                                                                                                                                                                                                                                                    b'2 ∧
                                                                                                                                                                                                                                                      b'1 ∧
                                                                                                                                                                                                                                                        b'0 then
                                                                                                                                                                                                instruction.System
                                                                                                                                                                                                  (System.MoveImmediateProcState
                                                                                                                                                                                                    (PSTATEField.PSTATEField_DAIFClr,
                                                                                                                                                                                                      v2w
                                                                                                                                                                                                        [b'11,
                                                                                                                                                                                                          b'10,
                                                                                                                                                                                                          b'9,
                                                                                                                                                                                                          b'8]))
                                                                                                                                                                                              else
                                                                                                                                                                                                if
                                                                                                                                                                                                    b'31 ∧
                                                                                                                                                                                                      b'30 ∧
                                                                                                                                                                                                        ¬b'29 ∧
                                                                                                                                                                                                          b'28 ∧
                                                                                                                                                                                                            ¬b'27 ∧
                                                                                                                                                                                                              b'26 ∧
                                                                                                                                                                                                                ¬b'25 ∧
                                                                                                                                                                                                                  b'24 ∧
                                                                                                                                                                                                                    ¬b'23 ∧
                                                                                                                                                                                                                      ¬b'22 ∧
                                                                                                                                                                                                                        ¬b'21 ∧
                                                                                                                                                                                                                          ¬b'20 ∧
                                                                                                                                                                                                                            ¬b'19 ∧
                                                                                                                                                                                                                              ¬b'18 ∧
                                                                                                                                                                                                                                b'17 ∧
                                                                                                                                                                                                                                  b'16 ∧
                                                                                                                                                                                                                                    ¬b'15 ∧
                                                                                                                                                                                                                                      ¬b'14 ∧
                                                                                                                                                                                                                                        b'13 ∧
                                                                                                                                                                                                                                          b'12 ∧
                                                                                                                                                                                                                                            b'7 ∧
                                                                                                                                                                                                                                              b'6 ∧
                                                                                                                                                                                                                                                b'5 ∧
                                                                                                                                                                                                                                                  b'4 ∧
                                                                                                                                                                                                                                                    b'3 ∧
                                                                                                                                                                                                                                                      b'2 ∧
                                                                                                                                                                                                                                                        b'1 ∧
                                                                                                                                                                                                                                                          b'0 then
                                                                                                                                                                                                  instruction.Unallocated
                                                                                                                                                                                                else
                                                                                                                                                                                                  if
                                                                                                                                                                                                      b'31 ∧
                                                                                                                                                                                                        b'30 ∧
                                                                                                                                                                                                          ¬b'29 ∧
                                                                                                                                                                                                            b'28 ∧
                                                                                                                                                                                                              ¬b'27 ∧
                                                                                                                                                                                                                b'26 ∧
                                                                                                                                                                                                                  ¬b'25 ∧
                                                                                                                                                                                                                    b'24 ∧
                                                                                                                                                                                                                      ¬b'23 ∧
                                                                                                                                                                                                                        ¬b'22 ∧
                                                                                                                                                                                                                          ¬b'21 ∧
                                                                                                                                                                                                                            ¬b'20 ∧
                                                                                                                                                                                                                              ¬b'19 ∧
                                                                                                                                                                                                                                ¬b'18 ∧
                                                                                                                                                                                                                                  b'17 ∧
                                                                                                                                                                                                                                    b'16 ∧
                                                                                                                                                                                                                                      ¬b'15 ∧
                                                                                                                                                                                                                                        ¬b'14 ∧
                                                                                                                                                                                                                                          b'13 ∧
                                                                                                                                                                                                                                            b'12 ∧
                                                                                                                                                                                                                                              b'7 ∧
                                                                                                                                                                                                                                                b'4 ∧
                                                                                                                                                                                                                                                  b'3 ∧
                                                                                                                                                                                                                                                    b'2 ∧
                                                                                                                                                                                                                                                      b'1 ∧
                                                                                                                                                                                                                                                        b'0 then
                                                                                                                                                                                                    instruction.MemoryBarrier
                                                                                                                                                                                                      (num2MemBarrierOp
                                                                                                                                                                                                          (w2n
                                                                                                                                                                                                            (v2w
                                                                                                                                                                                                                [b'6,
                                                                                                                                                                                                                  b'5] :
                                                                                                                                                                                                              word
                                                                                                                                                                                                                (Fin
                                                                                                                                                                                                                  2))),
                                                                                                                                                                                                        v2w
                                                                                                                                                                                                          [b'11,
                                                                                                                                                                                                            b'10,
                                                                                                                                                                                                            b'9,
                                                                                                                                                                                                            b'8])
                                                                                                                                                                                                  else
                                                                                                                                                                                                    if
                                                                                                                                                                                                        b'31 ∧
                                                                                                                                                                                                          b'30 ∧
                                                                                                                                                                                                            ¬b'29 ∧
                                                                                                                                                                                                              b'28 ∧
                                                                                                                                                                                                                ¬b'27 ∧
                                                                                                                                                                                                                  b'26 ∧
                                                                                                                                                                                                                    ¬b'25 ∧
                                                                                                                                                                                                                      ¬b'24 ∧
                                                                                                                                                                                                                        ¬b'23 ∧
                                                                                                                                                                                                                          ¬b'22 ∧
                                                                                                                                                                                                                            b'21 ∧
                                                                                                                                                                                                                              ¬b'4 ∧
                                                                                                                                                                                                                                ¬b'3 ∧
                                                                                                                                                                                                                                  ¬b'2 ∧
                                                                                                                                                                                                                                    ¬b'1 ∧
                                                                                                                                                                                                                                      ¬b'0 then
                                                                                                                                                                                                      instruction.Debug
                                                                                                                                                                                                        (Debug.Breakpoint
                                                                                                                                                                                                          (v2w
                                                                                                                                                                                                            [b'20,
                                                                                                                                                                                                              b'19,
                                                                                                                                                                                                              b'18,
                                                                                                                                                                                                              b'17,
                                                                                                                                                                                                              b'16,
                                                                                                                                                                                                              b'15,
                                                                                                                                                                                                              b'14,
                                                                                                                                                                                                              b'13,
                                                                                                                                                                                                              b'12,
                                                                                                                                                                                                              b'11,
                                                                                                                                                                                                              b'10,
                                                                                                                                                                                                              b'9,
                                                                                                                                                                                                              b'8,
                                                                                                                                                                                                              b'7,
                                                                                                                                                                                                              b'6,
                                                                                                                                                                                                              b'5]))
                                                                                                                                                                                                    else
                                                                                                                                                                                                      if
                                                                                                                                                                                                          b'31 ∧
                                                                                                                                                                                                            b'30 ∧
                                                                                                                                                                                                              ¬b'29 ∧
                                                                                                                                                                                                                b'28 ∧
                                                                                                                                                                                                                  ¬b'27 ∧
                                                                                                                                                                                                                    b'26 ∧
                                                                                                                                                                                                                      ¬b'25 ∧
                                                                                                                                                                                                                        b'24 ∧
                                                                                                                                                                                                                          ¬b'23 ∧
                                                                                                                                                                                                                            ¬b'22 ∧
                                                                                                                                                                                                                              ¬b'21 ∧
                                                                                                                                                                                                                                ¬b'20 ∧
                                                                                                                                                                                                                                  ¬b'19 ∧
                                                                                                                                                                                                                                    ¬b'18 ∧
                                                                                                                                                                                                                                      b'17 ∧
                                                                                                                                                                                                                                        b'16 ∧
                                                                                                                                                                                                                                          ¬b'15 ∧
                                                                                                                                                                                                                                            ¬b'14 ∧
                                                                                                                                                                                                                                              b'13 ∧
                                                                                                                                                                                                                                                ¬b'12 ∧
                                                                                                                                                                                                                                                  b'4 ∧
                                                                                                                                                                                                                                                    b'3 ∧
                                                                                                                                                                                                                                                      b'2 ∧
                                                                                                                                                                                                                                                        b'1 ∧
                                                                                                                                                                                                                                                          b'0 then
                                                                                                                                                                                                        let
                                                                                                                                                                                                          op2 :=
                                                                                                                                                                                                          (v2w
                                                                                                                                                                                                              [b'7,
                                                                                                                                                                                                                b'6,
                                                                                                                                                                                                                b'5] :
                                                                                                                                                                                                            word
                                                                                                                                                                                                              (Fin
                                                                                                                                                                                                                3));
                                                                                                                                                                                                        instruction.Hint
                                                                                                                                                                                                          (if
                                                                                                                                                                                                              (v2w
                                                                                                                                                                                                                      [b'11,
                                                                                                                                                                                                                        b'10,
                                                                                                                                                                                                                        b'9,
                                                                                                                                                                                                                        b'8] :
                                                                                                                                                                                                                    word
                                                                                                                                                                                                                      (Fin
                                                                                                                                                                                                                        4)) =
                                                                                                                                                                                                                  n2w
                                                                                                                                                                                                                    0 ∧
                                                                                                                                                                                                                word_lo
                                                                                                                                                                                                                  op2
                                                                                                                                                                                                                  (n2w
                                                                                                                                                                                                                    6) then
                                                                                                                                                                                                            num2SystemHintOp
                                                                                                                                                                                                              (w2n
                                                                                                                                                                                                                op2)
                                                                                                                                                                                                          else
                                                                                                                                                                                                            SystemHintOp.SystemHintOp_NOP)
                                                                                                                                                                                                      else
                                                                                                                                                                                                        if
                                                                                                                                                                                                            b'31 ∧
                                                                                                                                                                                                              b'30 ∧
                                                                                                                                                                                                                ¬b'29 ∧
                                                                                                                                                                                                                  b'28 ∧
                                                                                                                                                                                                                    ¬b'27 ∧
                                                                                                                                                                                                                      b'26 ∧
                                                                                                                                                                                                                        ¬b'25 ∧
                                                                                                                                                                                                                          b'24 ∧
                                                                                                                                                                                                                            ¬b'23 ∧
                                                                                                                                                                                                                              ¬b'22 ∧
                                                                                                                                                                                                                                ¬b'21 ∧
                                                                                                                                                                                                                                  ¬b'20 ∧
                                                                                                                                                                                                                                    ¬b'19 ∧
                                                                                                                                                                                                                                      ¬b'18 ∧
                                                                                                                                                                                                                                        b'17 ∧
                                                                                                                                                                                                                                          b'16 ∧
                                                                                                                                                                                                                                            ¬b'15 ∧
                                                                                                                                                                                                                                              ¬b'14 ∧
                                                                                                                                                                                                                                                b'13 ∧
                                                                                                                                                                                                                                                  b'12 ∧
                                                                                                                                                                                                                                                    ¬b'7 ∧
                                                                                                                                                                                                                                                      b'6 ∧
                                                                                                                                                                                                                                                        ¬b'5 ∧
                                                                                                                                                                                                                                                          b'4 ∧
                                                                                                                                                                                                                                                            b'3 ∧
                                                                                                                                                                                                                                                              b'2 ∧
                                                                                                                                                                                                                                                                b'1 ∧
                                                                                                                                                                                                                                                                  b'0 then
                                                                                                                                                                                                          instruction.ClearExclusive
                                                                                                                                                                                                            (v2w
                                                                                                                                                                                                              [b'11,
                                                                                                                                                                                                                b'10,
                                                                                                                                                                                                                b'9,
                                                                                                                                                                                                                b'8])
                                                                                                                                                                                                        else
                                                                                                                                                                                                          if
                                                                                                                                                                                                              b'31 ∧
                                                                                                                                                                                                                b'30 ∧
                                                                                                                                                                                                                  ¬b'29 ∧
                                                                                                                                                                                                                    b'28 ∧
                                                                                                                                                                                                                      ¬b'27 ∧
                                                                                                                                                                                                                        b'26 ∧
                                                                                                                                                                                                                          b'25 ∧
                                                                                                                                                                                                                            ¬b'24 ∧
                                                                                                                                                                                                                              b'23 ∧
                                                                                                                                                                                                                                ¬b'22 ∧
                                                                                                                                                                                                                                  b'21 ∧
                                                                                                                                                                                                                                    b'20 ∧
                                                                                                                                                                                                                                      b'19 ∧
                                                                                                                                                                                                                                        b'18 ∧
                                                                                                                                                                                                                                          b'17 ∧
                                                                                                                                                                                                                                            b'16 ∧
                                                                                                                                                                                                                                              ¬b'15 ∧
                                                                                                                                                                                                                                                ¬b'14 ∧
                                                                                                                                                                                                                                                  ¬b'13 ∧
                                                                                                                                                                                                                                                    ¬b'12 ∧
                                                                                                                                                                                                                                                      ¬b'11 ∧
                                                                                                                                                                                                                                                        ¬b'10 ∧
                                                                                                                                                                                                                                                          b'9 ∧
                                                                                                                                                                                                                                                            b'8 ∧
                                                                                                                                                                                                                                                              b'7 ∧
                                                                                                                                                                                                                                                                b'6 ∧
                                                                                                                                                                                                                                                                  b'5 ∧
                                                                                                                                                                                                                                                                    ¬b'4 ∧
                                                                                                                                                                                                                                                                      ¬b'3 ∧
                                                                                                                                                                                                                                                                        ¬b'2 ∧
                                                                                                                                                                                                                                                                          ¬b'1 ∧
                                                                                                                                                                                                                                                                            ¬b'0 then
                                                                                                                                                                                                            instruction.Debug
                                                                                                                                                                                                              Debug.DebugRestore
                                                                                                                                                                                                          else
                                                                                                                                                                                                            if
                                                                                                                                                                                                                b'31 ∧
                                                                                                                                                                                                                  b'30 ∧
                                                                                                                                                                                                                    ¬b'29 ∧
                                                                                                                                                                                                                      b'28 ∧
                                                                                                                                                                                                                        ¬b'27 ∧
                                                                                                                                                                                                                          b'26 ∧
                                                                                                                                                                                                                            ¬b'25 ∧
                                                                                                                                                                                                                              ¬b'24 ∧
                                                                                                                                                                                                                                b'23 ∧
                                                                                                                                                                                                                                  ¬b'22 ∧
                                                                                                                                                                                                                                    b'21 ∧
                                                                                                                                                                                                                                      ¬b'4 ∧
                                                                                                                                                                                                                                        ¬b'3 ∧
                                                                                                                                                                                                                                          ¬b'2 then
                                                                                                                                                                                                              instruction.Debug
                                                                                                                                                                                                                (Debug.DebugSwitch
                                                                                                                                                                                                                  (v2w
                                                                                                                                                                                                                    [b'1,
                                                                                                                                                                                                                      b'0]))
                                                                                                                                                                                                            else
                                                                                                                                                                                                              if
                                                                                                                                                                                                                  b'31 ∧
                                                                                                                                                                                                                    b'30 ∧
                                                                                                                                                                                                                      ¬b'29 ∧
                                                                                                                                                                                                                        b'28 ∧
                                                                                                                                                                                                                          ¬b'27 ∧
                                                                                                                                                                                                                            b'26 ∧
                                                                                                                                                                                                                              ¬b'25 ∧
                                                                                                                                                                                                                                ¬b'24 ∧
                                                                                                                                                                                                                                  ¬b'23 ∧
                                                                                                                                                                                                                                    b'22 ∧
                                                                                                                                                                                                                                      ¬b'21 ∧
                                                                                                                                                                                                                                        ¬b'4 ∧
                                                                                                                                                                                                                                          ¬b'3 ∧
                                                                                                                                                                                                                                            ¬b'2 ∧
                                                                                                                                                                                                                                              ¬b'1 ∧
                                                                                                                                                                                                                                                ¬b'0 then
                                                                                                                                                                                                                instruction.Debug
                                                                                                                                                                                                                  (Debug.Halt
                                                                                                                                                                                                                    (v2w
                                                                                                                                                                                                                      [b'20,
                                                                                                                                                                                                                        b'19,
                                                                                                                                                                                                                        b'18,
                                                                                                                                                                                                                        b'17,
                                                                                                                                                                                                                        b'16,
                                                                                                                                                                                                                        b'15,
                                                                                                                                                                                                                        b'14,
                                                                                                                                                                                                                        b'13,
                                                                                                                                                                                                                        b'12,
                                                                                                                                                                                                                        b'11,
                                                                                                                                                                                                                        b'10,
                                                                                                                                                                                                                        b'9,
                                                                                                                                                                                                                        b'8,
                                                                                                                                                                                                                        b'7,
                                                                                                                                                                                                                        b'6,
                                                                                                                                                                                                                        b'5]))
                                                                                                                                                                                                              else
                                                                                                                                                                                                                if
                                                                                                                                                                                                                    b'31 ∧
                                                                                                                                                                                                                      b'30 ∧
                                                                                                                                                                                                                        ¬b'29 ∧
                                                                                                                                                                                                                          b'28 ∧
                                                                                                                                                                                                                            ¬b'27 ∧
                                                                                                                                                                                                                              b'26 ∧
                                                                                                                                                                                                                                b'25 ∧
                                                                                                                                                                                                                                  ¬b'24 ∧
                                                                                                                                                                                                                                    b'23 ∧
                                                                                                                                                                                                                                      ¬b'22 ∧
                                                                                                                                                                                                                                        ¬b'21 ∧
                                                                                                                                                                                                                                          b'20 ∧
                                                                                                                                                                                                                                            b'19 ∧
                                                                                                                                                                                                                                              b'18 ∧
                                                                                                                                                                                                                                                b'17 ∧
                                                                                                                                                                                                                                                  b'16 ∧
                                                                                                                                                                                                                                                    ¬b'15 ∧
                                                                                                                                                                                                                                                      ¬b'14 ∧
                                                                                                                                                                                                                                                        ¬b'13 ∧
                                                                                                                                                                                                                                                          ¬b'12 ∧
                                                                                                                                                                                                                                                            ¬b'11 ∧
                                                                                                                                                                                                                                                              ¬b'10 ∧
                                                                                                                                                                                                                                                                b'9 ∧
                                                                                                                                                                                                                                                                  b'8 ∧
                                                                                                                                                                                                                                                                    b'7 ∧
                                                                                                                                                                                                                                                                      b'6 ∧
                                                                                                                                                                                                                                                                        b'5 ∧
                                                                                                                                                                                                                                                                          ¬b'4 ∧
                                                                                                                                                                                                                                                                            ¬b'3 ∧
                                                                                                                                                                                                                                                                              ¬b'2 ∧
                                                                                                                                                                                                                                                                                ¬b'1 ∧
                                                                                                                                                                                                                                                                                  ¬b'0 then
                                                                                                                                                                                                                  instruction.System
                                                                                                                                                                                                                    System.ExceptionReturn
                                                                                                                                                                                                                else
                                                                                                                                                                                                                  if
                                                                                                                                                                                                                      b'31 ∧
                                                                                                                                                                                                                        b'30 ∧
                                                                                                                                                                                                                          ¬b'29 ∧
                                                                                                                                                                                                                            b'28 ∧
                                                                                                                                                                                                                              ¬b'27 ∧
                                                                                                                                                                                                                                b'26 ∧
                                                                                                                                                                                                                                  ¬b'25 ∧
                                                                                                                                                                                                                                    ¬b'24 ∧
                                                                                                                                                                                                                                      ¬b'23 ∧
                                                                                                                                                                                                                                        ¬b'22 ∧
                                                                                                                                                                                                                                          ¬b'21 ∧
                                                                                                                                                                                                                                            ¬b'4 ∧
                                                                                                                                                                                                                                              ¬b'3 ∧
                                                                                                                                                                                                                                                ¬b'2 ∧
                                                                                                                                                                                                                                                  ¬b'1 ∧
                                                                                                                                                                                                                                                    b'0 then
                                                                                                                                                                                                                    instruction.System
                                                                                                                                                                                                                      (System.SupervisorCall
                                                                                                                                                                                                                        (v2w
                                                                                                                                                                                                                          [b'20,
                                                                                                                                                                                                                            b'19,
                                                                                                                                                                                                                            b'18,
                                                                                                                                                                                                                            b'17,
                                                                                                                                                                                                                            b'16,
                                                                                                                                                                                                                            b'15,
                                                                                                                                                                                                                            b'14,
                                                                                                                                                                                                                            b'13,
                                                                                                                                                                                                                            b'12,
                                                                                                                                                                                                                            b'11,
                                                                                                                                                                                                                            b'10,
                                                                                                                                                                                                                            b'9,
                                                                                                                                                                                                                            b'8,
                                                                                                                                                                                                                            b'7,
                                                                                                                                                                                                                            b'6,
                                                                                                                                                                                                                            b'5]))
                                                                                                                                                                                                                  else
                                                                                                                                                                                                                    if
                                                                                                                                                                                                                        b'31 ∧
                                                                                                                                                                                                                          b'30 ∧
                                                                                                                                                                                                                            ¬b'29 ∧
                                                                                                                                                                                                                              b'28 ∧
                                                                                                                                                                                                                                ¬b'27 ∧
                                                                                                                                                                                                                                  b'26 ∧
                                                                                                                                                                                                                                    ¬b'25 ∧
                                                                                                                                                                                                                                      ¬b'24 ∧
                                                                                                                                                                                                                                        ¬b'23 ∧
                                                                                                                                                                                                                                          ¬b'22 ∧
                                                                                                                                                                                                                                            ¬b'21 ∧
                                                                                                                                                                                                                                              ¬b'4 ∧
                                                                                                                                                                                                                                                ¬b'3 ∧
                                                                                                                                                                                                                                                  ¬b'2 ∧
                                                                                                                                                                                                                                                    b'1 ∧
                                                                                                                                                                                                                                                      ¬b'0 then
                                                                                                                                                                                                                      instruction.System
                                                                                                                                                                                                                        (System.HypervisorCall
                                                                                                                                                                                                                          (v2w
                                                                                                                                                                                                                            [b'20,
                                                                                                                                                                                                                              b'19,
                                                                                                                                                                                                                              b'18,
                                                                                                                                                                                                                              b'17,
                                                                                                                                                                                                                              b'16,
                                                                                                                                                                                                                              b'15,
                                                                                                                                                                                                                              b'14,
                                                                                                                                                                                                                              b'13,
                                                                                                                                                                                                                              b'12,
                                                                                                                                                                                                                              b'11,
                                                                                                                                                                                                                              b'10,
                                                                                                                                                                                                                              b'9,
                                                                                                                                                                                                                              b'8,
                                                                                                                                                                                                                              b'7,
                                                                                                                                                                                                                              b'6,
                                                                                                                                                                                                                              b'5]))
                                                                                                                                                                                                                    else
                                                                                                                                                                                                                      if
                                                                                                                                                                                                                          b'31 ∧
                                                                                                                                                                                                                            b'30 ∧
                                                                                                                                                                                                                              ¬b'29 ∧
                                                                                                                                                                                                                                b'28 ∧
                                                                                                                                                                                                                                  ¬b'27 ∧
                                                                                                                                                                                                                                    b'26 ∧
                                                                                                                                                                                                                                      ¬b'25 ∧
                                                                                                                                                                                                                                        ¬b'24 ∧
                                                                                                                                                                                                                                          ¬b'23 ∧
                                                                                                                                                                                                                                            ¬b'22 ∧
                                                                                                                                                                                                                                              ¬b'21 ∧
                                                                                                                                                                                                                                                ¬b'4 ∧
                                                                                                                                                                                                                                                  ¬b'3 ∧
                                                                                                                                                                                                                                                    ¬b'2 ∧
                                                                                                                                                                                                                                                      b'1 ∧
                                                                                                                                                                                                                                                        b'0 then
                                                                                                                                                                                                                        instruction.System
                                                                                                                                                                                                                          (System.SecureMonitorCall
                                                                                                                                                                                                                            (v2w
                                                                                                                                                                                                                              [b'20,
                                                                                                                                                                                                                                b'19,
                                                                                                                                                                                                                                b'18,
                                                                                                                                                                                                                                b'17,
                                                                                                                                                                                                                                b'16,
                                                                                                                                                                                                                                b'15,
                                                                                                                                                                                                                                b'14,
                                                                                                                                                                                                                                b'13,
                                                                                                                                                                                                                                b'12,
                                                                                                                                                                                                                                b'11,
                                                                                                                                                                                                                                b'10,
                                                                                                                                                                                                                                b'9,
                                                                                                                                                                                                                                b'8,
                                                                                                                                                                                                                                b'7,
                                                                                                                                                                                                                                b'6,
                                                                                                                                                                                                                                b'5]))
                                                                                                                                                                                                                      else
                                                                                                                                                                                                                        if
                                                                                                                                                                                                                            b'31 ∧
                                                                                                                                                                                                                              b'30 ∧
                                                                                                                                                                                                                                ¬b'29 ∧
                                                                                                                                                                                                                                  b'28 ∧
                                                                                                                                                                                                                                    ¬b'27 ∧
                                                                                                                                                                                                                                      b'26 ∧
                                                                                                                                                                                                                                        ¬b'25 ∧
                                                                                                                                                                                                                                          b'24 ∧
                                                                                                                                                                                                                                            ¬b'23 ∧
                                                                                                                                                                                                                                              ¬b'22 ∧
                                                                                                                                                                                                                                                ¬b'20 ∧
                                                                                                                                                                                                                                                  b'19 then
                                                                                                                                                                                                                          instruction.System
                                                                                                                                                                                                                            (System.SystemInstruction
                                                                                                                                                                                                                              (v2w
                                                                                                                                                                                                                                  [b'18,
                                                                                                                                                                                                                                    b'17,
                                                                                                                                                                                                                                    b'16],
                                                                                                                                                                                                                                v2w
                                                                                                                                                                                                                                  [b'7,
                                                                                                                                                                                                                                    b'6,
                                                                                                                                                                                                                                    b'5],
                                                                                                                                                                                                                                v2w
                                                                                                                                                                                                                                  [b'15,
                                                                                                                                                                                                                                    b'14,
                                                                                                                                                                                                                                    b'13,
                                                                                                                                                                                                                                    b'12],
                                                                                                                                                                                                                                v2w
                                                                                                                                                                                                                                  [b'11,
                                                                                                                                                                                                                                    b'10,
                                                                                                                                                                                                                                    b'9,
                                                                                                                                                                                                                                    b'8],
                                                                                                                                                                                                                                ¬(v2w
                                                                                                                                                                                                                                        [b'21] :
                                                                                                                                                                                                                                      word
                                                                                                                                                                                                                                        (Fin
                                                                                                                                                                                                                                          1)) =
                                                                                                                                                                                                                                    n2w
                                                                                                                                                                                                                                      0,
                                                                                                                                                                                                                                v2w
                                                                                                                                                                                                                                  [b'4,
                                                                                                                                                                                                                                    b'3,
                                                                                                                                                                                                                                    b'2,
                                                                                                                                                                                                                                    b'1,
                                                                                                                                                                                                                                    b'0]))
                                                                                                                                                                                                                        else
                                                                                                                                                                                                                          instruction.Unallocated

/- HOL4: ∀state. TranslationRegime state = if state.PSTATE.EL ≠ 0w then state.PSTATE.EL else 1w -/
def TranslationRegime (state : arm8_state) : word (Fin 2) :=
  if ¬ProcState.EL (arm8_state.PSTATE state) = n2w 0 then ProcState.EL (arm8_state.PSTATE state) else n2w 1

/- HOL4: ∀state.
    SCTLR state =
    case TranslationRegime state of
      1w => state.SCTLR_EL1
    | 2w => state.SCTLR_EL2
    | 3w => state.SCTLR_EL3
    | 0w => ARB
    | v => ARB -/
def SCTLR (state : arm8_state) : SCTLRType :=
  if TranslationRegime state = n2w 1 then arm8_state.SCTLR_EL1 state
  else
    if TranslationRegime state = n2w 2 then arm8_state.SCTLR_EL2 state
    else
      if TranslationRegime state = n2w 3 then arm8_state.SCTLR_EL3 state
      else if TranslationRegime state = n2w 0 then ARB else ARB

/- HOL4: ∀state. BigEndian state ⇔ if state.PSTATE.EL = 0w then state.SCTLR_EL1.E0E else (SCTLR state).EE -/
def BigEndian (state : arm8_state) : Prop :=
  if ProcState.EL (arm8_state.PSTATE state) = n2w 0 then SCTLRType.E0E (arm8_state.SCTLR_EL1 state)
  else SCTLRType.EE (SCTLR state)

/- HOL4: ∀l. ByteList l =
      case l of
        [] => []
      | [b0] => [[b0]]
      | [b0; b1] => [[b0; b1]]
      | [b0; b1; b2] => [[b0; b1; b2]]
      | [b0; b1; b2; b3] => [[b0; b1; b2; b3]]
      | [b0; b1; b2; b3; b4] => [[b0; b1; b2; b3; b4]]
      | [b0; b1; b2; b3; b4; b5] => [[b0; b1; b2; b3; b4; b5]]
      | [b0; b1; b2; b3; b4; b5; b6] => [[b0; b1; b2; b3; b4; b5; b6]]
      | b0::b1::b2::b3::b4::b5::b6::v7::rest => [b0; b1; b2; b3; b4; b5; b6; v7]::ByteList rest -/
def ByteList (l : List Prop) : List (List Prop) :=
  match l with
  | [] => []
  | b0 :: v3 =>
    match v3 with
    | [] => [[b0]]
    | b1 :: v8 =>
      match v8 with
      | [] => [[b0, b1]]
      | b2 :: v12 =>
        match v12 with
        | [] => [[b0, b1, b2]]
        | b3 :: v16 =>
          match v16 with
          | [] => [[b0, b1, b2, b3]]
          | b4 :: v20 =>
            match v20 with
            | [] => [[b0, b1, b2, b3, b4]]
            | b5 :: v24 =>
              match v24 with
              | [] => [[b0, b1, b2, b3, b4, b5]]
              | b6 :: v28 =>
                match v28 with
                | [] => [[b0, b1, b2, b3, b4, b5, b6]]
                | v7 :: rest => [b0, b1, b2, b3, b4, b5, b6, v7] :: ByteList rest

/- HOL4: ∀l. BigEndianReverse l = FLAT (REVERSE (ByteList l)) -/
def BigEndianReverse (l : List Prop) : List Prop := FLAT (REVERSE (ByteList l))

/- HOL4: ∀w n. Align (w,n) = n2w (n * (w2n w DIV n)) -/
def Align {N : Type} : word N × Nat → word N
  | (w, n) => n2w (n * (w2n w / n))

/- HOL4: ∀w n. Aligned (w,n) ⇔ w = Align (w,n) -/
def Aligned {N : Type} : word N × Nat → Prop
  | (w, n) => w = Align (w, n)

/- HOL4: ∀e. raise'exception e = (λstate. (ARB,if state.exception = NoException then state with exception := e else state)) -/
def raise'exception {α : Type} [Nonempty α] (e : exception) : arm8_state → α × arm8_state :=
  fun state =>
    (ARB, if arm8_state.exception state = exception.NoException then { state with exception := e } else state)

/- HOL4: ∀address size acctype iswrite.
    CheckAlignment (address,size,acctype,iswrite) =
    (λstate.
       if ¬Aligned (address,size) ∧ (acctype = AccType_ATOMIC ∨ acctype = AccType_ORDERED ∨ (SCTLR state).A) then
         SND (raise'exception ALIGNMENT_FAULT state)
       else state) -/
def CheckAlignment : word (Fin 64) × Nat × AccType × Prop → arm8_state → arm8_state
  | (address, size, acctype, iswrite) =>
    fun state =>
      if
          ¬Aligned (address, size) ∧
            (acctype = AccType.AccType_ATOMIC ∨ acctype = AccType.AccType_ORDERED ∨ SCTLRType.A (SCTLR state)) then
        Prod.snd (raise'exception exception.ALIGNMENT_FAULT state : Unit × arm8_state)
      else state

/- HOL4: ∀address size acctype.
    Mem (address,size,acctype) =
    (λstate.
       (let
          (r,s1) =
            (let
               s =
                 SND
                   (FOR (0,size − 1,(λi state. ((),w2v ((SND state).MEM (address + n2w i)) ⧺ FST state,SND state)))
                      ([],CheckAlignment (address,size,acctype,F) state))
             in
               (v2w (if BigEndian (SND s) then BigEndianReverse (FST s) else FST s),s))
        in
          (r,SND s1))) -/
def Mem {N : Type} : word (Fin 64) × Nat × AccType → arm8_state → word N × arm8_state
  | (address, size, acctype) =>
    fun state =>
      let (r, s1) :=
        let s :=
          Prod.snd
            (FOR
              (0, size - 1, fun i state =>
                (PUnit.unit, APPEND (w2v (arm8_state.MEM (Prod.snd state) (word_add address (n2w i)))) (Prod.fst state),
                  Prod.snd state))
              ([], CheckAlignment (address, size, acctype, False) state));
        (v2w (if BigEndian (Prod.snd s) then BigEndianReverse (Prod.fst s) else Prod.fst s), s);
      (r, Prod.snd s1)

/- HOL4: ∀state. Fetch state = Mem (state.PC,4,AccType_IFETCH) state -/
def Fetch (state : arm8_state) : word (Fin 32) × arm8_state :=
  Mem (arm8_state.PC state, 4, AccType.AccType_IFETCH) state

/- HOL4: ∀x y carry_in.
    AddWithCarry (x,y,carry_in) =
    (let
       unsigned_sum = w2n x + w2n y + if carry_in then 1 else 0;
       result = n2w unsigned_sum
     in
       (result,word_msb result,result = 0w,w2n result ≠ unsigned_sum,
        w2i result ≠ w2i x + w2i y + if carry_in then 1 else 0)) -/
def AddWithCarry {N : Type} : word N × word N × Prop → word N × Prop × Prop × Prop × Prop
  | (x, y, carry_in) =>
    let unsigned_sum := w2n x + w2n y + if carry_in then 1 else 0;
    let result := n2w unsigned_sum;
    (result, word_msb result, result = n2w 0, ¬w2n result = unsigned_sum,
      ¬w2i result = w2i x + w2i y + if carry_in then int_of_num 1 else int_of_num 0)

/- HOL4: ∀setflags n z c v.
    SetTheFlags (setflags,n,z,c,v) =
    (λstate.
       if setflags then
         (let
            s = state with PSTATE := state.PSTATE with N := n;
            s = s with PSTATE := s.PSTATE with Z := z;
            s = s with PSTATE := s.PSTATE with C := c
          in
            s with PSTATE := s.PSTATE with V := v)
       else state) -/
def SetTheFlags : Prop × Prop × Prop × Prop × Prop → arm8_state → arm8_state
  | (setflags, n, z, c, v) =>
    fun state =>
      if setflags then
        let s := { state with PSTATE := { arm8_state.PSTATE state with N := n } };
        let s := { s with PSTATE := { arm8_state.PSTATE s with Z := z } };
        let s := { s with PSTATE := { arm8_state.PSTATE s with C := c } };
        { s with PSTATE := { arm8_state.PSTATE s with V := v } }
      else state

/- HOL4: ∀n. X n = (λstate. if n = 31w then 0w else w2w (state.REG n)) -/
def X {N : Type} (n : word (Fin 5)) : arm8_state → word N :=
  fun state => if n = n2w 31 then n2w 0 else w2w (arm8_state.REG state n)

/- HOL4: ∀value n. write'X (value,n) = (λstate. if n ≠ 31w then state with REG := state.REG⦇n ↦ w2w value⦈ else state) -/
def write'X {N : Type} : word N × word (Fin 5) → arm8_state → arm8_state
  | (value, n) =>
    fun state => if ¬n = n2w 31 then { state with REG := UPDATE n (w2w value) (arm8_state.REG state) } else state

/- HOL4: ∀sf sub_op setflags m n d.
    dfn'AddSubCarry (sf,sub_op,setflags,m,n,d) =
    (λstate.
       (let
          v0 = X m state;
          (result,nzcv) = AddWithCarry (X n state,if sub_op then ¬v0 else v0,state.PSTATE.C)
        in
          write'X (result,d) (SetTheFlags (setflags,nzcv) state))) -/
def dfn'AddSubCarry {N : Type} : word N × Prop × Prop × word (Fin 5) × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (sf, sub_op, setflags, m, n, d) =>
    fun state =>
      let v0 := (X m state : word N);
      let (result, nzcv) :=
        (AddWithCarry (X n state, if sub_op then word_1comp v0 else v0, ProcState.C (arm8_state.PSTATE state)) :
          word N × Prop × Prop × Prop × Prop);
      write'X (result, d) (SetTheFlags (setflags, nzcv) state)

/- HOL4: ∀l unsigned. Extend (l,unsigned) = if unsigned ∨ ¬HD l then v2w l else v2w (PAD_LEFT T (word_len 0w) l) -/
def Extend {N : Type} : List Prop × Prop → word N
  | (l, unsigned) => if unsigned ∨ ¬HD l then v2w l else v2w (PAD_LEFT True (word_len (n2w 0 : word N)) l)

/- HOL4: ∀value ty sh.
    ExtendValue (value,ty,sh) =
    (let
       (unsigned,len) =
         case ty of
           ExtendType_UXTB => (T,8)
         | ExtendType_UXTH => (T,16)
         | ExtendType_UXTW => (T,32)
         | ExtendType_UXTX => (T,64)
         | ExtendType_SXTB => (F,8)
         | ExtendType_SXTH => (F,16)
         | ExtendType_SXTW => (F,32)
         | ExtendType_SXTX => (F,64)
     in
       Extend (shiftl (field (MIN len (word_len 0w − sh) − 1) 0 (w2v value)) sh,unsigned)) -/
def ExtendValue {N : Type} : word N × ExtendType × Nat → word N
  | (value, ty, sh) =>
    let (unsigned, len) :=
      match ty with
      | .ExtendType_UXTB => ((True, 8) : Prop × Nat)
      | .ExtendType_UXTH => ((True, 16) : Prop × Nat)
      | .ExtendType_UXTW => ((True, 32) : Prop × Nat)
      | .ExtendType_UXTX => ((True, 64) : Prop × Nat)
      | .ExtendType_SXTB => ((False, 8) : Prop × Nat)
      | .ExtendType_SXTH => ((False, 16) : Prop × Nat)
      | .ExtendType_SXTW => ((False, 32) : Prop × Nat)
      | .ExtendType_SXTX => ((False, 64) : Prop × Nat);
    Extend (shiftl (field (MIN len (word_len (n2w 0 : word N) - sh) - (1 : Nat)) 0 (w2v value)) sh, unsigned)

/- HOL4: ∀reg ty sh. ExtendReg (reg,ty,sh) = (λstate. ExtendValue (X reg state,ty,sh)) -/
def ExtendReg {N : Type} : word (Fin 5) × ExtendType × Nat → arm8_state → word N
  | (reg, ty, sh) => fun state => ExtendValue (X reg state, ty, sh)

/- HOL4: ∀state.
    SP state =
    w2w
      (if (¬state.PSTATE.SPS) then state.SP_EL0
       else
         (case state.PSTATE.EL of
            0w => state.SP_EL0
          | 1w => state.SP_EL1
          | 2w => state.SP_EL2
          | 3w => state.SP_EL3
          | v => ARB)) -/
def SP {N : Type} (state : arm8_state) : word N :=
  w2w
    (if ¬ProcState.SPS (arm8_state.PSTATE state) then arm8_state.SP_EL0 state
    else
      if ProcState.EL (arm8_state.PSTATE state) = n2w 0 then arm8_state.SP_EL0 state
      else
        if ProcState.EL (arm8_state.PSTATE state) = n2w 1 then arm8_state.SP_EL1 state
        else
          if ProcState.EL (arm8_state.PSTATE state) = n2w 2 then arm8_state.SP_EL2 state
          else if ProcState.EL (arm8_state.PSTATE state) = n2w 3 then arm8_state.SP_EL3 state else ARB)

/- HOL4: ∀value.
    write'SP value =
    (λstate.
       (let
          v = w2w value
        in
          if ¬state.PSTATE.SPS then state with SP_EL0 := v
          else
            case state.PSTATE.EL of
              0w => state with SP_EL0 := v
            | 1w => state with SP_EL1 := v
            | 2w => state with SP_EL2 := v
            | 3w => state with SP_EL3 := v
            | v1 => ARB)) -/
def write'SP {N : Type} (value : word N) : arm8_state → arm8_state :=
  fun state =>
    let v := w2w value;
    if ¬ProcState.SPS (arm8_state.PSTATE state) then { state with SP_EL0 := v }
    else
      if ProcState.EL (arm8_state.PSTATE state) = n2w 0 then { state with SP_EL0 := v }
      else
        if ProcState.EL (arm8_state.PSTATE state) = n2w 1 then { state with SP_EL1 := v }
        else
          if ProcState.EL (arm8_state.PSTATE state) = n2w 2 then { state with SP_EL2 := v }
          else if ProcState.EL (arm8_state.PSTATE state) = n2w 3 then { state with SP_EL3 := v } else ARB

/- HOL4: ∀sf sub_op setflags m extend_type imm3 n d.
    dfn'AddSubExtendRegister (sf,sub_op,setflags,m,extend_type,imm3,n,d) =
    (λstate.
       (let
          v0 = ExtendReg (m,extend_type,w2n imm3) state;
          (operand2,carry_in) = if sub_op then (¬v0,T) else (v0,F);
          (result,nzcv) = AddWithCarry (if n = 31w then SP state else X n state,operand2,carry_in);
          s = SetTheFlags (setflags,nzcv) state
        in
          if d = 31w ∧ ¬setflags then write'SP result s else write'X (result,d) s)) -/
def dfn'AddSubExtendRegister {N : Type} : word N × Prop × Prop × word (Fin 5) × ExtendType × word (Fin 3) × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (sf, sub_op, setflags, m, extend_type, imm3, n, d) =>
    fun state =>
      let v0 := (ExtendReg (m, extend_type, w2n imm3) state : word N);
      let (operand2, carry_in) := if sub_op then (word_1comp v0, True) else (v0, False);
      let (result, nzcv) :=
        (AddWithCarry (if n = n2w 31 then SP state else X n state, operand2, carry_in) :
          word N × Prop × Prop × Prop × Prop);
      let s := SetTheFlags (setflags, nzcv) state;
      if d = n2w 31 ∧ ¬setflags then write'SP result s else write'X (result, d) s

/- HOL4: ∀sf sub_op setflags imm n d.
    dfn'AddSubImmediate (sf,sub_op,setflags,imm,n,d) =
    (λstate.
       (let
          (operand2,carry_in) = if sub_op then (¬imm,T) else (imm,F);
          (result,nzcv) = AddWithCarry (if n = 31w then SP state else X n state,operand2,carry_in);
          s = SetTheFlags (setflags,nzcv) state
        in
          if d = 31w ∧ ¬setflags then write'SP result s else write'X (result,d) s)) -/
def dfn'AddSubImmediate {N : Type} : word N × Prop × Prop × word N × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (sf, sub_op, setflags, imm, n, d) =>
    fun state =>
      let (operand2, carry_in) := if sub_op then (word_1comp imm, True) else (imm, False);
      let (result, nzcv) := AddWithCarry (if n = n2w 31 then SP state else X n state, operand2, carry_in);
      let s := SetTheFlags (setflags, nzcv) state;
      if d = n2w 31 ∧ ¬setflags then write'SP result s else write'X (result, d) s

/- HOL4: ∀value ty amount.
    ShiftValue (value,ty,amount) =
    case ty of
      ShiftType_LSL => value ≪ amount
    | ShiftType_LSR => value ⋙ amount
    | ShiftType_ASR => value ≫ amount
    | ShiftType_ROR => value ⇄ amount -/
def ShiftValue {N : Type} : word N × ShiftType × Nat → word N
  | (value, ty, amount) =>
    match ty with
    | .ShiftType_LSL => word_lsl value amount
    | .ShiftType_LSR => word_lsr value amount
    | .ShiftType_ASR => word_asr value amount
    | .ShiftType_ROR => word_ror value amount

/- HOL4: ∀reg ty amount. ShiftReg (reg,ty,amount) = (λstate. ShiftValue (X reg state,ty,amount)) -/
def ShiftReg {N : Type} : word (Fin 5) × ShiftType × Nat → arm8_state → word N
  | (reg, ty, amount) => fun state => ShiftValue (X reg state, ty, amount)

/- HOL4: ∀sf sub_op setflags shift_type m imm n d.
    dfn'AddSubShiftedRegister (sf,sub_op,setflags,shift_type,m,imm,n,d) =
    (λstate.
       (let
          v0 = ShiftReg (m,shift_type,w2n imm) state;
          (operand2,carry_in) = if sub_op then (¬v0,T) else (v0,F);
          (result,nzcv) = AddWithCarry (X n state,operand2,carry_in)
        in
          write'X (result,d) (SetTheFlags (setflags,nzcv) state))) -/
def dfn'AddSubShiftedRegister {N : Type} : word N × Prop × Prop × ShiftType × word (Fin 5) × word (Fin 6) × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (sf, sub_op, setflags, shift_type, m, imm, n, d) =>
    fun state =>
      let v0 := (ShiftReg (m, shift_type, w2n imm) state : word N);
      let (operand2, carry_in) := if sub_op then (word_1comp v0, True) else (v0, False);
      let (result, nzcv) := (AddWithCarry (X n state, operand2, carry_in) : word N × Prop × Prop × Prop × Prop);
      write'X (result, d) (SetTheFlags (setflags, nzcv) state)

/- HOL4: ∀page imm d.
    dfn'Address (page,imm,d) =
    (λstate. (let v = state.PC in write'X ((if page then bit_field_insert 11 0 0w v else v) + imm,d) state)) -/
def dfn'Address : Prop × word (Fin 64) × word (Fin 5) → arm8_state → arm8_state
  | (page, imm, d) =>
    fun state =>
      let v := arm8_state.PC state;
      write'X (word_add (if page then bit_field_insert 11 0 (n2w 0 : word (Fin 12)) v else v) imm, d) state

/- HOL4: ∀sf inzero extend wmask tmask R S n d.
    dfn'BitfieldMove (sf,inzero,extend,wmask,tmask,R,S,n,d) =
    (λstate.
       (let
          v = if inzero then 0w else X d state;
          v0 = X n state
        in
          write'X
            ((if extend then Replicate [word_bit S v0] else v) && ¬tmask ‖ (v && ¬wmask ‖ v0 ⇄ R && wmask) && tmask,d)
            state)) -/
def dfn'BitfieldMove {N : Type} : word N × Prop × Prop × word N × word N × Nat × Nat × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (sf, inzero, extend, wmask, tmask, R, S, n, d) =>
    fun state =>
      let v := if inzero then n2w 0 else X d state;
      let v0 := X n state;
      write'X
        (word_or (word_and (if extend then Replicate [word_bit S v0] else v) (word_1comp tmask))
            (word_and (word_or (word_and v (word_1comp wmask)) (word_and (word_ror v0 R) wmask)) tmask),
          d)
        state

/- HOL4: ∀branch_type. Hint_Branch branch_type = (λstate. state with branch_hint := SOME branch_type) -/
def Hint_Branch (branch_type : BranchType) : arm8_state → arm8_state :=
  fun state => { state with branch_hint := some branch_type }

/- HOL4: ∀target0 branch_type.
    BranchTo (target0,branch_type) =
    (λstate.
       (let
          s1 = Hint_Branch branch_type state;
          s =
            case s1.PSTATE.EL of
              0w =>
                (let
                   s0 = if word_bit 55 target0 ∧ s1.TCR_EL1.TBI1 then bit_field_insert 63 56 255w target0 else target0
                 in
                   (if ¬word_bit 55 s0 ∧ s1.TCR_EL1.TBI0 then bit_field_insert 63 56 0w s0 else s0,s1))
            | 1w =>
              (let
                 s0 = if word_bit 55 target0 ∧ s1.TCR_EL1.TBI1 then bit_field_insert 63 56 255w target0 else target0
               in
                 (if ¬word_bit 55 s0 ∧ s1.TCR_EL1.TBI0 then bit_field_insert 63 56 0w s0 else s0,s1))
            | 2w => (if s1.TCR_EL2.TBI then bit_field_insert 63 56 0w target0 else target0,s1)
            | 3w => (if s1.TCR_EL3.TBI then bit_field_insert 63 56 0w target0 else target0,s1)
            | v => ARB
        in
          SND s with PC := FST s)) -/
def BranchTo : word (Fin 64) × BranchType → arm8_state → arm8_state
  | (target0, branch_type) =>
    fun state =>
      let s1 := Hint_Branch branch_type state;
      let s :=
        if ProcState.EL (arm8_state.PSTATE s1) = n2w 0 then
          let s0 :=
            if word_bit 55 target0 ∧ TCR_EL1.TBI1 (arm8_state.TCR_EL1 s1) then
              bit_field_insert 63 56 (n2w 255 : word (Fin 8)) target0
            else target0;
          (if ¬word_bit 55 s0 ∧ TCR_EL1.TBI0 (arm8_state.TCR_EL1 s1) then bit_field_insert 63 56 (n2w 0 : word (Fin 8)) s0
            else s0,
            s1)
        else
          if ProcState.EL (arm8_state.PSTATE s1) = n2w 1 then
            let s0 :=
              if word_bit 55 target0 ∧ TCR_EL1.TBI1 (arm8_state.TCR_EL1 s1) then
                bit_field_insert 63 56 (n2w 255 : word (Fin 8)) target0
              else target0;
            (if ¬word_bit 55 s0 ∧ TCR_EL1.TBI0 (arm8_state.TCR_EL1 s1) then
                bit_field_insert 63 56 (n2w 0 : word (Fin 8)) s0
              else s0,
              s1)
          else
            if ProcState.EL (arm8_state.PSTATE s1) = n2w 2 then
              (if TCR_EL2_EL3.TBI (arm8_state.TCR_EL2 s1) then bit_field_insert 63 56 (n2w 0 : word (Fin 8)) target0
                else target0,
                s1)
            else
              if ProcState.EL (arm8_state.PSTATE s1) = n2w 3 then
                (if TCR_EL2_EL3.TBI (arm8_state.TCR_EL3 s1) then bit_field_insert 63 56 (n2w 0 : word (Fin 8)) target0
                  else target0,
                  s1)
              else ARB;
      { Prod.snd s with PC := Prod.fst s }

/- HOL4: ∀cond N Z C V.
    ConditionTest (cond,N,Z,C,V) ⇔
    (let
       result =
         case (3 >< 1) cond of
           0w => Z
         | 1w => C
         | 2w => N
         | 3w => V
         | 4w => C ∧ ¬Z
         | 5w => N ⇔ V
         | 6w => (N ⇔ V) ∧ ¬Z
         | 7w => T
         | v => ARB
     in
       if word_bit 0 cond ∧ cond ≠ 15w then ¬result else result) -/
def ConditionTest : word (Fin 4) × Prop × Prop × Prop × Prop → Prop
  | (cond, N, Z, C, V) =>
    let result :=
      if (word_extract 3 1 cond : word (Fin 3)) = n2w 0 then Z
      else
        if (word_extract 3 1 cond : word (Fin 3)) = n2w 1 then C
        else
          if (word_extract 3 1 cond : word (Fin 3)) = n2w 2 then N
          else
            if (word_extract 3 1 cond : word (Fin 3)) = n2w 3 then V
            else
              if (word_extract 3 1 cond : word (Fin 3)) = n2w 4 then C ∧ ¬Z
              else
                if (word_extract 3 1 cond : word (Fin 3)) = n2w 5 then N = V
                else
                  if (word_extract 3 1 cond : word (Fin 3)) = n2w 6 then N = V ∧ ¬Z
                  else if (word_extract 3 1 cond : word (Fin 3)) = n2w 7 then True else ARB;
    if word_bit 0 cond ∧ ¬cond = n2w 15 then ¬result else result

/- HOL4: ∀cond.
    ConditionHolds cond = (λstate. ConditionTest (cond,state.PSTATE.N,state.PSTATE.Z,state.PSTATE.C,state.PSTATE.V)) -/
def ConditionHolds (cond : word (Fin 4)) : arm8_state → Prop :=
  fun state =>
    ConditionTest
      (cond, ProcState.N (arm8_state.PSTATE state), ProcState.Z (arm8_state.PSTATE state),
        ProcState.C (arm8_state.PSTATE state), ProcState.V (arm8_state.PSTATE state))

/- HOL4: ∀offset cond.
    dfn'BranchConditional (offset,cond) =
    (λstate. if ConditionHolds cond state then BranchTo (state.PC + offset,BranchType_JMP) state else state) -/
def dfn'BranchConditional : word (Fin 64) × word (Fin 4) → arm8_state → arm8_state
  | (offset, cond) =>
    fun state =>
      if ConditionHolds cond state then BranchTo (word_add (arm8_state.PC state) offset, BranchType.BranchType_JMP) state
      else state

/- HOL4: ∀offset branch_type.
    dfn'BranchImmediate (offset,branch_type) =
    (λstate.
       (let
          s = if branch_type = BranchType_CALL then write'X (state.PC + 4w,30w) state else state
        in
          BranchTo (s.PC + offset,branch_type) s)) -/
def dfn'BranchImmediate : word (Fin 64) × BranchType → arm8_state → arm8_state
  | (offset, branch_type) =>
    fun state =>
      let s :=
        if branch_type = BranchType.BranchType_CALL then write'X (word_add (arm8_state.PC state) (n2w 4), n2w 30) state
        else state;
      BranchTo (word_add (arm8_state.PC s) offset, branch_type) s

/- HOL4: ∀n branch_type.
    dfn'BranchRegister (n,branch_type) =
    (λstate.
       BranchTo (X n state,branch_type)
         (if branch_type = BranchType_CALL then write'X (state.PC + 4w,30w) state else state)) -/
def dfn'BranchRegister : word (Fin 5) × BranchType → arm8_state → arm8_state
  | (n, branch_type) =>
    fun state =>
      BranchTo (X n state, branch_type)
        (if branch_type = BranchType.BranchType_CALL then write'X (word_add (arm8_state.PC state) (n2w 4), n2w 30) state
        else state)

/- HOL4: ∀imm. dfn'Breakpoint imm = (λstate. SND (raise'exception (UNDEFINED_FAULT "Breakpoint") state)) -/
def dfn'Breakpoint (imm : word (Fin 16)) : arm8_state → arm8_state :=
  fun state => Prod.snd (raise'exception (exception.UNDEFINED_FAULT (lit "Breakpoint")) state : Unit × arm8_state)

/- HOL4: ∀poly i data.
    Poly32Mod2_loop (i,data,poly) =
    if i < 32 then data
    else
      Poly32Mod2_loop
        (i − 1,
         if testbit i data then field (LENGTH data − 1) i data ⧺ bxor (field (i − 1) 0 data) (PAD_RIGHT F i poly)
         else data,poly) -/
def Poly32Mod2_loop : Nat × List Prop × List Prop → List Prop
  | (i, data, poly) =>
    if i < 32 then data
    else
      Poly32Mod2_loop
        (i - (1 : Nat),
          if testbit i data then
            APPEND (field (LENGTH data - (1 : Nat)) i data) (bxor (field (i - (1 : Nat)) 0 data) (PAD_RIGHT False i poly))
          else data,
          poly)
  termination_by x => sizeOf x.1
  decreasing_by all_goals hol_decreasing

/- HOL4: ∀data poly. Poly32Mod2 (data,poly) = v2w (field 31 0 (Poly32Mod2_loop (LENGTH data − 1,data,w2v poly))) -/
def Poly32Mod2 : List Prop × word (Fin 32) → word (Fin 32)
  | (data, poly) => v2w (field 31 0 (Poly32Mod2_loop (LENGTH data - 1, data, w2v poly)))

/- HOL4: ∀n. Zeros n = PAD_LEFT F n [] -/
def Zeros (n : Nat) : List Prop := PAD_LEFT False n []

/- HOL4: ∀sz crc32c m n d.
    dfn'CRC (sz,crc32c,m,n,d) =
    (λstate.
       write'X
         (word_reverse
            (Poly32Mod2
               (bxor (REVERSE (w2v (X n state)) ⧺ Zeros (word_len 0w)) (REVERSE (w2v (X m state)) ⧺ Zeros 32),
                if crc32c then 0x1EDC6F41w else 0x4C11DB7w)),d) state) -/
def dfn'CRC {N : Type} : word N × Prop × word (Fin 5) × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (sz, crc32c, m, n, d) =>
    fun state =>
      write'X
        (word_reverse
            (Poly32Mod2
              (bxor (APPEND (REVERSE (w2v (X n state : word (Fin 32)))) (Zeros (word_len (n2w 0 : word N))))
                  (APPEND (REVERSE (w2v (X m state : word N))) (Zeros 32)),
                if crc32c then n2w 517762881 else n2w 79764919)),
          d)
        state

/- HOL4: ∀imm. dfn'ClearExclusive imm = (λstate. SND (raise'exception (UNDEFINED_FAULT "ClearExclusive") state)) -/
def dfn'ClearExclusive (imm : word (Fin 4)) : arm8_state → arm8_state :=
  fun state => Prod.snd (raise'exception (exception.UNDEFINED_FAULT (lit "ClearExclusive")) state : Unit × arm8_state)

/- HOL4: ∀sf iszero offset t.
    dfn'CompareAndBranch (sf,iszero,offset,t) =
    (λstate. if X t state = 0w ⇔ iszero then BranchTo (state.PC + offset,BranchType_JMP) state else state) -/
def dfn'CompareAndBranch {N : Type} : word N × Prop × word (Fin 64) × word (Fin 5) → arm8_state → arm8_state
  | (sf, iszero, offset, t) =>
    fun state =>
      if ((X t state : word N) = n2w 0) = iszero then
        BranchTo (word_add (arm8_state.PC state) offset, BranchType.BranchType_JMP) state
      else state

/- HOL4: ∀sf sub_op imm cond nzcv n.
    dfn'ConditionalCompareImmediate (sf,sub_op,imm,cond,nzcv,n) =
    (λstate.
       if ConditionHolds cond state then
         (let
            (operand2,carry_in) = if sub_op then (¬imm,T) else (imm,F);
            (_,flags) = AddWithCarry (X n state,operand2,carry_in)
          in
            SetTheFlags (T,flags) state)
       else SetTheFlags (T,nzcv) state) -/
def dfn'ConditionalCompareImmediate {N : Type} : word N × Prop × word N × word (Fin 4) × (Prop × Prop × Prop × Prop) × word (Fin 5) → arm8_state → arm8_state
  | (sf, sub_op, imm, cond, nzcv, n) =>
    fun state =>
      if ConditionHolds cond state then
        let (operand2, carry_in) := if sub_op then (word_1comp imm, True) else (imm, False);
        let (_, flags) := AddWithCarry (X n state, operand2, carry_in);
        SetTheFlags (True, flags) state
      else SetTheFlags (True, nzcv) state

/- HOL4: ∀sf sub_op cond nzcv m n.
    dfn'ConditionalCompareRegister (sf,sub_op,cond,nzcv,m,n) =
    (λstate.
       (let
          v0 = X m state
        in
          if ConditionHolds cond state then
            (let
               (operand2,carry_in) = if sub_op then (¬v0,T) else (v0,F);
               (_,flags) = AddWithCarry (X n state,operand2,carry_in)
             in
               SetTheFlags (T,flags) state)
          else SetTheFlags (T,nzcv) state)) -/
def dfn'ConditionalCompareRegister {N : Type} : word N × Prop × word (Fin 4) × (Prop × Prop × Prop × Prop) × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (sf, sub_op, cond, nzcv, m, n) =>
    fun state =>
      let v0 := (X m state : word N);
      if ConditionHolds cond state then
        let (operand2, carry_in) := if sub_op then (word_1comp v0, True) else (v0, False);
        let (_, flags) := (AddWithCarry (X n state, operand2, carry_in) : word N × Prop × Prop × Prop × Prop);
        SetTheFlags (True, flags) state
      else SetTheFlags (True, nzcv) state

/- HOL4: ∀sf else_inv else_inc cond m n d.
    dfn'ConditionalSelect (sf,else_inv,else_inc,cond,m,n,d) =
    (λstate.
       (let
          s =
            if ConditionHolds cond state then (X n state,state)
            else (let s3 = X m state; s0 = if else_inv then ¬s3 else s3 in (if else_inc then s0 + 1w else s0,state))
        in
          write'X (FST s,d) (SND s))) -/
def dfn'ConditionalSelect {N : Type} : word N × Prop × Prop × word (Fin 4) × word (Fin 5) × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (sf, else_inv, else_inc, cond, m, n, d) =>
    fun state =>
      let s :=
        if ConditionHolds cond state then (X n state, state)
        else
          let s3 := (X m state : word N);
          let s0 := if else_inv then word_1comp s3 else s3;
          (if else_inc then word_add s0 (n2w 1) else s0, state);
      write'X (Prod.fst s, d) (Prod.snd s)

/- HOL4: ∀w. CountLeadingZeroBits w = Num (&word_len 0w − 1 − HighestSetBit w) -/
def CountLeadingZeroBits {N : Type} (w : word N) : Nat :=
  Num (int_of_num (word_len (n2w 0 : word N)) - int_of_num 1 - HighestSetBit w)

/- HOL4: ∀w. CountLeadingSignBits w = CountLeadingZeroBits (w ⋙ 1 ⊕ w && ¬(1w ⇄ 1)) − 1 -/
def CountLeadingSignBits {N : Type} (w : word N) : Nat :=
  CountLeadingZeroBits (word_xor (word_lsr w 1) (word_and w (word_1comp (word_ror (n2w 1) 1)))) - 1

/- HOL4: ∀sf count_clz n d.
    dfn'CountLeading (sf,count_clz,n,d) =
    (λstate.
       (let
          v = X n state
        in
          write'X (n2w (if count_clz then CountLeadingZeroBits v else CountLeadingSignBits v),d) state)) -/
def dfn'CountLeading {N : Type} : word N × Prop × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (sf, count_clz, n, d) =>
    fun state =>
      let v := (X n state : word N);
      write'X ((n2w (if count_clz then CountLeadingZeroBits v else CountLeadingSignBits v), d) : word N × word (Fin 5))
        state

/- HOL4: ∀state. dfn'DebugRestore state = SND (raise'exception (UNDEFINED_FAULT "DebugRestore") state) -/
def dfn'DebugRestore (state : arm8_state) : arm8_state :=
  Prod.snd (raise'exception (exception.UNDEFINED_FAULT (lit "DebugRestore")) state : Unit × arm8_state)

/- HOL4: ∀target_level. dfn'DebugSwitch target_level = (λstate. SND (raise'exception (UNDEFINED_FAULT "DebugSwitch") state)) -/
def dfn'DebugSwitch (target_level : word (Fin 2)) : arm8_state → arm8_state :=
  fun state => Prod.snd (raise'exception (exception.UNDEFINED_FAULT (lit "DebugSwitch")) state : Unit × arm8_state)

/- HOL4: ∀sf unsigned m n d.
    dfn'Division (sf,unsigned,m,n,d) =
    (λstate.
       (let
          v = X n state;
          v0 = X m state
        in
          write'X (if v0 = 0w then 0w else if unsigned then v // v0 else v / v0,d) state)) -/
def dfn'Division {N : Type} : word N × Prop × word (Fin 5) × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (sf, unsigned, m, n, d) =>
    fun state =>
      let v := (X n state : word N);
      let v0 := (X m state : word N);
      write'X (if v0 = n2w 0 then n2w 0 else if unsigned then word_div v v0 else word_quot v v0, d) state

/- HOL4: ∀state. dfn'ExceptionReturn state = SND (raise'exception (UNDEFINED_FAULT "ExceptionReturn") state) -/
def dfn'ExceptionReturn (state : arm8_state) : arm8_state :=
  Prod.snd (raise'exception (exception.UNDEFINED_FAULT (lit "ExceptionReturn")) state : Unit × arm8_state)

/- HOL4: ∀sf imms m n d.
    dfn'ExtractRegister (sf,imms,m,n,d) =
    (λstate. write'X (v2w (shiftr (w2v (X n state) ⧺ w2v (X m state)) (w2n imms)),d) state) -/
def dfn'ExtractRegister {N : Type} : word N × word (Fin 6) × word (Fin 5) × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (sf, imms, m, n, d) =>
    fun state =>
      write'X
        ((v2w (shiftr (APPEND (w2v (X n state : word N)) (w2v (X m state : word N))) (w2n imms)), d) :
          word N × word (Fin 5))
        state

/- HOL4: ∀state.
    CheckFP state =
    if state.FPCR && ¬0xC00000w ≠ 0w then SND (raise'exception (UNDEFINED_FAULT "Unsupported FPCR controls") state)
    else state -/
def CheckFP (state : arm8_state) : arm8_state :=
  if ¬word_and (arm8_state.FPCR state) (word_1comp (n2w 12582912)) = n2w 0 then
    Prod.snd (raise'exception (exception.UNDEFINED_FAULT (lit "Unsupported FPCR controls")) state : Unit × arm8_state)
  else state

/- HOL4: ∀n. D n = (λstate. state.FP_REG n) -/
def D (n : word (Fin 5)) : arm8_state → word (Fin 64) := fun state => arm8_state.FP_REG state n

/- HOL4: ∀value n. write'D (value,n) = (λstate. state with FP_REG := state.FP_REG⦇n ↦ value⦈) -/
def write'D : word (Fin 64) × word (Fin 5) → arm8_state → arm8_state
  | (value, n) => fun state => { state with FP_REG := UPDATE n value (arm8_state.FP_REG state) }

/- HOL4: ∀n d. dfn'FAbs (n,d) = (λstate. (let (v,s) = (let s = CheckFP state in (D n s,s)) in write'D (fp64_abs v,d) s)) -/
def dfn'FAbs : word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (n, d) =>
    fun state =>
      let (v, s) :=
        let s := CheckFP state;
        (D n s, s);
      write'D (fp64_abs v, d) s

/- HOL4: ∀result a b c.
    FPNaNResult (result,a,b,c) =
    if ¬fp64_isNan result then result
    else if fp64_isSignallingNan a then a ‖ 0x8000000000000w
    else if fp64_isSignallingNan b then b ‖ 0x8000000000000w
    else if fp64_isSignallingNan c then c ‖ 0x8000000000000w
    else if fp64_isNan a then a
    else if fp64_isNan b then b
    else if fp64_isNan c then c
    else 0x7FF8000000000000w -/
def FPNaNResult : word (Fin 64) × word (Fin 64) × word (Fin 64) × word (Fin 64) → word (Fin 64)
  | (result, a, b, c) =>
    if ¬fp64_isNan result then result
    else
      if fp64_isSignallingNan a then word_or a (n2w 2251799813685248)
      else
        if fp64_isSignallingNan b then word_or b (n2w 2251799813685248)
        else
          if fp64_isSignallingNan c then word_or c (n2w 2251799813685248)
          else if fp64_isNan a then a else if fp64_isNan b then b else if fp64_isNan c then c else n2w 9221120237041090560

/- HOL4: ∀state.
    FPRoundingMode state =
    case (23 >< 22) state.FPCR of
      0w => roundTiesToEven
    | 1w => roundTowardPositive
    | 2w => roundTowardNegative
    | 3w => roundTowardZero
    | v => ARB -/
def FPRoundingMode (state : arm8_state) : rounding :=
  if (word_extract 23 22 (arm8_state.FPCR state) : word (Fin 2)) = n2w 0 then roundTiesToEven
  else
    if (word_extract 23 22 (arm8_state.FPCR state) : word (Fin 2)) = n2w 1 then roundTowardPositive
    else
      if (word_extract 23 22 (arm8_state.FPCR state) : word (Fin 2)) = n2w 2 then roundTowardNegative
      else if (word_extract 23 22 (arm8_state.FPCR state) : word (Fin 2)) = n2w 3 then roundTowardZero else ARB

/- HOL4: ∀flags.
    FPSetFlags flags =
    (λstate.
       state with
       FPSR :=
         state.FPSR ‖
         0w @@ v2w [flags.Precision] @@ v2w [flags.Underflow_BeforeRounding] @@ v2w [flags.Overflow] @@
         v2w [flags.DivideByZero] @@ v2w [flags.InvalidOp]) -/
def FPSetFlags (flags : HOL.flags) : arm8_state → arm8_state :=
  fun state =>
    { state with
      FPSR :=
        word_or (arm8_state.FPSR state)
          (word_concat (n2w 0 : word (Fin 27))
            (word_concat (v2w [HOL.flags.Precision flags] : word (Fin 1))
                (word_concat (v2w [HOL.flags.Underflow_BeforeRounding flags] : word (Fin 1))
                    (word_concat (v2w [HOL.flags.Overflow flags] : word (Fin 1))
                        (word_concat (v2w [HOL.flags.DivideByZero flags] : word (Fin 1))
                            (v2w [HOL.flags.InvalidOp flags] : word (Fin 1)) :
                          word (Fin 2)) :
                      word (Fin 3)) :
                  word (Fin 4)) :
              word (Fin 5))) }

/- HOL4: ∀m n d.
    dfn'FAdd (m,n,d) =
    (λstate.
       (let
          (v,s) = (let s = CheckFP state in (D n s,s));
          v0 = D m s;
          (flags,result) = fp64_add_with_flags (FPRoundingMode s) v v0
        in
          write'D (FPNaNResult (result,v,v0,v0),d) (FPSetFlags flags s))) -/
def dfn'FAdd : word (Fin 5) × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (m, n, d) =>
    fun state =>
      let (v, s) :=
        let s := CheckFP state;
        (D n s, s);
      let v0 := D m s;
      let (flags, result) := fp64_add_with_flags (FPRoundingMode s) v v0;
      write'D (FPNaNResult (result, v, v0, v0), d) (FPSetFlags flags s)

/- HOL4: ∀a b.
    FPCompare64 (a,b) =
    if fp64_isNan a ∨ fp64_isNan b then 3w else if fp64_equal a b then 6w else if fp64_lessThan a b then 8w else 2w -/
def FPCompare64 : word (Fin 64) × word (Fin 64) → word (Fin 4)
  | (a, b) =>
    if fp64_isNan a ∨ fp64_isNan b then n2w 3
    else if fp64_equal a b then n2w 6 else if fp64_lessThan a b then n2w 8 else n2w 2

/- HOL4: ∀n m.
    dfn'FCompare (n,m) =
    (λstate.
       (let
          (v,s) = (let s = CheckFP state in (D n s,s));
          v0 = D m s;
          nzcv = FPCompare64 (v,v0)
        in
          SetTheFlags (T,word_bit 3 nzcv,word_bit 2 nzcv,word_bit 1 nzcv,word_bit 0 nzcv)
            (s with
             FPSR :=
               bit_field_insert 0 0 (v2w [word_bit 0 s.FPSR ∨ fp64_isSignallingNan v ∨ fp64_isSignallingNan v0]) s.FPSR))) -/
def dfn'FCompare : word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (n, m) =>
    fun state =>
      let (v, s) :=
        let s := CheckFP state;
        (D n s, s);
      let v0 := D m s;
      let nzcv := FPCompare64 (v, v0);
      SetTheFlags (True, word_bit 3 nzcv, word_bit 2 nzcv, word_bit 1 nzcv, word_bit 0 nzcv)
        { s with
          FPSR :=
            bit_field_insert 0 0
              (v2w [word_bit 0 (arm8_state.FPSR s) ∨ fp64_isSignallingNan v ∨ fp64_isSignallingNan v0] : word (Fin 1))
              (arm8_state.FPSR s) }

/- HOL4: ∀m n d.
    dfn'FDiv (m,n,d) =
    (λstate.
       (let
          (v,s) = (let s = CheckFP state in (D n s,s));
          v0 = D m s;
          (flags,result) = fp64_div_with_flags (FPRoundingMode s) v v0
        in
          write'D (FPNaNResult (result,v,v0,v0),d) (FPSetFlags flags s))) -/
def dfn'FDiv : word (Fin 5) × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (m, n, d) =>
    fun state =>
      let (v, s) :=
        let s := CheckFP state;
        (D n s, s);
      let v0 := D m s;
      let (flags, result) := fp64_div_with_flags (FPRoundingMode s) v v0;
      write'D (FPNaNResult (result, v, v0, v0), d) (FPSetFlags flags s)

/- HOL4: ∀n d.
    dfn'FFromInt32 (n,d) =
    (λstate.
       (let
          (v,s) = (let s = CheckFP state in (X n s,s));
          v = w2i v
        in
          write'D (if v = 0 then 0w else int_to_fp64 (FPRoundingMode s) v,d) s)) -/
def dfn'FFromInt32 : word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (n, d) =>
    fun state =>
      let (v, s) :=
        let s := CheckFP state;
        ((X n s, s) : word (Fin 32) × arm8_state);
      let v := w2i v;
      write'D (if v = int_of_num 0 then n2w 0 else int_to_fp64 (FPRoundingMode s) v, d) s

/- HOL4: ∀m a n d.
    dfn'FMAdd (m,a,n,d) =
    (λstate.
       (let
          (v,s) = (let s = CheckFP state in (D n s,s));
          v0 = D m s;
          v1 = D a s;
          (flags,result) = fp64_mul_add_with_flags (FPRoundingMode s) v v0 v1;
          s = FPSetFlags flags s;
          invalid =
            (fp64_isNan v1 ∧ ¬fp64_isSignallingNan v1 ∧
             (fp64_abs v = fp64_posInf ∧ fp64_isZero v0 ∨ fp64_isZero v ∧ fp64_abs v0 = fp64_posInf))
        in
          write'D (if invalid then 0x7FF8000000000000w else FPNaNResult (result,v1,v,v0),d)
            (s with FPSR := bit_field_insert 0 0 (v2w [word_bit 0 s.FPSR ∨ invalid]) s.FPSR))) -/
def dfn'FMAdd : word (Fin 5) × word (Fin 5) × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (m, a, n, d) =>
    fun state =>
      let (v, s) :=
        let s := CheckFP state;
        (D n s, s);
      let v0 := D m s;
      let v1 := D a s;
      let (flags, result) := fp64_mul_add_with_flags (FPRoundingMode s) v v0 v1;
      let s := FPSetFlags flags s;
      let invalid :=
        fp64_isNan v1 ∧
          ¬fp64_isSignallingNan v1 ∧
            (fp64_abs v = fp64_posInf ∧ fp64_isZero v0 ∨ fp64_isZero v ∧ fp64_abs v0 = fp64_posInf);
      write'D (if invalid then n2w 9221120237041090560 else FPNaNResult (result, v1, v, v0), d)
        { s with
          FPSR :=
            bit_field_insert 0 0 (v2w [word_bit 0 (arm8_state.FPSR s) ∨ invalid] : word (Fin 1)) (arm8_state.FPSR s) }

/- HOL4: ∀n d. dfn'FMov (n,d) = (λstate. (let (v,s) = (let s = CheckFP state in (D n s,s)) in write'D (v,d) s)) -/
def dfn'FMov : word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (n, d) =>
    fun state =>
      let (v, s) :=
        let s := CheckFP state;
        (D n s, s);
      write'D (v, d) s

/- HOL4: ∀sf n d.
    dfn'FMovFromGeneral (sf,n,d) = (λstate. (let (v,s) = (let s = CheckFP state in (X n s,s)) in write'D (w2w v,d) s)) -/
def dfn'FMovFromGeneral {N : Type} : word N × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (sf, n, d) =>
    fun state =>
      let (v, s) :=
        let s := CheckFP state;
        ((X n s, s) : word N × arm8_state);
      write'D (w2w v, d) s

/- HOL4: ∀sf n d.
    dfn'FMovToGeneral (sf,n,d) = (λstate. (let (v,s) = (let s = CheckFP state in (D n s,s)) in write'X (w2w v,d) s)) -/
def dfn'FMovToGeneral {N : Type} : word N × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (sf, n, d) =>
    fun state =>
      let (v, s) :=
        let s := CheckFP state;
        (D n s, s);
      write'X ((w2w v, d) : word N × word (Fin 5)) s

/- HOL4: ∀m n d.
    dfn'FMul (m,n,d) =
    (λstate.
       (let
          (v,s) = (let s = CheckFP state in (D n s,s));
          v0 = D m s;
          (flags,result) = fp64_mul_with_flags (FPRoundingMode s) v v0
        in
          write'D (FPNaNResult (result,v,v0,v0),d) (FPSetFlags flags s))) -/
def dfn'FMul : word (Fin 5) × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (m, n, d) =>
    fun state =>
      let (v, s) :=
        let s := CheckFP state;
        (D n s, s);
      let v0 := D m s;
      let (flags, result) := fp64_mul_with_flags (FPRoundingMode s) v v0;
      write'D (FPNaNResult (result, v, v0, v0), d) (FPSetFlags flags s)

/- HOL4: ∀n d. dfn'FNeg (n,d) = (λstate. (let (v,s) = (let s = CheckFP state in (D n s,s)) in write'D (fp64_negate v,d) s)) -/
def dfn'FNeg : word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (n, d) =>
    fun state =>
      let (v, s) :=
        let s := CheckFP state;
        (D n s, s);
      write'D (fp64_negate v, d) s

/- HOL4: ∀n d.
    dfn'FSqrt (n,d) =
    (λstate.
       (let
          (v,s) = (let s = CheckFP state in (D n s,s));
          (flags,result) = fp64_sqrt_with_flags (FPRoundingMode s) v
        in
          write'D (FPNaNResult (result,v,v,v),d)
            (s with
             FPSR :=
               s.FPSR ‖
               if fp64_isNan v then 0w @@ v2w [fp64_isSignallingNan v]
               else
                 0w @@ v2w [flags.Precision] @@ v2w [flags.Underflow_BeforeRounding] @@ v2w [flags.Overflow] @@
                 v2w [flags.DivideByZero] @@ v2w [flags.InvalidOp]))) -/
def dfn'FSqrt : word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (n, d) =>
    fun state =>
      let (v, s) :=
        let s := CheckFP state;
        (D n s, s);
      let (flags, result) := fp64_sqrt_with_flags (FPRoundingMode s) v;
      write'D (FPNaNResult (result, v, v, v), d)
        { s with
          FPSR :=
            word_or (arm8_state.FPSR s)
              (if fp64_isNan v then word_concat (n2w 0 : word (Fin 31)) (v2w [fp64_isSignallingNan v] : word (Fin 1))
              else
                word_concat (n2w 0 : word (Fin 27))
                  (word_concat (v2w [HOL.flags.Precision flags] : word (Fin 1))
                      (word_concat (v2w [HOL.flags.Underflow_BeforeRounding flags] : word (Fin 1))
                          (word_concat (v2w [HOL.flags.Overflow flags] : word (Fin 1))
                              (word_concat (v2w [HOL.flags.DivideByZero flags] : word (Fin 1))
                                  (v2w [HOL.flags.InvalidOp flags] : word (Fin 1)) :
                                word (Fin 2)) :
                            word (Fin 3)) :
                        word (Fin 4)) :
                    word (Fin 5))) }

/- HOL4: ∀m n d.
    dfn'FSub (m,n,d) =
    (λstate.
       (let
          (v,s) = (let s = CheckFP state in (D n s,s));
          v0 = D m s;
          (flags,result) = fp64_sub_with_flags (FPRoundingMode s) v v0
        in
          write'D (FPNaNResult (result,v,v0,v0),d) (FPSetFlags flags s))) -/
def dfn'FSub : word (Fin 5) × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (m, n, d) =>
    fun state =>
      let (v, s) :=
        let s := CheckFP state;
        (D n s, s);
      let v0 := D m s;
      let (flags, result) := fp64_sub_with_flags (FPRoundingMode s) v v0;
      write'D (FPNaNResult (result, v, v0, v0), d) (FPSetFlags flags s)

/- HOL4: ∀n d.
    dfn'FToInt32 (n,d) =
    (λstate.
       (let
          (v,s) = (let s = CheckFP state in (D n s,s));
          (invalid,inexact,value) =
            case fp64_to_int roundTiesToEven v of
              NONE => (T,F,if fp64_isNan v then 0w else if word_bit 63 v then 0x80000000w else 0x7FFFFFFFw)
            | SOME i =>
              if i < -2147483648 then (T,F,0x80000000w)
              else if i > 2147483647 then (T,F,0x7FFFFFFFw)
              else (F,¬fp64_equal (int_to_fp64 roundTiesToEven i) v,i2w i);
          s = s with FPSR := bit_field_insert 0 0 (v2w [word_bit 0 s.FPSR ∨ invalid]) s.FPSR
        in
          write'X (value,d) (s with FPSR := bit_field_insert 4 4 (v2w [word_bit 4 s.FPSR ∨ inexact]) s.FPSR))) -/
def dfn'FToInt32 : word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (n, d) =>
    fun state =>
      let (v, s) :=
        let s := CheckFP state;
        (D n s, s);
      let (invalid, (inexact, value)) :=
        match fp64_to_int roundTiesToEven v with
        | none =>
          ((True, False, if fp64_isNan v then n2w 0 else if word_bit 63 v then n2w 2147483648 else n2w 2147483647) :
            Prop × Prop × word (Fin 32))
        | some i =>
          (if i < -int_of_num 2147483648 then (True, False, n2w 2147483648)
            else
              if i > int_of_num 2147483647 then (True, False, n2w 2147483647)
              else (False, ¬fp64_equal (int_to_fp64 roundTiesToEven i) v, i2w i) :
            Prop × Prop × word (Fin 32));
      let s :=
        { s with
          FPSR :=
            bit_field_insert 0 0 (v2w [word_bit 0 (arm8_state.FPSR s) ∨ invalid] : word (Fin 1)) (arm8_state.FPSR s) };
      write'X (value, d)
        { s with
          FPSR :=
            bit_field_insert 4 4 (v2w [word_bit 4 (arm8_state.FPSR s) ∨ inexact] : word (Fin 1)) (arm8_state.FPSR s) }

/- HOL4: ∀imm16. dfn'Halt imm16 = (λstate. SND (raise'exception (UNDEFINED_FAULT "Halt") state)) -/
def dfn'Halt (imm16 : word (Fin 16)) : arm8_state → arm8_state :=
  fun state => Prod.snd (raise'exception (exception.UNDEFINED_FAULT (lit "Halt")) state : Unit × arm8_state)

/- HOL4: ∀op.
    dfn'Hint op =
    (λstate. if op = SystemHintOp_NOP then state else SND (raise'exception (UNDEFINED_FAULT "Hint") state)) -/
def dfn'Hint (op : SystemHintOp) : arm8_state → arm8_state :=
  fun state =>
    if op = SystemHintOp.SystemHintOp_NOP then state
    else Prod.snd (raise'exception (exception.UNDEFINED_FAULT (lit "Hint")) state : Unit × arm8_state)

/- HOL4: ∀imm16. dfn'HypervisorCall imm16 = (λstate. SND (raise'exception (UNDEFINED_FAULT "HypervisorCall") state)) -/
def dfn'HypervisorCall (imm16 : word (Fin 16)) : arm8_state → arm8_state :=
  fun state => Prod.snd (raise'exception (exception.UNDEFINED_FAULT (lit "HypervisorCall")) state : Unit × arm8_state)

/- HOL4: ∀w signed. ExtendWord (w,signed) = if signed then sw2sw w else w2w w -/
def ExtendWord {M N : Type} : word M × Prop → word N
  | (w, signed) => if signed then sw2sw w else w2w w

/- HOL4: ∀size memop signed offset t.
    dfn'LoadLiteral (size,memop,signed,offset,t) =
    (λstate.
       case memop of
         MemOp_LOAD =>
           (let
              (v,s) = Mem (state.PC + offset,word_len 0w DIV 8,AccType_NORMAL) state
            in
              write'X (ExtendWord (v,signed),t) s)
       | MemOp_STORE => state
       | MemOp_PREFETCH => state) -/
def dfn'LoadLiteral {N : Type} : word N × MemOp × Prop × word (Fin 64) × word (Fin 5) → arm8_state → arm8_state
  | (size, memop, signed, offset, t) =>
    fun state =>
      match memop with
      | .MemOp_LOAD =>
        let (v, s) :=
          (Mem (word_add (arm8_state.PC state) offset, word_len (n2w 0 : word N) / (8 : Nat), AccType.AccType_NORMAL)
              state :
            word N × arm8_state);
        write'X ((ExtendWord (v, signed), t) : word (Fin 64) × word (Fin 5)) s
      | _ => state

/- HOL4: ∀state.
    CheckSPAlignment state =
    if (if state.PSTATE.EL = 0w then state.SCTLR_EL1.SA0 else (SCTLR state).SA) ∧ ¬Aligned (SP state,16) then
      SND (raise'exception ALIGNMENT_FAULT state)
    else state -/
def CheckSPAlignment (state : arm8_state) : arm8_state :=
  if
      (if ProcState.EL (arm8_state.PSTATE state) = n2w 0 then SCTLRType.SA0 (arm8_state.SCTLR_EL1 state)
        else SCTLRType.SA (SCTLR state)) ∧
        ¬Aligned ((SP state, 16) : word (Fin 64) × Nat) then
    Prod.snd (raise'exception exception.ALIGNMENT_FAULT state : Unit × arm8_state)
  else state

/- HOL4: ∀address n. ExclusiveMonitorPass (address,n) ⇔ ARB -/
def ExclusiveMonitorPass : word (Fin 64) × Nat → Prop
  | (address, n) => ARB

/- HOL4: ExclusiveMonitorStatus = ARB -/
def ExclusiveMonitorStatus : word (Fin 1) := ARB

/- HOL4: ∀value address size acctype.
    write'Mem (value,address,size,acctype) =
    (λstate.
       (let
          (v,s) = (let s = CheckAlignment (address,size,acctype,T) state in (BigEndian s,s))
        in
          SND
            (FOR
               (0,size − 1,
                (λi state.
                   ((),
                    state with
                    MEM :=
                      state.MEM⦇
                        address + n2w i ↦
                          v2w (field (8 * i + 7) (8 * i) (if v then BigEndianReverse (w2v value) else w2v value))
                      ⦈))) s))) -/
def write'Mem {N : Type} : word N × word (Fin 64) × Nat × AccType → arm8_state → arm8_state
  | (value, address, size, acctype) =>
    fun state =>
      let (v, s) :=
        let s := CheckAlignment (address, size, acctype, True) state;
        (BigEndian s, s);
      Prod.snd
        (FOR
          (0, size - 1, fun i state =>
            (PUnit.unit,
              { state with
                MEM :=
                  UPDATE (word_add address (n2w i))
                    (v2w (field (8 * i + 7) (8 * i) (if v then BigEndianReverse (w2v value) else w2v value)))
                    (arm8_state.MEM state) }))
          s)

/- HOL4: ∀size memop acctype excl rn_unknown rt_unknown s n t.
    dfn'LoadStoreAcquire (size,memop,acctype,excl,rn_unknown,rt_unknown,s,n,t) =
    (λstate.
       (let
          dbytes = word_len 0w DIV 8;
          s0 = if n = 31w then CheckSPAlignment state else state;
          v = if n = 31w then SP s0 else if rn_unknown then ARB else X n s0
        in
          case memop of
            MemOp_LOAD =>
              (let
                 (v,s) = Mem (v,dbytes,acctype) s0
               in
                 if word_len 0w = 64 then write'X (v,t) s else write'X (w2w v,t) s)
          | MemOp_STORE =>
            (let
               v0 = if rt_unknown then ARB else X t s0
             in
               if excl then
                 if ExclusiveMonitorPass (v,dbytes) then
                   write'X (w2w ExclusiveMonitorStatus,s) (write'Mem (v0,v,dbytes,acctype) s0)
                 else write'X (1w,s) s0
               else write'Mem (v0,v,dbytes,acctype) s0)
          | MemOp_PREFETCH => s0)) -/
def dfn'LoadStoreAcquire {N : Type} : word N × MemOp × AccType × Prop × Prop × Prop × word (Fin 5) × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (size, memop, acctype, excl, rn_unknown, rt_unknown, s, n, t) =>
    fun state =>
      let dbytes := word_len (n2w 0 : word N) / (8 : Nat);
      let s0 := if n = n2w 31 then CheckSPAlignment state else state;
      let v := (if n = n2w 31 then SP s0 else if rn_unknown then ARB else X n s0 : word (Fin 64));
      match memop with
      | .MemOp_LOAD =>
        let (v, s) := (Mem (v, dbytes, acctype) s0 : word N × arm8_state);
        if word_len (n2w 0 : word N) = 64 then write'X (v, t) s else write'X ((w2w v, t) : word (Fin 32) × word (Fin 5)) s
      | .MemOp_STORE =>
        let v0 := (if rt_unknown then ARB else X t s0 : word N);
        if excl then
          if ExclusiveMonitorPass (v, dbytes) then
            write'X ((w2w ExclusiveMonitorStatus, s) : word (Fin 32) × word (Fin 5))
              (write'Mem (v0, v, dbytes, acctype) s0)
          else write'X ((n2w 1, s) : word (Fin 32) × word (Fin 5)) s0
        else write'Mem (v0, v, dbytes, acctype) s0
      | .MemOp_PREFETCH => s0

/- HOL4: ∀size memop acctype rn_unknown rt_unknown s n t t2.
    dfn'LoadStoreAcquirePair (size,memop,acctype,rn_unknown,rt_unknown,s,n,t,t2) =
    (λstate.
       (let
          dbytes = word_len 0w DIV 8;
          s0 = if n = 31w then CheckSPAlignment state else state;
          v = if n = 31w then SP s0 else if rn_unknown then ARB else X n s0
        in
          case memop of
            MemOp_LOAD =>
              if rt_unknown then if word_len 0w = 64 then write'X (ARB,t) s0 else write'X (ARB,t) s0
              else if word_len 0w = 64 then
                (let
                   (v,s) = Mem (v,dbytes,acctype) s0
                 in
                   if BigEndian s then write'X ((31 >< 0) v,t2) (write'X ((63 >< 32) v,t) s)
                   else write'X ((63 >< 32) v,t2) (write'X ((31 >< 0) v,t) s))
              else
                (let
                   (v0,s) =
                     Mem (v,8,acctype) (if (¬Aligned (v,dbytes)) then SND (raise'exception ALIGNMENT_FAULT s0) else s0);
                   (v,s) = Mem (v + 8w,8,acctype) (write'X (v0,t) s)
                 in
                   write'X (v,t2) s)
          | MemOp_STORE =>
            if ExclusiveMonitorPass (v,dbytes) then
              write'X (w2w ExclusiveMonitorStatus,s)
                (write'Mem
                   (if rt_unknown then ARB
                    else if word_len 0w = 64 then
                      if BigEndian s0 then w2w (X t s0 @@ X t2 s0) else w2w (X t2 s0 @@ X t s0)
                    else if BigEndian s0 then w2w (X t s0 @@ X t2 s0)
                    else w2w (X t2 s0 @@ X t s0),v,dbytes,acctype) s0)
            else write'X (1w,s) s0
          | MemOp_PREFETCH => s0)) -/
def dfn'LoadStoreAcquirePair {N : Type} : word N × MemOp × AccType × Prop × Prop × word (Fin 5) × word (Fin 5) × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (size, memop, acctype, rn_unknown, rt_unknown, s, n, t, t2) =>
    fun state =>
      let dbytes := word_len (n2w 0 : word N) / (8 : Nat);
      let s0 := if n = n2w 31 then CheckSPAlignment state else state;
      let v := (if n = n2w 31 then SP s0 else if rn_unknown then ARB else X n s0 : word (Fin 64));
      match memop with
      | .MemOp_LOAD =>
        if rt_unknown then
          if word_len (n2w 0 : word N) = 64 then write'X ((ARB, t) : word (Fin 32) × word (Fin 5)) s0
          else write'X ((ARB, t) : word (Fin 64) × word (Fin 5)) s0
        else
          if word_len (n2w 0 : word N) = 64 then
            let (v, s) := (Mem (v, dbytes, acctype) s0 : word N × arm8_state);
            if BigEndian s then
              write'X ((word_extract 31 0 v, t2) : word (Fin 32) × word (Fin 5))
                (write'X ((word_extract 63 32 v, t) : word (Fin 32) × word (Fin 5)) s)
            else
              write'X ((word_extract 63 32 v, t2) : word (Fin 32) × word (Fin 5))
                (write'X ((word_extract 31 0 v, t) : word (Fin 32) × word (Fin 5)) s)
          else
            let (v0, s) :=
              (Mem (v, 8, acctype)
                  (if ¬Aligned (v, dbytes) then
                    Prod.snd (raise'exception exception.ALIGNMENT_FAULT s0 : Unit × arm8_state)
                  else s0) :
                word (Fin 64) × arm8_state);
            let (v, s) := (Mem (word_add v (n2w 8), 8, acctype) (write'X (v0, t) s) : word (Fin 64) × arm8_state);
            write'X (v, t2) s
      | .MemOp_STORE =>
        if ExclusiveMonitorPass (v, dbytes) then
          write'X ((w2w ExclusiveMonitorStatus, s) : word (Fin 32) × word (Fin 5))
            (write'Mem
              ((if rt_unknown then ARB
                  else
                    if word_len (n2w 0 : word N) = 64 then
                      if BigEndian s0 then
                        w2w (word_concat (X t s0 : word (Fin 32)) (X t2 s0 : word (Fin 32)) : word (Fin 64))
                      else w2w (word_concat (X t2 s0 : word (Fin 32)) (X t s0 : word (Fin 32)) : word (Fin 64))
                    else
                      if BigEndian s0 then
                        w2w (word_concat (X t s0 : word (Fin 64)) (X t2 s0 : word (Fin 64)) : word (Fin 128))
                      else w2w (word_concat (X t2 s0 : word (Fin 64)) (X t s0 : word (Fin 64)) : word (Fin 128)),
                  v, dbytes, acctype) :
                word N × word (Fin 64) × Nat × AccType)
              s0)
        else write'X ((n2w 1, s) : word (Fin 32) × word (Fin 5)) s0
      | .MemOp_PREFETCH => s0

/- HOL4: ∀size regsize_word memop acctype signed wb_unknown rt_unknown wback postindex offset n t.
    LoadStoreSingle (size,regsize_word,memop,acctype,signed,wb_unknown,rt_unknown,wback,postindex,offset,n,t) =
    (λstate.
       (let
          s = if n = 31w ∧ memop ≠ MemOp_PREFETCH then CheckSPAlignment state else state;
          v = if n = 31w then SP s else X n s;
          address = if postindex then v else v + offset;
          s =
            case memop of
              MemOp_LOAD =>
                (let
                   (v,s) = Mem (address,word_len 0w DIV 8,acctype) s
                 in
                   if regsize_word then write'X (ExtendWord (v,signed),t) s else write'X (ExtendWord (v,signed),t) s)
            | MemOp_STORE => write'Mem (if rt_unknown then ARB else X t s,address,word_len 0w DIV 8,acctype) s
            | MemOp_PREFETCH => s
        in
          if wback then
            (let
               address = if wb_unknown then ARB else if postindex then address + offset else address
             in
               if n = 31w then write'SP address s else write'X (address,n) s)
          else s)) -/
def LoadStoreSingle {N : Type} : word N × Prop × MemOp × AccType × Prop × Prop × Prop × Prop × Prop × word (Fin 64) × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (size, regsize_word, memop, acctype, signed, wb_unknown, rt_unknown, wback, postindex, offset, n, t) =>
    fun state =>
      let s := if n = n2w 31 ∧ ¬memop = MemOp.MemOp_PREFETCH then CheckSPAlignment state else state;
      let v := (if n = n2w 31 then SP s else X n s : word (Fin 64));
      let address := if postindex then v else word_add v offset;
      let s :=
        match memop with
        | .MemOp_LOAD =>
          let (v, s) := (Mem (address, word_len (n2w 0 : word N) / (8 : Nat), acctype) s : word N × arm8_state);
          if regsize_word then write'X ((ExtendWord (v, signed), t) : word (Fin 32) × word (Fin 5)) s
          else write'X ((ExtendWord (v, signed), t) : word (Fin 64) × word (Fin 5)) s
        | .MemOp_STORE =>
          write'Mem
            ((if rt_unknown then ARB else X t s, address, word_len (n2w 0 : word N) / (8 : Nat), acctype) :
              word N × word (Fin 64) × Nat × AccType)
            s
        | .MemOp_PREFETCH => s;
      if wback then
        let address := if wb_unknown then ARB else if postindex then word_add address offset else address;
        if n = n2w 31 then write'SP address s else write'X (address, n) s
      else s

/- HOL4: ∀size regsize_word memop acctype signed wb_unknown rt_unknown wback postindex unsigned_offset offset n t.
    dfn'LoadStoreImmediate
      (size,regsize_word,memop,acctype,signed,wb_unknown,rt_unknown,wback,postindex,unsigned_offset,offset,n,t) =
    (λstate.
       LoadStoreSingle (size,regsize_word,memop,acctype,signed,wb_unknown,rt_unknown,wback,postindex,offset,n,t) state) -/
def dfn'LoadStoreImmediate {N : Type} : word N ×
  Prop × MemOp × AccType × Prop × Prop × Prop × Prop × Prop × Prop × word (Fin 64) × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (size, regsize_word, memop, acctype, signed, wb_unknown, rt_unknown, wback, postindex, unsigned_offset, offset, n, t) =>
    fun state =>
      LoadStoreSingle (size, regsize_word, memop, acctype, signed, wb_unknown, rt_unknown, wback, postindex, offset, n, t)
        state

/- HOL4: ∀size memop acctype signed wb_unknown rt_unknown wback postindex offset n t t2.
    dfn'LoadStorePair (size,memop,acctype,signed,wb_unknown,rt_unknown,wback,postindex,offset,n,t,t2) =
    (λstate.
       (let
          dbytes = word_len 0w DIV 8;
          s = if n = 31w then CheckSPAlignment state else state;
          v = if n = 31w then SP s else X n s;
          address = if postindex then v else v + offset;
          s =
            case memop of
              MemOp_LOAD =>
                (let
                   (v,s) =
                     if rt_unknown then (ARB,s)
                     else
                       (let
                          (v,s) = Mem (address,dbytes,acctype) s;
                          (v0,s) = Mem (address + n2w dbytes,dbytes,acctype) s
                        in
                          ((v,v0),s));
                   (data1,data2) = v
                 in
                   if signed then write'X (ExtendWord (data2,signed),t2) (write'X (ExtendWord (data1,signed),t) s)
                   else write'X (data2,t2) (write'X (data1,t) s))
            | MemOp_STORE =>
              write'Mem (if rt_unknown ∧ t2 = n then ARB else X t2 s,address + n2w dbytes,dbytes,acctype)
                (write'Mem (if rt_unknown ∧ t = n then ARB else X t s,address,dbytes,acctype) s)
            | MemOp_PREFETCH => s
        in
          if wback then
            (let
               address = if wb_unknown then ARB else if postindex then address + offset else address
             in
               if n = 31w then write'SP address s else write'X (address,n) s)
          else s)) -/
def dfn'LoadStorePair {N : Type} : word N ×
  MemOp × AccType × Prop × Prop × Prop × Prop × Prop × word (Fin 64) × word (Fin 5) × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (size, memop, acctype, signed, wb_unknown, rt_unknown, wback, postindex, offset, n, t, t2) =>
    fun state =>
      let dbytes := word_len (n2w 0 : word N) / (8 : Nat);
      let s := if n = n2w 31 then CheckSPAlignment state else state;
      let v := (if n = n2w 31 then SP s else X n s : word (Fin 64));
      let address := if postindex then v else word_add v offset;
      let s :=
        match memop with
        | .MemOp_LOAD =>
          let (v, s) :=
            if rt_unknown then (ARB, s)
            else
              let (v, s) := (Mem (address, dbytes, acctype) s : word N × arm8_state);
              let (v0, s) := (Mem (word_add address (n2w dbytes), dbytes, acctype) s : word N × arm8_state);
              ((v, v0), s);
          let (data1, data2) := v;
          if signed then
            write'X ((ExtendWord (data2, signed), t2) : word (Fin 64) × word (Fin 5))
              (write'X ((ExtendWord (data1, signed), t) : word (Fin 64) × word (Fin 5)) s)
          else write'X (data2, t2) (write'X (data1, t) s)
        | .MemOp_STORE =>
          write'Mem
            ((if rt_unknown ∧ t2 = n then ARB else X t2 s, word_add address (n2w dbytes), dbytes, acctype) :
              word N × word (Fin 64) × Nat × AccType)
            (write'Mem
              ((if rt_unknown ∧ t = n then ARB else X t s, address, dbytes, acctype) :
                word N × word (Fin 64) × Nat × AccType)
              s)
        | .MemOp_PREFETCH => s;
      if wback then
        let address := if wb_unknown then ARB else if postindex then word_add address offset else address;
        if n = n2w 31 then write'SP address s else write'X (address, n) s
      else s

/- HOL4: ∀size regsize_word memop signed m extend_type shift n t.
    dfn'LoadStoreRegister (size,regsize_word,memop,signed,m,extend_type,shift,n,t) =
    (λstate.
       LoadStoreSingle (size,regsize_word,memop,AccType_NORMAL,signed,F,F,F,F,ExtendReg (m,extend_type,shift) state,n,t)
         state) -/
def dfn'LoadStoreRegister {N : Type} : word N × Prop × MemOp × Prop × word (Fin 5) × ExtendType × Nat × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (size, regsize_word, memop, signed, m, extend_type, shift, n, t) =>
    fun state =>
      LoadStoreSingle
        (size, regsize_word, memop, AccType.AccType_NORMAL, signed, False, False, False, False,
          ExtendReg (m, extend_type, shift) state, n, t)
        state

/- HOL4: ∀sf opc setflags imm n d.
    dfn'LogicalImmediate (sf,opc,setflags,imm,n,d) =
    (λstate.
       (let
          v = X n state;
          result = case opc of LogicalOp_AND => v && imm | LogicalOp_ORR => v ‖ imm | LogicalOp_EOR => v ⊕ imm;
          s = SetTheFlags (setflags,word_msb result,result = 0w,F,F) state
        in
          if d = 31w ∧ ¬setflags then write'SP result s else write'X (result,d) s)) -/
def dfn'LogicalImmediate {N : Type} : word N × LogicalOp × Prop × word N × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (sf, opc, setflags, imm, n, d) =>
    fun state =>
      let v := X n state;
      let result :=
        match opc with
        | .LogicalOp_AND => word_and v imm
        | .LogicalOp_ORR => word_or v imm
        | .LogicalOp_EOR => word_xor v imm;
      let s := SetTheFlags (setflags, word_msb result, result = n2w 0, False, False) state;
      if d = n2w 31 ∧ ¬setflags then write'SP result s else write'X (result, d) s

/- HOL4: ∀sf opc invert setflags shift_type shift_amount m n d.
    dfn'LogicalShiftedRegister (sf,opc,invert,setflags,shift_type,shift_amount,m,n,d) =
    (λstate.
       (let
          v = X n state;
          v0 = ShiftReg (m,shift_type,shift_amount) state;
          operand2 = if invert then ¬v0 else v0;
          result =
            case opc of LogicalOp_AND => v && operand2 | LogicalOp_ORR => v ‖ operand2 | LogicalOp_EOR => v ⊕ operand2
        in
          write'X (result,d) (SetTheFlags (setflags,word_msb result,result = 0w,F,F) state))) -/
def dfn'LogicalShiftedRegister {N : Type} : word N × LogicalOp × Prop × Prop × ShiftType × Nat × word (Fin 5) × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (sf, opc, invert, setflags, shift_type, shift_amount, m, n, d) =>
    fun state =>
      let v := (X n state : word N);
      let v0 := (ShiftReg (m, shift_type, shift_amount) state : word N);
      let operand2 := if invert then word_1comp v0 else v0;
      let result :=
        match opc with
        | .LogicalOp_AND => word_and v operand2
        | .LogicalOp_ORR => word_or v operand2
        | .LogicalOp_EOR => word_xor v operand2;
      write'X (result, d) (SetTheFlags (setflags, word_msb result, result = n2w 0, False, False) state)

/- HOL4: ∀op crm. dfn'MemoryBarrier (op,crm) = (λstate. SND (raise'exception (UNDEFINED_FAULT "MemoryBarrier") state)) -/
def dfn'MemoryBarrier : MemBarrierOp × word (Fin 4) → arm8_state → arm8_state
  | (op, crm) =>
    fun state => Prod.snd (raise'exception (exception.UNDEFINED_FAULT (lit "MemoryBarrier")) state : Unit × arm8_state)

/- HOL4: ∀field operand.
    dfn'MoveImmediateProcState (field,operand) =
    (λstate. SND (raise'exception (UNDEFINED_FAULT "MoveImmediateProcState") state)) -/
def dfn'MoveImmediateProcState : PSTATEField × word (Fin 4) → arm8_state → arm8_state
  | (field, operand) =>
    fun state =>
      Prod.snd (raise'exception (exception.UNDEFINED_FAULT (lit "MoveImmediateProcState")) state : Unit × arm8_state)

/- HOL4: ∀read sys_op0 sys_op1 sys_op2 sys_crn sys_crm t.
    dfn'MoveSystemRegister (read,sys_op0,sys_op1,sys_op2,sys_crn,sys_crm,t) =
    (λstate. SND (raise'exception (UNDEFINED_FAULT "MoveSystemRegister") state)) -/
def dfn'MoveSystemRegister : Prop × word (Fin 3) × word (Fin 3) × word (Fin 3) × word (Fin 4) × word (Fin 4) × word (Fin 5) → arm8_state → arm8_state
  | (read, sys_op0, sys_op1, sys_op2, sys_crn, sys_crm, t) =>
    fun state =>
      Prod.snd (raise'exception (exception.UNDEFINED_FAULT (lit "MoveSystemRegister")) state : Unit × arm8_state)

/- HOL4: ∀sf opcode hw imm d.
    dfn'MoveWide (sf,opcode,hw,imm,d) =
    (λstate.
       (let
          pos = w2n (hw @@ 0w);
          s0 = bit_field_insert (pos + 15) pos imm (if opcode = MoveWideOp_K then X d state else 0w)
        in
          write'X (if opcode = MoveWideOp_N then ¬s0 else s0,d) state)) -/
def dfn'MoveWide {N : Type} : word N × MoveWideOp × word (Fin 2) × word (Fin 16) × word (Fin 5) → arm8_state → arm8_state
  | (sf, opcode, hw, imm, d) =>
    fun state =>
      let pos := w2n (word_concat hw (n2w 0 : word (Fin 4)) : word (Fin 6));
      let s0 :=
        (bit_field_insert (pos + (15 : Nat)) pos imm (if opcode = MoveWideOp.MoveWideOp_K then X d state else n2w 0) :
          word N);
      write'X (if opcode = MoveWideOp.MoveWideOp_N then word_1comp s0 else s0, d) state

/- HOL4: ∀sf sub_op m a n d.
    dfn'MultiplyAddSub (sf,sub_op,m,a,n,d) =
    (λstate.
       (let
          v = X n state;
          v0 = X m state;
          v1 = X a state
        in
          write'X (if sub_op then v1 − v * v0 else v1 + v * v0,d) state)) -/
def dfn'MultiplyAddSub {N : Type} : word N × Prop × word (Fin 5) × word (Fin 5) × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (sf, sub_op, m, a, n, d) =>
    fun state =>
      let v := (X n state : word N);
      let v0 := (X m state : word N);
      let v1 := (X a state : word N);
      write'X (if sub_op then word_sub v1 (word_mul v v0) else word_add v1 (word_mul v v0), d) state

/- HOL4: ∀sub_op signed m a n d.
    dfn'MultiplyAddSubLong (sub_op,signed,m,a,n,d) =
    (λstate.
       (let
          v1 = X a state;
          product = ExtendWord (X n state,signed) * ExtendWord (X m state,signed)
        in
          write'X (if sub_op then v1 − product else v1 + product,d) state)) -/
def dfn'MultiplyAddSubLong : Prop × Prop × word (Fin 5) × word (Fin 5) × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (sub_op, signed, m, a, n, d) =>
    fun state =>
      let v1 := (X a state : word (Fin 64));
      let product :=
        (word_mul (ExtendWord ((X n state, signed) : word (Fin 32) × Prop))
            (ExtendWord ((X m state, signed) : word (Fin 32) × Prop)) :
          word (Fin 64));
      write'X (if sub_op then word_sub v1 product else word_add v1 product, d) state

/- HOL4: ∀signed m n d.
    dfn'MultiplyHigh (signed,m,n,d) =
    (λstate. write'X ((127 >< 64) (ExtendWord (X n state,signed) * ExtendWord (X m state,signed)),d) state) -/
def dfn'MultiplyHigh : Prop × word (Fin 5) × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (signed, m, n, d) =>
    fun state =>
      write'X
        ((word_extract 127 64
              (word_mul (ExtendWord ((X n state, signed) : word (Fin 64) × Prop))
                  (ExtendWord ((X m state, signed) : word (Fin 64) × Prop)) :
                word (Fin 128)),
            d) :
          word (Fin 64) × word (Fin 5))
        state

/- HOL4: ∀state. dfn'Reserved state = SND (raise'exception (UNDEFINED_FAULT "Reserved") state) -/
def dfn'Reserved (state : arm8_state) : arm8_state :=
  Prod.snd (raise'exception (exception.UNDEFINED_FAULT (lit "Reserved")) state : Unit × arm8_state)

/- HOL4: ∀sf op n d.
    dfn'Reverse (sf,op,n,d) =
    (λstate.
       if word_len 0w = 32 then
         (let
            v = X n state
          in
            write'X
              ((case op of
                  RevOp_RBIT => word_reverse v
                | RevOp_REV16 => (23 >< 16) v @@ (31 >< 24) v @@ (7 >< 0) v @@ (15 >< 8) v
                | RevOp_REV32 => (7 >< 0) v @@ (15 >< 8) v @@ (23 >< 16) v @@ (31 >< 24) v
                | RevOp_REV64 => ARB),d) state)
       else
         (let
            v = X n state
          in
            write'X
              ((case op of
                  RevOp_RBIT => word_reverse v
                | RevOp_REV16 =>
                  (55 >< 48) v @@ (63 >< 56) v @@ (39 >< 32) v @@ (47 >< 40) v @@ (23 >< 16) v @@ (31 >< 24) v @@
                  (7 >< 0) v @@ (15 >< 8) v
                | RevOp_REV32 =>
                  (39 >< 32) v @@ (47 >< 40) v @@ (55 >< 48) v @@ (63 >< 56) v @@ (7 >< 0) v @@ (15 >< 8) v @@
                  (23 >< 16) v @@ (31 >< 24) v
                | RevOp_REV64 =>
                  (7 >< 0) v @@ (15 >< 8) v @@ (23 >< 16) v @@ (31 >< 24) v @@ (39 >< 32) v @@ (47 >< 40) v @@
                  (55 >< 48) v @@ (63 >< 56) v),d) state)) -/
def dfn'Reverse {N : Type} : word N × RevOp × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (sf, op, n, d) =>
    fun state =>
      if word_len (n2w 0 : word N) = 32 then
        let v := (X n state : word (Fin 32));
        write'X
          (match op with
            | .RevOp_RBIT => word_reverse v
            | .RevOp_REV16 =>
              word_concat (word_extract 23 16 v : word (Fin 8))
                (word_concat (word_extract 31 24 v : word (Fin 8))
                    (word_concat (word_extract 7 0 v : word (Fin 8)) (word_extract 15 8 v : word (Fin 8)) :
                      word (Fin 16)) :
                  word (Fin 24))
            | .RevOp_REV32 =>
              word_concat (word_extract 7 0 v : word (Fin 8))
                (word_concat (word_extract 15 8 v : word (Fin 8))
                    (word_concat (word_extract 23 16 v : word (Fin 8)) (word_extract 31 24 v : word (Fin 8)) :
                      word (Fin 16)) :
                  word (Fin 24))
            | .RevOp_REV64 => ARB,
            d)
          state
      else
        let v := (X n state : word (Fin 64));
        write'X
          (match op with
            | .RevOp_RBIT => word_reverse v
            | .RevOp_REV16 =>
              word_concat (word_extract 55 48 v : word (Fin 8))
                (word_concat (word_extract 63 56 v : word (Fin 8))
                    (word_concat (word_extract 39 32 v : word (Fin 8))
                        (word_concat (word_extract 47 40 v : word (Fin 8))
                            (word_concat (word_extract 23 16 v : word (Fin 8))
                                (word_concat (word_extract 31 24 v : word (Fin 8))
                                    (word_concat (word_extract 7 0 v : word (Fin 8))
                                        (word_extract 15 8 v : word (Fin 8)) :
                                      word (Fin 16)) :
                                  word (Fin 24)) :
                              word (Fin 32)) :
                          word (Fin 40)) :
                      word (Fin 48)) :
                  word (Fin 56))
            | .RevOp_REV32 =>
              word_concat (word_extract 39 32 v : word (Fin 8))
                (word_concat (word_extract 47 40 v : word (Fin 8))
                    (word_concat (word_extract 55 48 v : word (Fin 8))
                        (word_concat (word_extract 63 56 v : word (Fin 8))
                            (word_concat (word_extract 7 0 v : word (Fin 8))
                                (word_concat (word_extract 15 8 v : word (Fin 8))
                                    (word_concat (word_extract 23 16 v : word (Fin 8))
                                        (word_extract 31 24 v : word (Fin 8)) :
                                      word (Fin 16)) :
                                  word (Fin 24)) :
                              word (Fin 32)) :
                          word (Fin 40)) :
                      word (Fin 48)) :
                  word (Fin 56))
            | .RevOp_REV64 =>
              word_concat (word_extract 7 0 v : word (Fin 8))
                (word_concat (word_extract 15 8 v : word (Fin 8))
                    (word_concat (word_extract 23 16 v : word (Fin 8))
                        (word_concat (word_extract 31 24 v : word (Fin 8))
                            (word_concat (word_extract 39 32 v : word (Fin 8))
                                (word_concat (word_extract 47 40 v : word (Fin 8))
                                    (word_concat (word_extract 55 48 v : word (Fin 8))
                                        (word_extract 63 56 v : word (Fin 8)) :
                                      word (Fin 16)) :
                                  word (Fin 24)) :
                              word (Fin 32)) :
                          word (Fin 40)) :
                      word (Fin 48)) :
                  word (Fin 56)),
            d)
          state

/- HOL4: ∀imm16. dfn'SecureMonitorCall imm16 = (λstate. SND (raise'exception (UNDEFINED_FAULT "SecureMonitorCall") state)) -/
def dfn'SecureMonitorCall (imm16 : word (Fin 16)) : arm8_state → arm8_state :=
  fun state =>
    Prod.snd (raise'exception (exception.UNDEFINED_FAULT (lit "SecureMonitorCall")) state : Unit × arm8_state)

/- HOL4: ∀sf shift_type m n d.
    dfn'Shift (sf,shift_type,m,n,d) =
    (λstate. write'X (ShiftReg (n,shift_type,w2n (X m state) MOD word_len 0w) state,d) state) -/
def dfn'Shift {N : Type} : word N × ShiftType × word (Fin 5) × word (Fin 5) × word (Fin 5) → arm8_state → arm8_state
  | (sf, shift_type, m, n, d) =>
    fun state =>
      write'X
        ((ShiftReg (n, shift_type, w2n (X m state : word N) % word_len (n2w 0 : word N)) state, d) :
          word N × word (Fin 5))
        state

/- HOL4: ∀imm16. dfn'SupervisorCall imm16 = (λstate. SND (raise'exception (UNDEFINED_FAULT "SupervisorCall") state)) -/
def dfn'SupervisorCall (imm16 : word (Fin 16)) : arm8_state → arm8_state :=
  fun state => Prod.snd (raise'exception (exception.UNDEFINED_FAULT (lit "SupervisorCall")) state : Unit × arm8_state)

/- HOL4: ∀sys_op1 sys_op2 sys_crn sys_crm has_result t.
    dfn'SystemInstruction (sys_op1,sys_op2,sys_crn,sys_crm,has_result,t) =
    (λstate. SND (raise'exception (UNDEFINED_FAULT "System") state)) -/
def dfn'SystemInstruction : word (Fin 3) × word (Fin 3) × word (Fin 4) × word (Fin 4) × Prop × word (Fin 5) → arm8_state → arm8_state
  | (sys_op1, sys_op2, sys_crn, sys_crm, has_result, t) =>
    fun state => Prod.snd (raise'exception (exception.UNDEFINED_FAULT (lit "System")) state : Unit × arm8_state)

/- HOL4: ∀sf bit_pos bit_val offset t.
    dfn'TestBitAndBranch (sf,bit_pos,bit_val,offset,t) =
    (λstate.
       if word_bit (w2n bit_pos) (X t state) ⇔ bit_val then BranchTo (state.PC + offset,BranchType_JMP) state else state) -/
def dfn'TestBitAndBranch {N : Type} : word N × word (Fin 6) × Prop × word (Fin 64) × word (Fin 5) → arm8_state → arm8_state
  | (sf, bit_pos, bit_val, offset, t) =>
    fun state =>
      if word_bit (w2n bit_pos) (X t state : word N) = bit_val then
        BranchTo (word_add (arm8_state.PC state) offset, BranchType.BranchType_JMP) state
      else state

/- HOL4: ∀state. dfn'Unallocated state = SND (raise'exception (UNDEFINED_FAULT "Unallocated") state) -/
def dfn'Unallocated (state : arm8_state) : arm8_state :=
  Prod.snd (raise'exception (exception.UNDEFINED_FAULT (lit "Unallocated")) state : Unit × arm8_state)

/- HOL4: ∀v0.
    Run v0 =
    (λstate.
       case v0 of
         Address v98 => dfn'Address v98 state
       | Branch (BranchConditional v2) => dfn'BranchConditional v2 state
       | Branch (BranchImmediate v3) => dfn'BranchImmediate v3 state
       | Branch (BranchRegister v4) => dfn'BranchRegister v4 state
       | Branch (CompareAndBranch@32 v5) => dfn'CompareAndBranch v5 state
       | Branch (CompareAndBranch@64 v6) => dfn'CompareAndBranch v6 state
       | Branch (TestBitAndBranch@32 v7) => dfn'TestBitAndBranch v7 state
       | Branch (TestBitAndBranch@64 v8) => dfn'TestBitAndBranch v8 state
       | CRCExt (CRC@16 v10) => dfn'CRC v10 state
       | CRCExt (CRC@32 v11) => dfn'CRC v11 state
       | CRCExt (CRC@64 v12) => dfn'CRC v12 state
       | CRCExt (CRC@8 v13) => dfn'CRC v13 state
       | ClearExclusive v99 => dfn'ClearExclusive v99 state
       | Data (AddSubCarry@32 v15) => dfn'AddSubCarry v15 state
       | Data (AddSubCarry@64 v16) => dfn'AddSubCarry v16 state
       | Data (AddSubExtendRegister@32 v17) => dfn'AddSubExtendRegister v17 state
       | Data (AddSubExtendRegister@64 v18) => dfn'AddSubExtendRegister v18 state
       | Data (AddSubImmediate@32 v19) => dfn'AddSubImmediate v19 state
       | Data (AddSubImmediate@64 v20) => dfn'AddSubImmediate v20 state
       | Data (AddSubShiftedRegister@32 v21) => dfn'AddSubShiftedRegister v21 state
       | Data (AddSubShiftedRegister@64 v22) => dfn'AddSubShiftedRegister v22 state
       | Data (BitfieldMove@32 v23) => dfn'BitfieldMove v23 state
       | Data (BitfieldMove@64 v24) => dfn'BitfieldMove v24 state
       | Data (ConditionalCompareImmediate@32 v25) => dfn'ConditionalCompareImmediate v25 state
       | Data (ConditionalCompareImmediate@64 v26) => dfn'ConditionalCompareImmediate v26 state
       | Data (ConditionalCompareRegister@32 v27) => dfn'ConditionalCompareRegister v27 state
       | Data (ConditionalCompareRegister@64 v28) => dfn'ConditionalCompareRegister v28 state
       | Data (ConditionalSelect@32 v29) => dfn'ConditionalSelect v29 state
       | Data (ConditionalSelect@64 v30) => dfn'ConditionalSelect v30 state
       | Data (CountLeading@32 v31) => dfn'CountLeading v31 state
       | Data (CountLeading@64 v32) => dfn'CountLeading v32 state
       | Data (Division@32 v33) => dfn'Division v33 state
       | Data (Division@64 v34) => dfn'Division v34 state
       | Data (ExtractRegister@32 v35) => dfn'ExtractRegister v35 state
       | Data (ExtractRegister@64 v36) => dfn'ExtractRegister v36 state
       | Data (LogicalImmediate@32 v37) => dfn'LogicalImmediate v37 state
       | Data (LogicalImmediate@64 v38) => dfn'LogicalImmediate v38 state
       | Data (LogicalShiftedRegister@32 v39) => dfn'LogicalShiftedRegister v39 state
       | Data (LogicalShiftedRegister@64 v40) => dfn'LogicalShiftedRegister v40 state
       | Data (MoveWide@32 v41) => dfn'MoveWide v41 state
       | Data (MoveWide@64 v42) => dfn'MoveWide v42 state
       | Data (MultiplyAddSub@32 v43) => dfn'MultiplyAddSub v43 state
       | Data (MultiplyAddSub@64 v44) => dfn'MultiplyAddSub v44 state
       | Data (MultiplyAddSubLong v45) => dfn'MultiplyAddSubLong v45 state
       | Data (MultiplyHigh v46) => dfn'MultiplyHigh v46 state
       | Data (Reverse@32 v47) => dfn'Reverse v47 state
       | Data (Reverse@64 v48) => dfn'Reverse v48 state
       | Data (Shift@32 v49) => dfn'Shift v49 state
       | Data (Shift@64 v50) => dfn'Shift v50 state
       | Debug (Breakpoint v52) => dfn'Breakpoint v52 state
       | Debug DebugRestore => dfn'DebugRestore state
       | Debug (DebugSwitch v53) => dfn'DebugSwitch v53 state
       | Debug (Halt v54) => dfn'Halt v54 state
       | FloatingPoint (FAbs v56) => dfn'FAbs v56 state
       | FloatingPoint (FAdd v57) => dfn'FAdd v57 state
       | FloatingPoint (FCompare v58) => dfn'FCompare v58 state
       | FloatingPoint (FDiv v59) => dfn'FDiv v59 state
       | FloatingPoint (FFromInt32 v60) => dfn'FFromInt32 v60 state
       | FloatingPoint (FMAdd v61) => dfn'FMAdd v61 state
       | FloatingPoint (FMov v62) => dfn'FMov v62 state
       | FloatingPoint (FMovFromGeneral@32 v63) => dfn'FMovFromGeneral v63 state
       | FloatingPoint (FMovFromGeneral@64 v64) => dfn'FMovFromGeneral v64 state
       | FloatingPoint (FMovToGeneral@32 v65) => dfn'FMovToGeneral v65 state
       | FloatingPoint (FMovToGeneral@64 v66) => dfn'FMovToGeneral v66 state
       | FloatingPoint (FMul v67) => dfn'FMul v67 state
       | FloatingPoint (FNeg v68) => dfn'FNeg v68 state
       | FloatingPoint (FSqrt v69) => dfn'FSqrt v69 state
       | FloatingPoint (FSub v70) => dfn'FSub v70 state
       | FloatingPoint (FToInt32 v71) => dfn'FToInt32 v71 state
       | Hint v100 => dfn'Hint v100 state
       | LoadStore (LoadLiteral@32 v73) => dfn'LoadLiteral v73 state
       | LoadStore (LoadLiteral@64 v74) => dfn'LoadLiteral v74 state
       | LoadStore (LoadStoreAcquire@16 v75) => dfn'LoadStoreAcquire v75 state
       | LoadStore (LoadStoreAcquire@32 v76) => dfn'LoadStoreAcquire v76 state
       | LoadStore (LoadStoreAcquire@64 v77) => dfn'LoadStoreAcquire v77 state
       | LoadStore (LoadStoreAcquire@8 v78) => dfn'LoadStoreAcquire v78 state
       | LoadStore (LoadStoreAcquirePair@128 v79) => dfn'LoadStoreAcquirePair v79 state
       | LoadStore (LoadStoreAcquirePair@64 v80) => dfn'LoadStoreAcquirePair v80 state
       | LoadStore (LoadStoreImmediate@16 v81) => dfn'LoadStoreImmediate v81 state
       | LoadStore (LoadStoreImmediate@32 v82) => dfn'LoadStoreImmediate v82 state
       | LoadStore (LoadStoreImmediate@64 v83) => dfn'LoadStoreImmediate v83 state
       | LoadStore (LoadStoreImmediate@8 v84) => dfn'LoadStoreImmediate v84 state
       | LoadStore (LoadStorePair@32 v85) => dfn'LoadStorePair v85 state
       | LoadStore (LoadStorePair@64 v86) => dfn'LoadStorePair v86 state
       | LoadStore (LoadStoreRegister@16 v87) => dfn'LoadStoreRegister v87 state
       | LoadStore (LoadStoreRegister@32 v88) => dfn'LoadStoreRegister v88 state
       | LoadStore (LoadStoreRegister@64 v89) => dfn'LoadStoreRegister v89 state
       | LoadStore (LoadStoreRegister@8 v90) => dfn'LoadStoreRegister v90 state
       | MemoryBarrier v101 => dfn'MemoryBarrier v101 state
       | Reserved => dfn'Reserved state
       | System ExceptionReturn => dfn'ExceptionReturn state
       | System (HypervisorCall v92) => dfn'HypervisorCall v92 state
       | System (MoveImmediateProcState v93) => dfn'MoveImmediateProcState v93 state
       | System (MoveSystemRegister v94) => dfn'MoveSystemRegister v94 state
       | System (SecureMonitorCall v95) => dfn'SecureMonitorCall v95 state
       | System (SupervisorCall v96) => dfn'SupervisorCall v96 state
       | System (SystemInstruction v97) => dfn'SystemInstruction v97 state
       | Unallocated => dfn'Unallocated state) -/
def Run (v0 : instruction) : arm8_state → arm8_state :=
  fun state =>
    match v0 with
    | .Address v98 => dfn'Address v98 state
    | .Branch v102 =>
      (match v102 with
      | .BranchConditional v2 => dfn'BranchConditional v2 state
      | .BranchImmediate v3 => dfn'BranchImmediate v3 state
      | .BranchRegister v4 => dfn'BranchRegister v4 state
      | .«CompareAndBranch@32» v5 => dfn'CompareAndBranch v5 state
      | .«CompareAndBranch@64» v6 => dfn'CompareAndBranch v6 state
      | .«TestBitAndBranch@32» v7 => dfn'TestBitAndBranch v7 state
      | .«TestBitAndBranch@64» v8 => dfn'TestBitAndBranch v8 state)
    | .CRCExt v103 =>
      (match v103 with
      | .«CRC@16» v10 => dfn'CRC v10 state
      | .«CRC@32» v11 => dfn'CRC v11 state
      | .«CRC@64» v12 => dfn'CRC v12 state
      | .«CRC@8» v13 => dfn'CRC v13 state)
    | .ClearExclusive v99 => dfn'ClearExclusive v99 state
    | .Data v105 =>
      (match v105 with
      | .«AddSubCarry@32» v15 => dfn'AddSubCarry v15 state
      | .«AddSubCarry@64» v16 => dfn'AddSubCarry v16 state
      | .«AddSubExtendRegister@32» v17 => dfn'AddSubExtendRegister v17 state
      | .«AddSubExtendRegister@64» v18 => dfn'AddSubExtendRegister v18 state
      | .«AddSubImmediate@32» v19 => dfn'AddSubImmediate v19 state
      | .«AddSubImmediate@64» v20 => dfn'AddSubImmediate v20 state
      | .«AddSubShiftedRegister@32» v21 => dfn'AddSubShiftedRegister v21 state
      | .«AddSubShiftedRegister@64» v22 => dfn'AddSubShiftedRegister v22 state
      | .«BitfieldMove@32» v23 => dfn'BitfieldMove v23 state
      | .«BitfieldMove@64» v24 => dfn'BitfieldMove v24 state
      | .«ConditionalCompareImmediate@32» v25 => dfn'ConditionalCompareImmediate v25 state
      | .«ConditionalCompareImmediate@64» v26 => dfn'ConditionalCompareImmediate v26 state
      | .«ConditionalCompareRegister@32» v27 => dfn'ConditionalCompareRegister v27 state
      | .«ConditionalCompareRegister@64» v28 => dfn'ConditionalCompareRegister v28 state
      | .«ConditionalSelect@32» v29 => dfn'ConditionalSelect v29 state
      | .«ConditionalSelect@64» v30 => dfn'ConditionalSelect v30 state
      | .«CountLeading@32» v31 => dfn'CountLeading v31 state
      | .«CountLeading@64» v32 => dfn'CountLeading v32 state
      | .«Division@32» v33 => dfn'Division v33 state
      | .«Division@64» v34 => dfn'Division v34 state
      | .«ExtractRegister@32» v35 => dfn'ExtractRegister v35 state
      | .«ExtractRegister@64» v36 => dfn'ExtractRegister v36 state
      | .«LogicalImmediate@32» v37 => dfn'LogicalImmediate v37 state
      | .«LogicalImmediate@64» v38 => dfn'LogicalImmediate v38 state
      | .«LogicalShiftedRegister@32» v39 => dfn'LogicalShiftedRegister v39 state
      | .«LogicalShiftedRegister@64» v40 => dfn'LogicalShiftedRegister v40 state
      | .«MoveWide@32» v41 => dfn'MoveWide v41 state
      | .«MoveWide@64» v42 => dfn'MoveWide v42 state
      | .«MultiplyAddSub@32» v43 => dfn'MultiplyAddSub v43 state
      | .«MultiplyAddSub@64» v44 => dfn'MultiplyAddSub v44 state
      | .MultiplyAddSubLong v45 => dfn'MultiplyAddSubLong v45 state
      | .MultiplyHigh v46 => dfn'MultiplyHigh v46 state
      | .«Reverse@32» v47 => dfn'Reverse v47 state
      | .«Reverse@64» v48 => dfn'Reverse v48 state
      | .«Shift@32» v49 => dfn'Shift v49 state
      | .«Shift@64» v50 => dfn'Shift v50 state)
    | .Debug v106 =>
      (match v106 with
      | .Breakpoint v52 => dfn'Breakpoint v52 state
      | .DebugRestore => dfn'DebugRestore state
      | .DebugSwitch v53 => dfn'DebugSwitch v53 state
      | .Halt v54 => dfn'Halt v54 state)
    | .FloatingPoint v107 =>
      (match v107 with
      | .FAbs v56 => dfn'FAbs v56 state
      | .FAdd v57 => dfn'FAdd v57 state
      | .FCompare v58 => dfn'FCompare v58 state
      | .FDiv v59 => dfn'FDiv v59 state
      | .FFromInt32 v60 => dfn'FFromInt32 v60 state
      | .FMAdd v61 => dfn'FMAdd v61 state
      | .FMov v62 => dfn'FMov v62 state
      | .«FMovFromGeneral@32» v63 => dfn'FMovFromGeneral v63 state
      | .«FMovFromGeneral@64» v64 => dfn'FMovFromGeneral v64 state
      | .«FMovToGeneral@32» v65 => dfn'FMovToGeneral v65 state
      | .«FMovToGeneral@64» v66 => dfn'FMovToGeneral v66 state
      | .FMul v67 => dfn'FMul v67 state
      | .FNeg v68 => dfn'FNeg v68 state
      | .FSqrt v69 => dfn'FSqrt v69 state
      | .FSub v70 => dfn'FSub v70 state
      | .FToInt32 v71 => dfn'FToInt32 v71 state)
    | .Hint v100 => dfn'Hint v100 state
    | .LoadStore v109 =>
      (match v109 with
      | .«LoadLiteral@32» v73 => dfn'LoadLiteral v73 state
      | .«LoadLiteral@64» v74 => dfn'LoadLiteral v74 state
      | .«LoadStoreAcquire@16» v75 => dfn'LoadStoreAcquire v75 state
      | .«LoadStoreAcquire@32» v76 => dfn'LoadStoreAcquire v76 state
      | .«LoadStoreAcquire@64» v77 => dfn'LoadStoreAcquire v77 state
      | .«LoadStoreAcquire@8» v78 => dfn'LoadStoreAcquire v78 state
      | .«LoadStoreAcquirePair@128» v79 => dfn'LoadStoreAcquirePair v79 state
      | .«LoadStoreAcquirePair@64» v80 => dfn'LoadStoreAcquirePair v80 state
      | .«LoadStoreImmediate@16» v81 => dfn'LoadStoreImmediate v81 state
      | .«LoadStoreImmediate@32» v82 => dfn'LoadStoreImmediate v82 state
      | .«LoadStoreImmediate@64» v83 => dfn'LoadStoreImmediate v83 state
      | .«LoadStoreImmediate@8» v84 => dfn'LoadStoreImmediate v84 state
      | .«LoadStorePair@32» v85 => dfn'LoadStorePair v85 state
      | .«LoadStorePair@64» v86 => dfn'LoadStorePair v86 state
      | .«LoadStoreRegister@16» v87 => dfn'LoadStoreRegister v87 state
      | .«LoadStoreRegister@32» v88 => dfn'LoadStoreRegister v88 state
      | .«LoadStoreRegister@64» v89 => dfn'LoadStoreRegister v89 state
      | .«LoadStoreRegister@8» v90 => dfn'LoadStoreRegister v90 state)
    | .MemoryBarrier v101 => dfn'MemoryBarrier v101 state
    | .Reserved => dfn'Reserved state
    | .System v111 =>
      (match v111 with
      | .ExceptionReturn => dfn'ExceptionReturn state
      | .HypervisorCall v92 => dfn'HypervisorCall v92 state
      | .MoveImmediateProcState v93 => dfn'MoveImmediateProcState v93 state
      | .MoveSystemRegister v94 => dfn'MoveSystemRegister v94 state
      | .SecureMonitorCall v95 => dfn'SecureMonitorCall v95 state
      | .SupervisorCall v96 => dfn'SupervisorCall v96 state
      | .SystemInstruction v97 => dfn'SystemInstruction v97 state)
    | .Unallocated => dfn'Unallocated state

/- HOL4: ∀state.
    Next state =
    (let
       (v,s) = Fetch (state with branch_hint := NONE);
       s = Run (Decode v) s
     in
       if ¬IS_SOME s.branch_hint then s with PC := s.PC + 4w else s) -/
def Next (state : arm8_state) : arm8_state :=
  let (v, s) := Fetch { state with branch_hint := none };
  let s := Run (Decode v) s;
  if ¬IS_SOME (arm8_state.branch_hint s) then { s with PC := word_add (arm8_state.PC s) (n2w 4) } else s

inductive MachineCode where
  | ARM8 (_ : word (Fin 32))
  | BadCode (_ : List char)
  deriving Inhabited

/- HOL4: MemBarrierOp2num MemBarrierOp_DSB = 0 ∧ MemBarrierOp2num MemBarrierOp_DMB = 1 ∧ MemBarrierOp2num MemBarrierOp_ISB = 2 -/
def MemBarrierOp2num : MemBarrierOp → Nat
  | MemBarrierOp.MemBarrierOp_DSB => 0
  | MemBarrierOp.MemBarrierOp_DMB => 1
  | MemBarrierOp.MemBarrierOp_ISB => 2

/- HOL4: SystemHintOp2num SystemHintOp_NOP = 0 ∧ SystemHintOp2num SystemHintOp_YIELD = 1 ∧
  SystemHintOp2num SystemHintOp_WFE = 2 ∧ SystemHintOp2num SystemHintOp_WFI = 3 ∧
  SystemHintOp2num SystemHintOp_SEV = 4 ∧ SystemHintOp2num SystemHintOp_SEVL = 5 -/
def SystemHintOp2num : SystemHintOp → Nat
  | SystemHintOp.SystemHintOp_NOP => 0
  | SystemHintOp.SystemHintOp_YIELD => 1
  | SystemHintOp.SystemHintOp_WFE => 2
  | SystemHintOp.SystemHintOp_WFI => 3
  | SystemHintOp.SystemHintOp_SEV => 4
  | SystemHintOp.SystemHintOp_SEVL => 5

/- HOL4: ∀i. e_branch i =
      case i of
        BranchConditional (imm,cd) =>
          (let
             imm19 = (20 >< 2) imm
           in
             if imm = sw2sw (imm19 @@ 0w) then ARM8 (84w @@ imm19 @@ 0w @@ cd) else BadCode "BranchConditional")
      | BranchImmediate (imm',btype) =>
        (let
           imm26 = (27 >< 2) imm'
         in
           if imm' = sw2sw (imm26 @@ 0w) ∧ btype ∈ {BranchType_CALL; BranchType_JMP} then
             ARM8 (v2w [btype = BranchType_CALL] @@ 5w @@ imm26)
           else BadCode "BranchImmediate")
      | BranchRegister (rn,btype') =>
        (let
           opc =
             case btype' of
               BranchType_CALL => 1w
             | BranchType_ERET => 3w
             | BranchType_DBGEXIT => 3w
             | BranchType_RET => 2w
             | BranchType_JMP => 0w
             | BranchType_EXCEPTION => 3w
             | BranchType_UNKNOWN => 3w
         in
           if opc = 3w then BadCode "BranchRegister" else ARM8 (428w @@ opc @@ 1984w @@ rn @@ 0w))
      | CompareAndBranch@32 (v13,iszero,offset,rt) =>
        (let
           imm19 = (20 >< 2) offset
         in
           if offset = sw2sw (imm19 @@ 0w) then ARM8 (26w @@ v2w [¬iszero] @@ imm19 @@ rt)
           else BadCode "CompareAndBranch32")
      | CompareAndBranch@64 (v19,iszero',offset',rt') =>
        (let
           imm19 = (20 >< 2) offset'
         in
           if offset' = sw2sw (imm19 @@ 0w) then ARM8 (90w @@ v2w [¬iszero'] @@ imm19 @@ rt')
           else BadCode "CompareAndBranch64")
      | TestBitAndBranch@32 (v25,bit_pos,bit_val,offset'',rt'') =>
        (let
           imm14 = (15 >< 2) offset''
         in
           if offset'' = sw2sw (imm14 @@ 0w) ∧ ¬word_bit 5 bit_pos then
             ARM8 (27w @@ v2w [bit_val] @@ (4 >< 0) bit_pos @@ imm14 @@ rt'')
           else BadCode "TestBitAndBranch32")
      | TestBitAndBranch@64 (v33,bit_pos',bit_val',offset'³',rt'³') =>
        (let
           imm14 = (15 >< 2) offset'³'
         in
           if offset'³' = sw2sw (imm14 @@ 0w) ∧ word_bit 5 bit_pos' then
             ARM8 (91w @@ v2w [bit_val'] @@ (4 >< 0) bit_pos' @@ imm14 @@ rt'³')
           else BadCode "TestBitAndBranch64") -/
def e_branch (i : Branch) : MachineCode :=
  match i with
  | .BranchConditional v =>
    (match v with
    | (imm, cd) =>
      let imm19 := (word_extract 20 2 imm : word (Fin 19));
      if imm = sw2sw (word_concat imm19 (n2w 0 : word (Fin 2)) : word (Fin 21)) then
        MachineCode.ARM8
          (word_concat (n2w 84 : word (Fin 8))
            (word_concat imm19 (word_concat (n2w 0 : word (Fin 1)) cd : word (Fin 5)) : word (Fin 24)))
      else MachineCode.BadCode (lit "BranchConditional"))
  | .BranchImmediate v1 =>
    (match v1 with
    | (imm', btype) =>
      let imm26 := (word_extract 27 2 imm' : word (Fin 26));
      if
          imm' = sw2sw (word_concat imm26 (n2w 0 : word (Fin 2)) : word (Fin 28)) ∧
            IN btype (INSERT BranchType.BranchType_CALL (INSERT BranchType.BranchType_JMP EMPTY)) then
        MachineCode.ARM8
          (word_concat (v2w [btype = BranchType.BranchType_CALL] : word (Fin 1))
            (word_concat (n2w 5 : word (Fin 5)) imm26 : word (Fin 31)))
      else MachineCode.BadCode (lit "BranchImmediate"))
  | .BranchRegister v2 =>
    (match v2 with
    | (rn, btype') =>
      let opc :=
        match btype' with
        | .BranchType_CALL => (n2w 1 : word (Fin 2))
        | .BranchType_RET => (n2w 2 : word (Fin 2))
        | .BranchType_JMP => (n2w 0 : word (Fin 2))
        | _ => (n2w 3 : word (Fin 2));
      if opc = n2w 3 then MachineCode.BadCode (lit "BranchRegister")
      else
        MachineCode.ARM8
          (word_concat (n2w 428 : word (Fin 9))
            (word_concat opc
                (word_concat (n2w 1984 : word (Fin 11)) (word_concat rn (n2w 0 : word (Fin 5)) : word (Fin 10)) :
                  word (Fin 21)) :
              word (Fin 23))))
  | .«CompareAndBranch@32» v3 =>
    (match v3 with
    | (_, v14) =>
      match v14 with
      | (iszero, v16) =>
        match v16 with
        | (offset, rt) =>
          let imm19 := (word_extract 20 2 offset : word (Fin 19));
          if offset = sw2sw (word_concat imm19 (n2w 0 : word (Fin 2)) : word (Fin 21)) then
            MachineCode.ARM8
              (word_concat (n2w 26 : word (Fin 7))
                (word_concat (v2w [¬iszero] : word (Fin 1)) (word_concat imm19 rt : word (Fin 24)) : word (Fin 25)))
          else MachineCode.BadCode (lit "CompareAndBranch32"))
  | .«CompareAndBranch@64» v4 =>
    (match v4 with
    | (_, v20) =>
      match v20 with
      | (iszero', v22) =>
        match v22 with
        | (offset', rt') =>
          let imm19 := (word_extract 20 2 offset' : word (Fin 19));
          if offset' = sw2sw (word_concat imm19 (n2w 0 : word (Fin 2)) : word (Fin 21)) then
            MachineCode.ARM8
              (word_concat (n2w 90 : word (Fin 7))
                (word_concat (v2w [¬iszero'] : word (Fin 1)) (word_concat imm19 rt' : word (Fin 24)) : word (Fin 25)))
          else MachineCode.BadCode (lit "CompareAndBranch64"))
  | .«TestBitAndBranch@32» v5 =>
    (match v5 with
    | (_, v26) =>
      match v26 with
      | (bit_pos, v28) =>
        match v28 with
        | (bit_val, v30) =>
          match v30 with
          | (offset'', rt'') =>
            let imm14 := (word_extract 15 2 offset'' : word (Fin 14));
            if offset'' = sw2sw (word_concat imm14 (n2w 0 : word (Fin 2)) : word (Fin 16)) ∧ ¬word_bit 5 bit_pos then
              MachineCode.ARM8
                (word_concat (n2w 27 : word (Fin 7))
                  (word_concat (v2w [bit_val] : word (Fin 1))
                      (word_concat (word_extract 4 0 bit_pos : word (Fin 5)) (word_concat imm14 rt'' : word (Fin 19)) :
                        word (Fin 24)) :
                    word (Fin 25)))
            else MachineCode.BadCode (lit "TestBitAndBranch32"))
  | .«TestBitAndBranch@64» v6 =>
    match v6 with
    | (_, v34) =>
      match v34 with
      | (bit_pos', v36) =>
        match v36 with
        | (bit_val', v38) =>
          match v38 with
          | (offset''', rt''') =>
            let imm14 := (word_extract 15 2 offset''' : word (Fin 14));
            if offset''' = sw2sw (word_concat imm14 (n2w 0 : word (Fin 2)) : word (Fin 16)) ∧ word_bit 5 bit_pos' then
              MachineCode.ARM8
                (word_concat (n2w 91 : word (Fin 7))
                  (word_concat (v2w [bit_val'] : word (Fin 1))
                      (word_concat (word_extract 4 0 bit_pos' : word (Fin 5))
                          (word_concat imm14 rt''' : word (Fin 19)) :
                        word (Fin 24)) :
                    word (Fin 25)))
            else MachineCode.BadCode (lit "TestBitAndBranch64")

/- HOL4: ∀i. e_crc i =
      case i of
        CRC@16 (v4,c',rm',rn',rd') => 214w @@ rm' @@ 2w @@ v2w [c'] @@ 1w @@ rn' @@ rd'
      | CRC@32 (v12,c'',rm'',rn'',rd'') => 214w @@ rm'' @@ 2w @@ v2w [c''] @@ 2w @@ rn'' @@ rd''
      | CRC@64 (v20,c'³',rm'³',rn'³',rd'³') => 1238w @@ rm'³' @@ 2w @@ v2w [c'³'] @@ 3w @@ rn'³' @@ rd'³'
      | CRC@8 (v28,c,rm,rn,rd) => 214w @@ rm @@ 2w @@ v2w [c] @@ 0w @@ rn @@ rd -/
def e_crc (i : CRCExt) : word (Fin 32) :=
  match i with
  | .«CRC@16» v =>
    (match v with
    | (_, v5) =>
      match v5 with
      | (c', v7) =>
        match v7 with
        | (rm', v9) =>
          match v9 with
          | (rn', rd') =>
            word_concat (n2w 214 : word (Fin 11))
              (word_concat rm'
                  (word_concat (n2w 2 : word (Fin 3))
                      (word_concat (v2w [c'] : word (Fin 1))
                          (word_concat (n2w 1 : word (Fin 2)) (word_concat rn' rd' : word (Fin 10)) : word (Fin 12)) :
                        word (Fin 13)) :
                    word (Fin 16)) :
                word (Fin 21)))
  | .«CRC@32» v1 =>
    (match v1 with
    | (_, v13) =>
      match v13 with
      | (c'', v15) =>
        match v15 with
        | (rm'', v17) =>
          match v17 with
          | (rn'', rd'') =>
            word_concat (n2w 214 : word (Fin 11))
              (word_concat rm''
                  (word_concat (n2w 2 : word (Fin 3))
                      (word_concat (v2w [c''] : word (Fin 1))
                          (word_concat (n2w 2 : word (Fin 2)) (word_concat rn'' rd'' : word (Fin 10)) : word (Fin 12)) :
                        word (Fin 13)) :
                    word (Fin 16)) :
                word (Fin 21)))
  | .«CRC@64» v2 =>
    (match v2 with
    | (_, v21) =>
      match v21 with
      | (c''', v23) =>
        match v23 with
        | (rm''', v25) =>
          match v25 with
          | (rn''', rd''') =>
            word_concat (n2w 1238 : word (Fin 11))
              (word_concat rm'''
                  (word_concat (n2w 2 : word (Fin 3))
                      (word_concat (v2w [c'''] : word (Fin 1))
                          (word_concat (n2w 3 : word (Fin 2)) (word_concat rn''' rd''' : word (Fin 10)) :
                            word (Fin 12)) :
                        word (Fin 13)) :
                    word (Fin 16)) :
                word (Fin 21)))
  | .«CRC@8» v3 =>
    match v3 with
    | (_, v29) =>
      match v29 with
      | (c, v31) =>
        match v31 with
        | (rm, v33) =>
          match v33 with
          | (rn, rd) =>
            word_concat (n2w 214 : word (Fin 11))
              (word_concat rm
                  (word_concat (n2w 2 : word (Fin 3))
                      (word_concat (v2w [c] : word (Fin 1))
                          (word_concat (n2w 0 : word (Fin 2)) (word_concat rn rd : word (Fin 10)) : word (Fin 12)) :
                        word (Fin 13)) :
                    word (Fin 16)) :
                word (Fin 21))

/- HOL4: ∀w b.
    CountTrailing (b,w) = if (word_bit 0 w ⇔ b) ∨ if b then w = 0w else w = -1w then 0 else 1 + CountTrailing (b,w ⋙ 1) -/
def CountTrailing {N : Type} : Prop × word N → Nat
  | (b, w) =>
    if word_bit 0 w = b ∨ if b then w = n2w 0 else w = word_2comp (n2w 1) then 0
    else (1 : Nat) + CountTrailing (b, word_lsr w 1)
  termination_by x => w2n x.2
  decreasing_by
    rename_i h
    refine w2n_lsr_lt _ fun h0 => h ?_
    subst h0
    by_cases hb : b
    · right; simp [hb]
    · left; simp [hb, word_bit, fcp_index, n2w, dimindex_ne_zero]

/- HOL4: ∀imm.
    EncodeBitMaskAux imm =
    (let
       pref0 = CountTrailing (T,imm)
     in
       if pref0 = 0 then
         (let
            pref1 = CountTrailing (F,imm);
            run0 = CountTrailing (T,imm ⇄ pref1);
            run1 = CountTrailing (F,imm ⇄ (pref1 + run0))
          in
            (run0 + run1,run1,run1 − pref1))
       else
         (let
            run1 = CountTrailing (F,imm ⇄ pref0);
            run0 = CountTrailing (T,imm ⇄ (pref0 + run1))
          in
            (run0 + run1,run1,run0 + run1 − pref0))) -/
def EncodeBitMaskAux {N : Type} (imm : word N) : Nat × Nat × Nat :=
  let pref0 := CountTrailing (True, imm);
  if pref0 = 0 then
    let pref1 := CountTrailing (False, imm);
    let run0 := CountTrailing (True, word_ror imm pref1);
    let run1 := CountTrailing (False, word_ror imm (pref1 + run0));
    (run0 + run1, run1, run1 - pref1)
  else
    let run1 := CountTrailing (False, word_ror imm pref0);
    let run0 := CountTrailing (True, word_ror imm (pref0 + run1));
    (run0 + run1, run1, run0 + run1 - pref0)

/- HOL4: ∀imm.
    EncodeBitMask imm =
    (let
       (e,S,R) = EncodeBitMaskAux imm;
       (immN,imms,immr) = if e = 64 then (1w,n2w (S − 1),n2w R) else (0w,¬n2w (e * 2 − 1) ‖ n2w (S − 1),n2w R)
     in
       case DecodeBitMasks (immN,imms,immr,T) of
         NONE => NONE
       | SOME (imm2,v2) => if imm = imm2 then SOME (immN,imms,immr) else NONE) -/
def EncodeBitMask {N : Type} (imm : word N) : Option (word (Fin 1) × word (Fin 6) × word (Fin 6)) :=
  let (e, (S, R)) := EncodeBitMaskAux imm;
  let (immN, (imms, immr)) :=
    if e = 64 then (n2w 1, n2w (S - 1), n2w R)
    else (n2w 0, word_or (word_1comp (n2w (e * 2 - 1))) (n2w (S - 1)), n2w R);
  match DecodeBitMasks (immN, imms, immr, True) with
  | none => none
  | some v =>
    match v with
    | (imm2, _) => if imm = imm2 then some (immN, imms, immr) else none

/- HOL4: ∀opc setflags.
    EncodeLogicalOp (opc,setflags) =
    case (opc,setflags) of
      (LogicalOp_AND,T) => SOME 3w
    | (LogicalOp_ORR,T) => NONE
    | (LogicalOp_EOR,T) => NONE
    | (LogicalOp_AND,F) => SOME 0w
    | (LogicalOp_ORR,F) => SOME 1w
    | (LogicalOp_EOR,F) => SOME 2w -/
def EncodeLogicalOp : LogicalOp × Prop → Option (word (Fin 2))
  | (opc, setflags) =>
    match (opc, setflags) with
    | (v2, v3) =>
      if v3 then
        match v2 with
        | .LogicalOp_AND => some (n2w 3)
        | _ => none
      else
        match v2 with
        | .LogicalOp_AND => some (n2w 0)
        | .LogicalOp_ORR => some (n2w 1)
        | .LogicalOp_EOR => some (n2w 2)

/- HOL4: ExtendType2num ExtendType_UXTB = 0 ∧ ExtendType2num ExtendType_UXTH = 1 ∧ ExtendType2num ExtendType_UXTW = 2 ∧
  ExtendType2num ExtendType_UXTX = 3 ∧ ExtendType2num ExtendType_SXTB = 4 ∧ ExtendType2num ExtendType_SXTH = 5 ∧
  ExtendType2num ExtendType_SXTW = 6 ∧ ExtendType2num ExtendType_SXTX = 7 -/
def ExtendType2num : ExtendType → Nat
  | ExtendType.ExtendType_UXTB => 0
  | ExtendType.ExtendType_UXTH => 1
  | ExtendType.ExtendType_UXTW => 2
  | ExtendType.ExtendType_UXTX => 3
  | ExtendType.ExtendType_SXTB => 4
  | ExtendType.ExtendType_SXTH => 5
  | ExtendType.ExtendType_SXTW => 6
  | ExtendType.ExtendType_SXTX => 7

/- HOL4: RevOp2num RevOp_RBIT = 0 ∧ RevOp2num RevOp_REV16 = 1 ∧ RevOp2num RevOp_REV32 = 2 ∧ RevOp2num RevOp_REV64 = 3 -/
def RevOp2num : RevOp → Nat
  | RevOp.RevOp_RBIT => 0
  | RevOp.RevOp_REV16 => 1
  | RevOp.RevOp_REV32 => 2
  | RevOp.RevOp_REV64 => 3

/- HOL4: ShiftType2num ShiftType_LSL = 0 ∧ ShiftType2num ShiftType_LSR = 1 ∧ ShiftType2num ShiftType_ASR = 2 ∧
  ShiftType2num ShiftType_ROR = 3 -/
def ShiftType2num : ShiftType → Nat
  | ShiftType.ShiftType_LSL => 0
  | ShiftType.ShiftType_LSR => 1
  | ShiftType.ShiftType_ASR => 2
  | ShiftType.ShiftType_ROR => 3

/- HOL4: ∀sf. e_sf sf = v2w [word_len 0w = 64] -/
def e_sf {N : Type} (sf : word N) : word (Fin 1) := v2w [word_len (n2w 0 : word N) = 64]

/- HOL4: ∀i. e_data i =
      case i of
        AddSubCarry@32 (v42,opc'⁶',s'⁶',rm'⁴',rn'⁶',rd'⁶') =>
          ARM8 (0w @@ v2w [opc'⁶'] @@ v2w [s'⁶'] @@ 208w @@ rm'⁴' @@ 0w @@ rn'⁶' @@ rd'⁶')
      | AddSubCarry@64 (v52,opc'⁷',s'⁷',rm'⁵',rn'⁷',rd'⁷') =>
        ARM8 (1w @@ v2w [opc'⁷'] @@ v2w [s'⁷'] @@ 208w @@ rm'⁵' @@ 0w @@ rn'⁷' @@ rd'⁷')
      | AddSubExtendRegister@32 (sf,opc'',s'',rm'',sty,imm3,rn'',rd'') =>
        ARM8 (e_sf sf @@ v2w [opc''] @@ v2w [s''] @@ 89w @@ rm'' @@ n2w (ExtendType2num sty) @@ imm3 @@ rn'' @@ rd'')
      | AddSubExtendRegister@64 (sf',opc'³',s'³',rm'³',sty',imm3',rn'³',rd'³') =>
        ARM8
          (e_sf sf' @@ v2w [opc'³'] @@ v2w [s'³'] @@ 89w @@ rm'³' @@ n2w (ExtendType2num sty') @@ imm3' @@ rn'³' @@
           rd'³')
      | AddSubImmediate@32 (sf'',opc'⁴',s'⁴',imm,rn'⁴',rd'⁴') =>
        if imm && ¬4095w = 0w then
          ARM8 (e_sf sf'' @@ v2w [opc'⁴'] @@ v2w [s'⁴'] @@ 68w @@ (11 >< 0) imm @@ rn'⁴' @@ rd'⁴')
        else if imm && ¬0xFFF000w = 0w then
          ARM8 (e_sf sf'' @@ v2w [opc'⁴'] @@ v2w [s'⁴'] @@ 69w @@ (23 >< 12) imm @@ rn'⁴' @@ rd'⁴')
        else BadCode "AddSubImmediate"
      | AddSubImmediate@64 (sf'³',opc'⁵',s'⁵',imm',rn'⁵',rd'⁵') =>
        if imm' && ¬4095w = 0w then
          ARM8 (e_sf sf'³' @@ v2w [opc'⁵'] @@ v2w [s'⁵'] @@ 68w @@ (11 >< 0) imm' @@ rn'⁵' @@ rd'⁵')
        else if imm' && ¬0xFFF000w = 0w then
          ARM8 (e_sf sf'³' @@ v2w [opc'⁵'] @@ v2w [s'⁵'] @@ 69w @@ (23 >< 12) imm' @@ rn'⁵' @@ rd'⁵')
        else BadCode "AddSubImmediate"
      | AddSubShiftedRegister@32 (v110,opc,s,sh,rm,imm6,rn,rd) =>
        if word_bit 5 imm6 then BadCode "AddSubShiftedRegister32"
        else ARM8 (0w @@ v2w [opc] @@ v2w [s] @@ 11w @@ n2w (ShiftType2num sh) @@ 0w @@ rm @@ imm6 @@ rn @@ rd)
      | AddSubShiftedRegister@64 (v124,opc',s',sh',rm',imm6',rn',rd') =>
        ARM8 (1w @@ v2w [opc'] @@ v2w [s'] @@ 11w @@ n2w (ShiftType2num sh') @@ 0w @@ rm' @@ imm6' @@ rn' @@ rd')
      | BitfieldMove@32 (sf'⁶',inzero,extend',wmask,tmask,immr,imms,rn'¹⁴',rd'¹⁶') =>
        (let
           sz = e_sf sf'⁶'
         in
           case case (inzero,extend') of (T,T) => SOME 0w | (T,F) => SOME 2w | (F,T) => NONE | (F,F) => SOME 1w of
             NONE => BadCode "BitfieldMove"
           | SOME opc =>
             (let
                r = n2w immr;
                s = n2w imms
              in
                if immr = w2n r ∧ imms = w2n s ∧ DecodeBitMasks (sz,s,r,F) = SOME (wmask,tmask) then
                  ARM8 (sz @@ opc @@ 38w @@ sz @@ r @@ s @@ rn'¹⁴' @@ rd'¹⁶')
                else BadCode "BitfieldMove"))
      | BitfieldMove@64 (sf'⁷',inzero',extend'',wmask',tmask',immr',imms',rn'¹⁵',rd'¹⁷') =>
        (let
           sz = e_sf sf'⁷'
         in
           case case (inzero',extend'') of (T,T) => SOME 0w | (T,F) => SOME 2w | (F,T) => NONE | (F,F) => SOME 1w of
             NONE => BadCode "BitfieldMove"
           | SOME opc =>
             (let
                r = n2w immr';
                s = n2w imms'
              in
                if immr' = w2n r ∧ imms' = w2n s ∧ DecodeBitMasks (sz,s,r,F) = SOME (wmask',tmask') then
                  ARM8 (sz @@ opc @@ 38w @@ sz @@ r @@ s @@ rn'¹⁵' @@ rd'¹⁷')
                else BadCode "BitfieldMove"))
      | ConditionalCompareImmediate@32 (sf'⁸',opc'¹⁴',imm'⁶',cd,(n,z,c,v),rn'¹⁶') =>
        (let
           imm5 = w2w imm'⁶'
         in
           if imm'⁶' = w2w imm5 then
             ARM8
               (e_sf sf'⁸' @@ v2w [opc'¹⁴'] @@ 466w @@ imm5 @@ cd @@ 2w @@ rn'¹⁶' @@ 0w @@ v2w [n] @@ v2w [z] @@
                v2w [c] @@ v2w [v])
           else BadCode "ConditionalCompareImmediate")
      | ConditionalCompareImmediate@64 (sf'⁹',opc'¹⁵',imm'⁷',cd',(n',z',c',v'),rn'¹⁷') =>
        (let
           imm5 = w2w imm'⁷'
         in
           if imm'⁷' = w2w imm5 then
             ARM8
               (e_sf sf'⁹' @@ v2w [opc'¹⁵'] @@ 466w @@ imm5 @@ cd' @@ 2w @@ rn'¹⁷' @@ 0w @@ v2w [n'] @@ v2w [z'] @@
                v2w [c'] @@ v2w [v'])
           else BadCode "ConditionalCompareImmediate")
      | ConditionalCompareRegister@32 (sf'¹⁰',opc'¹⁶',cd'',(n'',z'',c'',v''),rm'¹⁰',rn'¹⁸') =>
        ARM8
          (e_sf sf'¹⁰' @@ v2w [opc'¹⁶'] @@ 466w @@ rm'¹⁰' @@ cd'' @@ 0w @@ rn'¹⁸' @@ 0w @@ v2w [n''] @@ v2w [z''] @@
           v2w [c''] @@ v2w [v''])
      | ConditionalCompareRegister@64 (sf'¹¹',opc'¹⁷',cd'³',(n'³',z'³',c'³',v'³'),rm'¹¹',rn'¹⁹') =>
        ARM8
          (e_sf sf'¹¹' @@ v2w [opc'¹⁷'] @@ 466w @@ rm'¹¹' @@ cd'³' @@ 0w @@ rn'¹⁹' @@ 0w @@ v2w [n'³'] @@ v2w [z'³'] @@
           v2w [c'³'] @@ v2w [v'³'])
      | ConditionalSelect@32 (v234,op,o2,cd'⁴',rm'¹²',rn'²⁰',rd'¹⁸') =>
        ARM8 (0w @@ v2w [op] @@ 212w @@ rm'¹²' @@ cd'⁴' @@ 0w @@ v2w [o2] @@ rn'²⁰' @@ rd'¹⁸')
      | ConditionalSelect@64 (v246,op',o2',cd'⁵',rm'¹³',rn'²¹',rd'¹⁹') =>
        ARM8 (1w @@ v2w [op'] @@ 212w @@ rm'¹³' @@ cd'⁵' @@ 0w @@ v2w [o2'] @@ rn'²¹' @@ rd'¹⁹')
      | CountLeading@32 (v258,op'',rn'²²',rd'²⁰') => ARM8 (0xB5802w @@ v2w [op''] @@ rn'²²' @@ rd'²⁰')
      | CountLeading@64 (v264,op'³',rn'²³',rd'²¹') => ARM8 (0x1B5802w @@ v2w [op'³'] @@ rn'²³' @@ rd'²¹')
      | Division@32 (v270,o1,rm'¹⁶',rn'²⁶',rd'²⁴') => ARM8 (214w @@ rm'¹⁶' @@ 1w @@ v2w [¬o1] @@ rn'²⁶' @@ rd'²⁴')
      | Division@64 (v278,o1',rm'¹⁷',rn'²⁷',rd'²⁵') => ARM8 (1238w @@ rm'¹⁷' @@ 1w @@ v2w [¬o1'] @@ rn'²⁷' @@ rd'²⁵')
      | ExtractRegister@32 (v286,imms'',rm'¹⁴',rn'²⁴',rd'²²') =>
        if word_bit 5 imms'' then BadCode "ExtractRegister32" else ARM8 (156w @@ rm'¹⁴' @@ imms'' @@ rn'²⁴' @@ rd'²²')
      | ExtractRegister@64 (v294,imms'³',rm'¹⁵',rn'²⁵',rd'²³') => ARM8 (1182w @@ rm'¹⁵' @@ imms'³' @@ rn'²⁵' @@ rd'²³')
      | LogicalImmediate@32 (v302,opc'¹⁰',s'¹⁰',imm'⁴',rn'¹⁰',rd'¹⁰') =>
        (case (EncodeBitMask imm'⁴',EncodeLogicalOp (opc'¹⁰',s'¹⁰')) of
           (NONE,v3) => BadCode "LogicalImmediate32"
         | (SOME v5,NONE) => BadCode "LogicalImmediate32"
         | (SOME (v10,imms,immr),SOME opc) => ARM8 (0w @@ opc @@ 72w @@ immr @@ imms @@ rn'¹⁰' @@ rd'¹⁰'))
      | LogicalImmediate@64 (v312,opc'¹¹',s'¹¹',imm'⁵',rn'¹¹',rd'¹¹') =>
        (case (EncodeBitMask imm'⁵',EncodeLogicalOp (opc'¹¹',s'¹¹')) of
           (NONE,v3) => BadCode "LogicalImmediate64"
         | (SOME v5,NONE) => BadCode "LogicalImmediate64"
         | (SOME (N,imms,immr),SOME opc) => ARM8 (1w @@ opc @@ 36w @@ N @@ immr @@ imms @@ rn'¹¹' @@ rd'¹¹'))
      | LogicalShiftedRegister@32 (sf'⁴',opc'⁸',invert,s'⁸',sh'',imm'',rm'⁶',rn'⁸',rd'⁸') =>
        (case EncodeLogicalOp (opc'⁸',s'⁸') of
           NONE => BadCode "LogicalShiftedRegister"
         | SOME opc =>
           (let
              imm6 = n2w imm''
            in
              if imm'' = w2n imm6 then
                ARM8
                  (e_sf sf'⁴' @@ opc @@ 10w @@ n2w (ShiftType2num sh'') @@ v2w [invert] @@ rm'⁶' @@ imm6 @@ rn'⁸' @@
                   rd'⁸')
              else BadCode "LogicalShiftedRegister"))
      | LogicalShiftedRegister@64 (sf'⁵',opc'⁹',invert',s'⁹',sh'³',imm'³',rm'⁷',rn'⁹',rd'⁹') =>
        (case EncodeLogicalOp (opc'⁹',s'⁹') of
           NONE => BadCode "LogicalShiftedRegister"
         | SOME opc =>
           (let
              imm6 = n2w imm'³'
            in
              if imm'³' = w2n imm6 then
                ARM8
                  (e_sf sf'⁵' @@ opc @@ 10w @@ n2w (ShiftType2num sh'³') @@ v2w [invert'] @@ rm'⁷' @@ imm6 @@ rn'⁹' @@
                   rd'⁹')
              else BadCode "LogicalShiftedRegister"))
      | MoveWide@32 (v354,opc'¹²',hw,imm16,rd'¹⁴') =>
        ARM8
          (0w @@ (case opc'¹²' of MoveWideOp_N => 0w | MoveWideOp_Z => 2w | MoveWideOp_K => 3w) @@ 37w @@ hw @@ imm16 @@
           rd'¹⁴')
      | MoveWide@64 (v362,opc'¹³',hw',imm16',rd'¹⁵') =>
        ARM8
          (1w @@ (case opc'¹³' of MoveWideOp_N => 0w | MoveWideOp_Z => 2w | MoveWideOp_K => 3w) @@ 37w @@ hw' @@
           imm16' @@ rd'¹⁵')
      | MultiplyAddSub@32 (v370,o0,rm'¹⁸',ra,rn'²⁸',rd'²⁶') =>
        ARM8 (216w @@ rm'¹⁸' @@ v2w [o0] @@ ra @@ rn'²⁸' @@ rd'²⁶')
      | MultiplyAddSub@64 (v380,o0',rm'¹⁹',ra',rn'²⁹',rd'²⁷') =>
        ARM8 (1240w @@ rm'¹⁹' @@ v2w [o0'] @@ ra' @@ rn'²⁹' @@ rd'²⁷')
      | MultiplyAddSubLong (o0'',u,rm'²⁰',ra'',rn'³⁰',rd'²⁸') =>
        ARM8 (155w @@ v2w [¬u] @@ 1w @@ rm'²⁰' @@ v2w [o0''] @@ ra'' @@ rn'³⁰' @@ rd'²⁸')
      | MultiplyHigh (u',rm'²¹',rn'³¹',rd'²⁹') => ARM8 (155w @@ v2w [¬u'] @@ 2w @@ rm'²¹' @@ 31w @@ rn'³¹' @@ rd'²⁹')
      | Reverse@32 (v406,RevOp_REV64,rn'³²',rd'³⁰') => BadCode "Reverse32"
      | Reverse@32 (v406,opc'¹⁸',rn'³²',rd'³⁰') => ARM8 (0x5AC00w @@ n2w (RevOp2num opc'¹⁸') @@ rn'³²' @@ rd'³⁰')
      | Reverse@64 (v412,opc'¹⁹',rn'³³',rd'³¹') => ARM8 (0xDAC00w @@ n2w (RevOp2num opc'¹⁹') @@ rn'³³' @@ rd'³¹')
      | Shift@32 (v418,sh'⁴',rm'⁸',rn'¹²',rd'¹²') =>
        ARM8 (214w @@ rm'⁸' @@ 2w @@ n2w (ShiftType2num sh'⁴') @@ rn'¹²' @@ rd'¹²')
      | Shift@64 (v426,sh'⁵',rm'⁹',rn'¹³',rd'¹³') =>
        ARM8 (1238w @@ rm'⁹' @@ 2w @@ n2w (ShiftType2num sh'⁵') @@ rn'¹³' @@ rd'¹³') -/
def e_data (i : Data) : MachineCode :=
  match i with
  | .«AddSubCarry@32» v1 =>
    (match v1 with
    | (_, v43) =>
      match v43 with
      | (opc'''''', v45) =>
        match v45 with
        | (s'''''', v47) =>
          match v47 with
          | (rm'''', v49) =>
            match v49 with
            | (rn'''''', rd'''''') =>
              MachineCode.ARM8
                (word_concat (n2w 0 : word (Fin 1))
                  (word_concat (v2w [opc''''''] : word (Fin 1))
                      (word_concat (v2w [s''''''] : word (Fin 1))
                          (word_concat (n2w 208 : word (Fin 8))
                              (word_concat rm''''
                                  (word_concat (n2w 0 : word (Fin 6)) (word_concat rn'''''' rd'''''' : word (Fin 10)) :
                                    word (Fin 16)) :
                                word (Fin 21)) :
                            word (Fin 29)) :
                        word (Fin 30)) :
                    word (Fin 31))))
  | .«AddSubCarry@64» v4 =>
    (match v4 with
    | (_, v53) =>
      match v53 with
      | (opc''''''', v55) =>
        match v55 with
        | (s''''''', v57) =>
          match v57 with
          | (rm''''', v59) =>
            match v59 with
            | (rn''''''', rd''''''') =>
              MachineCode.ARM8
                (word_concat (n2w 1 : word (Fin 1))
                  (word_concat (v2w [opc'''''''] : word (Fin 1))
                      (word_concat (v2w [s'''''''] : word (Fin 1))
                          (word_concat (n2w 208 : word (Fin 8))
                              (word_concat rm'''''
                                  (word_concat (n2w 0 : word (Fin 6))
                                      (word_concat rn''''''' rd''''''' : word (Fin 10)) :
                                    word (Fin 16)) :
                                word (Fin 21)) :
                            word (Fin 29)) :
                        word (Fin 30)) :
                    word (Fin 31))))
  | .«AddSubExtendRegister@32» v6 =>
    (match v6 with
    | (sf, v63) =>
      match v63 with
      | (opc'', v65) =>
        match v65 with
        | (s'', v67) =>
          match v67 with
          | (rm'', v69) =>
            match v69 with
            | (sty, v71) =>
              match v71 with
              | (imm3, v73) =>
                match v73 with
                | (rn'', rd'') =>
                  MachineCode.ARM8
                    (word_concat (e_sf sf)
                      (word_concat (v2w [opc''] : word (Fin 1))
                          (word_concat (v2w [s''] : word (Fin 1))
                              (word_concat (n2w 89 : word (Fin 8))
                                  (word_concat rm''
                                      (word_concat (n2w (ExtendType2num sty) : word (Fin 3))
                                          (word_concat imm3 (word_concat rn'' rd'' : word (Fin 10)) : word (Fin 13)) :
                                        word (Fin 16)) :
                                    word (Fin 21)) :
                                word (Fin 29)) :
                            word (Fin 30)) :
                        word (Fin 31))))
  | .«AddSubExtendRegister@64» v7 =>
    (match v7 with
    | (sf', v77) =>
      match v77 with
      | (opc''', v79) =>
        match v79 with
        | (s''', v81) =>
          match v81 with
          | (rm''', v83) =>
            match v83 with
            | (sty', v85) =>
              match v85 with
              | (imm3', v87) =>
                match v87 with
                | (rn''', rd''') =>
                  MachineCode.ARM8
                    (word_concat (e_sf sf')
                      (word_concat (v2w [opc'''] : word (Fin 1))
                          (word_concat (v2w [s'''] : word (Fin 1))
                              (word_concat (n2w 89 : word (Fin 8))
                                  (word_concat rm'''
                                      (word_concat (n2w (ExtendType2num sty') : word (Fin 3))
                                          (word_concat imm3' (word_concat rn''' rd''' : word (Fin 10)) :
                                            word (Fin 13)) :
                                        word (Fin 16)) :
                                    word (Fin 21)) :
                                word (Fin 29)) :
                            word (Fin 30)) :
                        word (Fin 31))))
  | .«AddSubImmediate@32» v8 =>
    (match v8 with
    | (sf'', v91) =>
      match v91 with
      | (opc'''', v93) =>
        match v93 with
        | (s'''', v95) =>
          match v95 with
          | (imm, v97) =>
            match v97 with
            | (rn'''', rd'''') =>
              if word_and imm (word_1comp (n2w 4095)) = n2w 0 then
                MachineCode.ARM8
                  (word_concat (e_sf sf'')
                    (word_concat (v2w [opc''''] : word (Fin 1))
                        (word_concat (v2w [s''''] : word (Fin 1))
                            (word_concat (n2w 68 : word (Fin 7))
                                (word_concat (word_extract 11 0 imm : word (Fin 12))
                                    (word_concat rn'''' rd'''' : word (Fin 10)) :
                                  word (Fin 22)) :
                              word (Fin 29)) :
                          word (Fin 30)) :
                      word (Fin 31)))
              else
                if word_and imm (word_1comp (n2w 16773120)) = n2w 0 then
                  MachineCode.ARM8
                    (word_concat (e_sf sf'')
                      (word_concat (v2w [opc''''] : word (Fin 1))
                          (word_concat (v2w [s''''] : word (Fin 1))
                              (word_concat (n2w 69 : word (Fin 7))
                                  (word_concat (word_extract 23 12 imm : word (Fin 12))
                                      (word_concat rn'''' rd'''' : word (Fin 10)) :
                                    word (Fin 22)) :
                                word (Fin 29)) :
                            word (Fin 30)) :
                        word (Fin 31)))
                else MachineCode.BadCode (lit "AddSubImmediate"))
  | .«AddSubImmediate@64» v9 =>
    (match v9 with
    | (sf''', v101) =>
      match v101 with
      | (opc''''', v103) =>
        match v103 with
        | (s''''', v105) =>
          match v105 with
          | (imm', v107) =>
            match v107 with
            | (rn''''', rd''''') =>
              if word_and imm' (word_1comp (n2w 4095)) = n2w 0 then
                MachineCode.ARM8
                  (word_concat (e_sf sf''')
                    (word_concat (v2w [opc'''''] : word (Fin 1))
                        (word_concat (v2w [s'''''] : word (Fin 1))
                            (word_concat (n2w 68 : word (Fin 7))
                                (word_concat (word_extract 11 0 imm' : word (Fin 12))
                                    (word_concat rn''''' rd''''' : word (Fin 10)) :
                                  word (Fin 22)) :
                              word (Fin 29)) :
                          word (Fin 30)) :
                      word (Fin 31)))
              else
                if word_and imm' (word_1comp (n2w 16773120)) = n2w 0 then
                  MachineCode.ARM8
                    (word_concat (e_sf sf''')
                      (word_concat (v2w [opc'''''] : word (Fin 1))
                          (word_concat (v2w [s'''''] : word (Fin 1))
                              (word_concat (n2w 69 : word (Fin 7))
                                  (word_concat (word_extract 23 12 imm' : word (Fin 12))
                                      (word_concat rn''''' rd''''' : word (Fin 10)) :
                                    word (Fin 22)) :
                                word (Fin 29)) :
                            word (Fin 30)) :
                        word (Fin 31)))
                else MachineCode.BadCode (lit "AddSubImmediate"))
  | .«AddSubShiftedRegister@32» v12 =>
    (match v12 with
    | (_, v111) =>
      match v111 with
      | (opc, v113) =>
        match v113 with
        | (s, v115) =>
          match v115 with
          | (sh, v117) =>
            match v117 with
            | (rm, v119) =>
              match v119 with
              | (imm6, v121) =>
                match v121 with
                | (rn, rd) =>
                  if word_bit 5 imm6 then MachineCode.BadCode (lit "AddSubShiftedRegister32")
                  else
                    MachineCode.ARM8
                      (word_concat (n2w 0 : word (Fin 1))
                        (word_concat (v2w [opc] : word (Fin 1))
                            (word_concat (v2w [s] : word (Fin 1))
                                (word_concat (n2w 11 : word (Fin 5))
                                    (word_concat (n2w (ShiftType2num sh) : word (Fin 2))
                                        (word_concat (n2w 0 : word (Fin 1))
                                            (word_concat rm
                                                (word_concat imm6 (word_concat rn rd : word (Fin 10)) : word (Fin 16)) :
                                              word (Fin 21)) :
                                          word (Fin 22)) :
                                      word (Fin 24)) :
                                  word (Fin 29)) :
                              word (Fin 30)) :
                          word (Fin 31))))
  | .«AddSubShiftedRegister@64» v13 =>
    (match v13 with
    | (_, v125) =>
      match v125 with
      | (opc', v127) =>
        match v127 with
        | (s', v129) =>
          match v129 with
          | (sh', v131) =>
            match v131 with
            | (rm', v133) =>
              match v133 with
              | (imm6', v135) =>
                match v135 with
                | (rn', rd') =>
                  MachineCode.ARM8
                    (word_concat (n2w 1 : word (Fin 1))
                      (word_concat (v2w [opc'] : word (Fin 1))
                          (word_concat (v2w [s'] : word (Fin 1))
                              (word_concat (n2w 11 : word (Fin 5))
                                  (word_concat (n2w (ShiftType2num sh') : word (Fin 2))
                                      (word_concat (n2w 0 : word (Fin 1))
                                          (word_concat rm'
                                              (word_concat imm6' (word_concat rn' rd' : word (Fin 10)) :
                                                word (Fin 16)) :
                                            word (Fin 21)) :
                                        word (Fin 22)) :
                                    word (Fin 24)) :
                                word (Fin 29)) :
                            word (Fin 30)) :
                        word (Fin 31))))
  | .«BitfieldMove@32» v14 =>
    (match v14 with
    | (sf'''''', v139) =>
      match v139 with
      | (inzero, v141) =>
        match v141 with
        | (extend', v143) =>
          match v143 with
          | (wmask, v145) =>
            match v145 with
            | (tmask, v147) =>
              match v147 with
              | (immr, v149) =>
                match v149 with
                | (imms, v151) =>
                  match v151 with
                  | (rn'''''''''''''', rd'''''''''''''''') =>
                    let sz := e_sf sf'''''';
                    match
                      match (inzero, extend') with
                      | (v2, v3) =>
                        (if v2 then if v3 then some (n2w 0) else some (n2w 2) else if v3 then none else some (n2w 1) :
                          Option (word (Fin 2))) with
                    | none => MachineCode.BadCode (lit "BitfieldMove")
                    | some opc =>
                      let r := (n2w immr : word (Fin 6));
                      let s := (n2w imms : word (Fin 6));
                      if immr = w2n r ∧ imms = w2n s ∧ DecodeBitMasks (sz, s, r, False) = some (wmask, tmask) then
                        MachineCode.ARM8
                          (word_concat sz
                            (word_concat opc
                                (word_concat (n2w 38 : word (Fin 6))
                                    (word_concat sz
                                        (word_concat r
                                            (word_concat s
                                                (word_concat rn'''''''''''''' rd'''''''''''''''' : word (Fin 10)) :
                                              word (Fin 16)) :
                                          word (Fin 22)) :
                                      word (Fin 23)) :
                                  word (Fin 29)) :
                              word (Fin 31)))
                      else MachineCode.BadCode (lit "BitfieldMove"))
  | .«BitfieldMove@64» v15 =>
    (match v15 with
    | (sf''''''', v155) =>
      match v155 with
      | (inzero', v157) =>
        match v157 with
        | (extend'', v159) =>
          match v159 with
          | (wmask', v161) =>
            match v161 with
            | (tmask', v163) =>
              match v163 with
              | (immr', v165) =>
                match v165 with
                | (imms', v167) =>
                  match v167 with
                  | (rn''''''''''''''', rd''''''''''''''''') =>
                    let sz := e_sf sf''''''';
                    match
                      match (inzero', extend'') with
                      | (v2, v3) =>
                        (if v2 then if v3 then some (n2w 0) else some (n2w 2) else if v3 then none else some (n2w 1) :
                          Option (word (Fin 2))) with
                    | none => MachineCode.BadCode (lit "BitfieldMove")
                    | some opc =>
                      let r := (n2w immr' : word (Fin 6));
                      let s := (n2w imms' : word (Fin 6));
                      if immr' = w2n r ∧ imms' = w2n s ∧ DecodeBitMasks (sz, s, r, False) = some (wmask', tmask') then
                        MachineCode.ARM8
                          (word_concat sz
                            (word_concat opc
                                (word_concat (n2w 38 : word (Fin 6))
                                    (word_concat sz
                                        (word_concat r
                                            (word_concat s
                                                (word_concat rn''''''''''''''' rd''''''''''''''''' : word (Fin 10)) :
                                              word (Fin 16)) :
                                          word (Fin 22)) :
                                      word (Fin 23)) :
                                  word (Fin 29)) :
                              word (Fin 31)))
                      else MachineCode.BadCode (lit "BitfieldMove"))
  | .«ConditionalCompareImmediate@32» v16 =>
    (match v16 with
    | (sf'''''''', v171) =>
      match v171 with
      | (opc'''''''''''''', v173) =>
        match v173 with
        | (imm'''''', v175) =>
          match v175 with
          | (cd, v177) =>
            match v177 with
            | (v178, rn'''''''''''''''') =>
              match v178 with
              | (n, v181) =>
                match v181 with
                | (z, v183) =>
                  match v183 with
                  | (c, v) =>
                    let imm5 := (w2w imm'''''' : word (Fin 5));
                    if imm'''''' = w2w imm5 then
                      MachineCode.ARM8
                        (word_concat (e_sf sf'''''''')
                          (word_concat (v2w [opc''''''''''''''] : word (Fin 1))
                              (word_concat (n2w 466 : word (Fin 9))
                                  (word_concat imm5
                                      (word_concat cd
                                          (word_concat (n2w 2 : word (Fin 2))
                                              (word_concat rn''''''''''''''''
                                                  (word_concat (n2w 0 : word (Fin 1))
                                                      (word_concat (v2w [n] : word (Fin 1))
                                                          (word_concat (v2w [z] : word (Fin 1))
                                                              (word_concat (v2w [c] : word (Fin 1))
                                                                  (v2w [v] : word (Fin 1)) :
                                                                word (Fin 2)) :
                                                            word (Fin 3)) :
                                                        word (Fin 4)) :
                                                    word (Fin 5)) :
                                                word (Fin 10)) :
                                            word (Fin 12)) :
                                        word (Fin 16)) :
                                    word (Fin 21)) :
                                word (Fin 30)) :
                            word (Fin 31)))
                    else MachineCode.BadCode (lit "ConditionalCompareImmediate"))
  | .«ConditionalCompareImmediate@64» v17 =>
    (match v17 with
    | (sf''''''''', v187) =>
      match v187 with
      | (opc''''''''''''''', v189) =>
        match v189 with
        | (imm''''''', v191) =>
          match v191 with
          | (cd', v193) =>
            match v193 with
            | (v194, rn''''''''''''''''') =>
              match v194 with
              | (n', v197) =>
                match v197 with
                | (z', v199) =>
                  match v199 with
                  | (c', v') =>
                    let imm5 := (w2w imm''''''' : word (Fin 5));
                    if imm''''''' = w2w imm5 then
                      MachineCode.ARM8
                        (word_concat (e_sf sf''''''''')
                          (word_concat (v2w [opc'''''''''''''''] : word (Fin 1))
                              (word_concat (n2w 466 : word (Fin 9))
                                  (word_concat imm5
                                      (word_concat cd'
                                          (word_concat (n2w 2 : word (Fin 2))
                                              (word_concat rn'''''''''''''''''
                                                  (word_concat (n2w 0 : word (Fin 1))
                                                      (word_concat (v2w [n'] : word (Fin 1))
                                                          (word_concat (v2w [z'] : word (Fin 1))
                                                              (word_concat (v2w [c'] : word (Fin 1))
                                                                  (v2w [v'] : word (Fin 1)) :
                                                                word (Fin 2)) :
                                                            word (Fin 3)) :
                                                        word (Fin 4)) :
                                                    word (Fin 5)) :
                                                word (Fin 10)) :
                                            word (Fin 12)) :
                                        word (Fin 16)) :
                                    word (Fin 21)) :
                                word (Fin 30)) :
                            word (Fin 31)))
                    else MachineCode.BadCode (lit "ConditionalCompareImmediate"))
  | .«ConditionalCompareRegister@32» v18 =>
    (match v18 with
    | (sf'''''''''', v203) =>
      match v203 with
      | (opc'''''''''''''''', v205) =>
        match v205 with
        | (cd'', v207) =>
          match v207 with
          | (v208, v209) =>
            match v208 with
            | (n'', v211) =>
              match v211 with
              | (z'', v213) =>
                match v213 with
                | (c'', v'') =>
                  match v209 with
                  | (rm'''''''''', rn'''''''''''''''''') =>
                    MachineCode.ARM8
                      (word_concat (e_sf sf'''''''''')
                        (word_concat (v2w [opc''''''''''''''''] : word (Fin 1))
                            (word_concat (n2w 466 : word (Fin 9))
                                (word_concat rm''''''''''
                                    (word_concat cd''
                                        (word_concat (n2w 0 : word (Fin 2))
                                            (word_concat rn''''''''''''''''''
                                                (word_concat (n2w 0 : word (Fin 1))
                                                    (word_concat (v2w [n''] : word (Fin 1))
                                                        (word_concat (v2w [z''] : word (Fin 1))
                                                            (word_concat (v2w [c''] : word (Fin 1))
                                                                (v2w [v''] : word (Fin 1)) :
                                                              word (Fin 2)) :
                                                          word (Fin 3)) :
                                                      word (Fin 4)) :
                                                  word (Fin 5)) :
                                              word (Fin 10)) :
                                          word (Fin 12)) :
                                      word (Fin 16)) :
                                  word (Fin 21)) :
                              word (Fin 30)) :
                          word (Fin 31))))
  | .«ConditionalCompareRegister@64» v19 =>
    (match v19 with
    | (sf''''''''''', v219) =>
      match v219 with
      | (opc''''''''''''''''', v221) =>
        match v221 with
        | (cd''', v223) =>
          match v223 with
          | (v224, v225) =>
            match v224 with
            | (n''', v227) =>
              match v227 with
              | (z''', v229) =>
                match v229 with
                | (c''', v''') =>
                  match v225 with
                  | (rm''''''''''', rn''''''''''''''''''') =>
                    MachineCode.ARM8
                      (word_concat (e_sf sf''''''''''')
                        (word_concat (v2w [opc'''''''''''''''''] : word (Fin 1))
                            (word_concat (n2w 466 : word (Fin 9))
                                (word_concat rm'''''''''''
                                    (word_concat cd'''
                                        (word_concat (n2w 0 : word (Fin 2))
                                            (word_concat rn'''''''''''''''''''
                                                (word_concat (n2w 0 : word (Fin 1))
                                                    (word_concat (v2w [n'''] : word (Fin 1))
                                                        (word_concat (v2w [z'''] : word (Fin 1))
                                                            (word_concat (v2w [c'''] : word (Fin 1))
                                                                (v2w [v'''] : word (Fin 1)) :
                                                              word (Fin 2)) :
                                                          word (Fin 3)) :
                                                      word (Fin 4)) :
                                                  word (Fin 5)) :
                                              word (Fin 10)) :
                                          word (Fin 12)) :
                                      word (Fin 16)) :
                                  word (Fin 21)) :
                              word (Fin 30)) :
                          word (Fin 31))))
  | .«ConditionalSelect@32» v20 =>
    (match v20 with
    | (_, v235) =>
      match v235 with
      | (op, v237) =>
        match v237 with
        | (o2, v239) =>
          match v239 with
          | (cd'''', v241) =>
            match v241 with
            | (rm'''''''''''', v243) =>
              match v243 with
              | (rn'''''''''''''''''''', rd'''''''''''''''''') =>
                MachineCode.ARM8
                  (word_concat (n2w 0 : word (Fin 1))
                    (word_concat (v2w [op] : word (Fin 1))
                        (word_concat (n2w 212 : word (Fin 9))
                            (word_concat rm''''''''''''
                                (word_concat cd''''
                                    (word_concat (n2w 0 : word (Fin 1))
                                        (word_concat (v2w [o2] : word (Fin 1))
                                            (word_concat rn'''''''''''''''''''' rd'''''''''''''''''' : word (Fin 10)) :
                                          word (Fin 11)) :
                                      word (Fin 12)) :
                                  word (Fin 16)) :
                              word (Fin 21)) :
                          word (Fin 30)) :
                      word (Fin 31))))
  | .«ConditionalSelect@64» v21 =>
    (match v21 with
    | (_, v247) =>
      match v247 with
      | (op', v249) =>
        match v249 with
        | (o2', v251) =>
          match v251 with
          | (cd''''', v253) =>
            match v253 with
            | (rm''''''''''''', v255) =>
              match v255 with
              | (rn''''''''''''''''''''', rd''''''''''''''''''') =>
                MachineCode.ARM8
                  (word_concat (n2w 1 : word (Fin 1))
                    (word_concat (v2w [op'] : word (Fin 1))
                        (word_concat (n2w 212 : word (Fin 9))
                            (word_concat rm'''''''''''''
                                (word_concat cd'''''
                                    (word_concat (n2w 0 : word (Fin 1))
                                        (word_concat (v2w [o2'] : word (Fin 1))
                                            (word_concat rn''''''''''''''''''''' rd''''''''''''''''''' :
                                              word (Fin 10)) :
                                          word (Fin 11)) :
                                      word (Fin 12)) :
                                  word (Fin 16)) :
                              word (Fin 21)) :
                          word (Fin 30)) :
                      word (Fin 31))))
  | .«CountLeading@32» v22 =>
    (match v22 with
    | (_, v259) =>
      match v259 with
      | (op'', v261) =>
        match v261 with
        | (rn'''''''''''''''''''''', rd'''''''''''''''''''') =>
          MachineCode.ARM8
            (word_concat (n2w 743426 : word (Fin 21))
              (word_concat (v2w [op''] : word (Fin 1))
                  (word_concat rn'''''''''''''''''''''' rd'''''''''''''''''''' : word (Fin 10)) :
                word (Fin 11))))
  | .«CountLeading@64» v23 =>
    (match v23 with
    | (_, v265) =>
      match v265 with
      | (op''', v267) =>
        match v267 with
        | (rn''''''''''''''''''''''', rd''''''''''''''''''''') =>
          MachineCode.ARM8
            (word_concat (n2w 1792002 : word (Fin 21))
              (word_concat (v2w [op'''] : word (Fin 1))
                  (word_concat rn''''''''''''''''''''''' rd''''''''''''''''''''' : word (Fin 10)) :
                word (Fin 11))))
  | .«Division@32» v24 =>
    (match v24 with
    | (_, v271) =>
      match v271 with
      | (o1, v273) =>
        match v273 with
        | (rm'''''''''''''''', v275) =>
          match v275 with
          | (rn'''''''''''''''''''''''''', rd'''''''''''''''''''''''') =>
            MachineCode.ARM8
              (word_concat (n2w 214 : word (Fin 11))
                (word_concat rm''''''''''''''''
                    (word_concat (n2w 1 : word (Fin 5))
                        (word_concat (v2w [¬o1] : word (Fin 1))
                            (word_concat rn'''''''''''''''''''''''''' rd'''''''''''''''''''''''' : word (Fin 10)) :
                          word (Fin 11)) :
                      word (Fin 16)) :
                  word (Fin 21))))
  | .«Division@64» v25 =>
    (match v25 with
    | (_, v279) =>
      match v279 with
      | (o1', v281) =>
        match v281 with
        | (rm''''''''''''''''', v283) =>
          match v283 with
          | (rn''''''''''''''''''''''''''', rd''''''''''''''''''''''''') =>
            MachineCode.ARM8
              (word_concat (n2w 1238 : word (Fin 11))
                (word_concat rm'''''''''''''''''
                    (word_concat (n2w 1 : word (Fin 5))
                        (word_concat (v2w [¬o1'] : word (Fin 1))
                            (word_concat rn''''''''''''''''''''''''''' rd''''''''''''''''''''''''' : word (Fin 10)) :
                          word (Fin 11)) :
                      word (Fin 16)) :
                  word (Fin 21))))
  | .«ExtractRegister@32» v26 =>
    (match v26 with
    | (_, v287) =>
      match v287 with
      | (imms'', v289) =>
        match v289 with
        | (rm'''''''''''''', v291) =>
          match v291 with
          | (rn'''''''''''''''''''''''', rd'''''''''''''''''''''') =>
            if word_bit 5 imms'' then MachineCode.BadCode (lit "ExtractRegister32")
            else
              MachineCode.ARM8
                (word_concat (n2w 156 : word (Fin 11))
                  (word_concat rm''''''''''''''
                      (word_concat imms''
                          (word_concat rn'''''''''''''''''''''''' rd'''''''''''''''''''''' : word (Fin 10)) :
                        word (Fin 16)) :
                    word (Fin 21))))
  | .«ExtractRegister@64» v27 =>
    (match v27 with
    | (_, v295) =>
      match v295 with
      | (imms''', v297) =>
        match v297 with
        | (rm''''''''''''''', v299) =>
          match v299 with
          | (rn''''''''''''''''''''''''', rd''''''''''''''''''''''') =>
            MachineCode.ARM8
              (word_concat (n2w 1182 : word (Fin 11))
                (word_concat rm'''''''''''''''
                    (word_concat imms'''
                        (word_concat rn''''''''''''''''''''''''' rd''''''''''''''''''''''' : word (Fin 10)) :
                      word (Fin 16)) :
                  word (Fin 21))))
  | .«LogicalImmediate@32» v28 =>
    (match v28 with
    | (_, v303) =>
      match v303 with
      | (opc'''''''''', v305) =>
        match v305 with
        | (s'''''''''', v307) =>
          match v307 with
          | (imm'''', v309) =>
            match v309 with
            | (rn'''''''''', rd'''''''''') =>
              match (EncodeBitMask imm'''', EncodeLogicalOp (opc'''''''''', s'''''''''')) with
              | (v2, v3) =>
                match v2 with
                | none => MachineCode.BadCode (lit "LogicalImmediate32")
                | some v5 =>
                  match v3 with
                  | none => MachineCode.BadCode (lit "LogicalImmediate32")
                  | some opc =>
                    match v5 with
                    | (_, v11) =>
                      match v11 with
                      | (imms, immr) =>
                        MachineCode.ARM8
                          (word_concat (n2w 0 : word (Fin 1))
                            (word_concat opc
                                (word_concat (n2w 72 : word (Fin 7))
                                    (word_concat immr
                                        (word_concat imms (word_concat rn'''''''''' rd'''''''''' : word (Fin 10)) :
                                          word (Fin 16)) :
                                      word (Fin 22)) :
                                  word (Fin 29)) :
                              word (Fin 31))))
  | .«LogicalImmediate@64» v29 =>
    (match v29 with
    | (_, v313) =>
      match v313 with
      | (opc''''''''''', v315) =>
        match v315 with
        | (s''''''''''', v317) =>
          match v317 with
          | (imm''''', v319) =>
            match v319 with
            | (rn''''''''''', rd''''''''''') =>
              match (EncodeBitMask imm''''', EncodeLogicalOp (opc''''''''''', s''''''''''')) with
              | (v2, v3) =>
                match v2 with
                | none => MachineCode.BadCode (lit "LogicalImmediate64")
                | some v5 =>
                  match v3 with
                  | none => MachineCode.BadCode (lit "LogicalImmediate64")
                  | some opc =>
                    match v5 with
                    | (N, v11) =>
                      match v11 with
                      | (imms, immr) =>
                        MachineCode.ARM8
                          (word_concat (n2w 1 : word (Fin 1))
                            (word_concat opc
                                (word_concat (n2w 36 : word (Fin 6))
                                    (word_concat N
                                        (word_concat immr
                                            (word_concat imms
                                                (word_concat rn''''''''''' rd''''''''''' : word (Fin 10)) :
                                              word (Fin 16)) :
                                          word (Fin 22)) :
                                      word (Fin 23)) :
                                  word (Fin 29)) :
                              word (Fin 31))))
  | .«LogicalShiftedRegister@32» v30 =>
    (match v30 with
    | (sf'''', v323) =>
      match v323 with
      | (opc'''''''', v325) =>
        match v325 with
        | (invert, v327) =>
          match v327 with
          | (s'''''''', v329) =>
            match v329 with
            | (sh'', v331) =>
              match v331 with
              | (imm'', v333) =>
                match v333 with
                | (rm'''''', v335) =>
                  match v335 with
                  | (rn'''''''', rd'''''''') =>
                    match EncodeLogicalOp (opc'''''''', s'''''''') with
                    | none => MachineCode.BadCode (lit "LogicalShiftedRegister")
                    | some opc =>
                      let imm6 := (n2w imm'' : word (Fin 6));
                      if imm'' = w2n imm6 then
                        MachineCode.ARM8
                          (word_concat (e_sf sf'''')
                            (word_concat opc
                                (word_concat (n2w 10 : word (Fin 5))
                                    (word_concat (n2w (ShiftType2num sh'') : word (Fin 2))
                                        (word_concat (v2w [invert] : word (Fin 1))
                                            (word_concat rm''''''
                                                (word_concat imm6 (word_concat rn'''''''' rd'''''''' : word (Fin 10)) :
                                                  word (Fin 16)) :
                                              word (Fin 21)) :
                                          word (Fin 22)) :
                                      word (Fin 24)) :
                                  word (Fin 29)) :
                              word (Fin 31)))
                      else MachineCode.BadCode (lit "LogicalShiftedRegister"))
  | .«LogicalShiftedRegister@64» v31 =>
    (match v31 with
    | (sf''''', v339) =>
      match v339 with
      | (opc''''''''', v341) =>
        match v341 with
        | (invert', v343) =>
          match v343 with
          | (s''''''''', v345) =>
            match v345 with
            | (sh''', v347) =>
              match v347 with
              | (imm''', v349) =>
                match v349 with
                | (rm''''''', v351) =>
                  match v351 with
                  | (rn''''''''', rd''''''''') =>
                    match EncodeLogicalOp (opc''''''''', s''''''''') with
                    | none => MachineCode.BadCode (lit "LogicalShiftedRegister")
                    | some opc =>
                      let imm6 := (n2w imm''' : word (Fin 6));
                      if imm''' = w2n imm6 then
                        MachineCode.ARM8
                          (word_concat (e_sf sf''''')
                            (word_concat opc
                                (word_concat (n2w 10 : word (Fin 5))
                                    (word_concat (n2w (ShiftType2num sh''') : word (Fin 2))
                                        (word_concat (v2w [invert'] : word (Fin 1))
                                            (word_concat rm'''''''
                                                (word_concat imm6
                                                    (word_concat rn''''''''' rd''''''''' : word (Fin 10)) :
                                                  word (Fin 16)) :
                                              word (Fin 21)) :
                                          word (Fin 22)) :
                                      word (Fin 24)) :
                                  word (Fin 29)) :
                              word (Fin 31)))
                      else MachineCode.BadCode (lit "LogicalShiftedRegister"))
  | .«MoveWide@32» v32 =>
    (match v32 with
    | (_, v355) =>
      match v355 with
      | (opc'''''''''''', v357) =>
        match v357 with
        | (hw, v359) =>
          match v359 with
          | (imm16, rd'''''''''''''') =>
            MachineCode.ARM8
              (word_concat (n2w 0 : word (Fin 1))
                (word_concat
                    (match opc'''''''''''' with
                    | .MoveWideOp_N => (n2w 0 : word (Fin 2))
                    | .MoveWideOp_Z => (n2w 2 : word (Fin 2))
                    | .MoveWideOp_K => (n2w 3 : word (Fin 2)))
                    (word_concat (n2w 37 : word (Fin 6))
                        (word_concat hw (word_concat imm16 rd'''''''''''''' : word (Fin 21)) : word (Fin 23)) :
                      word (Fin 29)) :
                  word (Fin 31))))
  | .«MoveWide@64» v33 =>
    (match v33 with
    | (_, v363) =>
      match v363 with
      | (opc''''''''''''', v365) =>
        match v365 with
        | (hw', v367) =>
          match v367 with
          | (imm16', rd''''''''''''''') =>
            MachineCode.ARM8
              (word_concat (n2w 1 : word (Fin 1))
                (word_concat
                    (match opc''''''''''''' with
                    | .MoveWideOp_N => (n2w 0 : word (Fin 2))
                    | .MoveWideOp_Z => (n2w 2 : word (Fin 2))
                    | .MoveWideOp_K => (n2w 3 : word (Fin 2)))
                    (word_concat (n2w 37 : word (Fin 6))
                        (word_concat hw' (word_concat imm16' rd''''''''''''''' : word (Fin 21)) : word (Fin 23)) :
                      word (Fin 29)) :
                  word (Fin 31))))
  | .«MultiplyAddSub@32» v34 =>
    (match v34 with
    | (_, v371) =>
      match v371 with
      | (o0, v373) =>
        match v373 with
        | (rm'''''''''''''''''', v375) =>
          match v375 with
          | (ra, v377) =>
            match v377 with
            | (rn'''''''''''''''''''''''''''', rd'''''''''''''''''''''''''') =>
              MachineCode.ARM8
                (word_concat (n2w 216 : word (Fin 11))
                  (word_concat rm''''''''''''''''''
                      (word_concat (v2w [o0] : word (Fin 1))
                          (word_concat ra
                              (word_concat rn'''''''''''''''''''''''''''' rd'''''''''''''''''''''''''' :
                                word (Fin 10)) :
                            word (Fin 15)) :
                        word (Fin 16)) :
                    word (Fin 21))))
  | .«MultiplyAddSub@64» v35 =>
    (match v35 with
    | (_, v381) =>
      match v381 with
      | (o0', v383) =>
        match v383 with
        | (rm''''''''''''''''''', v385) =>
          match v385 with
          | (ra', v387) =>
            match v387 with
            | (rn''''''''''''''''''''''''''''', rd''''''''''''''''''''''''''') =>
              MachineCode.ARM8
                (word_concat (n2w 1240 : word (Fin 11))
                  (word_concat rm'''''''''''''''''''
                      (word_concat (v2w [o0'] : word (Fin 1))
                          (word_concat ra'
                              (word_concat rn''''''''''''''''''''''''''''' rd''''''''''''''''''''''''''' :
                                word (Fin 10)) :
                            word (Fin 15)) :
                        word (Fin 16)) :
                    word (Fin 21))))
  | .MultiplyAddSubLong v36 =>
    (match v36 with
    | (o0'', v391) =>
      match v391 with
      | (u, v393) =>
        match v393 with
        | (rm'''''''''''''''''''', v395) =>
          match v395 with
          | (ra'', v397) =>
            match v397 with
            | (rn'''''''''''''''''''''''''''''', rd'''''''''''''''''''''''''''') =>
              MachineCode.ARM8
                (word_concat (n2w 155 : word (Fin 8))
                  (word_concat (v2w [¬u] : word (Fin 1))
                      (word_concat (n2w 1 : word (Fin 2))
                          (word_concat rm''''''''''''''''''''
                              (word_concat (v2w [o0''] : word (Fin 1))
                                  (word_concat ra''
                                      (word_concat rn'''''''''''''''''''''''''''''' rd'''''''''''''''''''''''''''' :
                                        word (Fin 10)) :
                                    word (Fin 15)) :
                                word (Fin 16)) :
                            word (Fin 21)) :
                        word (Fin 23)) :
                    word (Fin 24))))
  | .MultiplyHigh v37 =>
    (match v37 with
    | (u', v401) =>
      match v401 with
      | (rm''''''''''''''''''''', v403) =>
        match v403 with
        | (rn''''''''''''''''''''''''''''''', rd''''''''''''''''''''''''''''') =>
          MachineCode.ARM8
            (word_concat (n2w 155 : word (Fin 8))
              (word_concat (v2w [¬u'] : word (Fin 1))
                  (word_concat (n2w 2 : word (Fin 2))
                      (word_concat rm'''''''''''''''''''''
                          (word_concat (n2w 31 : word (Fin 6))
                              (word_concat rn''''''''''''''''''''''''''''''' rd''''''''''''''''''''''''''''' :
                                word (Fin 10)) :
                            word (Fin 16)) :
                        word (Fin 21)) :
                    word (Fin 23)) :
                word (Fin 24))))
  | .«Reverse@32» v38 =>
    (match v38 with
    | (_, v407) =>
      match v407 with
      | (opc'''''''''''''''''', v409) =>
        match v409 with
        | (rn'''''''''''''''''''''''''''''''', rd'''''''''''''''''''''''''''''') =>
          if opc'''''''''''''''''' = RevOp.RevOp_REV64 then MachineCode.BadCode (lit "Reverse32")
          else
            MachineCode.ARM8
              (word_concat (n2w 371712 : word (Fin 20))
                (word_concat (n2w (RevOp2num opc'''''''''''''''''') : word (Fin 2))
                    (word_concat rn'''''''''''''''''''''''''''''''' rd'''''''''''''''''''''''''''''' : word (Fin 10)) :
                  word (Fin 12))))
  | .«Reverse@64» v39 =>
    (match v39 with
    | (_, v413) =>
      match v413 with
      | (opc''''''''''''''''''', v415) =>
        match v415 with
        | (rn''''''''''''''''''''''''''''''''', rd''''''''''''''''''''''''''''''') =>
          MachineCode.ARM8
            (word_concat (n2w 896000 : word (Fin 20))
              (word_concat (n2w (RevOp2num opc''''''''''''''''''') : word (Fin 2))
                  (word_concat rn''''''''''''''''''''''''''''''''' rd''''''''''''''''''''''''''''''' : word (Fin 10)) :
                word (Fin 12))))
  | .«Shift@32» v40 =>
    (match v40 with
    | (_, v419) =>
      match v419 with
      | (sh'''', v421) =>
        match v421 with
        | (rm'''''''', v423) =>
          match v423 with
          | (rn'''''''''''', rd'''''''''''') =>
            MachineCode.ARM8
              (word_concat (n2w 214 : word (Fin 11))
                (word_concat rm''''''''
                    (word_concat (n2w 2 : word (Fin 4))
                        (word_concat (n2w (ShiftType2num sh'''') : word (Fin 2))
                            (word_concat rn'''''''''''' rd'''''''''''' : word (Fin 10)) :
                          word (Fin 12)) :
                      word (Fin 16)) :
                  word (Fin 21))))
  | .«Shift@64» v41 =>
    match v41 with
    | (_, v427) =>
      match v427 with
      | (sh''''', v429) =>
        match v429 with
        | (rm''''''''', v431) =>
          match v431 with
          | (rn''''''''''''', rd''''''''''''') =>
            MachineCode.ARM8
              (word_concat (n2w 1238 : word (Fin 11))
                (word_concat rm'''''''''
                    (word_concat (n2w 2 : word (Fin 4))
                        (word_concat (n2w (ShiftType2num sh''''') : word (Fin 2))
                            (word_concat rn''''''''''''' rd''''''''''''' : word (Fin 10)) :
                          word (Fin 12)) :
                      word (Fin 16)) :
                  word (Fin 21)))

/- HOL4: ∀i. e_debug i =
      case i of
        Breakpoint imm16 => 1697w @@ imm16 @@ 0w
      | DebugRestore => 0xD6BF03E0w
      | DebugSwitch LL => 1701w @@ 0w @@ 0w @@ LL
      | Halt imm16' => 1698w @@ imm16' @@ 0w -/
def e_debug (i : Debug) : word (Fin 32) :=
  match i with
  | .Breakpoint imm16 =>
    word_concat (n2w 1697 : word (Fin 11)) (word_concat imm16 (n2w 0 : word (Fin 5)) : word (Fin 21))
  | .DebugRestore => n2w 3602842592
  | .DebugSwitch LL =>
    word_concat (n2w 1701 : word (Fin 11))
      (word_concat (n2w 0 : word (Fin 16)) (word_concat (n2w 0 : word (Fin 3)) LL : word (Fin 5)) : word (Fin 21))
  | .Halt imm16' => word_concat (n2w 1698 : word (Fin 11)) (word_concat imm16' (n2w 0 : word (Fin 5)) : word (Fin 21))

/- HOL4: ∀i. e_fp i =
      case i of
        FAbs (n',d') => 0x79830w @@ n' @@ d'
      | FAdd (m,n'⁶',d'⁶') => 243w @@ m @@ 10w @@ n'⁶' @@ d'⁶'
      | FCompare (n'¹⁴',m'⁴') => 243w @@ m'⁴' @@ 8w @@ n'¹⁴' @@ 0w
      | FDiv (m'³',n'⁹',d'⁹') => 243w @@ m'³' @@ 6w @@ n'⁹' @@ d'⁹'
      | FFromInt32 (n'⁵',d'⁵') => 0x79880w @@ n'⁵' @@ d'⁵'
      | FMAdd (m'⁵',a,n'¹⁵',d'¹⁴') => 250w @@ m'⁵' @@ 0w @@ a @@ n'¹⁵' @@ d'¹⁴'
      | FMov (n,d) => 0x79810w @@ n @@ d
      | FMovFromGeneral@32 (v38,n'¹²',d'¹²') => 0x789C0w @@ n'¹²' @@ d'¹²'
      | FMovFromGeneral@64 (v42,n'¹³',d'¹³') => 0x2799C0w @@ n'¹³' @@ d'¹³'
      | FMovToGeneral@32 (v46,n'¹⁰',d'¹⁰') => 0x78980w @@ n'¹⁰' @@ d'¹⁰'
      | FMovToGeneral@64 (v50,n'¹¹',d'¹¹') => 0x279980w @@ n'¹¹' @@ d'¹¹'
      | FMul (m'',n'⁸',d'⁸') => 243w @@ m'' @@ 2w @@ n'⁸' @@ d'⁸'
      | FNeg (n'',d'') => 0x79850w @@ n'' @@ d''
      | FSqrt (n'³',d'³') => 0x79870w @@ n'³' @@ d'³'
      | FSub (m',n'⁷',d'⁷') => 243w @@ m' @@ 14w @@ n'⁷' @@ d'⁷'
      | FToInt32 (n'⁴',d'⁴') => 0x79800w @@ n'⁴' @@ d'⁴' -/
def e_fp (i : FloatingPoint) : word (Fin 32) :=
  match i with
  | .FAbs v =>
    (match v with
    | (n', d') => word_concat (n2w 497712 : word (Fin 22)) (word_concat n' d' : word (Fin 10)))
  | .FAdd v1 =>
    (match v1 with
    | (m, v19) =>
      match v19 with
      | (n'''''', d'''''') =>
        word_concat (n2w 243 : word (Fin 11))
          (word_concat m
              (word_concat (n2w 10 : word (Fin 6)) (word_concat n'''''' d'''''' : word (Fin 10)) : word (Fin 16)) :
            word (Fin 21)))
  | .FCompare v2 =>
    (match v2 with
    | (n'''''''''''''', m'''') =>
      word_concat (n2w 243 : word (Fin 11))
        (word_concat m''''
            (word_concat (n2w 8 : word (Fin 6)) (word_concat n'''''''''''''' (n2w 0 : word (Fin 5)) : word (Fin 10)) :
              word (Fin 16)) :
          word (Fin 21)))
  | .FDiv v3 =>
    (match v3 with
    | (m''', v25) =>
      match v25 with
      | (n''''''''', d''''''''') =>
        word_concat (n2w 243 : word (Fin 11))
          (word_concat m'''
              (word_concat (n2w 6 : word (Fin 6)) (word_concat n''''''''' d''''''''' : word (Fin 10)) : word (Fin 16)) :
            word (Fin 21)))
  | .FFromInt32 v4 =>
    (match v4 with
    | (n''''', d''''') => word_concat (n2w 497792 : word (Fin 22)) (word_concat n''''' d''''' : word (Fin 10)))
  | .FMAdd v5 =>
    (match v5 with
    | (m''''', v31) =>
      match v31 with
      | (a, v33) =>
        match v33 with
        | (n''''''''''''''', d'''''''''''''') =>
          word_concat (n2w 250 : word (Fin 11))
            (word_concat m'''''
                (word_concat (n2w 0 : word (Fin 1))
                    (word_concat a (word_concat n''''''''''''''' d'''''''''''''' : word (Fin 10)) : word (Fin 15)) :
                  word (Fin 16)) :
              word (Fin 21)))
  | .FMov v6 =>
    (match v6 with
    | (n, d) => word_concat (n2w 497680 : word (Fin 22)) (word_concat n d : word (Fin 10)))
  | .«FMovFromGeneral@32» v7 =>
    (match v7 with
    | (_, v39) =>
      match v39 with
      | (n'''''''''''', d'''''''''''') =>
        word_concat (n2w 494016 : word (Fin 22)) (word_concat n'''''''''''' d'''''''''''' : word (Fin 10)))
  | .«FMovFromGeneral@64» v8 =>
    (match v8 with
    | (_, v43) =>
      match v43 with
      | (n''''''''''''', d''''''''''''') =>
        word_concat (n2w 2595264 : word (Fin 22)) (word_concat n''''''''''''' d''''''''''''' : word (Fin 10)))
  | .«FMovToGeneral@32» v9 =>
    (match v9 with
    | (_, v47) =>
      match v47 with
      | (n'''''''''', d'''''''''') =>
        word_concat (n2w 493952 : word (Fin 22)) (word_concat n'''''''''' d'''''''''' : word (Fin 10)))
  | .«FMovToGeneral@64» v10 =>
    (match v10 with
    | (_, v51) =>
      match v51 with
      | (n''''''''''', d''''''''''') =>
        word_concat (n2w 2595200 : word (Fin 22)) (word_concat n''''''''''' d''''''''''' : word (Fin 10)))
  | .FMul v11 =>
    (match v11 with
    | (m'', v55) =>
      match v55 with
      | (n'''''''', d'''''''') =>
        word_concat (n2w 243 : word (Fin 11))
          (word_concat m''
              (word_concat (n2w 2 : word (Fin 6)) (word_concat n'''''''' d'''''''' : word (Fin 10)) : word (Fin 16)) :
            word (Fin 21)))
  | .FNeg v12 =>
    (match v12 with
    | (n'', d'') => word_concat (n2w 497744 : word (Fin 22)) (word_concat n'' d'' : word (Fin 10)))
  | .FSqrt v13 =>
    (match v13 with
    | (n''', d''') => word_concat (n2w 497776 : word (Fin 22)) (word_concat n''' d''' : word (Fin 10)))
  | .FSub v14 =>
    (match v14 with
    | (m', v63) =>
      match v63 with
      | (n''''''', d''''''') =>
        word_concat (n2w 243 : word (Fin 11))
          (word_concat m'
              (word_concat (n2w 14 : word (Fin 6)) (word_concat n''''''' d''''''' : word (Fin 10)) : word (Fin 16)) :
            word (Fin 21)))
  | .FToInt32 v15 =>
    match v15 with
    | (n'''', d'''') => word_concat (n2w 497664 : word (Fin 22)) (word_concat n'''' d'''' : word (Fin 10))

/- HOL4: ∀size regsize_word memop acctype signed wback postindex unsigned_offset offset rn rt.
    e_LoadStoreImmediate (size,regsize_word,memop,acctype,signed,wback,postindex,unsigned_offset,offset,rn,rt) =
    (let
       sz = if memop = MemOp_PREFETCH then 3w else size;
       imm9 = (8 >< 0) offset;
       imm12 = (11 >< 0) (offset ⋙ w2n sz);
       opc = if memop = MemOp_STORE then 0w else if memop = MemOp_LOAD ∧ ¬signed then 1w else 1w @@ v2w [regsize_word]
     in
       if wback then
         if offset = sw2sw imm9 ∧ acctype = AccType_NORMAL then
           ARM8 (sz @@ 56w @@ opc @@ 0w @@ imm9 @@ v2w [¬postindex] @@ 1w @@ rn @@ rt)
         else BadCode "LoadStoreImmediate"
       else if postindex then BadCode "LoadStoreImmediate"
       else if unsigned_offset ∧ offset = w2w imm12 ≪ w2n sz ∧ acctype = AccType_NORMAL then
         ARM8 (sz @@ 57w @@ opc @@ imm12 @@ rn @@ rt)
       else if offset = sw2sw imm9 then
         ARM8 (sz @@ 56w @@ opc @@ 0w @@ imm9 @@ v2w [acctype = AccType_UNPRIV] @@ 0w @@ rn @@ rt)
       else BadCode "LoadStoreImmediate") -/
def e_LoadStoreImmediate : word (Fin 2) × Prop × MemOp × AccType × Prop × Prop × Prop × Prop × word (Fin 64) × word (Fin 5) × word (Fin 5) → MachineCode
  | (size, regsize_word, memop, acctype, signed, wback, postindex, unsigned_offset, offset, rn, rt) =>
    let sz := if memop = MemOp.MemOp_PREFETCH then n2w 3 else size;
    let imm9 := (word_extract 8 0 offset : word (Fin 9));
    let imm12 := (word_extract 11 0 (word_lsr offset (w2n sz)) : word (Fin 12));
    let opc :=
      (if memop = MemOp.MemOp_STORE then n2w 0
        else
          if memop = MemOp.MemOp_LOAD ∧ ¬signed then n2w 1
          else word_concat (n2w 1 : word (Fin 1)) (v2w [regsize_word] : word (Fin 1)) :
        word (Fin 2));
    if wback then
      if offset = sw2sw imm9 ∧ acctype = AccType.AccType_NORMAL then
        MachineCode.ARM8
          (word_concat sz
            (word_concat (n2w 56 : word (Fin 6))
                (word_concat opc
                    (word_concat (n2w 0 : word (Fin 1))
                        (word_concat imm9
                            (word_concat (v2w [¬postindex] : word (Fin 1))
                                (word_concat (n2w 1 : word (Fin 1)) (word_concat rn rt : word (Fin 10)) : word (Fin 11)) :
                              word (Fin 12)) :
                          word (Fin 21)) :
                      word (Fin 22)) :
                  word (Fin 24)) :
              word (Fin 30)))
      else MachineCode.BadCode (lit "LoadStoreImmediate")
    else
      if postindex then MachineCode.BadCode (lit "LoadStoreImmediate")
      else
        if unsigned_offset ∧ offset = word_lsl (w2w imm12) (w2n sz) ∧ acctype = AccType.AccType_NORMAL then
          MachineCode.ARM8
            (word_concat sz
              (word_concat (n2w 57 : word (Fin 6))
                  (word_concat opc (word_concat imm12 (word_concat rn rt : word (Fin 10)) : word (Fin 22)) :
                    word (Fin 24)) :
                word (Fin 30)))
        else
          if offset = sw2sw imm9 then
            MachineCode.ARM8
              (word_concat sz
                (word_concat (n2w 56 : word (Fin 6))
                    (word_concat opc
                        (word_concat (n2w 0 : word (Fin 1))
                            (word_concat imm9
                                (word_concat (v2w [acctype = AccType.AccType_UNPRIV] : word (Fin 1))
                                    (word_concat (n2w 0 : word (Fin 1)) (word_concat rn rt : word (Fin 10)) :
                                      word (Fin 11)) :
                                  word (Fin 12)) :
                              word (Fin 21)) :
                          word (Fin 22)) :
                      word (Fin 24)) :
                  word (Fin 30)))
          else MachineCode.BadCode (lit "LoadStoreImmediate")

/- HOL4: ∀size regsize_word memop signed rm extend_type shift rn rt.
    e_LoadStoreRegister (size,regsize_word,memop,signed,rm,extend_type,shift,rn,rt) =
    ARM8
      ((if memop = MemOp_PREFETCH then 3w else size) @@ 56w @@
       (if memop = MemOp_STORE then 0w else if memop = MemOp_LOAD ∧ ¬signed then 1w else (1w @@ v2w [regsize_word])) @@
       1w @@ rm @@ n2w (ExtendType2num extend_type) @@ v2w [shift ≠ 0] @@ 2w @@ rn @@ rt) -/
def e_LoadStoreRegister : word (Fin 2) × Prop × MemOp × Prop × word (Fin 5) × ExtendType × Nat × word (Fin 5) × word (Fin 5) → MachineCode
  | (size, regsize_word, memop, signed, rm, extend_type, shift, rn, rt) =>
    MachineCode.ARM8
      (word_concat (if memop = MemOp.MemOp_PREFETCH then n2w 3 else size)
        (word_concat (n2w 56 : word (Fin 6))
            (word_concat
                (if memop = MemOp.MemOp_STORE then n2w 0
                  else
                    if memop = MemOp.MemOp_LOAD ∧ ¬signed then n2w 1
                    else word_concat (n2w 1 : word (Fin 1)) (v2w [regsize_word] : word (Fin 1)) :
                  word (Fin 2))
                (word_concat (n2w 1 : word (Fin 1))
                    (word_concat rm
                        (word_concat (n2w (ExtendType2num extend_type) : word (Fin 3))
                            (word_concat (v2w [¬shift = 0] : word (Fin 1))
                                (word_concat (n2w 2 : word (Fin 2)) (word_concat rn rt : word (Fin 10)) : word (Fin 12)) :
                              word (Fin 13)) :
                          word (Fin 16)) :
                      word (Fin 21)) :
                  word (Fin 22)) :
              word (Fin 24)) :
          word (Fin 30)))

/- HOL4: ∀i. e_load_store i =
      case i of
        LoadLiteral@32 (v21,memop'⁸',signed'⁸',offset'⁴',rt'⁸') =>
          (let
             imm19 = (20 >< 2) offset'⁴';
             opc =
               case (memop'⁸',signed'⁸') of
                 (MemOp_LOAD,T) => SOME 2w
               | (MemOp_LOAD,F) => SOME 0w
               | (MemOp_STORE,v3) => NONE
               | (MemOp_PREFETCH,T) => NONE
               | (MemOp_PREFETCH,F) => SOME 3w
           in
             if IS_SOME opc ∧ offset'⁴' = sw2sw (imm19 @@ 0w) then ARM8 (THE opc @@ 24w @@ imm19 @@ rt'⁸')
             else BadCode "LoadLiteral32")
      | LoadLiteral@64 (v31,MemOp_LOAD,T,v40) => BadCode "LoadLiteral64"
      | LoadLiteral@64 (v31,MemOp_LOAD,F,offset'⁵',rt'⁹') =>
        (let
           imm19 = (20 >< 2) offset'⁵'
         in
           if offset'⁵' = sw2sw (imm19 @@ 0w) then ARM8 (88w @@ imm19 @@ rt'⁹') else BadCode "LoadLiteral64")
      | LoadLiteral@64 (v31,MemOp_STORE,v36) => BadCode "LoadLiteral64"
      | LoadLiteral@64 (v31,MemOp_PREFETCH,v36) => BadCode "LoadLiteral64"
      | LoadStoreAcquire@16 (size'¹¹',memop'¹²',acctype'⁷',excl',rn_unknown',rt_unknown'⁷',rs',rn'¹¹',rt'¹³') =>
        if
          (case word_len size'¹¹' of
             8 => size'¹¹' = 0w
           | 16 => size'¹¹' = 1w
           | 32 => size'¹¹' = 2w
           | v => size'¹¹' = 3w) ∧ memop'¹²' ∈ {MemOp_LOAD; MemOp_STORE} ∧
          acctype'⁷' ∈ {AccType_ORDERED; AccType_ATOMIC}
        then
          ARM8
            (w2w size'¹¹' @@ 8w @@ v2w [¬excl'] @@ v2w [memop'¹²' = MemOp_LOAD] @@ 0w @@ rs' @@
             v2w [acctype'⁷' = AccType_ORDERED] @@ 31w @@ rn'¹¹' @@ rt'¹³')
        else BadCode "LoadStoreAcquire"
      | LoadStoreAcquire@32 (size'¹²',memop'¹³',acctype'⁸',excl'',rn_unknown'',rt_unknown'⁸',rs'',rn'¹²',rt'¹⁴') =>
        if
          (case word_len size'¹²' of
             8 => size'¹²' = 0w
           | 16 => size'¹²' = 1w
           | 32 => size'¹²' = 2w
           | v => size'¹²' = 3w) ∧ memop'¹³' ∈ {MemOp_LOAD; MemOp_STORE} ∧
          acctype'⁸' ∈ {AccType_ORDERED; AccType_ATOMIC}
        then
          ARM8
            (w2w size'¹²' @@ 8w @@ v2w [¬excl''] @@ v2w [memop'¹³' = MemOp_LOAD] @@ 0w @@ rs'' @@
             v2w [acctype'⁸' = AccType_ORDERED] @@ 31w @@ rn'¹²' @@ rt'¹⁴')
        else BadCode "LoadStoreAcquire"
      | LoadStoreAcquire@64 (size'¹³',memop'¹⁴',acctype'⁹',excl'³',rn_unknown'³',rt_unknown'⁹',rs'³',rn'¹³',rt'¹⁵') =>
        if
          (case word_len size'¹³' of
             8 => size'¹³' = 0w
           | 16 => size'¹³' = 1w
           | 32 => size'¹³' = 2w
           | v => size'¹³' = 3w) ∧ memop'¹⁴' ∈ {MemOp_LOAD; MemOp_STORE} ∧
          acctype'⁹' ∈ {AccType_ORDERED; AccType_ATOMIC}
        then
          ARM8
            (w2w size'¹³' @@ 8w @@ v2w [¬excl'³'] @@ v2w [memop'¹⁴' = MemOp_LOAD] @@ 0w @@ rs'³' @@
             v2w [acctype'⁹' = AccType_ORDERED] @@ 31w @@ rn'¹³' @@ rt'¹⁵')
        else BadCode "LoadStoreAcquire"
      | LoadStoreAcquire@8 (size'¹⁰',memop'¹¹',acctype'⁶',excl,rn_unknown,rt_unknown'⁶',rs,rn'¹⁰',rt'¹²') =>
        if
          (case word_len size'¹⁰' of
             8 => size'¹⁰' = 0w
           | 16 => size'¹⁰' = 1w
           | 32 => size'¹⁰' = 2w
           | v => size'¹⁰' = 3w) ∧ memop'¹¹' ∈ {MemOp_LOAD; MemOp_STORE} ∧
          acctype'⁶' ∈ {AccType_ORDERED; AccType_ATOMIC}
        then
          ARM8
            (w2w size'¹⁰' @@ 8w @@ v2w [¬excl] @@ v2w [memop'¹¹' = MemOp_LOAD] @@ 0w @@ rs @@
             v2w [acctype'⁶' = AccType_ORDERED] @@ 31w @@ rn'¹⁰' @@ rt'¹²')
        else BadCode "LoadStoreAcquire"
      | LoadStoreAcquirePair@128
        (size'¹⁵',memop'¹⁶',acctype'¹¹',rn_unknown'⁵',rt_unknown'¹¹',rs'⁵',rn'¹⁵',rt'¹⁷',rt2'³') =>
        if
          size'¹⁵' = (if word_len size'¹⁵' = 64 then 2w else 3w) ∧ memop'¹⁶' ∈ {MemOp_LOAD; MemOp_STORE} ∧
          acctype'¹¹' ∈ {AccType_ORDERED; AccType_ATOMIC}
        then
          ARM8
            (w2w size'¹⁵' @@ 16w @@ v2w [memop'¹⁶' = MemOp_LOAD] @@ 1w @@ rs'⁵' @@
             v2w [acctype'¹¹' = AccType_ORDERED] @@ rt2'³' @@ rn'¹⁵' @@ rt'¹⁷')
        else BadCode "LoadStoreAcquirePair"
      | LoadStoreAcquirePair@64 (size'¹⁴',memop'¹⁵',acctype'¹⁰',rn_unknown'⁴',rt_unknown'¹⁰',rs'⁴',rn'¹⁴',rt'¹⁶',rt2'') =>
        if
          size'¹⁴' = (if word_len size'¹⁴' = 64 then 2w else 3w) ∧ memop'¹⁵' ∈ {MemOp_LOAD; MemOp_STORE} ∧
          acctype'¹⁰' ∈ {AccType_ORDERED; AccType_ATOMIC}
        then
          ARM8
            (w2w size'¹⁴' @@ 16w @@ v2w [memop'¹⁵' = MemOp_LOAD] @@ 1w @@ rs'⁴' @@
             v2w [acctype'¹⁰' = AccType_ORDERED] @@ rt2'' @@ rn'¹⁴' @@ rt'¹⁶')
        else BadCode "LoadStoreAcquirePair"
      | LoadStoreImmediate@16
        (size',regsize_word',memop',acctype',signed',wb_unknown',rt_unknown',wback',postindex',unsigned_offset',offset',
         rn',rt') =>
        e_LoadStoreImmediate
          (w2w size',regsize_word',memop',acctype',signed',wback',postindex',unsigned_offset',offset',rn',rt')
      | LoadStoreImmediate@32
        (size'',regsize_word'',memop'',acctype'',signed'',wb_unknown'',rt_unknown'',wback'',postindex'',
         unsigned_offset'',offset'',rn'',rt'') =>
        e_LoadStoreImmediate
          (w2w size'',regsize_word'',memop'',acctype'',signed'',wback'',postindex'',unsigned_offset'',offset'',rn'',rt'')
      | LoadStoreImmediate@64
        (size'³',regsize_word'³',memop'³',acctype'³',signed'³',wb_unknown'³',rt_unknown'³',wback'³',postindex'³',
         unsigned_offset'³',offset'³',rn'³',rt'³') =>
        e_LoadStoreImmediate
          (w2w size'³',regsize_word'³',memop'³',acctype'³',signed'³',wback'³',postindex'³',unsigned_offset'³',offset'³',
           rn'³',rt'³')
      | LoadStoreImmediate@8
        (size,regsize_word,memop,acctype,signed,wb_unknown,rt_unknown,wback,postindex,unsigned_offset,offset,rn,rt) =>
        e_LoadStoreImmediate (w2w size,regsize_word,memop,acctype,signed,wback,postindex,unsigned_offset,offset,rn,rt)
      | LoadStorePair@32
        (size'⁸',memop'⁹',acctype'⁴',signed'⁹',wb_unknown'⁴',rt_unknown'⁴',wback'⁴',postindex'⁴',offset'⁶',rn'⁸',rt'¹⁰',
         rt2) =>
        (let
           sf = w2w size'⁸';
           scale = 2 + w2n sf;
           imm7 = (6 >< 0) (offset'⁶' ⋙ scale)
         in
           if
             (sf = 1w ⇔ word_len size'⁸' = 64) ∧ memop'⁹' ∈ {MemOp_LOAD; MemOp_STORE} ∧
             acctype'⁴' ∈ {AccType_STREAM; AccType_NORMAL} ∧ offset'⁶' = sw2sw imm7 ≪ scale
           then
             ARM8
               (sf @@ v2w [signed'⁹'] @@ 20w @@ v2w [¬postindex'⁴'] @@ v2w [wback'⁴'] @@ v2w [memop'⁹' = MemOp_LOAD] @@
                imm7 @@ rt2 @@ rn'⁸' @@ rt'¹⁰')
           else BadCode "LoadStorePair")
      | LoadStorePair@64
        (size'⁹',memop'¹⁰',acctype'⁵',signed'¹⁰',wb_unknown'⁵',rt_unknown'⁵',wback'⁵',postindex'⁵',offset'⁷',rn'⁹',
         rt'¹¹',rt2') =>
        (let
           sf = w2w size'⁹';
           scale = 2 + w2n sf;
           imm7 = (6 >< 0) (offset'⁷' ⋙ scale)
         in
           if
             (sf = 1w ⇔ word_len size'⁹' = 64) ∧ memop'¹⁰' ∈ {MemOp_LOAD; MemOp_STORE} ∧
             acctype'⁵' ∈ {AccType_STREAM; AccType_NORMAL} ∧ offset'⁷' = sw2sw imm7 ≪ scale
           then
             ARM8
               (sf @@ v2w [signed'¹⁰'] @@ 20w @@ v2w [¬postindex'⁵'] @@ v2w [wback'⁵'] @@
                v2w [memop'¹⁰' = MemOp_LOAD] @@ imm7 @@ rt2' @@ rn'⁹' @@ rt'¹¹')
           else BadCode "LoadStorePair")
      | LoadStoreRegister@16 (size'⁵',regsize_word'⁵',memop'⁵',signed'⁵',rm',extend_type',shift',rn'⁵',rt'⁵') =>
        e_LoadStoreRegister (w2w size'⁵',regsize_word'⁵',memop'⁵',signed'⁵',rm',extend_type',shift',rn'⁵',rt'⁵')
      | LoadStoreRegister@32 (size'⁶',regsize_word'⁶',memop'⁶',signed'⁶',rm'',extend_type'',shift'',rn'⁶',rt'⁶') =>
        e_LoadStoreRegister (w2w size'⁶',regsize_word'⁶',memop'⁶',signed'⁶',rm'',extend_type'',shift'',rn'⁶',rt'⁶')
      | LoadStoreRegister@64 (size'⁷',regsize_word'⁷',memop'⁷',signed'⁷',rm'³',extend_type'³',shift'³',rn'⁷',rt'⁷') =>
        e_LoadStoreRegister (w2w size'⁷',regsize_word'⁷',memop'⁷',signed'⁷',rm'³',extend_type'³',shift'³',rn'⁷',rt'⁷')
      | LoadStoreRegister@8 (size'⁴',regsize_word'⁴',memop'⁴',signed'⁴',rm,extend_type,shift,rn'⁴',rt'⁴') =>
        e_LoadStoreRegister (w2w size'⁴',regsize_word'⁴',memop'⁴',signed'⁴',rm,extend_type,shift,rn'⁴',rt'⁴') -/
def e_load_store (i : LoadStore) : MachineCode :=
  match i with
  | .«LoadLiteral@32» v1 =>
    (match v1 with
    | (_, v22) =>
      match v22 with
      | (memop'''''''', v24) =>
        match v24 with
        | (signed'''''''', v26) =>
          match v26 with
          | (offset'''', rt'''''''') =>
            let imm19 := (word_extract 20 2 offset'''' : word (Fin 19));
            let opc :=
              match (memop'''''''', signed'''''''') with
              | (v2, v3) =>
                match v2 with
                | .MemOp_LOAD => (if v3 then some (n2w 2) else some (n2w 0) : Option (word (Fin 2)))
                | .MemOp_STORE => (none : Option (word (Fin 2)))
                | .MemOp_PREFETCH => (if v3 then none else some (n2w 3) : Option (word (Fin 2)));
            if IS_SOME opc ∧ offset'''' = sw2sw (word_concat imm19 (n2w 0 : word (Fin 2)) : word (Fin 21)) then
              MachineCode.ARM8
                (word_concat (THE opc)
                  (word_concat (n2w 24 : word (Fin 6)) (word_concat imm19 rt'''''''' : word (Fin 24)) : word (Fin 30)))
            else MachineCode.BadCode (lit "LoadLiteral32"))
  | .«LoadLiteral@64» v4 =>
    (match v4 with
    | (_, v32) =>
      match v32 with
      | (v35, v36) =>
        match v35 with
        | .MemOp_LOAD =>
          (match v36 with
          | (v39, v40) =>
            if v39 then MachineCode.BadCode (lit "LoadLiteral64")
            else
              match v40 with
              | (offset''''', rt''''''''') =>
                let imm19 := (word_extract 20 2 offset''''' : word (Fin 19));
                if offset''''' = sw2sw (word_concat imm19 (n2w 0 : word (Fin 2)) : word (Fin 21)) then
                  MachineCode.ARM8 (word_concat (n2w 88 : word (Fin 8)) (word_concat imm19 rt''''''''' : word (Fin 24)))
                else MachineCode.BadCode (lit "LoadLiteral64"))
        | _ => MachineCode.BadCode (lit "LoadLiteral64"))
  | .«LoadStoreAcquire@16» v5 =>
    (match v5 with
    | (size''''''''''', v46) =>
      match v46 with
      | (memop'''''''''''', v48) =>
        match v48 with
        | (acctype''''''', v50) =>
          match v50 with
          | (excl', v52) =>
            match v52 with
            | (_, v54) =>
              match v54 with
              | (_, v56) =>
                match v56 with
                | (rs', v58) =>
                  match v58 with
                  | (rn''''''''''', rt''''''''''''') =>
                    if
                        (if word_len size''''''''''' = 8 then size''''''''''' = n2w 0
                          else
                            if word_len size''''''''''' = 16 then size''''''''''' = n2w 1
                            else
                              if word_len size''''''''''' = 32 then size''''''''''' = n2w 2
                              else size''''''''''' = n2w 3) ∧
                          IN memop'''''''''''' (INSERT MemOp.MemOp_LOAD (INSERT MemOp.MemOp_STORE EMPTY)) ∧
                            IN acctype'''''''
                              (INSERT AccType.AccType_ORDERED (INSERT AccType.AccType_ATOMIC EMPTY)) then
                      MachineCode.ARM8
                        (word_concat (w2w size''''''''''' : word (Fin 2))
                          (word_concat (n2w 8 : word (Fin 6))
                              (word_concat (v2w [¬excl'] : word (Fin 1))
                                  (word_concat (v2w [memop'''''''''''' = MemOp.MemOp_LOAD] : word (Fin 1))
                                      (word_concat (n2w 0 : word (Fin 1))
                                          (word_concat rs'
                                              (word_concat
                                                  (v2w [acctype''''''' = AccType.AccType_ORDERED] : word (Fin 1))
                                                  (word_concat (n2w 31 : word (Fin 5))
                                                      (word_concat rn''''''''''' rt''''''''''''' : word (Fin 10)) :
                                                    word (Fin 15)) :
                                                word (Fin 16)) :
                                            word (Fin 21)) :
                                        word (Fin 22)) :
                                    word (Fin 23)) :
                                word (Fin 24)) :
                            word (Fin 30)))
                    else MachineCode.BadCode (lit "LoadStoreAcquire"))
  | .«LoadStoreAcquire@32» v6 =>
    (match v6 with
    | (size'''''''''''', v62) =>
      match v62 with
      | (memop''''''''''''', v64) =>
        match v64 with
        | (acctype'''''''', v66) =>
          match v66 with
          | (excl'', v68) =>
            match v68 with
            | (_, v70) =>
              match v70 with
              | (_, v72) =>
                match v72 with
                | (rs'', v74) =>
                  match v74 with
                  | (rn'''''''''''', rt'''''''''''''') =>
                    if
                        (if word_len size'''''''''''' = 8 then size'''''''''''' = n2w 0
                          else
                            if word_len size'''''''''''' = 16 then size'''''''''''' = n2w 1
                            else
                              if word_len size'''''''''''' = 32 then size'''''''''''' = n2w 2
                              else size'''''''''''' = n2w 3) ∧
                          IN memop''''''''''''' (INSERT MemOp.MemOp_LOAD (INSERT MemOp.MemOp_STORE EMPTY)) ∧
                            IN acctype''''''''
                              (INSERT AccType.AccType_ORDERED (INSERT AccType.AccType_ATOMIC EMPTY)) then
                      MachineCode.ARM8
                        (word_concat (w2w size'''''''''''' : word (Fin 2))
                          (word_concat (n2w 8 : word (Fin 6))
                              (word_concat (v2w [¬excl''] : word (Fin 1))
                                  (word_concat (v2w [memop''''''''''''' = MemOp.MemOp_LOAD] : word (Fin 1))
                                      (word_concat (n2w 0 : word (Fin 1))
                                          (word_concat rs''
                                              (word_concat
                                                  (v2w [acctype'''''''' = AccType.AccType_ORDERED] : word (Fin 1))
                                                  (word_concat (n2w 31 : word (Fin 5))
                                                      (word_concat rn'''''''''''' rt'''''''''''''' : word (Fin 10)) :
                                                    word (Fin 15)) :
                                                word (Fin 16)) :
                                            word (Fin 21)) :
                                        word (Fin 22)) :
                                    word (Fin 23)) :
                                word (Fin 24)) :
                            word (Fin 30)))
                    else MachineCode.BadCode (lit "LoadStoreAcquire"))
  | .«LoadStoreAcquire@64» v7 =>
    (match v7 with
    | (size''''''''''''', v78) =>
      match v78 with
      | (memop'''''''''''''', v80) =>
        match v80 with
        | (acctype''''''''', v82) =>
          match v82 with
          | (excl''', v84) =>
            match v84 with
            | (_, v86) =>
              match v86 with
              | (_, v88) =>
                match v88 with
                | (rs''', v90) =>
                  match v90 with
                  | (rn''''''''''''', rt''''''''''''''') =>
                    if
                        (if word_len size''''''''''''' = 8 then size''''''''''''' = n2w 0
                          else
                            if word_len size''''''''''''' = 16 then size''''''''''''' = n2w 1
                            else
                              if word_len size''''''''''''' = 32 then size''''''''''''' = n2w 2
                              else size''''''''''''' = n2w 3) ∧
                          IN memop'''''''''''''' (INSERT MemOp.MemOp_LOAD (INSERT MemOp.MemOp_STORE EMPTY)) ∧
                            IN acctype'''''''''
                              (INSERT AccType.AccType_ORDERED (INSERT AccType.AccType_ATOMIC EMPTY)) then
                      MachineCode.ARM8
                        (word_concat (w2w size''''''''''''' : word (Fin 2))
                          (word_concat (n2w 8 : word (Fin 6))
                              (word_concat (v2w [¬excl'''] : word (Fin 1))
                                  (word_concat (v2w [memop'''''''''''''' = MemOp.MemOp_LOAD] : word (Fin 1))
                                      (word_concat (n2w 0 : word (Fin 1))
                                          (word_concat rs'''
                                              (word_concat
                                                  (v2w [acctype''''''''' = AccType.AccType_ORDERED] : word (Fin 1))
                                                  (word_concat (n2w 31 : word (Fin 5))
                                                      (word_concat rn''''''''''''' rt''''''''''''''' : word (Fin 10)) :
                                                    word (Fin 15)) :
                                                word (Fin 16)) :
                                            word (Fin 21)) :
                                        word (Fin 22)) :
                                    word (Fin 23)) :
                                word (Fin 24)) :
                            word (Fin 30)))
                    else MachineCode.BadCode (lit "LoadStoreAcquire"))
  | .«LoadStoreAcquire@8» v8 =>
    (match v8 with
    | (size'''''''''', v94) =>
      match v94 with
      | (memop''''''''''', v96) =>
        match v96 with
        | (acctype'''''', v98) =>
          match v98 with
          | (excl, v100) =>
            match v100 with
            | (_, v102) =>
              match v102 with
              | (_, v104) =>
                match v104 with
                | (rs, v106) =>
                  match v106 with
                  | (rn'''''''''', rt'''''''''''') =>
                    if
                        (if word_len size'''''''''' = 8 then size'''''''''' = n2w 0
                          else
                            if word_len size'''''''''' = 16 then size'''''''''' = n2w 1
                            else
                              if word_len size'''''''''' = 32 then size'''''''''' = n2w 2 else size'''''''''' = n2w 3) ∧
                          IN memop''''''''''' (INSERT MemOp.MemOp_LOAD (INSERT MemOp.MemOp_STORE EMPTY)) ∧
                            IN acctype'''''' (INSERT AccType.AccType_ORDERED (INSERT AccType.AccType_ATOMIC EMPTY)) then
                      MachineCode.ARM8
                        (word_concat (w2w size'''''''''' : word (Fin 2))
                          (word_concat (n2w 8 : word (Fin 6))
                              (word_concat (v2w [¬excl] : word (Fin 1))
                                  (word_concat (v2w [memop''''''''''' = MemOp.MemOp_LOAD] : word (Fin 1))
                                      (word_concat (n2w 0 : word (Fin 1))
                                          (word_concat rs
                                              (word_concat
                                                  (v2w [acctype'''''' = AccType.AccType_ORDERED] : word (Fin 1))
                                                  (word_concat (n2w 31 : word (Fin 5))
                                                      (word_concat rn'''''''''' rt'''''''''''' : word (Fin 10)) :
                                                    word (Fin 15)) :
                                                word (Fin 16)) :
                                            word (Fin 21)) :
                                        word (Fin 22)) :
                                    word (Fin 23)) :
                                word (Fin 24)) :
                            word (Fin 30)))
                    else MachineCode.BadCode (lit "LoadStoreAcquire"))
  | .«LoadStoreAcquirePair@128» v9 =>
    (match v9 with
    | (size''''''''''''''', v110) =>
      match v110 with
      | (memop'''''''''''''''', v112) =>
        match v112 with
        | (acctype''''''''''', v114) =>
          match v114 with
          | (_, v116) =>
            match v116 with
            | (_, v118) =>
              match v118 with
              | (rs''''', v120) =>
                match v120 with
                | (rn''''''''''''''', v122) =>
                  match v122 with
                  | (rt''''''''''''''''', rt2''') =>
                    if
                        (size''''''''''''''' = if word_len size''''''''''''''' = 64 then n2w 2 else n2w 3) ∧
                          IN memop'''''''''''''''' (INSERT MemOp.MemOp_LOAD (INSERT MemOp.MemOp_STORE EMPTY)) ∧
                            IN acctype'''''''''''
                              (INSERT AccType.AccType_ORDERED (INSERT AccType.AccType_ATOMIC EMPTY)) then
                      MachineCode.ARM8
                        (word_concat (w2w size''''''''''''''' : word (Fin 2))
                          (word_concat (n2w 16 : word (Fin 7))
                              (word_concat (v2w [memop'''''''''''''''' = MemOp.MemOp_LOAD] : word (Fin 1))
                                  (word_concat (n2w 1 : word (Fin 1))
                                      (word_concat rs'''''
                                          (word_concat
                                              (v2w [acctype''''''''''' = AccType.AccType_ORDERED] : word (Fin 1))
                                              (word_concat rt2'''
                                                  (word_concat rn''''''''''''''' rt''''''''''''''''' : word (Fin 10)) :
                                                word (Fin 15)) :
                                            word (Fin 16)) :
                                        word (Fin 21)) :
                                    word (Fin 22)) :
                                word (Fin 23)) :
                            word (Fin 30)))
                    else MachineCode.BadCode (lit "LoadStoreAcquirePair"))
  | .«LoadStoreAcquirePair@64» v10 =>
    (match v10 with
    | (size'''''''''''''', v126) =>
      match v126 with
      | (memop''''''''''''''', v128) =>
        match v128 with
        | (acctype'''''''''', v130) =>
          match v130 with
          | (_, v132) =>
            match v132 with
            | (_, v134) =>
              match v134 with
              | (rs'''', v136) =>
                match v136 with
                | (rn'''''''''''''', v138) =>
                  match v138 with
                  | (rt'''''''''''''''', rt2'') =>
                    if
                        (size'''''''''''''' = if word_len size'''''''''''''' = 64 then n2w 2 else n2w 3) ∧
                          IN memop''''''''''''''' (INSERT MemOp.MemOp_LOAD (INSERT MemOp.MemOp_STORE EMPTY)) ∧
                            IN acctype''''''''''
                              (INSERT AccType.AccType_ORDERED (INSERT AccType.AccType_ATOMIC EMPTY)) then
                      MachineCode.ARM8
                        (word_concat (w2w size'''''''''''''' : word (Fin 2))
                          (word_concat (n2w 16 : word (Fin 7))
                              (word_concat (v2w [memop''''''''''''''' = MemOp.MemOp_LOAD] : word (Fin 1))
                                  (word_concat (n2w 1 : word (Fin 1))
                                      (word_concat rs''''
                                          (word_concat
                                              (v2w [acctype'''''''''' = AccType.AccType_ORDERED] : word (Fin 1))
                                              (word_concat rt2''
                                                  (word_concat rn'''''''''''''' rt'''''''''''''''' : word (Fin 10)) :
                                                word (Fin 15)) :
                                            word (Fin 16)) :
                                        word (Fin 21)) :
                                    word (Fin 22)) :
                                word (Fin 23)) :
                            word (Fin 30)))
                    else MachineCode.BadCode (lit "LoadStoreAcquirePair"))
  | .«LoadStoreImmediate@16» v11 =>
    (match v11 with
    | (size', v142) =>
      match v142 with
      | (regsize_word', v144) =>
        match v144 with
        | (memop', v146) =>
          match v146 with
          | (acctype', v148) =>
            match v148 with
            | (signed', v150) =>
              match v150 with
              | (_, v152) =>
                match v152 with
                | (_, v154) =>
                  match v154 with
                  | (wback', v156) =>
                    match v156 with
                    | (postindex', v158) =>
                      match v158 with
                      | (unsigned_offset', v160) =>
                        match v160 with
                        | (offset', v162) =>
                          match v162 with
                          | (rn', rt') =>
                            e_LoadStoreImmediate
                              (w2w size', regsize_word', memop', acctype', signed', wback', postindex',
                                unsigned_offset', offset', rn', rt'))
  | .«LoadStoreImmediate@32» v12 =>
    (match v12 with
    | (size'', v166) =>
      match v166 with
      | (regsize_word'', v168) =>
        match v168 with
        | (memop'', v170) =>
          match v170 with
          | (acctype'', v172) =>
            match v172 with
            | (signed'', v174) =>
              match v174 with
              | (_, v176) =>
                match v176 with
                | (_, v178) =>
                  match v178 with
                  | (wback'', v180) =>
                    match v180 with
                    | (postindex'', v182) =>
                      match v182 with
                      | (unsigned_offset'', v184) =>
                        match v184 with
                        | (offset'', v186) =>
                          match v186 with
                          | (rn'', rt'') =>
                            e_LoadStoreImmediate
                              (w2w size'', regsize_word'', memop'', acctype'', signed'', wback'', postindex'',
                                unsigned_offset'', offset'', rn'', rt''))
  | .«LoadStoreImmediate@64» v13 =>
    (match v13 with
    | (size''', v190) =>
      match v190 with
      | (regsize_word''', v192) =>
        match v192 with
        | (memop''', v194) =>
          match v194 with
          | (acctype''', v196) =>
            match v196 with
            | (signed''', v198) =>
              match v198 with
              | (_, v200) =>
                match v200 with
                | (_, v202) =>
                  match v202 with
                  | (wback''', v204) =>
                    match v204 with
                    | (postindex''', v206) =>
                      match v206 with
                      | (unsigned_offset''', v208) =>
                        match v208 with
                        | (offset''', v210) =>
                          match v210 with
                          | (rn''', rt''') =>
                            e_LoadStoreImmediate
                              (w2w size''', regsize_word''', memop''', acctype''', signed''', wback''', postindex''',
                                unsigned_offset''', offset''', rn''', rt'''))
  | .«LoadStoreImmediate@8» v14 =>
    (match v14 with
    | (size, v214) =>
      match v214 with
      | (regsize_word, v216) =>
        match v216 with
        | (memop, v218) =>
          match v218 with
          | (acctype, v220) =>
            match v220 with
            | (signed, v222) =>
              match v222 with
              | (_, v224) =>
                match v224 with
                | (_, v226) =>
                  match v226 with
                  | (wback, v228) =>
                    match v228 with
                    | (postindex, v230) =>
                      match v230 with
                      | (unsigned_offset, v232) =>
                        match v232 with
                        | (offset, v234) =>
                          match v234 with
                          | (rn, rt) =>
                            e_LoadStoreImmediate
                              (w2w size, regsize_word, memop, acctype, signed, wback, postindex, unsigned_offset,
                                offset, rn, rt))
  | .«LoadStorePair@32» v15 =>
    (match v15 with
    | (size'''''''', v238) =>
      match v238 with
      | (memop''''''''', v240) =>
        match v240 with
        | (acctype'''', v242) =>
          match v242 with
          | (signed''''''''', v244) =>
            match v244 with
            | (_, v246) =>
              match v246 with
              | (_, v248) =>
                match v248 with
                | (wback'''', v250) =>
                  match v250 with
                  | (postindex'''', v252) =>
                    match v252 with
                    | (offset'''''', v254) =>
                      match v254 with
                      | (rn'''''''', v256) =>
                        match v256 with
                        | (rt'''''''''', rt2) =>
                          let sf := (w2w size'''''''' : word (Fin 1));
                          let scale := (2 : Nat) + w2n sf;
                          let imm7 := (word_extract 6 0 (word_lsr offset'''''' scale) : word (Fin 7));
                          if
                              (sf = n2w 1) = (word_len size'''''''' = 64) ∧
                                IN memop''''''''' (INSERT MemOp.MemOp_LOAD (INSERT MemOp.MemOp_STORE EMPTY)) ∧
                                  IN acctype'''' (INSERT AccType.AccType_STREAM (INSERT AccType.AccType_NORMAL EMPTY)) ∧
                                    offset'''''' = word_lsl (sw2sw imm7) scale then
                            MachineCode.ARM8
                              (word_concat sf
                                (word_concat (v2w [signed'''''''''] : word (Fin 1))
                                    (word_concat (n2w 20 : word (Fin 5))
                                        (word_concat (v2w [¬postindex''''] : word (Fin 1))
                                            (word_concat (v2w [wback''''] : word (Fin 1))
                                                (word_concat (v2w [memop''''''''' = MemOp.MemOp_LOAD] : word (Fin 1))
                                                    (word_concat imm7
                                                        (word_concat rt2
                                                            (word_concat rn'''''''' rt'''''''''' : word (Fin 10)) :
                                                          word (Fin 15)) :
                                                      word (Fin 22)) :
                                                  word (Fin 23)) :
                                              word (Fin 24)) :
                                          word (Fin 25)) :
                                      word (Fin 30)) :
                                  word (Fin 31)))
                          else MachineCode.BadCode (lit "LoadStorePair"))
  | .«LoadStorePair@64» v16 =>
    (match v16 with
    | (size''''''''', v260) =>
      match v260 with
      | (memop'''''''''', v262) =>
        match v262 with
        | (acctype''''', v264) =>
          match v264 with
          | (signed'''''''''', v266) =>
            match v266 with
            | (_, v268) =>
              match v268 with
              | (_, v270) =>
                match v270 with
                | (wback''''', v272) =>
                  match v272 with
                  | (postindex''''', v274) =>
                    match v274 with
                    | (offset''''''', v276) =>
                      match v276 with
                      | (rn''''''''', v278) =>
                        match v278 with
                        | (rt''''''''''', rt2') =>
                          let sf := (w2w size''''''''' : word (Fin 1));
                          let scale := (2 : Nat) + w2n sf;
                          let imm7 := (word_extract 6 0 (word_lsr offset''''''' scale) : word (Fin 7));
                          if
                              (sf = n2w 1) = (word_len size''''''''' = 64) ∧
                                IN memop'''''''''' (INSERT MemOp.MemOp_LOAD (INSERT MemOp.MemOp_STORE EMPTY)) ∧
                                  IN acctype'''''
                                      (INSERT AccType.AccType_STREAM (INSERT AccType.AccType_NORMAL EMPTY)) ∧
                                    offset''''''' = word_lsl (sw2sw imm7) scale then
                            MachineCode.ARM8
                              (word_concat sf
                                (word_concat (v2w [signed''''''''''] : word (Fin 1))
                                    (word_concat (n2w 20 : word (Fin 5))
                                        (word_concat (v2w [¬postindex'''''] : word (Fin 1))
                                            (word_concat (v2w [wback'''''] : word (Fin 1))
                                                (word_concat (v2w [memop'''''''''' = MemOp.MemOp_LOAD] : word (Fin 1))
                                                    (word_concat imm7
                                                        (word_concat rt2'
                                                            (word_concat rn''''''''' rt''''''''''' : word (Fin 10)) :
                                                          word (Fin 15)) :
                                                      word (Fin 22)) :
                                                  word (Fin 23)) :
                                              word (Fin 24)) :
                                          word (Fin 25)) :
                                      word (Fin 30)) :
                                  word (Fin 31)))
                          else MachineCode.BadCode (lit "LoadStorePair"))
  | .«LoadStoreRegister@16» v17 =>
    (match v17 with
    | (size''''', v282) =>
      match v282 with
      | (regsize_word''''', v284) =>
        match v284 with
        | (memop''''', v286) =>
          match v286 with
          | (signed''''', v288) =>
            match v288 with
            | (rm', v290) =>
              match v290 with
              | (extend_type', v292) =>
                match v292 with
                | (shift', v294) =>
                  match v294 with
                  | (rn''''', rt''''') =>
                    e_LoadStoreRegister
                      (w2w size''''', regsize_word''''', memop''''', signed''''', rm', extend_type', shift', rn''''',
                        rt'''''))
  | .«LoadStoreRegister@32» v18 =>
    (match v18 with
    | (size'''''', v298) =>
      match v298 with
      | (regsize_word'''''', v300) =>
        match v300 with
        | (memop'''''', v302) =>
          match v302 with
          | (signed'''''', v304) =>
            match v304 with
            | (rm'', v306) =>
              match v306 with
              | (extend_type'', v308) =>
                match v308 with
                | (shift'', v310) =>
                  match v310 with
                  | (rn'''''', rt'''''') =>
                    e_LoadStoreRegister
                      (w2w size'''''', regsize_word'''''', memop'''''', signed'''''', rm'', extend_type'', shift'',
                        rn'''''', rt''''''))
  | .«LoadStoreRegister@64» v19 =>
    (match v19 with
    | (size''''''', v314) =>
      match v314 with
      | (regsize_word''''''', v316) =>
        match v316 with
        | (memop''''''', v318) =>
          match v318 with
          | (signed''''''', v320) =>
            match v320 with
            | (rm''', v322) =>
              match v322 with
              | (extend_type''', v324) =>
                match v324 with
                | (shift''', v326) =>
                  match v326 with
                  | (rn''''''', rt''''''') =>
                    e_LoadStoreRegister
                      (w2w size''''''', regsize_word''''''', memop''''''', signed''''''', rm''', extend_type''',
                        shift''', rn''''''', rt'''''''))
  | .«LoadStoreRegister@8» v20 =>
    match v20 with
    | (size'''', v330) =>
      match v330 with
      | (regsize_word'''', v332) =>
        match v332 with
        | (memop'''', v334) =>
          match v334 with
          | (signed'''', v336) =>
            match v336 with
            | (rm, v338) =>
              match v338 with
              | (extend_type, v340) =>
                match v340 with
                | (shift, v342) =>
                  match v342 with
                  | (rn'''', rt'''') =>
                    e_LoadStoreRegister
                      (w2w size'''', regsize_word'''', memop'''', signed'''', rm, extend_type, shift, rn'''', rt'''')

/- HOL4: ∀i. e_system i =
      case i of
        ExceptionReturn => 0xD69F03E0w
      | HypervisorCall imm16' => 1696w @@ imm16' @@ 2w
      | MoveImmediateProcState (PSTATEField_DAIFSet,crm') => 0xD5034w @@ crm' @@ 223w
      | MoveImmediateProcState (PSTATEField_DAIFClr,crm') => 0xD5034w @@ crm' @@ 255w
      | MoveImmediateProcState (PSTATEField_SP,crm') => 0xD5004w @@ crm' @@ 191w
      | MoveSystemRegister (l,op0,op1,op2,crn,crm,rt) =>
        852w @@ v2w [l] @@ 1w @@ w2w (op0 − 2w) @@ op1 @@ crn @@ crm @@ op2 @@ rt
      | SecureMonitorCall imm16'' => 1696w @@ imm16'' @@ 3w
      | SupervisorCall imm16 => 1696w @@ imm16 @@ 1w
      | SystemInstruction (op1',op2',crn',crm'',l',rt') =>
        852w @@ v2w [l'] @@ 1w @@ op1' @@ crn' @@ crm'' @@ op2' @@ rt' -/
def e_system (i : System) : word (Fin 32) :=
  match i with
  | .ExceptionReturn => n2w 3600745440
  | .HypervisorCall imm16' =>
    word_concat (n2w 1696 : word (Fin 11)) (word_concat imm16' (n2w 2 : word (Fin 5)) : word (Fin 21))
  | .MoveImmediateProcState v1 =>
    (match v1 with
    | (v6, crm') =>
      match v6 with
      | .PSTATEField_DAIFSet =>
        word_concat (n2w 872500 : word (Fin 20)) (word_concat crm' (n2w 223 : word (Fin 8)) : word (Fin 12))
      | .PSTATEField_DAIFClr =>
        word_concat (n2w 872500 : word (Fin 20)) (word_concat crm' (n2w 255 : word (Fin 8)) : word (Fin 12))
      | .PSTATEField_SP =>
        word_concat (n2w 872452 : word (Fin 20)) (word_concat crm' (n2w 191 : word (Fin 8)) : word (Fin 12)))
  | .MoveSystemRegister v2 =>
    (match v2 with
    | (l, v9) =>
      match v9 with
      | (op0, v11) =>
        match v11 with
        | (op1, v13) =>
          match v13 with
          | (op2, v15) =>
            match v15 with
            | (crn, v17) =>
              match v17 with
              | (crm, rt) =>
                word_concat (n2w 852 : word (Fin 10))
                  (word_concat (v2w [l] : word (Fin 1))
                      (word_concat (n2w 1 : word (Fin 1))
                          (word_concat (w2w (word_sub op0 (n2w 2)) : word (Fin 1))
                              (word_concat op1
                                  (word_concat crn
                                      (word_concat crm (word_concat op2 rt : word (Fin 8)) : word (Fin 12)) :
                                    word (Fin 16)) :
                                word (Fin 19)) :
                            word (Fin 20)) :
                        word (Fin 21)) :
                    word (Fin 22)))
  | .SecureMonitorCall imm16'' =>
    word_concat (n2w 1696 : word (Fin 11)) (word_concat imm16'' (n2w 3 : word (Fin 5)) : word (Fin 21))
  | .SupervisorCall imm16 =>
    word_concat (n2w 1696 : word (Fin 11)) (word_concat imm16 (n2w 1 : word (Fin 5)) : word (Fin 21))
  | .SystemInstruction v5 =>
    match v5 with
    | (op1', v21) =>
      match v21 with
      | (op2', v23) =>
        match v23 with
        | (crn', v25) =>
          match v25 with
          | (crm'', v27) =>
            match v27 with
            | (l', rt') =>
              word_concat (n2w 852 : word (Fin 10))
                (word_concat (v2w [l'] : word (Fin 1))
                    (word_concat (n2w 1 : word (Fin 2))
                        (word_concat op1'
                            (word_concat crn'
                                (word_concat crm'' (word_concat op2' rt' : word (Fin 8)) : word (Fin 12)) :
                              word (Fin 16)) :
                          word (Fin 19)) :
                      word (Fin 21)) :
                  word (Fin 22))

/- HOL4: ∀i. Encode i =
      case i of
        Address (T,v13,v14) =>
          (let
             immlo = (13 >< 12) v13;
             immhi = (32 >< 14) v13
           in
             if sw2sw (immhi @@ immlo @@ 0w) = v13 then ARM8 (1w @@ immlo @@ 16w @@ immhi @@ v14) else BadCode "Address")
      | Address (F,v13,v14) =>
        (let
           immlo = (1 >< 0) v13;
           immhi = (20 >< 2) v13
         in
           if sw2sw (immhi @@ immlo) = v13 then ARM8 (0w @@ immlo @@ 16w @@ immhi @@ v14) else BadCode "Address")
      | Branch x'' => e_branch x''
      | CRCExt x'⁴' => ARM8 (e_crc x'⁴')
      | ClearExclusive crm' => ARM8 (0xD5033w @@ crm' @@ 95w)
      | Data x' => e_data x'
      | Debug x'⁵' => ARM8 (e_debug x'⁵')
      | FloatingPoint x => ARM8 (e_fp x)
      | Hint opc' => ARM8 (0xD50320w @@ n2w (SystemHintOp2num opc') @@ 31w)
      | LoadStore x'³' => e_load_store x'³'
      | MemoryBarrier (opc,crm) => ARM8 (0xD5033w @@ crm @@ 1w @@ n2w (MemBarrierOp2num opc) @@ 31w)
      | Reserved => BadCode "Reserved"
      | System x'⁶' => ARM8 (e_system x'⁶')
      | Unallocated => BadCode "Unallocated" -/
def Encode (i : instruction) : MachineCode :=
  match i with
  | .Address v =>
    (match v with
    | (v11, v12) =>
      match v12 with
      | (v13, v14) =>
        if v11 then
          let immlo := (word_extract 13 12 v13 : word (Fin 2));
          let immhi := (word_extract 32 14 v13 : word (Fin 19));
          if
              sw2sw (word_concat immhi (word_concat immlo (n2w 0 : word (Fin 12)) : word (Fin 14)) : word (Fin 33)) =
                v13 then
            MachineCode.ARM8
              (word_concat (n2w 1 : word (Fin 1))
                (word_concat immlo
                    (word_concat (n2w 16 : word (Fin 5)) (word_concat immhi v14 : word (Fin 24)) : word (Fin 29)) :
                  word (Fin 31)))
          else MachineCode.BadCode (lit "Address")
        else
          let immlo := (word_extract 1 0 v13 : word (Fin 2));
          let immhi := (word_extract 20 2 v13 : word (Fin 19));
          if sw2sw (word_concat immhi immlo : word (Fin 21)) = v13 then
            MachineCode.ARM8
              (word_concat (n2w 0 : word (Fin 1))
                (word_concat immlo
                    (word_concat (n2w 16 : word (Fin 5)) (word_concat immhi v14 : word (Fin 24)) : word (Fin 29)) :
                  word (Fin 31)))
          else MachineCode.BadCode (lit "Address"))
  | .Branch x'' => e_branch x''
  | .CRCExt x'''' => MachineCode.ARM8 (e_crc x'''')
  | .ClearExclusive crm' =>
    MachineCode.ARM8
      (word_concat (n2w 872499 : word (Fin 20)) (word_concat crm' (n2w 95 : word (Fin 8)) : word (Fin 12)))
  | .Data x' => e_data x'
  | .Debug x''''' => MachineCode.ARM8 (e_debug x''''')
  | .FloatingPoint x => MachineCode.ARM8 (e_fp x)
  | .Hint opc' =>
    MachineCode.ARM8
      (word_concat (n2w 13959968 : word (Fin 24))
        (word_concat (n2w (SystemHintOp2num opc') : word (Fin 3)) (n2w 31 : word (Fin 5)) : word (Fin 8)))
  | .LoadStore x''' => e_load_store x'''
  | .MemoryBarrier v9 =>
    (match v9 with
    | (opc, crm) =>
      MachineCode.ARM8
        (word_concat (n2w 872499 : word (Fin 20))
          (word_concat crm
              (word_concat (n2w 1 : word (Fin 1))
                  (word_concat (n2w (MemBarrierOp2num opc) : word (Fin 2)) (n2w 31 : word (Fin 5)) : word (Fin 7)) :
                word (Fin 8)) :
            word (Fin 12))))
  | .Reserved => MachineCode.BadCode (lit "Reserved")
  | .System x'''''' => MachineCode.ARM8 (e_system x'''''')
  | .Unallocated => MachineCode.BadCode (lit "Unallocated")

end arm8
