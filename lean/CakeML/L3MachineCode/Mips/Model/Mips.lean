import CakeML.Prelude.Hol.MachineIeee
import CakeML.Prelude.Hol.Words
import CakeML.Prelude.WordDivision

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace mips
open HOL

structure CauseRegister where
  BD : Prop
  CE : word (Fin 2)
  ExcCode : word (Fin 5)
  IP : word (Fin 8)
  TI : Prop
  causeregister'rst : word (Fin 15)
  deriving Inhabited

structure ConfigRegister where
  AR : word (Fin 3)
  AT : word (Fin 2)
  BE : Prop
  K0 : word (Fin 3)
  M : Prop
  MT : word (Fin 3)
  configregister'rst : word (Fin 19)
  deriving Inhabited

structure ConfigRegister1 where
  C2 : Prop
  CA : Prop
  DA : word (Fin 3)
  DL : word (Fin 3)
  DS : word (Fin 3)
  EP : Prop
  FP : Prop
  IA : word (Fin 3)
  IL : word (Fin 3)
  IS : word (Fin 3)
  M : Prop
  MD : Prop
  MMUSize : word (Fin 6)
  PC : Prop
  WR : Prop
  deriving Inhabited

structure ConfigRegister2 where
  M : Prop
  SA : word (Fin 4)
  SL : word (Fin 4)
  SS : word (Fin 4)
  SU : word (Fin 4)
  TA : word (Fin 4)
  TL : word (Fin 4)
  TS : word (Fin 4)
  TU : word (Fin 3)
  deriving Inhabited

structure ConfigRegister3 where
  DSPP : Prop
  LPA : Prop
  M : Prop
  MT : Prop
  SM : Prop
  SP : Prop
  TL : Prop
  ULRI : Prop
  VEIC : Prop
  VInt : Prop
  configregister3'rst : word (Fin 22)
  deriving Inhabited

structure ConfigRegister6 where
  LTLB : Prop
  TLBSize : word (Fin 16)
  configregister6'rst : word (Fin 15)
  deriving Inhabited

structure Context where
  BadVPN2 : word (Fin 19)
  PTEBase : word (Fin 41)
  context'rst : word (Fin 4)
  deriving Inhabited

structure EntryHi where
  ASID : word (Fin 8)
  R : word (Fin 2)
  VPN2 : word (Fin 27)
  entryhi'rst : word (Fin 27)
  deriving Inhabited

structure EntryLo where
  C : word (Fin 3)
  D : Prop
  G : Prop
  PFN : word (Fin 28)
  V : Prop
  entrylo'rst : word (Fin 30)
  deriving Inhabited

structure HWREna where
  CC : Prop
  CCRes : Prop
  CPUNum : Prop
  UL : Prop
  hwrena'rst : word (Fin 28)
  deriving Inhabited

structure Index where
  Index : word (Fin 8)
  P : Prop
  index'rst : word (Fin 23)
  deriving Inhabited

structure PageMask where
  Mask : word (Fin 12)
  pagemask'rst : word (Fin 20)
  deriving Inhabited

structure Random where
  Random : word (Fin 8)
  random'rst : word (Fin 24)
  deriving Inhabited

structure StatusRegister where
  BEV : Prop
  CU0 : Prop
  CU1 : Prop
  ERL : Prop
  EXL : Prop
  FR : Prop
  IE : Prop
  IM : word (Fin 8)
  KSU : word (Fin 2)
  KX : Prop
  RE : Prop
  SX : Prop
  UX : Prop
  statusregister'rst : word (Fin 11)
  deriving Inhabited

structure Wired where
  Wired : word (Fin 8)
  wired'rst : word (Fin 24)
  deriving Inhabited

structure XContext where
  BadVPN2 : word (Fin 27)
  PTEBase : word (Fin 31)
  R : word (Fin 2)
  xcontext'rst : word (Fin 4)
  deriving Inhabited

structure CP0 where
  BadVAddr : word (Fin 64)
  Cause : CauseRegister
  Compare : word (Fin 32)
  Config : ConfigRegister
  Config1 : ConfigRegister1
  Config2 : ConfigRegister2
  Config3 : ConfigRegister3
  Config6 : ConfigRegister6
  Context : Context
  Count : word (Fin 32)
  Debug : word (Fin 32)
  EPC : word (Fin 64)
  EntryHi : EntryHi
  EntryLo0 : EntryLo
  EntryLo1 : EntryLo
  ErrCtl : word (Fin 32)
  ErrorEPC : word (Fin 64)
  HWREna : HWREna
  Index : Index
  LLAddr : word (Fin 64)
  PRId : word (Fin 32)
  PageMask : PageMask
  Random : Random
  Status : StatusRegister
  UsrLocal : word (Fin 64)
  Wired : Wired
  XContext : XContext
  deriving Inhabited

inductive exception where
  | NoException
  | UNPREDICTABLE (_ : List char)
  deriving Inhabited

structure FCSR where
  ABS2008 : Prop
  CauseE : Prop
  CauseI : Prop
  CauseO : Prop
  CauseU : Prop
  CauseV : Prop
  CauseZ : Prop
  EnableI : Prop
  EnableO : Prop
  EnableU : Prop
  EnableV : Prop
  EnableZ : Prop
  FCC : word (Fin 8)
  FS : Prop
  FlagI : Prop
  FlagO : Prop
  FlagU : Prop
  FlagV : Prop
  FlagZ : Prop
  NAN2008 : Prop
  RM : word (Fin 2)
  fcsr'rst : word (Fin 3)
  deriving Inhabited

structure FIR where
  ASE : Prop
  D : Prop
  F64 : Prop
  L : Prop
  PS : Prop
  PrID : word (Fin 8)
  Rev : word (Fin 8)
  S : Prop
  W : Prop
  fir'rst : word (Fin 9)
  deriving Inhabited

structure mips_state where
  BranchDelay : Option (Option (word (Fin 64)))
  BranchTo : Option (Prop × word (Fin 64))
  CP0 : CP0
  FGR : word (Fin 5) → word (Fin 64)
  LLbit : Option Prop
  MEM : word (Fin 64) → word (Fin 8)
  PC : word (Fin 64)
  exception : exception
  exceptionSignalled : Prop
  fcsr : FCSR
  fir : FIR
  gpr : word (Fin 5) → word (Fin 64)
  hi : Option (word (Fin 64))
  lo : Option (word (Fin 64))
  deriving Inhabited

inductive ArithI where
  | ADDI (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | ADDIU (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | ANDI (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | DADDI (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | DADDIU (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | LUI (_ : word (Fin 5) × word (Fin 16))
  | ORI (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | SLTI (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | SLTIU (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | XORI (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  deriving Inhabited

inductive ArithR where
  | ADD (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | ADDU (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | AND (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | DADD (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | DADDU (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | DSUB (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | DSUBU (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | MOVN (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | MOVZ (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | NOR (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | OR (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | SLT (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | SLTU (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | SUB (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | SUBU (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | XOR (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  deriving Inhabited

inductive Branch where
  | BEQ (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | BEQL (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | BGEZ (_ : word (Fin 5) × word (Fin 16))
  | BGEZAL (_ : word (Fin 5) × word (Fin 16))
  | BGEZALL (_ : word (Fin 5) × word (Fin 16))
  | BGEZL (_ : word (Fin 5) × word (Fin 16))
  | BGTZ (_ : word (Fin 5) × word (Fin 16))
  | BGTZL (_ : word (Fin 5) × word (Fin 16))
  | BLEZ (_ : word (Fin 5) × word (Fin 16))
  | BLEZL (_ : word (Fin 5) × word (Fin 16))
  | BLTZ (_ : word (Fin 5) × word (Fin 16))
  | BLTZAL (_ : word (Fin 5) × word (Fin 16))
  | BLTZALL (_ : word (Fin 5) × word (Fin 16))
  | BLTZL (_ : word (Fin 5) × word (Fin 16))
  | BNE (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | BNEL (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | J (_ : word (Fin 26))
  | JAL (_ : word (Fin 26))
  | JALR (_ : word (Fin 5) × word (Fin 5))
  | JR (_ : word (Fin 5))
  deriving Inhabited

inductive COP1 where
  | ABS_D (_ : word (Fin 5) × word (Fin 5))
  | ABS_S (_ : word (Fin 5) × word (Fin 5))
  | ADD_D (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | ADD_S (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | BC1F (_ : word (Fin 16) × word (Fin 3))
  | BC1FL (_ : word (Fin 16) × word (Fin 3))
  | BC1T (_ : word (Fin 16) × word (Fin 3))
  | BC1TL (_ : word (Fin 16) × word (Fin 3))
  | CEIL_L_D (_ : word (Fin 5) × word (Fin 5))
  | CEIL_L_S (_ : word (Fin 5) × word (Fin 5))
  | CEIL_W_D (_ : word (Fin 5) × word (Fin 5))
  | CEIL_W_S (_ : word (Fin 5) × word (Fin 5))
  | CFC1 (_ : word (Fin 5) × word (Fin 5))
  | CTC1 (_ : word (Fin 5) × word (Fin 5))
  | CVT_D_L (_ : word (Fin 5) × word (Fin 5))
  | CVT_D_S (_ : word (Fin 5) × word (Fin 5))
  | CVT_D_W (_ : word (Fin 5) × word (Fin 5))
  | CVT_L_D (_ : word (Fin 5) × word (Fin 5))
  | CVT_L_S (_ : word (Fin 5) × word (Fin 5))
  | CVT_S_D (_ : word (Fin 5) × word (Fin 5))
  | CVT_S_L (_ : word (Fin 5) × word (Fin 5))
  | CVT_S_W (_ : word (Fin 5) × word (Fin 5))
  | CVT_W_D (_ : word (Fin 5) × word (Fin 5))
  | CVT_W_S (_ : word (Fin 5) × word (Fin 5))
  | C_cond_D (_ : word (Fin 5) × word (Fin 5) × word (Fin 3) × word (Fin 3))
  | C_cond_S (_ : word (Fin 5) × word (Fin 5) × word (Fin 3) × word (Fin 3))
  | DIV_D (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | DIV_S (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | DMFC1 (_ : word (Fin 5) × word (Fin 5))
  | DMTC1 (_ : word (Fin 5) × word (Fin 5))
  | FLOOR_L_D (_ : word (Fin 5) × word (Fin 5))
  | FLOOR_L_S (_ : word (Fin 5) × word (Fin 5))
  | FLOOR_W_D (_ : word (Fin 5) × word (Fin 5))
  | FLOOR_W_S (_ : word (Fin 5) × word (Fin 5))
  | LDC1 (_ : word (Fin 5) × word (Fin 16) × word (Fin 5))
  | LDXC1 (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | LWC1 (_ : word (Fin 5) × word (Fin 16) × word (Fin 5))
  | LWXC1 (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | MADD_D (_ : word (Fin 5) × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | MADD_S (_ : word (Fin 5) × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | MFC1 (_ : word (Fin 5) × word (Fin 5))
  | MOVF (_ : word (Fin 5) × word (Fin 5) × word (Fin 3))
  | MOVF_D (_ : word (Fin 5) × word (Fin 5) × word (Fin 3))
  | MOVF_S (_ : word (Fin 5) × word (Fin 5) × word (Fin 3))
  | MOVN_D (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | MOVN_S (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | MOVT (_ : word (Fin 5) × word (Fin 5) × word (Fin 3))
  | MOVT_D (_ : word (Fin 5) × word (Fin 5) × word (Fin 3))
  | MOVT_S (_ : word (Fin 5) × word (Fin 5) × word (Fin 3))
  | MOVZ_D (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | MOVZ_S (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | MOV_D (_ : word (Fin 5) × word (Fin 5))
  | MOV_S (_ : word (Fin 5) × word (Fin 5))
  | MSUB_D (_ : word (Fin 5) × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | MSUB_S (_ : word (Fin 5) × word (Fin 5) × word (Fin 5) × word (Fin 5))
  | MTC1 (_ : word (Fin 5) × word (Fin 5))
  | MUL_D (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | MUL_S (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | NEG_D (_ : word (Fin 5) × word (Fin 5))
  | NEG_S (_ : word (Fin 5) × word (Fin 5))
  | ROUND_L_D (_ : word (Fin 5) × word (Fin 5))
  | ROUND_L_S (_ : word (Fin 5) × word (Fin 5))
  | ROUND_W_D (_ : word (Fin 5) × word (Fin 5))
  | ROUND_W_S (_ : word (Fin 5) × word (Fin 5))
  | SDC1 (_ : word (Fin 5) × word (Fin 16) × word (Fin 5))
  | SDXC1 (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | SQRT_D (_ : word (Fin 5) × word (Fin 5))
  | SQRT_S (_ : word (Fin 5) × word (Fin 5))
  | SUB_D (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | SUB_S (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | SWC1 (_ : word (Fin 5) × word (Fin 16) × word (Fin 5))
  | SWXC1 (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | TRUNC_L_D (_ : word (Fin 5) × word (Fin 5))
  | TRUNC_L_S (_ : word (Fin 5) × word (Fin 5))
  | TRUNC_W_D (_ : word (Fin 5) × word (Fin 5))
  | TRUNC_W_S (_ : word (Fin 5) × word (Fin 5))
  | UnknownFPInstruction
  deriving Inhabited

inductive CP where
  | DMFC0 (_ : word (Fin 5) × word (Fin 5) × word (Fin 3))
  | DMTC0 (_ : word (Fin 5) × word (Fin 5) × word (Fin 3))
  | MFC0 (_ : word (Fin 5) × word (Fin 5) × word (Fin 3))
  | MTC0 (_ : word (Fin 5) × word (Fin 5) × word (Fin 3))
  deriving Inhabited

inductive Load where
  | LB (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | LBU (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | LD (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | LDL (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | LDR (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | LH (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | LHU (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | LL (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | LLD (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | LW (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | LWL (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | LWR (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | LWU (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  deriving Inhabited

inductive MultDiv where
  | DDIV (_ : word (Fin 5) × word (Fin 5))
  | DDIVU (_ : word (Fin 5) × word (Fin 5))
  | DIV (_ : word (Fin 5) × word (Fin 5))
  | DIVU (_ : word (Fin 5) × word (Fin 5))
  | DMULT (_ : word (Fin 5) × word (Fin 5))
  | DMULTU (_ : word (Fin 5) × word (Fin 5))
  | MADD (_ : word (Fin 5) × word (Fin 5))
  | MADDU (_ : word (Fin 5) × word (Fin 5))
  | MFHI (_ : word (Fin 5))
  | MFLO (_ : word (Fin 5))
  | MSUB (_ : word (Fin 5) × word (Fin 5))
  | MSUBU (_ : word (Fin 5) × word (Fin 5))
  | MTHI (_ : word (Fin 5))
  | MTLO (_ : word (Fin 5))
  | MUL (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | MULT (_ : word (Fin 5) × word (Fin 5))
  | MULTU (_ : word (Fin 5) × word (Fin 5))
  deriving Inhabited

inductive Shift where
  | DSLL (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | DSLL32 (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | DSLLV (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | DSRA (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | DSRA32 (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | DSRAV (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | DSRL (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | DSRL32 (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | DSRLV (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | SLL (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | SLLV (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | SRA (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | SRAV (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | SRL (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  | SRLV (_ : word (Fin 5) × word (Fin 5) × word (Fin 5))
  deriving Inhabited

inductive Store where
  | SB (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | SC (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | SCD (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | SD (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | SDL (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | SDR (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | SH (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | SW (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | SWL (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | SWR (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  deriving Inhabited

inductive Trap where
  | TEQ (_ : word (Fin 5) × word (Fin 5))
  | TEQI (_ : word (Fin 5) × word (Fin 16))
  | TGE (_ : word (Fin 5) × word (Fin 5))
  | TGEI (_ : word (Fin 5) × word (Fin 16))
  | TGEIU (_ : word (Fin 5) × word (Fin 16))
  | TGEU (_ : word (Fin 5) × word (Fin 5))
  | TLT (_ : word (Fin 5) × word (Fin 5))
  | TLTI (_ : word (Fin 5) × word (Fin 16))
  | TLTIU (_ : word (Fin 5) × word (Fin 16))
  | TLTU (_ : word (Fin 5) × word (Fin 5))
  | TNE (_ : word (Fin 5) × word (Fin 5))
  | TNEI (_ : word (Fin 5) × word (Fin 16))
  deriving Inhabited

inductive instruction where
  | ArithI (_ : ArithI)
  | ArithR (_ : ArithR)
  | BREAK
  | Branch (_ : Branch)
  | CACHE (_ : word (Fin 5) × word (Fin 5) × word (Fin 16))
  | COP1 (_ : COP1)
  | CP (_ : CP)
  | ERET
  | Load (_ : Load)
  | MultDiv (_ : MultDiv)
  | RDHWR (_ : word (Fin 5) × word (Fin 5))
  | ReservedInstruction
  | SYNC (_ : word (Fin 5))
  | SYSCALL
  | Shift (_ : Shift)
  | Store (_ : Store)
  | TLBP
  | TLBR
  | TLBWI
  | TLBWR
  | Trap (_ : Trap)
  | Unpredictable
  | WAIT
  deriving Inhabited

/- HOL4: ∀w. boolify26 w =
      (word_bit 25 w,word_bit 24 w,word_bit 23 w,word_bit 22 w,word_bit 21 w,word_bit 20 w,word_bit 19 w,word_bit 18 w,
       word_bit 17 w,word_bit 16 w,word_bit 15 w,word_bit 14 w,word_bit 13 w,word_bit 12 w,word_bit 11 w,word_bit 10 w,
       word_bit 9 w,word_bit 8 w,word_bit 7 w,word_bit 6 w,word_bit 5 w,word_bit 4 w,word_bit 3 w,word_bit 2 w,
       word_bit 1 w,word_bit 0 w) -/
def boolify26 (w : word (Fin 26)) : Prop ×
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
                          Prop × Prop × Prop × Prop × Prop × Prop × Prop × Prop × Prop × Prop × Prop × Prop × Prop :=
  (word_bit 25 w, word_bit 24 w, word_bit 23 w, word_bit 22 w, word_bit 21 w, word_bit 20 w, word_bit 19 w,
    word_bit 18 w, word_bit 17 w, word_bit 16 w, word_bit 15 w, word_bit 14 w, word_bit 13 w, word_bit 12 w,
    word_bit 11 w, word_bit 10 w, word_bit 9 w, word_bit 8 w, word_bit 7 w, word_bit 6 w, word_bit 5 w, word_bit 4 w,
    word_bit 3 w, word_bit 2 w, word_bit 1 w, word_bit 0 w)

/- HOL4: ∀v. COP1Decode v =
      COP1
        (let
           (b'25,b'24,b'23,b'22,b'21,b'20,b'19,b'18,b'17,b'16,b'15,b'14,b'13,b'12,b'11,b'10,b'9,b'8,b'7,b'6,b'5,b'4,b'3,
              b'2,b'1,b'0) = boolify26 v
         in
           if b'21 then
             if b'3 then
               if b'2 then
                 if b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'5 ∧ ¬b'4 then
                   if ¬b'1 ∧ ¬b'0 then ROUND_W_D (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                   else if ¬b'1 ∧ b'0 then TRUNC_W_D (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                   else if b'1 ∧ ¬b'0 then CEIL_W_D (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                   else if b'1 ∧ b'0 then FLOOR_W_D (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                   else UnknownFPInstruction
                 else UnknownFPInstruction
               else if b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'5 ∧ ¬b'4 then
                 if ¬b'1 ∧ ¬b'0 then ROUND_L_D (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                 else if ¬b'1 ∧ b'0 then TRUNC_L_D (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                 else if b'1 ∧ ¬b'0 then CEIL_L_D (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                 else if b'1 ∧ b'0 then FLOOR_L_D (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                 else UnknownFPInstruction
               else UnknownFPInstruction
             else if b'5 then
               if b'25 ∧ ¬b'24 ∧ ¬b'22 then
                 if ¬b'23 ∧ ¬b'7 ∧ ¬b'6 ∧ b'4 then
                   C_cond_D
                     (v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'2; b'1; b'0],
                      v2w [b'10; b'9; b'8])
                 else if ¬b'23 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0 then
                   CVT_S_D (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                 else if b'23 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0 then
                   CVT_S_L (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                 else if b'23 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ ¬b'2 ∧ ¬b'1 ∧ b'0 then
                   CVT_D_L (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                 else if ¬b'23 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ b'2 ∧ ¬b'1 ∧ ¬b'0 then
                   CVT_W_D (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                 else if ¬b'23 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ b'2 ∧ ¬b'1 ∧ b'0 then
                   CVT_L_D (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                 else UnknownFPInstruction
               else UnknownFPInstruction
             else if b'0 then
               if b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 then
                 if ¬b'4 ∧ ¬b'2 ∧ ¬b'1 then
                   SUB_D
                     (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11],
                      v2w [b'20; b'19; b'18; b'17; b'16])
                 else if ¬b'4 ∧ ¬b'2 ∧ b'1 then
                   DIV_D
                     (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11],
                      v2w [b'20; b'19; b'18; b'17; b'16])
                 else if ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ b'2 ∧ ¬b'1 then
                   ABS_D (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                 else if ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ b'2 ∧ b'1 then
                   NEG_D (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                 else if ¬b'17 ∧ ¬b'16 ∧ b'4 ∧ ¬b'2 ∧ ¬b'1 then
                   MOVF_D (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'20; b'19; b'18])
                 else if ¬b'17 ∧ b'16 ∧ b'4 ∧ ¬b'2 ∧ ¬b'1 then
                   MOVT_D (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'20; b'19; b'18])
                 else if b'4 ∧ ¬b'2 ∧ b'1 then
                   MOVN_D
                     (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11],
                      v2w [b'20; b'19; b'18; b'17; b'16])
                 else UnknownFPInstruction
               else UnknownFPInstruction
             else if ¬b'24 ∧ ¬b'22 then
               if ¬b'25 ∧ ¬b'23 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'4 ∧ ¬b'2 ∧ ¬b'1 then
                 DMFC1 (v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'15; b'14; b'13; b'12; b'11])
               else if ¬b'25 ∧ b'23 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'4 ∧ ¬b'2 ∧ ¬b'1 then
                 DMTC1 (v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'15; b'14; b'13; b'12; b'11])
               else if b'25 ∧ ¬b'23 ∧ ¬b'4 ∧ ¬b'2 ∧ ¬b'1 then
                 ADD_D
                   (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'20; b'19; b'18; b'17; b'16])
               else if b'25 ∧ ¬b'23 ∧ ¬b'4 ∧ ¬b'2 ∧ b'1 then
                 MUL_D
                   (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'20; b'19; b'18; b'17; b'16])
               else if b'25 ∧ ¬b'23 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ b'2 ∧ ¬b'1 then
                 SQRT_D (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
               else if b'25 ∧ ¬b'23 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ b'2 ∧ b'1 then
                 MOV_D (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
               else if b'25 ∧ ¬b'23 ∧ b'4 ∧ ¬b'2 ∧ b'1 then
                 MOVZ_D
                   (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'20; b'19; b'18; b'17; b'16])
               else UnknownFPInstruction
             else UnknownFPInstruction
           else if b'25 then
             if b'3 then
               if b'2 then
                 if ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'5 ∧ ¬b'4 then
                   if ¬b'1 ∧ ¬b'0 then ROUND_W_S (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                   else if ¬b'1 ∧ b'0 then TRUNC_W_S (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                   else if b'1 ∧ ¬b'0 then CEIL_W_S (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                   else if b'1 ∧ b'0 then FLOOR_W_S (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                   else UnknownFPInstruction
                 else UnknownFPInstruction
               else if ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'5 ∧ ¬b'4 then
                 if ¬b'1 ∧ ¬b'0 then ROUND_L_S (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                 else if ¬b'1 ∧ b'0 then TRUNC_L_S (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                 else if b'1 ∧ ¬b'0 then CEIL_L_S (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                 else if b'1 ∧ b'0 then FLOOR_L_S (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                 else UnknownFPInstruction
               else UnknownFPInstruction
             else if b'5 then
               if ¬b'24 ∧ ¬b'22 then
                 if ¬b'23 ∧ ¬b'7 ∧ ¬b'6 ∧ b'4 then
                   C_cond_S
                     (v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'2; b'1; b'0],
                      v2w [b'10; b'9; b'8])
                 else if b'23 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0 then
                   CVT_S_W (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                 else if ¬b'23 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ ¬b'2 ∧ ¬b'1 ∧ b'0 then
                   CVT_D_S (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                 else if b'23 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ ¬b'2 ∧ ¬b'1 ∧ b'0 then
                   CVT_D_W (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                 else if ¬b'23 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ b'2 ∧ ¬b'1 ∧ ¬b'0 then
                   CVT_W_S (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                 else if ¬b'23 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ b'2 ∧ ¬b'1 ∧ b'0 then
                   CVT_L_S (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                 else UnknownFPInstruction
               else UnknownFPInstruction
             else if b'1 then
               if ¬b'24 ∧ ¬b'23 ∧ ¬b'22 then
                 if ¬b'4 ∧ ¬b'2 ∧ ¬b'0 then
                   MUL_S
                     (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11],
                      v2w [b'20; b'19; b'18; b'17; b'16])
                 else if ¬b'4 ∧ ¬b'2 ∧ b'0 then
                   DIV_S
                     (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11],
                      v2w [b'20; b'19; b'18; b'17; b'16])
                 else if ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ b'2 ∧ ¬b'0 then
                   MOV_S (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                 else if ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ b'2 ∧ b'0 then
                   NEG_S (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
                 else if b'4 ∧ ¬b'2 ∧ ¬b'0 then
                   MOVZ_S
                     (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11],
                      v2w [b'20; b'19; b'18; b'17; b'16])
                 else if b'4 ∧ ¬b'2 ∧ b'0 then
                   MOVN_S
                     (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11],
                      v2w [b'20; b'19; b'18; b'17; b'16])
                 else UnknownFPInstruction
               else UnknownFPInstruction
             else if ¬b'24 ∧ ¬b'23 ∧ ¬b'22 then
               if ¬b'4 ∧ ¬b'2 ∧ ¬b'0 then
                 ADD_S
                   (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'20; b'19; b'18; b'17; b'16])
               else if ¬b'4 ∧ ¬b'2 ∧ b'0 then
                 SUB_S
                   (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'20; b'19; b'18; b'17; b'16])
               else if ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ b'2 ∧ ¬b'0 then
                 SQRT_S (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
               else if ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ b'2 ∧ b'0 then
                 ABS_S (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11])
               else if ¬b'17 ∧ ¬b'16 ∧ b'4 ∧ ¬b'2 ∧ b'0 then
                 MOVF_S (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'20; b'19; b'18])
               else if ¬b'17 ∧ b'16 ∧ b'4 ∧ ¬b'2 ∧ b'0 then
                 MOVT_S (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'20; b'19; b'18])
               else UnknownFPInstruction
             else UnknownFPInstruction
           else if b'24 then
             if ¬b'23 ∧ ¬b'22 then
               if ¬b'17 ∧ ¬b'16 then
                 BC1F
                   (v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0],
                    v2w [b'20; b'19; b'18])
               else if ¬b'17 ∧ b'16 then
                 BC1T
                   (v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0],
                    v2w [b'20; b'19; b'18])
               else if b'17 ∧ ¬b'16 then
                 BC1FL
                   (v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0],
                    v2w [b'20; b'19; b'18])
               else if b'17 ∧ b'16 then
                 BC1TL
                   (v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0],
                    v2w [b'20; b'19; b'18])
               else UnknownFPInstruction
             else UnknownFPInstruction
           else if ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0 then
             if ¬b'23 ∧ ¬b'22 then MFC1 (v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'15; b'14; b'13; b'12; b'11])
             else if ¬b'23 ∧ b'22 then CFC1 (v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'15; b'14; b'13; b'12; b'11])
             else if b'23 ∧ ¬b'22 then MTC1 (v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'15; b'14; b'13; b'12; b'11])
             else if b'23 ∧ b'22 then CTC1 (v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'15; b'14; b'13; b'12; b'11])
             else UnknownFPInstruction
           else UnknownFPInstruction) -/
def COP1Decode (v : word (Fin 26)) : instruction :=
  instruction.COP1
    (let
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
                                        (b'8, (b'7, (b'6, (b'5, (b'4, (b'3, (b'2, (b'1, b'0))))))))))))))))))))))))) :=
      boolify26 v;
    if b'21 then
      if b'3 then
        if b'2 then
          if b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'5 ∧ ¬b'4 then
            if ¬b'1 ∧ ¬b'0 then COP1.ROUND_W_D (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
            else
              if ¬b'1 ∧ b'0 then COP1.TRUNC_W_D (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
              else
                if b'1 ∧ ¬b'0 then COP1.CEIL_W_D (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
                else
                  if b'1 ∧ b'0 then COP1.FLOOR_W_D (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
                  else COP1.UnknownFPInstruction
          else COP1.UnknownFPInstruction
        else
          if b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'5 ∧ ¬b'4 then
            if ¬b'1 ∧ ¬b'0 then COP1.ROUND_L_D (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
            else
              if ¬b'1 ∧ b'0 then COP1.TRUNC_L_D (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
              else
                if b'1 ∧ ¬b'0 then COP1.CEIL_L_D (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
                else
                  if b'1 ∧ b'0 then COP1.FLOOR_L_D (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
                  else COP1.UnknownFPInstruction
          else COP1.UnknownFPInstruction
      else
        if b'5 then
          if b'25 ∧ ¬b'24 ∧ ¬b'22 then
            if ¬b'23 ∧ ¬b'7 ∧ ¬b'6 ∧ b'4 then
              COP1.C_cond_D
                (v2w [b'15, b'14, b'13, b'12, b'11], v2w [b'20, b'19, b'18, b'17, b'16], v2w [b'2, b'1, b'0],
                  v2w [b'10, b'9, b'8])
            else
              if ¬b'23 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0 then
                COP1.CVT_S_D (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
              else
                if b'23 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0 then
                  COP1.CVT_S_L (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
                else
                  if b'23 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ ¬b'2 ∧ ¬b'1 ∧ b'0 then
                    COP1.CVT_D_L (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
                  else
                    if ¬b'23 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ b'2 ∧ ¬b'1 ∧ ¬b'0 then
                      COP1.CVT_W_D (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
                    else
                      if ¬b'23 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ b'2 ∧ ¬b'1 ∧ b'0 then
                        COP1.CVT_L_D (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
                      else COP1.UnknownFPInstruction
          else COP1.UnknownFPInstruction
        else
          if b'0 then
            if b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 then
              if ¬b'4 ∧ ¬b'2 ∧ ¬b'1 then
                COP1.SUB_D
                  (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11],
                    v2w [b'20, b'19, b'18, b'17, b'16])
              else
                if ¬b'4 ∧ ¬b'2 ∧ b'1 then
                  COP1.DIV_D
                    (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11],
                      v2w [b'20, b'19, b'18, b'17, b'16])
                else
                  if ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ b'2 ∧ ¬b'1 then
                    COP1.ABS_D (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
                  else
                    if ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ b'2 ∧ b'1 then
                      COP1.NEG_D (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
                    else
                      if ¬b'17 ∧ ¬b'16 ∧ b'4 ∧ ¬b'2 ∧ ¬b'1 then
                        COP1.MOVF_D
                          (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11], v2w [b'20, b'19, b'18])
                      else
                        if ¬b'17 ∧ b'16 ∧ b'4 ∧ ¬b'2 ∧ ¬b'1 then
                          COP1.MOVT_D
                            (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11], v2w [b'20, b'19, b'18])
                        else
                          if b'4 ∧ ¬b'2 ∧ b'1 then
                            COP1.MOVN_D
                              (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11],
                                v2w [b'20, b'19, b'18, b'17, b'16])
                          else COP1.UnknownFPInstruction
            else COP1.UnknownFPInstruction
          else
            if ¬b'24 ∧ ¬b'22 then
              if ¬b'25 ∧ ¬b'23 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'4 ∧ ¬b'2 ∧ ¬b'1 then
                COP1.DMFC1 (v2w [b'20, b'19, b'18, b'17, b'16], v2w [b'15, b'14, b'13, b'12, b'11])
              else
                if ¬b'25 ∧ b'23 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'4 ∧ ¬b'2 ∧ ¬b'1 then
                  COP1.DMTC1 (v2w [b'20, b'19, b'18, b'17, b'16], v2w [b'15, b'14, b'13, b'12, b'11])
                else
                  if b'25 ∧ ¬b'23 ∧ ¬b'4 ∧ ¬b'2 ∧ ¬b'1 then
                    COP1.ADD_D
                      (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11],
                        v2w [b'20, b'19, b'18, b'17, b'16])
                  else
                    if b'25 ∧ ¬b'23 ∧ ¬b'4 ∧ ¬b'2 ∧ b'1 then
                      COP1.MUL_D
                        (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11],
                          v2w [b'20, b'19, b'18, b'17, b'16])
                    else
                      if b'25 ∧ ¬b'23 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ b'2 ∧ ¬b'1 then
                        COP1.SQRT_D (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
                      else
                        if b'25 ∧ ¬b'23 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ b'2 ∧ b'1 then
                          COP1.MOV_D (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
                        else
                          if b'25 ∧ ¬b'23 ∧ b'4 ∧ ¬b'2 ∧ b'1 then
                            COP1.MOVZ_D
                              (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11],
                                v2w [b'20, b'19, b'18, b'17, b'16])
                          else COP1.UnknownFPInstruction
            else COP1.UnknownFPInstruction
    else
      if b'25 then
        if b'3 then
          if b'2 then
            if ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'5 ∧ ¬b'4 then
              if ¬b'1 ∧ ¬b'0 then COP1.ROUND_W_S (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
              else
                if ¬b'1 ∧ b'0 then COP1.TRUNC_W_S (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
                else
                  if b'1 ∧ ¬b'0 then COP1.CEIL_W_S (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
                  else
                    if b'1 ∧ b'0 then
                      COP1.FLOOR_W_S (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
                    else COP1.UnknownFPInstruction
            else COP1.UnknownFPInstruction
          else
            if ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'5 ∧ ¬b'4 then
              if ¬b'1 ∧ ¬b'0 then COP1.ROUND_L_S (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
              else
                if ¬b'1 ∧ b'0 then COP1.TRUNC_L_S (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
                else
                  if b'1 ∧ ¬b'0 then COP1.CEIL_L_S (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
                  else
                    if b'1 ∧ b'0 then
                      COP1.FLOOR_L_S (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
                    else COP1.UnknownFPInstruction
            else COP1.UnknownFPInstruction
        else
          if b'5 then
            if ¬b'24 ∧ ¬b'22 then
              if ¬b'23 ∧ ¬b'7 ∧ ¬b'6 ∧ b'4 then
                COP1.C_cond_S
                  (v2w [b'15, b'14, b'13, b'12, b'11], v2w [b'20, b'19, b'18, b'17, b'16], v2w [b'2, b'1, b'0],
                    v2w [b'10, b'9, b'8])
              else
                if b'23 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0 then
                  COP1.CVT_S_W (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
                else
                  if ¬b'23 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ ¬b'2 ∧ ¬b'1 ∧ b'0 then
                    COP1.CVT_D_S (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
                  else
                    if b'23 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ ¬b'2 ∧ ¬b'1 ∧ b'0 then
                      COP1.CVT_D_W (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
                    else
                      if ¬b'23 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ b'2 ∧ ¬b'1 ∧ ¬b'0 then
                        COP1.CVT_W_S (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
                      else
                        if ¬b'23 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ b'2 ∧ ¬b'1 ∧ b'0 then
                          COP1.CVT_L_S (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
                        else COP1.UnknownFPInstruction
            else COP1.UnknownFPInstruction
          else
            if b'1 then
              if ¬b'24 ∧ ¬b'23 ∧ ¬b'22 then
                if ¬b'4 ∧ ¬b'2 ∧ ¬b'0 then
                  COP1.MUL_S
                    (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11],
                      v2w [b'20, b'19, b'18, b'17, b'16])
                else
                  if ¬b'4 ∧ ¬b'2 ∧ b'0 then
                    COP1.DIV_S
                      (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11],
                        v2w [b'20, b'19, b'18, b'17, b'16])
                  else
                    if ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ b'2 ∧ ¬b'0 then
                      COP1.MOV_S (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
                    else
                      if ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ b'2 ∧ b'0 then
                        COP1.NEG_S (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
                      else
                        if b'4 ∧ ¬b'2 ∧ ¬b'0 then
                          COP1.MOVZ_S
                            (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11],
                              v2w [b'20, b'19, b'18, b'17, b'16])
                        else
                          if b'4 ∧ ¬b'2 ∧ b'0 then
                            COP1.MOVN_S
                              (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11],
                                v2w [b'20, b'19, b'18, b'17, b'16])
                          else COP1.UnknownFPInstruction
              else COP1.UnknownFPInstruction
            else
              if ¬b'24 ∧ ¬b'23 ∧ ¬b'22 then
                if ¬b'4 ∧ ¬b'2 ∧ ¬b'0 then
                  COP1.ADD_S
                    (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11],
                      v2w [b'20, b'19, b'18, b'17, b'16])
                else
                  if ¬b'4 ∧ ¬b'2 ∧ b'0 then
                    COP1.SUB_S
                      (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11],
                        v2w [b'20, b'19, b'18, b'17, b'16])
                  else
                    if ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ b'2 ∧ ¬b'0 then
                      COP1.SQRT_S (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
                    else
                      if ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'4 ∧ b'2 ∧ b'0 then
                        COP1.ABS_S (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11])
                      else
                        if ¬b'17 ∧ ¬b'16 ∧ b'4 ∧ ¬b'2 ∧ b'0 then
                          COP1.MOVF_S
                            (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11], v2w [b'20, b'19, b'18])
                        else
                          if ¬b'17 ∧ b'16 ∧ b'4 ∧ ¬b'2 ∧ b'0 then
                            COP1.MOVT_S
                              (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'15, b'14, b'13, b'12, b'11],
                                v2w [b'20, b'19, b'18])
                          else COP1.UnknownFPInstruction
              else COP1.UnknownFPInstruction
      else
        if b'24 then
          if ¬b'23 ∧ ¬b'22 then
            if ¬b'17 ∧ ¬b'16 then
              COP1.BC1F
                (v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0],
                  v2w [b'20, b'19, b'18])
            else
              if ¬b'17 ∧ b'16 then
                COP1.BC1T
                  (v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0],
                    v2w [b'20, b'19, b'18])
              else
                if b'17 ∧ ¬b'16 then
                  COP1.BC1FL
                    (v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0],
                      v2w [b'20, b'19, b'18])
                else
                  if b'17 ∧ b'16 then
                    COP1.BC1TL
                      (v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0],
                        v2w [b'20, b'19, b'18])
                  else COP1.UnknownFPInstruction
          else COP1.UnknownFPInstruction
        else
          if ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0 then
            if ¬b'23 ∧ ¬b'22 then COP1.MFC1 (v2w [b'20, b'19, b'18, b'17, b'16], v2w [b'15, b'14, b'13, b'12, b'11])
            else
              if ¬b'23 ∧ b'22 then COP1.CFC1 (v2w [b'20, b'19, b'18, b'17, b'16], v2w [b'15, b'14, b'13, b'12, b'11])
              else
                if b'23 ∧ ¬b'22 then COP1.MTC1 (v2w [b'20, b'19, b'18, b'17, b'16], v2w [b'15, b'14, b'13, b'12, b'11])
                else
                  if b'23 ∧ b'22 then COP1.CTC1 (v2w [b'20, b'19, b'18, b'17, b'16], v2w [b'15, b'14, b'13, b'12, b'11])
                  else COP1.UnknownFPInstruction
          else COP1.UnknownFPInstruction)

/- HOL4: ∀v. COP3Decode v =
      COP1
        (let
           (b'25,b'24,b'23,b'22,b'21,b'20,b'19,b'18,b'17,b'16,b'15,b'14,b'13,b'12,b'11,b'10,b'9,b'8,b'7,b'6,b'5,b'4,b'3,
              b'2,b'1,b'0) = boolify26 v
         in
           if b'5 then
             if ¬b'4 ∧ ¬b'2 ∧ ¬b'1 then
               if ¬b'3 ∧ ¬b'0 then
                 MADD_S
                   (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'25; b'24; b'23; b'22; b'21],
                    v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'20; b'19; b'18; b'17; b'16])
               else if ¬b'3 ∧ b'0 then
                 MADD_D
                   (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'25; b'24; b'23; b'22; b'21],
                    v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'20; b'19; b'18; b'17; b'16])
               else if b'3 ∧ ¬b'0 then
                 MSUB_S
                   (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'25; b'24; b'23; b'22; b'21],
                    v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'20; b'19; b'18; b'17; b'16])
               else if b'3 ∧ b'0 then
                 MSUB_D
                   (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'25; b'24; b'23; b'22; b'21],
                    v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'20; b'19; b'18; b'17; b'16])
               else UnknownFPInstruction
             else UnknownFPInstruction
           else if ¬b'4 ∧ ¬b'2 ∧ ¬b'1 then
             if ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'3 ∧ ¬b'0 then
               LWXC1
                 (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'25; b'24; b'23; b'22; b'21])
             else if ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'3 ∧ b'0 then
               LDXC1
                 (v2w [b'10; b'9; b'8; b'7; b'6],v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'25; b'24; b'23; b'22; b'21])
             else if ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ b'3 ∧ ¬b'0 then
               SWXC1
                 (v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'20; b'19; b'18; b'17; b'16],
                  v2w [b'25; b'24; b'23; b'22; b'21])
             else if ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ b'3 ∧ b'0 then
               SDXC1
                 (v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'20; b'19; b'18; b'17; b'16],
                  v2w [b'25; b'24; b'23; b'22; b'21])
             else UnknownFPInstruction
           else UnknownFPInstruction) -/
def COP3Decode (v : word (Fin 26)) : instruction :=
  instruction.COP1
    (let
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
                                        (b'8, (b'7, (b'6, (b'5, (b'4, (b'3, (b'2, (b'1, b'0))))))))))))))))))))))))) :=
      boolify26 v;
    if b'5 then
      if ¬b'4 ∧ ¬b'2 ∧ ¬b'1 then
        if ¬b'3 ∧ ¬b'0 then
          COP1.MADD_S
            (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'15, b'14, b'13, b'12, b'11],
              v2w [b'20, b'19, b'18, b'17, b'16])
        else
          if ¬b'3 ∧ b'0 then
            COP1.MADD_D
              (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'15, b'14, b'13, b'12, b'11],
                v2w [b'20, b'19, b'18, b'17, b'16])
          else
            if b'3 ∧ ¬b'0 then
              COP1.MSUB_S
                (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'15, b'14, b'13, b'12, b'11],
                  v2w [b'20, b'19, b'18, b'17, b'16])
            else
              if b'3 ∧ b'0 then
                COP1.MSUB_D
                  (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'25, b'24, b'23, b'22, b'21],
                    v2w [b'15, b'14, b'13, b'12, b'11], v2w [b'20, b'19, b'18, b'17, b'16])
              else COP1.UnknownFPInstruction
      else COP1.UnknownFPInstruction
    else
      if ¬b'4 ∧ ¬b'2 ∧ ¬b'1 then
        if ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'3 ∧ ¬b'0 then
          COP1.LWXC1
            (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'20, b'19, b'18, b'17, b'16], v2w [b'25, b'24, b'23, b'22, b'21])
        else
          if ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'3 ∧ b'0 then
            COP1.LDXC1
              (v2w [b'10, b'9, b'8, b'7, b'6], v2w [b'20, b'19, b'18, b'17, b'16], v2w [b'25, b'24, b'23, b'22, b'21])
          else
            if ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ b'3 ∧ ¬b'0 then
              COP1.SWXC1
                (v2w [b'15, b'14, b'13, b'12, b'11], v2w [b'20, b'19, b'18, b'17, b'16],
                  v2w [b'25, b'24, b'23, b'22, b'21])
            else
              if ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ b'3 ∧ b'0 then
                COP1.SDXC1
                  (v2w [b'15, b'14, b'13, b'12, b'11], v2w [b'20, b'19, b'18, b'17, b'16],
                    v2w [b'25, b'24, b'23, b'22, b'21])
              else COP1.UnknownFPInstruction
      else COP1.UnknownFPInstruction)

/- HOL4: ∀base offset ft. LDC1Decode (base,offset,ft) = COP1 (LDC1 (base,offset,ft)) -/
def LDC1Decode : word (Fin 5) × word (Fin 16) × word (Fin 5) → instruction
  | (base, offset, ft) => instruction.COP1 (COP1.LDC1 (base, offset, ft))

/- HOL4: ∀base offset ft. LWC1Decode (base,offset,ft) = COP1 (LWC1 (base,offset,ft)) -/
def LWC1Decode : word (Fin 5) × word (Fin 16) × word (Fin 5) → instruction
  | (base, offset, ft) => instruction.COP1 (COP1.LWC1 (base, offset, ft))

/- HOL4: ∀w. boolify5 w = (word_bit 4 w,word_bit 3 w,word_bit 2 w,word_bit 1 w,word_bit 0 w) -/
def boolify5 (w : word (Fin 5)) : Prop × Prop × Prop × Prop × Prop :=
  (word_bit 4 w, word_bit 3 w, word_bit 2 w, word_bit 1 w, word_bit 0 w)

/- HOL4: ∀rs rt rd.
    MOVCIDecode (rs,rt,rd) =
    (let
       (b'4,b'3,b'2,b'1,b'0) = boolify5 rt
     in
       if ¬b'1 then
         if ¬b'0 then COP1 (MOVF (rd,rs,v2w [b'4; b'3; b'2]))
         else if b'0 then COP1 (MOVT (rd,rs,v2w [b'4; b'3; b'2]))
         else ReservedInstruction
       else ReservedInstruction) -/
def MOVCIDecode : word (Fin 5) × word (Fin 5) × word (Fin 5) → instruction
  | (rs, rt, rd) =>
    let (b'4, (b'3, (b'2, (b'1, b'0)))) := boolify5 rt;
    if ¬b'1 then
      if ¬b'0 then instruction.COP1 (COP1.MOVF (rd, rs, v2w [b'4, b'3, b'2]))
      else if b'0 then instruction.COP1 (COP1.MOVT (rd, rs, v2w [b'4, b'3, b'2])) else instruction.ReservedInstruction
    else instruction.ReservedInstruction

/- HOL4: ∀base offset ft. SDC1Decode (base,offset,ft) = COP1 (SDC1 (base,offset,ft)) -/
def SDC1Decode : word (Fin 5) × word (Fin 16) × word (Fin 5) → instruction
  | (base, offset, ft) => instruction.COP1 (COP1.SDC1 (base, offset, ft))

/- HOL4: ∀base offset ft. SWC1Decode (base,offset,ft) = COP1 (SWC1 (base,offset,ft)) -/
def SWC1Decode : word (Fin 5) × word (Fin 16) × word (Fin 5) → instruction
  | (base, offset, ft) => instruction.COP1 (COP1.SWC1 (base, offset, ft))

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

/- HOL4: ∀w. Decode w =
      (let
         (b'31,b'30,b'29,b'28,b'27,b'26,b'25,b'24,b'23,b'22,b'21,b'20,b'19,b'18,b'17,b'16,b'15,b'14,b'13,b'12,b'11,b'10,
            b'9,b'8,b'7,b'6,b'5,b'4,b'3,b'2,b'1,b'0) = boolify32 w
       in
         if b'26 then
           if b'28 then
             if b'31 then
               if b'30 then
                 if ¬b'29 ∧ b'27 then
                   Load
                     (LD
                        (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                         v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
                 else if b'29 ∧ b'27 then
                   Store
                     (SD
                        (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                         v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
                 else if ¬b'29 ∧ ¬b'27 then
                   LDC1Decode
                     (v2w [b'20; b'19; b'18; b'17; b'16],
                      v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0],
                      v2w [b'25; b'24; b'23; b'22; b'21])
                 else if b'29 ∧ ¬b'27 then
                   SDC1Decode
                     (v2w [b'20; b'19; b'18; b'17; b'16],
                      v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0],
                      v2w [b'25; b'24; b'23; b'22; b'21])
                 else ReservedInstruction
               else if ¬b'29 ∧ ¬b'27 then
                 Load
                   (LHU
                      (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                       v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
               else if ¬b'29 ∧ b'27 then
                 Load
                   (LWU
                      (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                       v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
               else if b'29 ∧ ¬b'27 then
                 Store
                   (SDR
                      (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                       v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
               else if b'29 ∧ b'27 then
                 CACHE
                   (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                    v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0])
               else ReservedInstruction
             else if ¬b'30 ∧ ¬b'29 ∧ b'27 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 then
               Branch
                 (BGTZ
                    (v2w [b'25; b'24; b'23; b'22; b'21],
                     v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
             else if ¬b'30 ∧ b'29 ∧ b'27 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 then
               ArithI
                 (LUI
                    (v2w [b'20; b'19; b'18; b'17; b'16],
                     v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
             else if b'30 ∧ ¬b'29 ∧ b'27 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 then
               Branch
                 (BGTZL
                    (v2w [b'25; b'24; b'23; b'22; b'21],
                     v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
             else if ¬b'30 ∧ ¬b'29 ∧ ¬b'27 then
               Branch
                 (BNE
                    (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                     v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
             else if ¬b'30 ∧ b'29 ∧ ¬b'27 then
               ArithI
                 (ORI
                    (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                     v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
             else if b'30 ∧ ¬b'29 ∧ ¬b'27 then
               Branch
                 (BNEL
                    (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                     v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
             else if
               b'30 ∧ b'29 ∧ b'27 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ b'5 ∧
               b'4 ∧ b'3 ∧ ¬b'2 ∧ b'1 ∧ b'0
             then
               RDHWR (v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'15; b'14; b'13; b'12; b'11])
             else ReservedInstruction
           else if b'29 then
             if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 then
               ArithI
                 (ADDIU
                    (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                     v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
             else if ¬b'31 ∧ ¬b'30 ∧ b'27 then
               ArithI
                 (SLTIU
                    (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                     v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
             else if ¬b'31 ∧ b'30 ∧ ¬b'27 then
               ArithI
                 (DADDIU
                    (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                     v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
             else if ¬b'31 ∧ b'30 ∧ b'27 then
               Load
                 (LDR
                    (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                     v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
             else if b'31 ∧ ¬b'30 ∧ ¬b'27 then
               Store
                 (SH
                    (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                     v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
             else if b'31 ∧ ¬b'30 ∧ b'27 then
               Store
                 (SW
                    (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                     v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
             else if b'31 ∧ b'30 ∧ ¬b'27 then
               SWC1Decode
                 (v2w [b'20; b'19; b'18; b'17; b'16],
                  v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0],
                  v2w [b'25; b'24; b'23; b'22; b'21])
             else ReservedInstruction
           else if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 then
             Branch
               (BLTZ
                  (v2w [b'25; b'24; b'23; b'22; b'21],
                   v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
           else if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ b'16 then
             Branch
               (BGEZ
                  (v2w [b'25; b'24; b'23; b'22; b'21],
                   v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
           else if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ b'17 ∧ ¬b'16 then
             Branch
               (BLTZL
                  (v2w [b'25; b'24; b'23; b'22; b'21],
                   v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
           else if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ b'17 ∧ b'16 then
             Branch
               (BGEZL
                  (v2w [b'25; b'24; b'23; b'22; b'21],
                   v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
           else if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ ¬b'20 ∧ b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 then
             Trap
               (TGEI
                  (v2w [b'25; b'24; b'23; b'22; b'21],
                   v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
           else if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ ¬b'20 ∧ b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ b'16 then
             Trap
               (TGEIU
                  (v2w [b'25; b'24; b'23; b'22; b'21],
                   v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
           else if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ ¬b'20 ∧ b'19 ∧ ¬b'18 ∧ b'17 ∧ ¬b'16 then
             Trap
               (TLTI
                  (v2w [b'25; b'24; b'23; b'22; b'21],
                   v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
           else if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ ¬b'20 ∧ b'19 ∧ ¬b'18 ∧ b'17 ∧ b'16 then
             Trap
               (TLTIU
                  (v2w [b'25; b'24; b'23; b'22; b'21],
                   v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
           else if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ ¬b'20 ∧ b'19 ∧ b'18 ∧ ¬b'17 ∧ ¬b'16 then
             Trap
               (TEQI
                  (v2w [b'25; b'24; b'23; b'22; b'21],
                   v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
           else if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ ¬b'20 ∧ b'19 ∧ b'18 ∧ b'17 ∧ ¬b'16 then
             Trap
               (TNEI
                  (v2w [b'25; b'24; b'23; b'22; b'21],
                   v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
           else if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ b'25 ∧ b'24 ∧ b'23 ∧ b'22 ∧ b'21 ∧ b'20 ∧ ¬b'19 ∧ ¬b'18 then Unpredictable
           else if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 then
             Branch
               (BLTZAL
                  (v2w [b'25; b'24; b'23; b'22; b'21],
                   v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
           else if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ b'16 then
             Branch
               (BGEZAL
                  (v2w [b'25; b'24; b'23; b'22; b'21],
                   v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
           else if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ b'17 ∧ ¬b'16 then
             Branch
               (BLTZALL
                  (v2w [b'25; b'24; b'23; b'22; b'21],
                   v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
           else if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ b'17 ∧ b'16 then
             Branch
               (BGEZALL
                  (v2w [b'25; b'24; b'23; b'22; b'21],
                   v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
           else if ¬b'31 ∧ ¬b'30 ∧ b'27 then
             Branch
               (JAL
                  (v2w
                     [b'25; b'24; b'23; b'22; b'21; b'20; b'19; b'18; b'17; b'16; b'15; b'14; b'13; b'12; b'11; b'10;
                      b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
           else if b'31 ∧ ¬b'30 ∧ ¬b'27 then
             Load
               (LH
                  (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                   v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
           else if b'31 ∧ ¬b'30 ∧ b'27 then
             Load
               (LW
                  (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                   v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
           else if ¬b'31 ∧ b'30 ∧ ¬b'27 then
             COP1Decode
               (v2w
                  [b'25; b'24; b'23; b'22; b'21; b'20; b'19; b'18; b'17; b'16; b'15; b'14; b'13; b'12; b'11; b'10; b'9;
                   b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0])
           else if ¬b'31 ∧ b'30 ∧ b'27 then
             COP3Decode
               (v2w
                  [b'25; b'24; b'23; b'22; b'21; b'20; b'19; b'18; b'17; b'16; b'15; b'14; b'13; b'12; b'11; b'10; b'9;
                   b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0])
           else if b'31 ∧ b'30 ∧ ¬b'27 then
             LWC1Decode
               (v2w [b'20; b'19; b'18; b'17; b'16],
                v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0],
                v2w [b'25; b'24; b'23; b'22; b'21])
           else ReservedInstruction
         else if b'30 then
           if b'29 then
             if
               ¬b'31 ∧ b'28 ∧ ¬b'27 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧
               ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0
             then
               MultDiv (MADD (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16]))
             else if
               ¬b'31 ∧ b'28 ∧ ¬b'27 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧
               ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ b'0
             then
               MultDiv (MADDU (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16]))
             else if
               ¬b'31 ∧ b'28 ∧ ¬b'27 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧
               ¬b'4 ∧ ¬b'3 ∧ b'2 ∧ ¬b'1 ∧ ¬b'0
             then
               MultDiv (MSUB (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16]))
             else if
               ¬b'31 ∧ b'28 ∧ ¬b'27 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧
               ¬b'4 ∧ ¬b'3 ∧ b'2 ∧ ¬b'1 ∧ b'0
             then
               MultDiv (MSUBU (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16]))
             else if
               ¬b'31 ∧ b'28 ∧ ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ b'1 ∧ ¬b'0
             then
               MultDiv
                 (MUL
                    (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                     v2w [b'15; b'14; b'13; b'12; b'11]))
             else if ¬b'31 ∧ ¬b'28 ∧ ¬b'27 then
               ArithI
                 (DADDI
                    (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                     v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
             else if ¬b'31 ∧ ¬b'28 ∧ b'27 then
               Load
                 (LDL
                    (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                     v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
             else if b'31 ∧ ¬b'28 ∧ ¬b'27 then
               Store
                 (SC
                    (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                     v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
             else if b'31 ∧ b'28 ∧ ¬b'27 then
               Store
                 (SCD
                    (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                     v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
             else ReservedInstruction
           else if
             ¬b'31 ∧ ¬b'28 ∧ ¬b'27 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧
             ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧
             ¬b'1 ∧ b'0
           then
             TLBR
           else if
             ¬b'31 ∧ ¬b'28 ∧ ¬b'27 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧
             ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧
             b'1 ∧ ¬b'0
           then
             TLBWI
           else if
             ¬b'31 ∧ ¬b'28 ∧ ¬b'27 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧
             ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ b'2 ∧
             b'1 ∧ ¬b'0
           then
             TLBWR
           else if
             ¬b'31 ∧ ¬b'28 ∧ ¬b'27 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧
             ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ b'3 ∧ ¬b'2 ∧
             ¬b'1 ∧ ¬b'0
           then
             TLBP
           else if
             ¬b'31 ∧ ¬b'28 ∧ ¬b'27 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧
             ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ b'4 ∧ b'3 ∧ ¬b'2 ∧
             ¬b'1 ∧ ¬b'0
           then
             ERET
           else if
             ¬b'31 ∧ ¬b'28 ∧ ¬b'27 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧
             ¬b'4 ∧ ¬b'3
           then
             CP (MFC0 (v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'2; b'1; b'0]))
           else if
             ¬b'31 ∧ ¬b'28 ∧ ¬b'27 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ b'21 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧
             ¬b'4 ∧ ¬b'3
           then
             CP (DMFC0 (v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'2; b'1; b'0]))
           else if
             ¬b'31 ∧ ¬b'28 ∧ ¬b'27 ∧ ¬b'25 ∧ ¬b'24 ∧ b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧
             ¬b'4 ∧ ¬b'3
           then
             CP (MTC0 (v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'2; b'1; b'0]))
           else if
             ¬b'31 ∧ ¬b'28 ∧ ¬b'27 ∧ ¬b'25 ∧ ¬b'24 ∧ b'23 ∧ ¬b'22 ∧ b'21 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧
             ¬b'4 ∧ ¬b'3
           then
             CP (DMTC0 (v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'2; b'1; b'0]))
           else if ¬b'31 ∧ b'28 ∧ b'27 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 then
             Branch
               (BLEZL
                  (v2w [b'25; b'24; b'23; b'22; b'21],
                   v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
           else if ¬b'31 ∧ b'28 ∧ ¬b'27 then
             Branch
               (BEQL
                  (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                   v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
           else if b'31 ∧ ¬b'28 ∧ ¬b'27 then
             Load
               (LL
                  (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                   v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
           else if b'31 ∧ b'28 ∧ ¬b'27 then
             Load
               (LLD
                  (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                   v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
           else if
             ¬b'31 ∧ ¬b'28 ∧ ¬b'27 ∧ b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧
             ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧
             ¬b'1 ∧ ¬b'0
           then
             WAIT
           else ReservedInstruction
         else if b'31 then
           if b'29 then
             if ¬b'28 ∧ ¬b'27 then
               Store
                 (SB
                    (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                     v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
             else if ¬b'28 ∧ b'27 then
               Store
                 (SWL
                    (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                     v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
             else if b'28 ∧ ¬b'27 then
               Store
                 (SDL
                    (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                     v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
             else if b'28 ∧ b'27 then
               Store
                 (SWR
                    (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                     v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
             else ReservedInstruction
           else if ¬b'28 ∧ ¬b'27 then
             Load
               (LB
                  (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                   v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
           else if ¬b'28 ∧ b'27 then
             Load
               (LWL
                  (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                   v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
           else if b'28 ∧ ¬b'27 then
             Load
               (LBU
                  (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                   v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
           else if b'28 ∧ b'27 then
             Load
               (LWR
                  (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                   v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
           else ReservedInstruction
         else if b'29 then
           if ¬b'28 ∧ ¬b'27 then
             ArithI
               (ADDI
                  (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                   v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
           else if ¬b'28 ∧ b'27 then
             ArithI
               (SLTI
                  (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                   v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
           else if b'28 ∧ ¬b'27 then
             ArithI
               (ANDI
                  (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                   v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
           else if b'28 ∧ b'27 then
             ArithI
               (XORI
                  (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                   v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
           else ReservedInstruction
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ b'0 then
           MOVCIDecode
             (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'15; b'14; b'13; b'12; b'11])
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0 then
           Shift
             (SLL (v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'10; b'9; b'8; b'7; b'6]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ b'1 ∧ ¬b'0 then
           Shift
             (SRL (v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'10; b'9; b'8; b'7; b'6]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ b'1 ∧ b'0 then
           Shift
             (SRA (v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'10; b'9; b'8; b'7; b'6]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ b'2 ∧ ¬b'1 ∧ ¬b'0 then
           Shift
             (SLLV
                (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                 v2w [b'15; b'14; b'13; b'12; b'11]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ b'2 ∧ b'1 ∧ ¬b'0 then
           Shift
             (SRLV
                (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                 v2w [b'15; b'14; b'13; b'12; b'11]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ b'2 ∧ b'1 ∧ b'0 then
           Shift
             (SRAV
                (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                 v2w [b'15; b'14; b'13; b'12; b'11]))
         else if
           ¬b'28 ∧ ¬b'27 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'5 ∧ ¬b'4 ∧
           b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0
         then
           Branch (JR (v2w [b'25; b'24; b'23; b'22; b'21]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'5 ∧ ¬b'4 ∧ b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ b'0 then
           Branch (JALR (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'15; b'14; b'13; b'12; b'11]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ b'3 ∧ ¬b'2 ∧ b'1 ∧ ¬b'0 then
           ArithR
             (MOVZ
                (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                 v2w [b'15; b'14; b'13; b'12; b'11]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ b'3 ∧ ¬b'2 ∧ b'1 ∧ b'0 then
           ArithR
             (MOVN
                (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                 v2w [b'15; b'14; b'13; b'12; b'11]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'5 ∧ ¬b'4 ∧ b'3 ∧ b'2 ∧ ¬b'1 ∧ ¬b'0 then
           SYSCALL
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'5 ∧ ¬b'4 ∧ b'3 ∧ b'2 ∧ ¬b'1 ∧ b'0 then BREAK
         else if
           ¬b'28 ∧ ¬b'27 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'15 ∧
           ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'5 ∧ ¬b'4 ∧ b'3 ∧ b'2 ∧ b'1 ∧ b'0
         then
           SYNC (v2w [b'10; b'9; b'8; b'7; b'6])
         else if
           ¬b'28 ∧ ¬b'27 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'10 ∧
           ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0
         then
           MultDiv (MFHI (v2w [b'15; b'14; b'13; b'12; b'11]))
         else if
           ¬b'28 ∧ ¬b'27 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 ∧
           ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ b'0
         then
           MultDiv (MTHI (v2w [b'25; b'24; b'23; b'22; b'21]))
         else if
           ¬b'28 ∧ ¬b'27 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'10 ∧
           ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ b'1 ∧ ¬b'0
         then
           MultDiv (MFLO (v2w [b'15; b'14; b'13; b'12; b'11]))
         else if
           ¬b'28 ∧ ¬b'27 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 ∧
           ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ b'1 ∧ b'0
         then
           MultDiv (MTLO (v2w [b'25; b'24; b'23; b'22; b'21]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ b'4 ∧ ¬b'3 ∧ b'2 ∧ ¬b'1 ∧ ¬b'0 then
           Shift
             (DSLLV
                (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                 v2w [b'15; b'14; b'13; b'12; b'11]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ b'4 ∧ ¬b'3 ∧ b'2 ∧ b'1 ∧ ¬b'0 then
           Shift
             (DSRLV
                (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                 v2w [b'15; b'14; b'13; b'12; b'11]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ b'4 ∧ ¬b'3 ∧ b'2 ∧ b'1 ∧ b'0 then
           Shift
             (DSRAV
                (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                 v2w [b'15; b'14; b'13; b'12; b'11]))
         else if
           ¬b'28 ∧ ¬b'27 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ b'4 ∧
           b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0
         then
           MultDiv (MULT (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16]))
         else if
           ¬b'28 ∧ ¬b'27 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ b'4 ∧
           b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ b'0
         then
           MultDiv (MULTU (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16]))
         else if
           ¬b'28 ∧ ¬b'27 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ b'4 ∧
           b'3 ∧ ¬b'2 ∧ b'1 ∧ ¬b'0
         then
           MultDiv ($DIV (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16]))
         else if
           ¬b'28 ∧ ¬b'27 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ b'4 ∧
           b'3 ∧ ¬b'2 ∧ b'1 ∧ b'0
         then
           MultDiv (DIVU (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16]))
         else if
           ¬b'28 ∧ ¬b'27 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ b'4 ∧
           b'3 ∧ b'2 ∧ ¬b'1 ∧ ¬b'0
         then
           MultDiv (DMULT (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16]))
         else if
           ¬b'28 ∧ ¬b'27 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ b'4 ∧
           b'3 ∧ b'2 ∧ ¬b'1 ∧ b'0
         then
           MultDiv (DMULTU (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16]))
         else if
           ¬b'28 ∧ ¬b'27 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ b'4 ∧
           b'3 ∧ b'2 ∧ b'1 ∧ ¬b'0
         then
           MultDiv (DDIV (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16]))
         else if
           ¬b'28 ∧ ¬b'27 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ b'4 ∧
           b'3 ∧ b'2 ∧ b'1 ∧ b'0
         then
           MultDiv (DDIVU (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0 then
           ArithR
             (ADD
                (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                 v2w [b'15; b'14; b'13; b'12; b'11]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ b'0 then
           ArithR
             (ADDU
                (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                 v2w [b'15; b'14; b'13; b'12; b'11]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ b'1 ∧ ¬b'0 then
           ArithR
             (SUB
                (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                 v2w [b'15; b'14; b'13; b'12; b'11]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ b'1 ∧ b'0 then
           ArithR
             (SUBU
                (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                 v2w [b'15; b'14; b'13; b'12; b'11]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ b'2 ∧ ¬b'1 ∧ ¬b'0 then
           ArithR
             (AND
                (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                 v2w [b'15; b'14; b'13; b'12; b'11]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ b'2 ∧ ¬b'1 ∧ b'0 then
           ArithR
             (OR
                (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                 v2w [b'15; b'14; b'13; b'12; b'11]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ b'2 ∧ b'1 ∧ ¬b'0 then
           ArithR
             (XOR
                (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                 v2w [b'15; b'14; b'13; b'12; b'11]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ b'2 ∧ b'1 ∧ b'0 then
           ArithR
             (NOR
                (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                 v2w [b'15; b'14; b'13; b'12; b'11]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ b'5 ∧ ¬b'4 ∧ b'3 ∧ ¬b'2 ∧ b'1 ∧ ¬b'0 then
           ArithR
             (SLT
                (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                 v2w [b'15; b'14; b'13; b'12; b'11]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ b'5 ∧ ¬b'4 ∧ b'3 ∧ ¬b'2 ∧ b'1 ∧ b'0 then
           ArithR
             (SLTU
                (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                 v2w [b'15; b'14; b'13; b'12; b'11]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ b'5 ∧ ¬b'4 ∧ b'3 ∧ b'2 ∧ ¬b'1 ∧ ¬b'0 then
           ArithR
             (DADD
                (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                 v2w [b'15; b'14; b'13; b'12; b'11]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ b'5 ∧ ¬b'4 ∧ b'3 ∧ b'2 ∧ ¬b'1 ∧ b'0 then
           ArithR
             (DADDU
                (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                 v2w [b'15; b'14; b'13; b'12; b'11]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ b'5 ∧ ¬b'4 ∧ b'3 ∧ b'2 ∧ b'1 ∧ ¬b'0 then
           ArithR
             (DSUB
                (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                 v2w [b'15; b'14; b'13; b'12; b'11]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ b'5 ∧ ¬b'4 ∧ b'3 ∧ b'2 ∧ b'1 ∧ b'0 then
           ArithR
             (DSUBU
                (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                 v2w [b'15; b'14; b'13; b'12; b'11]))
         else if ¬b'28 ∧ ¬b'27 ∧ b'5 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0 then
           Trap (TGE (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16]))
         else if ¬b'28 ∧ ¬b'27 ∧ b'5 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ b'0 then
           Trap (TGEU (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16]))
         else if ¬b'28 ∧ ¬b'27 ∧ b'5 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ b'1 ∧ ¬b'0 then
           Trap (TLT (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16]))
         else if ¬b'28 ∧ ¬b'27 ∧ b'5 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ b'1 ∧ b'0 then
           Trap (TLTU (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16]))
         else if ¬b'28 ∧ ¬b'27 ∧ b'5 ∧ b'4 ∧ ¬b'3 ∧ b'2 ∧ ¬b'1 ∧ ¬b'0 then
           Trap (TEQ (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16]))
         else if ¬b'28 ∧ ¬b'27 ∧ b'5 ∧ b'4 ∧ ¬b'3 ∧ b'2 ∧ b'1 ∧ ¬b'0 then
           Trap (TNE (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ b'5 ∧ b'4 ∧ b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0 then
           Shift
             (DSLL
                (v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'10; b'9; b'8; b'7; b'6]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ b'5 ∧ b'4 ∧ b'3 ∧ ¬b'2 ∧ b'1 ∧ ¬b'0 then
           Shift
             (DSRL
                (v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'10; b'9; b'8; b'7; b'6]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ b'5 ∧ b'4 ∧ b'3 ∧ ¬b'2 ∧ b'1 ∧ b'0 then
           Shift
             (DSRA
                (v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'10; b'9; b'8; b'7; b'6]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ b'5 ∧ b'4 ∧ b'3 ∧ b'2 ∧ ¬b'1 ∧ ¬b'0 then
           Shift
             (DSLL32
                (v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'10; b'9; b'8; b'7; b'6]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ b'5 ∧ b'4 ∧ b'3 ∧ b'2 ∧ b'1 ∧ ¬b'0 then
           Shift
             (DSRL32
                (v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'10; b'9; b'8; b'7; b'6]))
         else if ¬b'28 ∧ ¬b'27 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ b'5 ∧ b'4 ∧ b'3 ∧ b'2 ∧ b'1 ∧ b'0 then
           Shift
             (DSRA32
                (v2w [b'20; b'19; b'18; b'17; b'16],v2w [b'15; b'14; b'13; b'12; b'11],v2w [b'10; b'9; b'8; b'7; b'6]))
         else if ¬b'28 ∧ b'27 then
           Branch
             (J
                (v2w
                   [b'25; b'24; b'23; b'22; b'21; b'20; b'19; b'18; b'17; b'16; b'15; b'14; b'13; b'12; b'11; b'10; b'9;
                    b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
         else if b'28 ∧ b'27 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 then
           Branch
             (BLEZ
                (v2w [b'25; b'24; b'23; b'22; b'21],
                 v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
         else if b'28 ∧ ¬b'27 then
           Branch
             (BEQ
                (v2w [b'25; b'24; b'23; b'22; b'21],v2w [b'20; b'19; b'18; b'17; b'16],
                 v2w [b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0]))
         else ReservedInstruction) -/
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
  if b'26 then
    if b'28 then
      if b'31 then
        if b'30 then
          if ¬b'29 ∧ b'27 then
            instruction.Load
              (Load.LD
                (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                  v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
          else
            if b'29 ∧ b'27 then
              instruction.Store
                (Store.SD
                  (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                    v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
            else
              if ¬b'29 ∧ ¬b'27 then
                LDC1Decode
                  (v2w [b'20, b'19, b'18, b'17, b'16],
                    v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0],
                    v2w [b'25, b'24, b'23, b'22, b'21])
              else
                if b'29 ∧ ¬b'27 then
                  SDC1Decode
                    (v2w [b'20, b'19, b'18, b'17, b'16],
                      v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0],
                      v2w [b'25, b'24, b'23, b'22, b'21])
                else instruction.ReservedInstruction
        else
          if ¬b'29 ∧ ¬b'27 then
            instruction.Load
              (Load.LHU
                (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                  v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
          else
            if ¬b'29 ∧ b'27 then
              instruction.Load
                (Load.LWU
                  (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                    v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
            else
              if b'29 ∧ ¬b'27 then
                instruction.Store
                  (Store.SDR
                    (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                      v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
              else
                if b'29 ∧ b'27 then
                  instruction.CACHE
                    (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                      v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0])
                else instruction.ReservedInstruction
      else
        if ¬b'30 ∧ ¬b'29 ∧ b'27 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 then
          instruction.Branch
            (Branch.BGTZ
              (v2w [b'25, b'24, b'23, b'22, b'21],
                v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
        else
          if ¬b'30 ∧ b'29 ∧ b'27 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 then
            instruction.ArithI
              (ArithI.LUI
                (v2w [b'20, b'19, b'18, b'17, b'16],
                  v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
          else
            if b'30 ∧ ¬b'29 ∧ b'27 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 then
              instruction.Branch
                (Branch.BGTZL
                  (v2w [b'25, b'24, b'23, b'22, b'21],
                    v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
            else
              if ¬b'30 ∧ ¬b'29 ∧ ¬b'27 then
                instruction.Branch
                  (Branch.BNE
                    (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                      v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
              else
                if ¬b'30 ∧ b'29 ∧ ¬b'27 then
                  instruction.ArithI
                    (ArithI.ORI
                      (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                        v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
                else
                  if b'30 ∧ ¬b'29 ∧ ¬b'27 then
                    instruction.Branch
                      (Branch.BNEL
                        (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                          v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
                  else
                    if
                        b'30 ∧
                          b'29 ∧
                            b'27 ∧
                              ¬b'25 ∧
                                ¬b'24 ∧
                                  ¬b'23 ∧
                                    ¬b'22 ∧
                                      ¬b'21 ∧
                                        ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ b'5 ∧ b'4 ∧ b'3 ∧ ¬b'2 ∧ b'1 ∧ b'0 then
                      instruction.RDHWR (v2w [b'20, b'19, b'18, b'17, b'16], v2w [b'15, b'14, b'13, b'12, b'11])
                    else instruction.ReservedInstruction
    else
      if b'29 then
        if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 then
          instruction.ArithI
            (ArithI.ADDIU
              (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
        else
          if ¬b'31 ∧ ¬b'30 ∧ b'27 then
            instruction.ArithI
              (ArithI.SLTIU
                (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                  v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
          else
            if ¬b'31 ∧ b'30 ∧ ¬b'27 then
              instruction.ArithI
                (ArithI.DADDIU
                  (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                    v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
            else
              if ¬b'31 ∧ b'30 ∧ b'27 then
                instruction.Load
                  (Load.LDR
                    (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                      v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
              else
                if b'31 ∧ ¬b'30 ∧ ¬b'27 then
                  instruction.Store
                    (Store.SH
                      (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                        v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
                else
                  if b'31 ∧ ¬b'30 ∧ b'27 then
                    instruction.Store
                      (Store.SW
                        (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                          v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
                  else
                    if b'31 ∧ b'30 ∧ ¬b'27 then
                      SWC1Decode
                        (v2w [b'20, b'19, b'18, b'17, b'16],
                          v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0],
                          v2w [b'25, b'24, b'23, b'22, b'21])
                    else instruction.ReservedInstruction
      else
        if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 then
          instruction.Branch
            (Branch.BLTZ
              (v2w [b'25, b'24, b'23, b'22, b'21],
                v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
        else
          if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ b'16 then
            instruction.Branch
              (Branch.BGEZ
                (v2w [b'25, b'24, b'23, b'22, b'21],
                  v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
          else
            if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ b'17 ∧ ¬b'16 then
              instruction.Branch
                (Branch.BLTZL
                  (v2w [b'25, b'24, b'23, b'22, b'21],
                    v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
            else
              if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ b'17 ∧ b'16 then
                instruction.Branch
                  (Branch.BGEZL
                    (v2w [b'25, b'24, b'23, b'22, b'21],
                      v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
              else
                if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ ¬b'20 ∧ b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 then
                  instruction.Trap
                    (Trap.TGEI
                      (v2w [b'25, b'24, b'23, b'22, b'21],
                        v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
                else
                  if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ ¬b'20 ∧ b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ b'16 then
                    instruction.Trap
                      (Trap.TGEIU
                        (v2w [b'25, b'24, b'23, b'22, b'21],
                          v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
                  else
                    if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ ¬b'20 ∧ b'19 ∧ ¬b'18 ∧ b'17 ∧ ¬b'16 then
                      instruction.Trap
                        (Trap.TLTI
                          (v2w [b'25, b'24, b'23, b'22, b'21],
                            v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
                    else
                      if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ ¬b'20 ∧ b'19 ∧ ¬b'18 ∧ b'17 ∧ b'16 then
                        instruction.Trap
                          (Trap.TLTIU
                            (v2w [b'25, b'24, b'23, b'22, b'21],
                              v2w
                                [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
                      else
                        if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ ¬b'20 ∧ b'19 ∧ b'18 ∧ ¬b'17 ∧ ¬b'16 then
                          instruction.Trap
                            (Trap.TEQI
                              (v2w [b'25, b'24, b'23, b'22, b'21],
                                v2w
                                  [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1,
                                    b'0]))
                        else
                          if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ ¬b'20 ∧ b'19 ∧ b'18 ∧ b'17 ∧ ¬b'16 then
                            instruction.Trap
                              (Trap.TNEI
                                (v2w [b'25, b'24, b'23, b'22, b'21],
                                  v2w
                                    [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1,
                                      b'0]))
                          else
                            if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ b'25 ∧ b'24 ∧ b'23 ∧ b'22 ∧ b'21 ∧ b'20 ∧ ¬b'19 ∧ ¬b'18 then
                              instruction.Unpredictable
                            else
                              if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 then
                                instruction.Branch
                                  (Branch.BLTZAL
                                    (v2w [b'25, b'24, b'23, b'22, b'21],
                                      v2w
                                        [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2,
                                          b'1, b'0]))
                              else
                                if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ b'16 then
                                  instruction.Branch
                                    (Branch.BGEZAL
                                      (v2w [b'25, b'24, b'23, b'22, b'21],
                                        v2w
                                          [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2,
                                            b'1, b'0]))
                                else
                                  if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ b'17 ∧ ¬b'16 then
                                    instruction.Branch
                                      (Branch.BLTZALL
                                        (v2w [b'25, b'24, b'23, b'22, b'21],
                                          v2w
                                            [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2,
                                              b'1, b'0]))
                                  else
                                    if ¬b'31 ∧ ¬b'30 ∧ ¬b'27 ∧ b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ b'17 ∧ b'16 then
                                      instruction.Branch
                                        (Branch.BGEZALL
                                          (v2w [b'25, b'24, b'23, b'22, b'21],
                                            v2w
                                              [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3,
                                                b'2, b'1, b'0]))
                                    else
                                      if ¬b'31 ∧ ¬b'30 ∧ b'27 then
                                        instruction.Branch
                                          (Branch.JAL
                                            (v2w
                                              [b'25, b'24, b'23, b'22, b'21, b'20, b'19, b'18, b'17, b'16, b'15, b'14,
                                                b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1,
                                                b'0]))
                                      else
                                        if b'31 ∧ ¬b'30 ∧ ¬b'27 then
                                          instruction.Load
                                            (Load.LH
                                              (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                                                v2w
                                                  [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4,
                                                    b'3, b'2, b'1, b'0]))
                                        else
                                          if b'31 ∧ ¬b'30 ∧ b'27 then
                                            instruction.Load
                                              (Load.LW
                                                (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                                                  v2w
                                                    [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4,
                                                      b'3, b'2, b'1, b'0]))
                                          else
                                            if ¬b'31 ∧ b'30 ∧ ¬b'27 then
                                              COP1Decode
                                                (v2w
                                                  [b'25, b'24, b'23, b'22, b'21, b'20, b'19, b'18, b'17, b'16, b'15,
                                                    b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3,
                                                    b'2, b'1, b'0])
                                            else
                                              if ¬b'31 ∧ b'30 ∧ b'27 then
                                                COP3Decode
                                                  (v2w
                                                    [b'25, b'24, b'23, b'22, b'21, b'20, b'19, b'18, b'17, b'16, b'15,
                                                      b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3,
                                                      b'2, b'1, b'0])
                                              else
                                                if b'31 ∧ b'30 ∧ ¬b'27 then
                                                  LWC1Decode
                                                    (v2w [b'20, b'19, b'18, b'17, b'16],
                                                      v2w
                                                        [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5,
                                                          b'4, b'3, b'2, b'1, b'0],
                                                      v2w [b'25, b'24, b'23, b'22, b'21])
                                                else instruction.ReservedInstruction
  else
    if b'30 then
      if b'29 then
        if
            ¬b'31 ∧
              b'28 ∧
                ¬b'27 ∧
                  ¬b'15 ∧
                    ¬b'14 ∧
                      ¬b'13 ∧
                        ¬b'12 ∧ ¬b'11 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0 then
          instruction.MultDiv (MultDiv.MADD (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16]))
        else
          if
              ¬b'31 ∧
                b'28 ∧
                  ¬b'27 ∧
                    ¬b'15 ∧
                      ¬b'14 ∧
                        ¬b'13 ∧
                          ¬b'12 ∧
                            ¬b'11 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ b'0 then
            instruction.MultDiv (MultDiv.MADDU (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16]))
          else
            if
                ¬b'31 ∧
                  b'28 ∧
                    ¬b'27 ∧
                      ¬b'15 ∧
                        ¬b'14 ∧
                          ¬b'13 ∧
                            ¬b'12 ∧
                              ¬b'11 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ b'2 ∧ ¬b'1 ∧ ¬b'0 then
              instruction.MultDiv
                (MultDiv.MSUB (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16]))
            else
              if
                  ¬b'31 ∧
                    b'28 ∧
                      ¬b'27 ∧
                        ¬b'15 ∧
                          ¬b'14 ∧
                            ¬b'13 ∧
                              ¬b'12 ∧
                                ¬b'11 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ b'2 ∧ ¬b'1 ∧ b'0 then
                instruction.MultDiv
                  (MultDiv.MSUBU (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16]))
              else
                if
                    ¬b'31 ∧
                      b'28 ∧ ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ b'1 ∧ ¬b'0 then
                  instruction.MultDiv
                    (MultDiv.MUL
                      (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                        v2w [b'15, b'14, b'13, b'12, b'11]))
                else
                  if ¬b'31 ∧ ¬b'28 ∧ ¬b'27 then
                    instruction.ArithI
                      (ArithI.DADDI
                        (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                          v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
                  else
                    if ¬b'31 ∧ ¬b'28 ∧ b'27 then
                      instruction.Load
                        (Load.LDL
                          (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                            v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
                    else
                      if b'31 ∧ ¬b'28 ∧ ¬b'27 then
                        instruction.Store
                          (Store.SC
                            (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                              v2w
                                [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
                      else
                        if b'31 ∧ b'28 ∧ ¬b'27 then
                          instruction.Store
                            (Store.SCD
                              (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                                v2w
                                  [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1,
                                    b'0]))
                        else instruction.ReservedInstruction
      else
        if
            ¬b'31 ∧
              ¬b'28 ∧
                ¬b'27 ∧
                  b'25 ∧
                    ¬b'24 ∧
                      ¬b'23 ∧
                        ¬b'22 ∧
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
                                              ¬b'11 ∧
                                                ¬b'10 ∧
                                                  ¬b'9 ∧
                                                    ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ b'0 then
          instruction.TLBR
        else
          if
              ¬b'31 ∧
                ¬b'28 ∧
                  ¬b'27 ∧
                    b'25 ∧
                      ¬b'24 ∧
                        ¬b'23 ∧
                          ¬b'22 ∧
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
                                                ¬b'11 ∧
                                                  ¬b'10 ∧
                                                    ¬b'9 ∧
                                                      ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ b'1 ∧ ¬b'0 then
            instruction.TLBWI
          else
            if
                ¬b'31 ∧
                  ¬b'28 ∧
                    ¬b'27 ∧
                      b'25 ∧
                        ¬b'24 ∧
                          ¬b'23 ∧
                            ¬b'22 ∧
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
                                                  ¬b'11 ∧
                                                    ¬b'10 ∧
                                                      ¬b'9 ∧
                                                        ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ b'2 ∧ b'1 ∧ ¬b'0 then
              instruction.TLBWR
            else
              if
                  ¬b'31 ∧
                    ¬b'28 ∧
                      ¬b'27 ∧
                        b'25 ∧
                          ¬b'24 ∧
                            ¬b'23 ∧
                              ¬b'22 ∧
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
                                                    ¬b'11 ∧
                                                      ¬b'10 ∧
                                                        ¬b'9 ∧
                                                          ¬b'8 ∧
                                                            ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0 then
                instruction.TLBP
              else
                if
                    ¬b'31 ∧
                      ¬b'28 ∧
                        ¬b'27 ∧
                          b'25 ∧
                            ¬b'24 ∧
                              ¬b'23 ∧
                                ¬b'22 ∧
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
                                                      ¬b'11 ∧
                                                        ¬b'10 ∧
                                                          ¬b'9 ∧
                                                            ¬b'8 ∧
                                                              ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ b'4 ∧ b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0 then
                  instruction.ERET
                else
                  if
                      ¬b'31 ∧
                        ¬b'28 ∧
                          ¬b'27 ∧
                            ¬b'25 ∧
                              ¬b'24 ∧
                                ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 then
                    instruction.CP
                      (CP.MFC0
                        (v2w [b'20, b'19, b'18, b'17, b'16], v2w [b'15, b'14, b'13, b'12, b'11], v2w [b'2, b'1, b'0]))
                  else
                    if
                        ¬b'31 ∧
                          ¬b'28 ∧
                            ¬b'27 ∧
                              ¬b'25 ∧
                                ¬b'24 ∧
                                  ¬b'23 ∧ ¬b'22 ∧ b'21 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 then
                      instruction.CP
                        (CP.DMFC0
                          (v2w [b'20, b'19, b'18, b'17, b'16], v2w [b'15, b'14, b'13, b'12, b'11], v2w [b'2, b'1, b'0]))
                    else
                      if
                          ¬b'31 ∧
                            ¬b'28 ∧
                              ¬b'27 ∧
                                ¬b'25 ∧
                                  ¬b'24 ∧
                                    b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 then
                        instruction.CP
                          (CP.MTC0
                            (v2w [b'20, b'19, b'18, b'17, b'16], v2w [b'15, b'14, b'13, b'12, b'11],
                              v2w [b'2, b'1, b'0]))
                      else
                        if
                            ¬b'31 ∧
                              ¬b'28 ∧
                                ¬b'27 ∧
                                  ¬b'25 ∧
                                    ¬b'24 ∧
                                      b'23 ∧ ¬b'22 ∧ b'21 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 then
                          instruction.CP
                            (CP.DMTC0
                              (v2w [b'20, b'19, b'18, b'17, b'16], v2w [b'15, b'14, b'13, b'12, b'11],
                                v2w [b'2, b'1, b'0]))
                        else
                          if ¬b'31 ∧ b'28 ∧ b'27 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 then
                            instruction.Branch
                              (Branch.BLEZL
                                (v2w [b'25, b'24, b'23, b'22, b'21],
                                  v2w
                                    [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1,
                                      b'0]))
                          else
                            if ¬b'31 ∧ b'28 ∧ ¬b'27 then
                              instruction.Branch
                                (Branch.BEQL
                                  (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                                    v2w
                                      [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1,
                                        b'0]))
                            else
                              if b'31 ∧ ¬b'28 ∧ ¬b'27 then
                                instruction.Load
                                  (Load.LL
                                    (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                                      v2w
                                        [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2,
                                          b'1, b'0]))
                              else
                                if b'31 ∧ b'28 ∧ ¬b'27 then
                                  instruction.Load
                                    (Load.LLD
                                      (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                                        v2w
                                          [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2,
                                            b'1, b'0]))
                                else
                                  if
                                      ¬b'31 ∧
                                        ¬b'28 ∧
                                          ¬b'27 ∧
                                            b'25 ∧
                                              ¬b'24 ∧
                                                ¬b'23 ∧
                                                  ¬b'22 ∧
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
                                                                        ¬b'11 ∧
                                                                          ¬b'10 ∧
                                                                            ¬b'9 ∧
                                                                              ¬b'8 ∧
                                                                                ¬b'7 ∧
                                                                                  ¬b'6 ∧
                                                                                    b'5 ∧
                                                                                      ¬b'4 ∧
                                                                                        ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0 then
                                    instruction.WAIT
                                  else instruction.ReservedInstruction
    else
      if b'31 then
        if b'29 then
          if ¬b'28 ∧ ¬b'27 then
            instruction.Store
              (Store.SB
                (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                  v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
          else
            if ¬b'28 ∧ b'27 then
              instruction.Store
                (Store.SWL
                  (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                    v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
            else
              if b'28 ∧ ¬b'27 then
                instruction.Store
                  (Store.SDL
                    (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                      v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
              else
                if b'28 ∧ b'27 then
                  instruction.Store
                    (Store.SWR
                      (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                        v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
                else instruction.ReservedInstruction
        else
          if ¬b'28 ∧ ¬b'27 then
            instruction.Load
              (Load.LB
                (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                  v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
          else
            if ¬b'28 ∧ b'27 then
              instruction.Load
                (Load.LWL
                  (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                    v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
            else
              if b'28 ∧ ¬b'27 then
                instruction.Load
                  (Load.LBU
                    (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                      v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
              else
                if b'28 ∧ b'27 then
                  instruction.Load
                    (Load.LWR
                      (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                        v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
                else instruction.ReservedInstruction
      else
        if b'29 then
          if ¬b'28 ∧ ¬b'27 then
            instruction.ArithI
              (ArithI.ADDI
                (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                  v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
          else
            if ¬b'28 ∧ b'27 then
              instruction.ArithI
                (ArithI.SLTI
                  (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                    v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
            else
              if b'28 ∧ ¬b'27 then
                instruction.ArithI
                  (ArithI.ANDI
                    (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                      v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
              else
                if b'28 ∧ b'27 then
                  instruction.ArithI
                    (ArithI.XORI
                      (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                        v2w [b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0]))
                else instruction.ReservedInstruction
        else
          if ¬b'28 ∧ ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ b'0 then
            MOVCIDecode
              (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                v2w [b'15, b'14, b'13, b'12, b'11])
          else
            if ¬b'28 ∧ ¬b'27 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0 then
              instruction.Shift
                (Shift.SLL
                  (v2w [b'20, b'19, b'18, b'17, b'16], v2w [b'15, b'14, b'13, b'12, b'11],
                    v2w [b'10, b'9, b'8, b'7, b'6]))
            else
              if ¬b'28 ∧ ¬b'27 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ b'1 ∧ ¬b'0 then
                instruction.Shift
                  (Shift.SRL
                    (v2w [b'20, b'19, b'18, b'17, b'16], v2w [b'15, b'14, b'13, b'12, b'11],
                      v2w [b'10, b'9, b'8, b'7, b'6]))
              else
                if ¬b'28 ∧ ¬b'27 ∧ ¬b'25 ∧ ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ b'1 ∧ b'0 then
                  instruction.Shift
                    (Shift.SRA
                      (v2w [b'20, b'19, b'18, b'17, b'16], v2w [b'15, b'14, b'13, b'12, b'11],
                        v2w [b'10, b'9, b'8, b'7, b'6]))
                else
                  if ¬b'28 ∧ ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ b'2 ∧ ¬b'1 ∧ ¬b'0 then
                    instruction.Shift
                      (Shift.SLLV
                        (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                          v2w [b'15, b'14, b'13, b'12, b'11]))
                  else
                    if ¬b'28 ∧ ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ b'2 ∧ b'1 ∧ ¬b'0 then
                      instruction.Shift
                        (Shift.SRLV
                          (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                            v2w [b'15, b'14, b'13, b'12, b'11]))
                    else
                      if ¬b'28 ∧ ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ ¬b'3 ∧ b'2 ∧ b'1 ∧ b'0 then
                        instruction.Shift
                          (Shift.SRAV
                            (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                              v2w [b'15, b'14, b'13, b'12, b'11]))
                      else
                        if
                            ¬b'28 ∧
                              ¬b'27 ∧
                                ¬b'20 ∧
                                  ¬b'19 ∧
                                    ¬b'18 ∧
                                      ¬b'17 ∧
                                        ¬b'16 ∧
                                          ¬b'15 ∧
                                            ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'5 ∧ ¬b'4 ∧ b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0 then
                          instruction.Branch (Branch.JR (v2w [b'25, b'24, b'23, b'22, b'21]))
                        else
                          if
                              ¬b'28 ∧
                                ¬b'27 ∧
                                  ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'5 ∧ ¬b'4 ∧ b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ b'0 then
                            instruction.Branch
                              (Branch.JALR (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'15, b'14, b'13, b'12, b'11]))
                          else
                            if
                                ¬b'28 ∧
                                  ¬b'27 ∧ ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ b'3 ∧ ¬b'2 ∧ b'1 ∧ ¬b'0 then
                              instruction.ArithR
                                (ArithR.MOVZ
                                  (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                                    v2w [b'15, b'14, b'13, b'12, b'11]))
                            else
                              if
                                  ¬b'28 ∧
                                    ¬b'27 ∧
                                      ¬b'10 ∧ ¬b'9 ∧ ¬b'8 ∧ ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ ¬b'4 ∧ b'3 ∧ ¬b'2 ∧ b'1 ∧ b'0 then
                                instruction.ArithR
                                  (ArithR.MOVN
                                    (v2w [b'25, b'24, b'23, b'22, b'21], v2w [b'20, b'19, b'18, b'17, b'16],
                                      v2w [b'15, b'14, b'13, b'12, b'11]))
                              else
                                if
                                    ¬b'28 ∧
                                      ¬b'27 ∧
                                        ¬b'25 ∧
                                          ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'5 ∧ ¬b'4 ∧ b'3 ∧ b'2 ∧ ¬b'1 ∧ ¬b'0 then
                                  instruction.SYSCALL
                                else
                                  if
                                      ¬b'28 ∧
                                        ¬b'27 ∧
                                          ¬b'25 ∧
                                            ¬b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'5 ∧ ¬b'4 ∧ b'3 ∧ b'2 ∧ ¬b'1 ∧ b'0 then
                                    instruction.BREAK
                                  else
                                    if
                                        ¬b'28 ∧
                                          ¬b'27 ∧
                                            ¬b'25 ∧
                                              ¬b'24 ∧
                                                ¬b'23 ∧
                                                  ¬b'22 ∧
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
                                                                        ¬b'11 ∧ ¬b'5 ∧ ¬b'4 ∧ b'3 ∧ b'2 ∧ b'1 ∧ b'0 then
                                      instruction.SYNC (v2w [b'10, b'9, b'8, b'7, b'6])
                                    else
                                      if
                                          ¬b'28 ∧
                                            ¬b'27 ∧
                                              ¬b'25 ∧
                                                ¬b'24 ∧
                                                  ¬b'23 ∧
                                                    ¬b'22 ∧
                                                      ¬b'21 ∧
                                                        ¬b'20 ∧
                                                          ¬b'19 ∧
                                                            ¬b'18 ∧
                                                              ¬b'17 ∧
                                                                ¬b'16 ∧
                                                                  ¬b'10 ∧
                                                                    ¬b'9 ∧
                                                                      ¬b'8 ∧
                                                                        ¬b'7 ∧
                                                                          ¬b'6 ∧
                                                                            ¬b'5 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0 then
                                        instruction.MultDiv (MultDiv.MFHI (v2w [b'15, b'14, b'13, b'12, b'11]))
                                      else
                                        if
                                            ¬b'28 ∧
                                              ¬b'27 ∧
                                                ¬b'20 ∧
                                                  ¬b'19 ∧
                                                    ¬b'18 ∧
                                                      ¬b'17 ∧
                                                        ¬b'16 ∧
                                                          ¬b'15 ∧
                                                            ¬b'14 ∧
                                                              ¬b'13 ∧
                                                                ¬b'12 ∧
                                                                  ¬b'11 ∧
                                                                    ¬b'10 ∧
                                                                      ¬b'9 ∧
                                                                        ¬b'8 ∧
                                                                          ¬b'7 ∧
                                                                            ¬b'6 ∧
                                                                              ¬b'5 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ b'0 then
                                          instruction.MultDiv (MultDiv.MTHI (v2w [b'25, b'24, b'23, b'22, b'21]))
                                        else
                                          if
                                              ¬b'28 ∧
                                                ¬b'27 ∧
                                                  ¬b'25 ∧
                                                    ¬b'24 ∧
                                                      ¬b'23 ∧
                                                        ¬b'22 ∧
                                                          ¬b'21 ∧
                                                            ¬b'20 ∧
                                                              ¬b'19 ∧
                                                                ¬b'18 ∧
                                                                  ¬b'17 ∧
                                                                    ¬b'16 ∧
                                                                      ¬b'10 ∧
                                                                        ¬b'9 ∧
                                                                          ¬b'8 ∧
                                                                            ¬b'7 ∧
                                                                              ¬b'6 ∧
                                                                                ¬b'5 ∧
                                                                                  b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ b'1 ∧ ¬b'0 then
                                            instruction.MultDiv (MultDiv.MFLO (v2w [b'15, b'14, b'13, b'12, b'11]))
                                          else
                                            if
                                                ¬b'28 ∧
                                                  ¬b'27 ∧
                                                    ¬b'20 ∧
                                                      ¬b'19 ∧
                                                        ¬b'18 ∧
                                                          ¬b'17 ∧
                                                            ¬b'16 ∧
                                                              ¬b'15 ∧
                                                                ¬b'14 ∧
                                                                  ¬b'13 ∧
                                                                    ¬b'12 ∧
                                                                      ¬b'11 ∧
                                                                        ¬b'10 ∧
                                                                          ¬b'9 ∧
                                                                            ¬b'8 ∧
                                                                              ¬b'7 ∧
                                                                                ¬b'6 ∧
                                                                                  ¬b'5 ∧
                                                                                    b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ b'1 ∧ b'0 then
                                              instruction.MultDiv (MultDiv.MTLO (v2w [b'25, b'24, b'23, b'22, b'21]))
                                            else
                                              if
                                                  ¬b'28 ∧
                                                    ¬b'27 ∧
                                                      ¬b'10 ∧
                                                        ¬b'9 ∧
                                                          ¬b'8 ∧
                                                            ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ b'4 ∧ ¬b'3 ∧ b'2 ∧ ¬b'1 ∧ ¬b'0 then
                                                instruction.Shift
                                                  (Shift.DSLLV
                                                    (v2w [b'25, b'24, b'23, b'22, b'21],
                                                      v2w [b'20, b'19, b'18, b'17, b'16],
                                                      v2w [b'15, b'14, b'13, b'12, b'11]))
                                              else
                                                if
                                                    ¬b'28 ∧
                                                      ¬b'27 ∧
                                                        ¬b'10 ∧
                                                          ¬b'9 ∧
                                                            ¬b'8 ∧
                                                              ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ b'4 ∧ ¬b'3 ∧ b'2 ∧ b'1 ∧ ¬b'0 then
                                                  instruction.Shift
                                                    (Shift.DSRLV
                                                      (v2w [b'25, b'24, b'23, b'22, b'21],
                                                        v2w [b'20, b'19, b'18, b'17, b'16],
                                                        v2w [b'15, b'14, b'13, b'12, b'11]))
                                                else
                                                  if
                                                      ¬b'28 ∧
                                                        ¬b'27 ∧
                                                          ¬b'10 ∧
                                                            ¬b'9 ∧
                                                              ¬b'8 ∧
                                                                ¬b'7 ∧ ¬b'6 ∧ ¬b'5 ∧ b'4 ∧ ¬b'3 ∧ b'2 ∧ b'1 ∧ b'0 then
                                                    instruction.Shift
                                                      (Shift.DSRAV
                                                        (v2w [b'25, b'24, b'23, b'22, b'21],
                                                          v2w [b'20, b'19, b'18, b'17, b'16],
                                                          v2w [b'15, b'14, b'13, b'12, b'11]))
                                                  else
                                                    if
                                                        ¬b'28 ∧
                                                          ¬b'27 ∧
                                                            ¬b'15 ∧
                                                              ¬b'14 ∧
                                                                ¬b'13 ∧
                                                                  ¬b'12 ∧
                                                                    ¬b'11 ∧
                                                                      ¬b'10 ∧
                                                                        ¬b'9 ∧
                                                                          ¬b'8 ∧
                                                                            ¬b'7 ∧
                                                                              ¬b'6 ∧
                                                                                ¬b'5 ∧
                                                                                  b'4 ∧ b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0 then
                                                      instruction.MultDiv
                                                        (MultDiv.MULT
                                                          (v2w [b'25, b'24, b'23, b'22, b'21],
                                                            v2w [b'20, b'19, b'18, b'17, b'16]))
                                                    else
                                                      if
                                                          ¬b'28 ∧
                                                            ¬b'27 ∧
                                                              ¬b'15 ∧
                                                                ¬b'14 ∧
                                                                  ¬b'13 ∧
                                                                    ¬b'12 ∧
                                                                      ¬b'11 ∧
                                                                        ¬b'10 ∧
                                                                          ¬b'9 ∧
                                                                            ¬b'8 ∧
                                                                              ¬b'7 ∧
                                                                                ¬b'6 ∧
                                                                                  ¬b'5 ∧
                                                                                    b'4 ∧ b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ b'0 then
                                                        instruction.MultDiv
                                                          (MultDiv.MULTU
                                                            (v2w [b'25, b'24, b'23, b'22, b'21],
                                                              v2w [b'20, b'19, b'18, b'17, b'16]))
                                                      else
                                                        if
                                                            ¬b'28 ∧
                                                              ¬b'27 ∧
                                                                ¬b'15 ∧
                                                                  ¬b'14 ∧
                                                                    ¬b'13 ∧
                                                                      ¬b'12 ∧
                                                                        ¬b'11 ∧
                                                                          ¬b'10 ∧
                                                                            ¬b'9 ∧
                                                                              ¬b'8 ∧
                                                                                ¬b'7 ∧
                                                                                  ¬b'6 ∧
                                                                                    ¬b'5 ∧
                                                                                      b'4 ∧ b'3 ∧ ¬b'2 ∧ b'1 ∧ ¬b'0 then
                                                          instruction.MultDiv
                                                            (MultDiv.DIV
                                                              (v2w [b'25, b'24, b'23, b'22, b'21],
                                                                v2w [b'20, b'19, b'18, b'17, b'16]))
                                                        else
                                                          if
                                                              ¬b'28 ∧
                                                                ¬b'27 ∧
                                                                  ¬b'15 ∧
                                                                    ¬b'14 ∧
                                                                      ¬b'13 ∧
                                                                        ¬b'12 ∧
                                                                          ¬b'11 ∧
                                                                            ¬b'10 ∧
                                                                              ¬b'9 ∧
                                                                                ¬b'8 ∧
                                                                                  ¬b'7 ∧
                                                                                    ¬b'6 ∧
                                                                                      ¬b'5 ∧
                                                                                        b'4 ∧
                                                                                          b'3 ∧ ¬b'2 ∧ b'1 ∧ b'0 then
                                                            instruction.MultDiv
                                                              (MultDiv.DIVU
                                                                (v2w [b'25, b'24, b'23, b'22, b'21],
                                                                  v2w [b'20, b'19, b'18, b'17, b'16]))
                                                          else
                                                            if
                                                                ¬b'28 ∧
                                                                  ¬b'27 ∧
                                                                    ¬b'15 ∧
                                                                      ¬b'14 ∧
                                                                        ¬b'13 ∧
                                                                          ¬b'12 ∧
                                                                            ¬b'11 ∧
                                                                              ¬b'10 ∧
                                                                                ¬b'9 ∧
                                                                                  ¬b'8 ∧
                                                                                    ¬b'7 ∧
                                                                                      ¬b'6 ∧
                                                                                        ¬b'5 ∧
                                                                                          b'4 ∧
                                                                                            b'3 ∧ b'2 ∧ ¬b'1 ∧ ¬b'0 then
                                                              instruction.MultDiv
                                                                (MultDiv.DMULT
                                                                  (v2w [b'25, b'24, b'23, b'22, b'21],
                                                                    v2w [b'20, b'19, b'18, b'17, b'16]))
                                                            else
                                                              if
                                                                  ¬b'28 ∧
                                                                    ¬b'27 ∧
                                                                      ¬b'15 ∧
                                                                        ¬b'14 ∧
                                                                          ¬b'13 ∧
                                                                            ¬b'12 ∧
                                                                              ¬b'11 ∧
                                                                                ¬b'10 ∧
                                                                                  ¬b'9 ∧
                                                                                    ¬b'8 ∧
                                                                                      ¬b'7 ∧
                                                                                        ¬b'6 ∧
                                                                                          ¬b'5 ∧
                                                                                            b'4 ∧
                                                                                              b'3 ∧
                                                                                                b'2 ∧ ¬b'1 ∧ b'0 then
                                                                instruction.MultDiv
                                                                  (MultDiv.DMULTU
                                                                    (v2w [b'25, b'24, b'23, b'22, b'21],
                                                                      v2w [b'20, b'19, b'18, b'17, b'16]))
                                                              else
                                                                if
                                                                    ¬b'28 ∧
                                                                      ¬b'27 ∧
                                                                        ¬b'15 ∧
                                                                          ¬b'14 ∧
                                                                            ¬b'13 ∧
                                                                              ¬b'12 ∧
                                                                                ¬b'11 ∧
                                                                                  ¬b'10 ∧
                                                                                    ¬b'9 ∧
                                                                                      ¬b'8 ∧
                                                                                        ¬b'7 ∧
                                                                                          ¬b'6 ∧
                                                                                            ¬b'5 ∧
                                                                                              b'4 ∧
                                                                                                b'3 ∧
                                                                                                  b'2 ∧ b'1 ∧ ¬b'0 then
                                                                  instruction.MultDiv
                                                                    (MultDiv.DDIV
                                                                      (v2w [b'25, b'24, b'23, b'22, b'21],
                                                                        v2w [b'20, b'19, b'18, b'17, b'16]))
                                                                else
                                                                  if
                                                                      ¬b'28 ∧
                                                                        ¬b'27 ∧
                                                                          ¬b'15 ∧
                                                                            ¬b'14 ∧
                                                                              ¬b'13 ∧
                                                                                ¬b'12 ∧
                                                                                  ¬b'11 ∧
                                                                                    ¬b'10 ∧
                                                                                      ¬b'9 ∧
                                                                                        ¬b'8 ∧
                                                                                          ¬b'7 ∧
                                                                                            ¬b'6 ∧
                                                                                              ¬b'5 ∧
                                                                                                b'4 ∧
                                                                                                  b'3 ∧
                                                                                                    b'2 ∧ b'1 ∧ b'0 then
                                                                    instruction.MultDiv
                                                                      (MultDiv.DDIVU
                                                                        (v2w [b'25, b'24, b'23, b'22, b'21],
                                                                          v2w [b'20, b'19, b'18, b'17, b'16]))
                                                                  else
                                                                    if
                                                                        ¬b'28 ∧
                                                                          ¬b'27 ∧
                                                                            ¬b'10 ∧
                                                                              ¬b'9 ∧
                                                                                ¬b'8 ∧
                                                                                  ¬b'7 ∧
                                                                                    ¬b'6 ∧
                                                                                      b'5 ∧
                                                                                        ¬b'4 ∧
                                                                                          ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0 then
                                                                      instruction.ArithR
                                                                        (ArithR.ADD
                                                                          (v2w [b'25, b'24, b'23, b'22, b'21],
                                                                            v2w [b'20, b'19, b'18, b'17, b'16],
                                                                            v2w [b'15, b'14, b'13, b'12, b'11]))
                                                                    else
                                                                      if
                                                                          ¬b'28 ∧
                                                                            ¬b'27 ∧
                                                                              ¬b'10 ∧
                                                                                ¬b'9 ∧
                                                                                  ¬b'8 ∧
                                                                                    ¬b'7 ∧
                                                                                      ¬b'6 ∧
                                                                                        b'5 ∧
                                                                                          ¬b'4 ∧
                                                                                            ¬b'3 ∧
                                                                                              ¬b'2 ∧ ¬b'1 ∧ b'0 then
                                                                        instruction.ArithR
                                                                          (ArithR.ADDU
                                                                            (v2w [b'25, b'24, b'23, b'22, b'21],
                                                                              v2w [b'20, b'19, b'18, b'17, b'16],
                                                                              v2w [b'15, b'14, b'13, b'12, b'11]))
                                                                      else
                                                                        if
                                                                            ¬b'28 ∧
                                                                              ¬b'27 ∧
                                                                                ¬b'10 ∧
                                                                                  ¬b'9 ∧
                                                                                    ¬b'8 ∧
                                                                                      ¬b'7 ∧
                                                                                        ¬b'6 ∧
                                                                                          b'5 ∧
                                                                                            ¬b'4 ∧
                                                                                              ¬b'3 ∧
                                                                                                ¬b'2 ∧ b'1 ∧ ¬b'0 then
                                                                          instruction.ArithR
                                                                            (ArithR.SUB
                                                                              (v2w [b'25, b'24, b'23, b'22, b'21],
                                                                                v2w [b'20, b'19, b'18, b'17, b'16],
                                                                                v2w [b'15, b'14, b'13, b'12, b'11]))
                                                                        else
                                                                          if
                                                                              ¬b'28 ∧
                                                                                ¬b'27 ∧
                                                                                  ¬b'10 ∧
                                                                                    ¬b'9 ∧
                                                                                      ¬b'8 ∧
                                                                                        ¬b'7 ∧
                                                                                          ¬b'6 ∧
                                                                                            b'5 ∧
                                                                                              ¬b'4 ∧
                                                                                                ¬b'3 ∧
                                                                                                  ¬b'2 ∧ b'1 ∧ b'0 then
                                                                            instruction.ArithR
                                                                              (ArithR.SUBU
                                                                                (v2w [b'25, b'24, b'23, b'22, b'21],
                                                                                  v2w [b'20, b'19, b'18, b'17, b'16],
                                                                                  v2w [b'15, b'14, b'13, b'12, b'11]))
                                                                          else
                                                                            if
                                                                                ¬b'28 ∧
                                                                                  ¬b'27 ∧
                                                                                    ¬b'10 ∧
                                                                                      ¬b'9 ∧
                                                                                        ¬b'8 ∧
                                                                                          ¬b'7 ∧
                                                                                            ¬b'6 ∧
                                                                                              b'5 ∧
                                                                                                ¬b'4 ∧
                                                                                                  ¬b'3 ∧
                                                                                                    b'2 ∧
                                                                                                      ¬b'1 ∧ ¬b'0 then
                                                                              instruction.ArithR
                                                                                (ArithR.AND
                                                                                  (v2w [b'25, b'24, b'23, b'22, b'21],
                                                                                    v2w [b'20, b'19, b'18, b'17, b'16],
                                                                                    v2w [b'15, b'14, b'13, b'12, b'11]))
                                                                            else
                                                                              if
                                                                                  ¬b'28 ∧
                                                                                    ¬b'27 ∧
                                                                                      ¬b'10 ∧
                                                                                        ¬b'9 ∧
                                                                                          ¬b'8 ∧
                                                                                            ¬b'7 ∧
                                                                                              ¬b'6 ∧
                                                                                                b'5 ∧
                                                                                                  ¬b'4 ∧
                                                                                                    ¬b'3 ∧
                                                                                                      b'2 ∧
                                                                                                        ¬b'1 ∧ b'0 then
                                                                                instruction.ArithR
                                                                                  (ArithR.OR
                                                                                    (v2w [b'25, b'24, b'23, b'22, b'21],
                                                                                      v2w
                                                                                        [b'20, b'19, b'18, b'17, b'16],
                                                                                      v2w
                                                                                        [b'15, b'14, b'13, b'12, b'11]))
                                                                              else
                                                                                if
                                                                                    ¬b'28 ∧
                                                                                      ¬b'27 ∧
                                                                                        ¬b'10 ∧
                                                                                          ¬b'9 ∧
                                                                                            ¬b'8 ∧
                                                                                              ¬b'7 ∧
                                                                                                ¬b'6 ∧
                                                                                                  b'5 ∧
                                                                                                    ¬b'4 ∧
                                                                                                      ¬b'3 ∧
                                                                                                        b'2 ∧
                                                                                                          b'1 ∧
                                                                                                            ¬b'0 then
                                                                                  instruction.ArithR
                                                                                    (ArithR.XOR
                                                                                      (v2w
                                                                                          [b'25, b'24, b'23, b'22,
                                                                                            b'21],
                                                                                        v2w
                                                                                          [b'20, b'19, b'18, b'17,
                                                                                            b'16],
                                                                                        v2w
                                                                                          [b'15, b'14, b'13, b'12,
                                                                                            b'11]))
                                                                                else
                                                                                  if
                                                                                      ¬b'28 ∧
                                                                                        ¬b'27 ∧
                                                                                          ¬b'10 ∧
                                                                                            ¬b'9 ∧
                                                                                              ¬b'8 ∧
                                                                                                ¬b'7 ∧
                                                                                                  ¬b'6 ∧
                                                                                                    b'5 ∧
                                                                                                      ¬b'4 ∧
                                                                                                        ¬b'3 ∧
                                                                                                          b'2 ∧
                                                                                                            b'1 ∧
                                                                                                              b'0 then
                                                                                    instruction.ArithR
                                                                                      (ArithR.NOR
                                                                                        (v2w
                                                                                            [b'25, b'24, b'23, b'22,
                                                                                              b'21],
                                                                                          v2w
                                                                                            [b'20, b'19, b'18, b'17,
                                                                                              b'16],
                                                                                          v2w
                                                                                            [b'15, b'14, b'13, b'12,
                                                                                              b'11]))
                                                                                  else
                                                                                    if
                                                                                        ¬b'28 ∧
                                                                                          ¬b'27 ∧
                                                                                            ¬b'10 ∧
                                                                                              ¬b'9 ∧
                                                                                                ¬b'8 ∧
                                                                                                  ¬b'7 ∧
                                                                                                    ¬b'6 ∧
                                                                                                      b'5 ∧
                                                                                                        ¬b'4 ∧
                                                                                                          b'3 ∧
                                                                                                            ¬b'2 ∧
                                                                                                              b'1 ∧
                                                                                                                ¬b'0 then
                                                                                      instruction.ArithR
                                                                                        (ArithR.SLT
                                                                                          (v2w
                                                                                              [b'25, b'24, b'23, b'22,
                                                                                                b'21],
                                                                                            v2w
                                                                                              [b'20, b'19, b'18, b'17,
                                                                                                b'16],
                                                                                            v2w
                                                                                              [b'15, b'14, b'13, b'12,
                                                                                                b'11]))
                                                                                    else
                                                                                      if
                                                                                          ¬b'28 ∧
                                                                                            ¬b'27 ∧
                                                                                              ¬b'10 ∧
                                                                                                ¬b'9 ∧
                                                                                                  ¬b'8 ∧
                                                                                                    ¬b'7 ∧
                                                                                                      ¬b'6 ∧
                                                                                                        b'5 ∧
                                                                                                          ¬b'4 ∧
                                                                                                            b'3 ∧
                                                                                                              ¬b'2 ∧
                                                                                                                b'1 ∧
                                                                                                                  b'0 then
                                                                                        instruction.ArithR
                                                                                          (ArithR.SLTU
                                                                                            (v2w
                                                                                                [b'25, b'24, b'23, b'22,
                                                                                                  b'21],
                                                                                              v2w
                                                                                                [b'20, b'19, b'18, b'17,
                                                                                                  b'16],
                                                                                              v2w
                                                                                                [b'15, b'14, b'13, b'12,
                                                                                                  b'11]))
                                                                                      else
                                                                                        if
                                                                                            ¬b'28 ∧
                                                                                              ¬b'27 ∧
                                                                                                ¬b'10 ∧
                                                                                                  ¬b'9 ∧
                                                                                                    ¬b'8 ∧
                                                                                                      ¬b'7 ∧
                                                                                                        ¬b'6 ∧
                                                                                                          b'5 ∧
                                                                                                            ¬b'4 ∧
                                                                                                              b'3 ∧
                                                                                                                b'2 ∧
                                                                                                                  ¬b'1 ∧
                                                                                                                    ¬b'0 then
                                                                                          instruction.ArithR
                                                                                            (ArithR.DADD
                                                                                              (v2w
                                                                                                  [b'25, b'24, b'23,
                                                                                                    b'22, b'21],
                                                                                                v2w
                                                                                                  [b'20, b'19, b'18,
                                                                                                    b'17, b'16],
                                                                                                v2w
                                                                                                  [b'15, b'14, b'13,
                                                                                                    b'12, b'11]))
                                                                                        else
                                                                                          if
                                                                                              ¬b'28 ∧
                                                                                                ¬b'27 ∧
                                                                                                  ¬b'10 ∧
                                                                                                    ¬b'9 ∧
                                                                                                      ¬b'8 ∧
                                                                                                        ¬b'7 ∧
                                                                                                          ¬b'6 ∧
                                                                                                            b'5 ∧
                                                                                                              ¬b'4 ∧
                                                                                                                b'3 ∧
                                                                                                                  b'2 ∧
                                                                                                                    ¬b'1 ∧
                                                                                                                      b'0 then
                                                                                            instruction.ArithR
                                                                                              (ArithR.DADDU
                                                                                                (v2w
                                                                                                    [b'25, b'24, b'23,
                                                                                                      b'22, b'21],
                                                                                                  v2w
                                                                                                    [b'20, b'19, b'18,
                                                                                                      b'17, b'16],
                                                                                                  v2w
                                                                                                    [b'15, b'14, b'13,
                                                                                                      b'12, b'11]))
                                                                                          else
                                                                                            if
                                                                                                ¬b'28 ∧
                                                                                                  ¬b'27 ∧
                                                                                                    ¬b'10 ∧
                                                                                                      ¬b'9 ∧
                                                                                                        ¬b'8 ∧
                                                                                                          ¬b'7 ∧
                                                                                                            ¬b'6 ∧
                                                                                                              b'5 ∧
                                                                                                                ¬b'4 ∧
                                                                                                                  b'3 ∧
                                                                                                                    b'2 ∧
                                                                                                                      b'1 ∧
                                                                                                                        ¬b'0 then
                                                                                              instruction.ArithR
                                                                                                (ArithR.DSUB
                                                                                                  (v2w
                                                                                                      [b'25, b'24, b'23,
                                                                                                        b'22, b'21],
                                                                                                    v2w
                                                                                                      [b'20, b'19, b'18,
                                                                                                        b'17, b'16],
                                                                                                    v2w
                                                                                                      [b'15, b'14, b'13,
                                                                                                        b'12, b'11]))
                                                                                            else
                                                                                              if
                                                                                                  ¬b'28 ∧
                                                                                                    ¬b'27 ∧
                                                                                                      ¬b'10 ∧
                                                                                                        ¬b'9 ∧
                                                                                                          ¬b'8 ∧
                                                                                                            ¬b'7 ∧
                                                                                                              ¬b'6 ∧
                                                                                                                b'5 ∧
                                                                                                                  ¬b'4 ∧
                                                                                                                    b'3 ∧
                                                                                                                      b'2 ∧
                                                                                                                        b'1 ∧
                                                                                                                          b'0 then
                                                                                                instruction.ArithR
                                                                                                  (ArithR.DSUBU
                                                                                                    (v2w
                                                                                                        [b'25, b'24,
                                                                                                          b'23, b'22,
                                                                                                          b'21],
                                                                                                      v2w
                                                                                                        [b'20, b'19,
                                                                                                          b'18, b'17,
                                                                                                          b'16],
                                                                                                      v2w
                                                                                                        [b'15, b'14,
                                                                                                          b'13, b'12,
                                                                                                          b'11]))
                                                                                              else
                                                                                                if
                                                                                                    ¬b'28 ∧
                                                                                                      ¬b'27 ∧
                                                                                                        b'5 ∧
                                                                                                          b'4 ∧
                                                                                                            ¬b'3 ∧
                                                                                                              ¬b'2 ∧
                                                                                                                ¬b'1 ∧
                                                                                                                  ¬b'0 then
                                                                                                  instruction.Trap
                                                                                                    (Trap.TGE
                                                                                                      (v2w
                                                                                                          [b'25, b'24,
                                                                                                            b'23, b'22,
                                                                                                            b'21],
                                                                                                        v2w
                                                                                                          [b'20, b'19,
                                                                                                            b'18, b'17,
                                                                                                            b'16]))
                                                                                                else
                                                                                                  if
                                                                                                      ¬b'28 ∧
                                                                                                        ¬b'27 ∧
                                                                                                          b'5 ∧
                                                                                                            b'4 ∧
                                                                                                              ¬b'3 ∧
                                                                                                                ¬b'2 ∧
                                                                                                                  ¬b'1 ∧
                                                                                                                    b'0 then
                                                                                                    instruction.Trap
                                                                                                      (Trap.TGEU
                                                                                                        (v2w
                                                                                                            [b'25, b'24,
                                                                                                              b'23,
                                                                                                              b'22,
                                                                                                              b'21],
                                                                                                          v2w
                                                                                                            [b'20, b'19,
                                                                                                              b'18,
                                                                                                              b'17,
                                                                                                              b'16]))
                                                                                                  else
                                                                                                    if
                                                                                                        ¬b'28 ∧
                                                                                                          ¬b'27 ∧
                                                                                                            b'5 ∧
                                                                                                              b'4 ∧
                                                                                                                ¬b'3 ∧
                                                                                                                  ¬b'2 ∧
                                                                                                                    b'1 ∧
                                                                                                                      ¬b'0 then
                                                                                                      instruction.Trap
                                                                                                        (Trap.TLT
                                                                                                          (v2w
                                                                                                              [b'25,
                                                                                                                b'24,
                                                                                                                b'23,
                                                                                                                b'22,
                                                                                                                b'21],
                                                                                                            v2w
                                                                                                              [b'20,
                                                                                                                b'19,
                                                                                                                b'18,
                                                                                                                b'17,
                                                                                                                b'16]))
                                                                                                    else
                                                                                                      if
                                                                                                          ¬b'28 ∧
                                                                                                            ¬b'27 ∧
                                                                                                              b'5 ∧
                                                                                                                b'4 ∧
                                                                                                                  ¬b'3 ∧
                                                                                                                    ¬b'2 ∧
                                                                                                                      b'1 ∧
                                                                                                                        b'0 then
                                                                                                        instruction.Trap
                                                                                                          (Trap.TLTU
                                                                                                            (v2w
                                                                                                                [b'25,
                                                                                                                  b'24,
                                                                                                                  b'23,
                                                                                                                  b'22,
                                                                                                                  b'21],
                                                                                                              v2w
                                                                                                                [b'20,
                                                                                                                  b'19,
                                                                                                                  b'18,
                                                                                                                  b'17,
                                                                                                                  b'16]))
                                                                                                      else
                                                                                                        if
                                                                                                            ¬b'28 ∧
                                                                                                              ¬b'27 ∧
                                                                                                                b'5 ∧
                                                                                                                  b'4 ∧
                                                                                                                    ¬b'3 ∧
                                                                                                                      b'2 ∧
                                                                                                                        ¬b'1 ∧
                                                                                                                          ¬b'0 then
                                                                                                          instruction.Trap
                                                                                                            (Trap.TEQ
                                                                                                              (v2w
                                                                                                                  [b'25,
                                                                                                                    b'24,
                                                                                                                    b'23,
                                                                                                                    b'22,
                                                                                                                    b'21],
                                                                                                                v2w
                                                                                                                  [b'20,
                                                                                                                    b'19,
                                                                                                                    b'18,
                                                                                                                    b'17,
                                                                                                                    b'16]))
                                                                                                        else
                                                                                                          if
                                                                                                              ¬b'28 ∧
                                                                                                                ¬b'27 ∧
                                                                                                                  b'5 ∧
                                                                                                                    b'4 ∧
                                                                                                                      ¬b'3 ∧
                                                                                                                        b'2 ∧
                                                                                                                          b'1 ∧
                                                                                                                            ¬b'0 then
                                                                                                            instruction.Trap
                                                                                                              (Trap.TNE
                                                                                                                (v2w
                                                                                                                    [b'25,
                                                                                                                      b'24,
                                                                                                                      b'23,
                                                                                                                      b'22,
                                                                                                                      b'21],
                                                                                                                  v2w
                                                                                                                    [b'20,
                                                                                                                      b'19,
                                                                                                                      b'18,
                                                                                                                      b'17,
                                                                                                                      b'16]))
                                                                                                          else
                                                                                                            if
                                                                                                                ¬b'28 ∧
                                                                                                                  ¬b'27 ∧
                                                                                                                    ¬b'25 ∧
                                                                                                                      ¬b'24 ∧
                                                                                                                        ¬b'23 ∧
                                                                                                                          ¬b'22 ∧
                                                                                                                            ¬b'21 ∧
                                                                                                                              b'5 ∧
                                                                                                                                b'4 ∧
                                                                                                                                  b'3 ∧
                                                                                                                                    ¬b'2 ∧
                                                                                                                                      ¬b'1 ∧
                                                                                                                                        ¬b'0 then
                                                                                                              instruction.Shift
                                                                                                                (Shift.DSLL
                                                                                                                  (v2w
                                                                                                                      [b'20,
                                                                                                                        b'19,
                                                                                                                        b'18,
                                                                                                                        b'17,
                                                                                                                        b'16],
                                                                                                                    v2w
                                                                                                                      [b'15,
                                                                                                                        b'14,
                                                                                                                        b'13,
                                                                                                                        b'12,
                                                                                                                        b'11],
                                                                                                                    v2w
                                                                                                                      [b'10,
                                                                                                                        b'9,
                                                                                                                        b'8,
                                                                                                                        b'7,
                                                                                                                        b'6]))
                                                                                                            else
                                                                                                              if
                                                                                                                  ¬b'28 ∧
                                                                                                                    ¬b'27 ∧
                                                                                                                      ¬b'25 ∧
                                                                                                                        ¬b'24 ∧
                                                                                                                          ¬b'23 ∧
                                                                                                                            ¬b'22 ∧
                                                                                                                              ¬b'21 ∧
                                                                                                                                b'5 ∧
                                                                                                                                  b'4 ∧
                                                                                                                                    b'3 ∧
                                                                                                                                      ¬b'2 ∧
                                                                                                                                        b'1 ∧
                                                                                                                                          ¬b'0 then
                                                                                                                instruction.Shift
                                                                                                                  (Shift.DSRL
                                                                                                                    (v2w
                                                                                                                        [b'20,
                                                                                                                          b'19,
                                                                                                                          b'18,
                                                                                                                          b'17,
                                                                                                                          b'16],
                                                                                                                      v2w
                                                                                                                        [b'15,
                                                                                                                          b'14,
                                                                                                                          b'13,
                                                                                                                          b'12,
                                                                                                                          b'11],
                                                                                                                      v2w
                                                                                                                        [b'10,
                                                                                                                          b'9,
                                                                                                                          b'8,
                                                                                                                          b'7,
                                                                                                                          b'6]))
                                                                                                              else
                                                                                                                if
                                                                                                                    ¬b'28 ∧
                                                                                                                      ¬b'27 ∧
                                                                                                                        ¬b'25 ∧
                                                                                                                          ¬b'24 ∧
                                                                                                                            ¬b'23 ∧
                                                                                                                              ¬b'22 ∧
                                                                                                                                ¬b'21 ∧
                                                                                                                                  b'5 ∧
                                                                                                                                    b'4 ∧
                                                                                                                                      b'3 ∧
                                                                                                                                        ¬b'2 ∧
                                                                                                                                          b'1 ∧
                                                                                                                                            b'0 then
                                                                                                                  instruction.Shift
                                                                                                                    (Shift.DSRA
                                                                                                                      (v2w
                                                                                                                          [b'20,
                                                                                                                            b'19,
                                                                                                                            b'18,
                                                                                                                            b'17,
                                                                                                                            b'16],
                                                                                                                        v2w
                                                                                                                          [b'15,
                                                                                                                            b'14,
                                                                                                                            b'13,
                                                                                                                            b'12,
                                                                                                                            b'11],
                                                                                                                        v2w
                                                                                                                          [b'10,
                                                                                                                            b'9,
                                                                                                                            b'8,
                                                                                                                            b'7,
                                                                                                                            b'6]))
                                                                                                                else
                                                                                                                  if
                                                                                                                      ¬b'28 ∧
                                                                                                                        ¬b'27 ∧
                                                                                                                          ¬b'25 ∧
                                                                                                                            ¬b'24 ∧
                                                                                                                              ¬b'23 ∧
                                                                                                                                ¬b'22 ∧
                                                                                                                                  ¬b'21 ∧
                                                                                                                                    b'5 ∧
                                                                                                                                      b'4 ∧
                                                                                                                                        b'3 ∧
                                                                                                                                          b'2 ∧
                                                                                                                                            ¬b'1 ∧
                                                                                                                                              ¬b'0 then
                                                                                                                    instruction.Shift
                                                                                                                      (Shift.DSLL32
                                                                                                                        (v2w
                                                                                                                            [b'20,
                                                                                                                              b'19,
                                                                                                                              b'18,
                                                                                                                              b'17,
                                                                                                                              b'16],
                                                                                                                          v2w
                                                                                                                            [b'15,
                                                                                                                              b'14,
                                                                                                                              b'13,
                                                                                                                              b'12,
                                                                                                                              b'11],
                                                                                                                          v2w
                                                                                                                            [b'10,
                                                                                                                              b'9,
                                                                                                                              b'8,
                                                                                                                              b'7,
                                                                                                                              b'6]))
                                                                                                                  else
                                                                                                                    if
                                                                                                                        ¬b'28 ∧
                                                                                                                          ¬b'27 ∧
                                                                                                                            ¬b'25 ∧
                                                                                                                              ¬b'24 ∧
                                                                                                                                ¬b'23 ∧
                                                                                                                                  ¬b'22 ∧
                                                                                                                                    ¬b'21 ∧
                                                                                                                                      b'5 ∧
                                                                                                                                        b'4 ∧
                                                                                                                                          b'3 ∧
                                                                                                                                            b'2 ∧
                                                                                                                                              b'1 ∧
                                                                                                                                                ¬b'0 then
                                                                                                                      instruction.Shift
                                                                                                                        (Shift.DSRL32
                                                                                                                          (v2w
                                                                                                                              [b'20,
                                                                                                                                b'19,
                                                                                                                                b'18,
                                                                                                                                b'17,
                                                                                                                                b'16],
                                                                                                                            v2w
                                                                                                                              [b'15,
                                                                                                                                b'14,
                                                                                                                                b'13,
                                                                                                                                b'12,
                                                                                                                                b'11],
                                                                                                                            v2w
                                                                                                                              [b'10,
                                                                                                                                b'9,
                                                                                                                                b'8,
                                                                                                                                b'7,
                                                                                                                                b'6]))
                                                                                                                    else
                                                                                                                      if
                                                                                                                          ¬b'28 ∧
                                                                                                                            ¬b'27 ∧
                                                                                                                              ¬b'25 ∧
                                                                                                                                ¬b'24 ∧
                                                                                                                                  ¬b'23 ∧
                                                                                                                                    ¬b'22 ∧
                                                                                                                                      ¬b'21 ∧
                                                                                                                                        b'5 ∧
                                                                                                                                          b'4 ∧
                                                                                                                                            b'3 ∧
                                                                                                                                              b'2 ∧
                                                                                                                                                b'1 ∧
                                                                                                                                                  b'0 then
                                                                                                                        instruction.Shift
                                                                                                                          (Shift.DSRA32
                                                                                                                            (v2w
                                                                                                                                [b'20,
                                                                                                                                  b'19,
                                                                                                                                  b'18,
                                                                                                                                  b'17,
                                                                                                                                  b'16],
                                                                                                                              v2w
                                                                                                                                [b'15,
                                                                                                                                  b'14,
                                                                                                                                  b'13,
                                                                                                                                  b'12,
                                                                                                                                  b'11],
                                                                                                                              v2w
                                                                                                                                [b'10,
                                                                                                                                  b'9,
                                                                                                                                  b'8,
                                                                                                                                  b'7,
                                                                                                                                  b'6]))
                                                                                                                      else
                                                                                                                        if
                                                                                                                            ¬b'28 ∧
                                                                                                                              b'27 then
                                                                                                                          instruction.Branch
                                                                                                                            (Branch.J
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
                                                                                                                                  b'0]))
                                                                                                                        else
                                                                                                                          if
                                                                                                                              b'28 ∧
                                                                                                                                b'27 ∧
                                                                                                                                  ¬b'20 ∧
                                                                                                                                    ¬b'19 ∧
                                                                                                                                      ¬b'18 ∧
                                                                                                                                        ¬b'17 ∧
                                                                                                                                          ¬b'16 then
                                                                                                                            instruction.Branch
                                                                                                                              (Branch.BLEZ
                                                                                                                                (v2w
                                                                                                                                    [b'25,
                                                                                                                                      b'24,
                                                                                                                                      b'23,
                                                                                                                                      b'22,
                                                                                                                                      b'21],
                                                                                                                                  v2w
                                                                                                                                    [b'15,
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
                                                                                                                                      b'0]))
                                                                                                                          else
                                                                                                                            if
                                                                                                                                b'28 ∧
                                                                                                                                  ¬b'27 then
                                                                                                                              instruction.Branch
                                                                                                                                (Branch.BEQ
                                                                                                                                  (v2w
                                                                                                                                      [b'25,
                                                                                                                                        b'24,
                                                                                                                                        b'23,
                                                                                                                                        b'22,
                                                                                                                                        b'21],
                                                                                                                                    v2w
                                                                                                                                      [b'20,
                                                                                                                                        b'19,
                                                                                                                                        b'18,
                                                                                                                                        b'17,
                                                                                                                                        b'16],
                                                                                                                                    v2w
                                                                                                                                      [b'15,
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
                                                                                                                                        b'0]))
                                                                                                                            else
                                                                                                                              instruction.ReservedInstruction

/- HOL4: ∀state. BigEndianMem state ⇔ state.CP0.Config.BE -/
def BigEndianMem (state : mips_state) : Prop := ConfigRegister.BE (CP0.Config (mips_state.CP0 state))

/- HOL4: ∀state. UserMode state ⇔ state.CP0.Status.KSU = 2w ∧ ¬(state.CP0.Status.EXL ∨ state.CP0.Status.ERL) -/
def UserMode (state : mips_state) : Prop :=
  StatusRegister.KSU (CP0.Status (mips_state.CP0 state)) = n2w 2 ∧
    ¬(StatusRegister.EXL (CP0.Status (mips_state.CP0 state)) ∨ StatusRegister.ERL (CP0.Status (mips_state.CP0 state)))

/- HOL4: ∀state. ReverseEndian state = v2w [state.CP0.Status.RE ∧ UserMode state] -/
def ReverseEndian (state : mips_state) : word (Fin 1) :=
  v2w [StatusRegister.RE (CP0.Status (mips_state.CP0 state)) ∧ UserMode state]

/- HOL4: ∀state. BigEndianCPU state = v2w [BigEndianMem state] ⊕ ReverseEndian state -/
def BigEndianCPU (state : mips_state) : word (Fin 1) :=
  word_xor (v2w [BigEndianMem state]) (ReverseEndian state)

inductive ExceptionType where | Int | Mod | TLBL | TLBS | AdEL | AdES | Sys | Bp | ResI | CpU | Ov | Tr | XTLBRefillL | XTLBRefillS
  deriving Inhabited

inductive LorS where | LOAD | STORE
  deriving Inhabited

/- HOL4: ∀vAddr LorS. AddressTranslation (vAddr,LorS) = (vAddr,2w) -/
def AddressTranslation : word (Fin 64) × mips.LorS → word (Fin 64) × word (Fin 3)
  | (vAddr, LorS) => (vAddr, n2w 2)

/- HOL4: ∀e. raise'exception e = (λstate. (ARB,if state.exception = NoException then state with exception := e else state)) -/
def raise'exception {α : Type} [Nonempty α] (e : exception) : mips_state → α × mips_state :=
  fun state =>
    (ARB, if mips_state.exception state = exception.NoException then { state with exception := e } else state)

/- HOL4: ∀MemType pAddr.
    AdjustEndian (MemType,pAddr) =
    (λstate.
       case MemType of
         0w => (pAddr ⊕ w2w (word_replicate 3 (ReverseEndian state)),state)
       | 1w => (pAddr ⊕ w2w (word_replicate 2 (ReverseEndian state) @@ 0w),state)
       | 3w => (pAddr ⊕ w2w (ReverseEndian state @@ 0w),state)
       | 7w => (pAddr,state)
       | v => raise'exception (UNPREDICTABLE "bad access length") state) -/
def AdjustEndian : word (Fin 3) × word (Fin 64) → mips_state → word (Fin 64) × mips_state
  | (MemType, pAddr) =>
    fun state =>
      if MemType = n2w 0 then (word_xor pAddr (w2w (word_replicate 3 (ReverseEndian state) : word (Fin 3))), state)
      else
        if MemType = n2w 1 then
          (word_xor pAddr
              (w2w
                (word_concat (word_replicate 2 (ReverseEndian state) : word (Fin 2)) (n2w 0 : word (Fin 1)) :
                  word (Fin 3))),
            state)
        else
          if MemType = n2w 3 then
            (word_xor pAddr (w2w (word_concat (ReverseEndian state) (n2w 0 : word (Fin 2)) : word (Fin 3))), state)
          else
            if MemType = n2w 7 then (pAddr, state)
            else raise'exception (exception.UNPREDICTABLE (lit "bad access length")) state

/- HOL4: ∀vAddr MemType. Aligned (vAddr,MemType) ⇔ w2w vAddr && MemType = 0w -/
def Aligned : word (Fin 64) × word (Fin 3) → Prop
  | (vAddr, MemType) => word_and (w2w vAddr) MemType = n2w 0

/- HOL4: ∀a. ReadData a =
      (λstate.
         (let
            a = a && ¬7w
          in
            if BigEndianMem state then
              state.MEM a @@ state.MEM (a + 1w) @@ state.MEM (a + 2w) @@ state.MEM (a + 3w) @@ state.MEM (a + 4w) @@
              state.MEM (a + 5w) @@ state.MEM (a + 6w) @@ state.MEM (a + 7w)
            else
              state.MEM (a + 7w) @@ state.MEM (a + 6w) @@ state.MEM (a + 5w) @@ state.MEM (a + 4w) @@
              state.MEM (a + 3w) @@ state.MEM (a + 2w) @@ state.MEM (a + 1w) @@ state.MEM a)) -/
def ReadData (a : word (Fin 64)) : mips_state → word (Fin 64) :=
  fun state =>
    let a := word_and a (word_1comp (n2w 7));
    if BigEndianMem state then
      word_concat (mips_state.MEM state a)
        (word_concat (mips_state.MEM state (word_add a (n2w 1)))
            (word_concat (mips_state.MEM state (word_add a (n2w 2)))
                (word_concat (mips_state.MEM state (word_add a (n2w 3)))
                    (word_concat (mips_state.MEM state (word_add a (n2w 4)))
                        (word_concat (mips_state.MEM state (word_add a (n2w 5)))
                            (word_concat (mips_state.MEM state (word_add a (n2w 6)))
                                (mips_state.MEM state (word_add a (n2w 7))) :
                              word (Fin 16)) :
                          word (Fin 24)) :
                      word (Fin 32)) :
                  word (Fin 40)) :
              word (Fin 48)) :
          word (Fin 56))
    else
      word_concat (mips_state.MEM state (word_add a (n2w 7)))
        (word_concat (mips_state.MEM state (word_add a (n2w 6)))
            (word_concat (mips_state.MEM state (word_add a (n2w 5)))
                (word_concat (mips_state.MEM state (word_add a (n2w 4)))
                    (word_concat (mips_state.MEM state (word_add a (n2w 3)))
                        (word_concat (mips_state.MEM state (word_add a (n2w 2)))
                            (word_concat (mips_state.MEM state (word_add a (n2w 1))) (mips_state.MEM state a) :
                              word (Fin 16)) :
                          word (Fin 24)) :
                      word (Fin 32)) :
                  word (Fin 40)) :
              word (Fin 48)) :
          word (Fin 56))

/- HOL4: ∀ExceptionType.
    ExceptionCode ExceptionType =
    (λstate.
       state with
       CP0 :=
         state.CP0 with
         Cause :=
           state.CP0.Cause with
           ExcCode :=
             case ExceptionType of
               Int => 0w
             | Mod => 1w
             | TLBL => 2w
             | TLBS => 3w
             | AdEL => 4w
             | AdES => 5w
             | Sys => 8w
             | Bp => 9w
             | ResI => 10w
             | CpU => 11w
             | Ov => 12w
             | Tr => 13w
             | XTLBRefillL => 2w
             | XTLBRefillS => 3w) -/
def ExceptionCode (ExceptionType : mips.ExceptionType) : mips_state → mips_state :=
  fun state =>
    { state with
      CP0 :=
        { mips_state.CP0 state with
          Cause :=
            { CP0.Cause (mips_state.CP0 state) with
              ExcCode :=
                match ExceptionType with
                | .Int => n2w 0
                | .Mod => n2w 1
                | .TLBS => n2w 3
                | .AdEL => n2w 4
                | .AdES => n2w 5
                | .Sys => n2w 8
                | .Bp => n2w 9
                | .ResI => n2w 10
                | .CpU => n2w 11
                | .Ov => n2w 12
                | .Tr => n2w 13
                | .XTLBRefillS => n2w 3
                | _ => n2w 2 } } }

/- HOL4: ∀ExceptionType.
    SignalException ExceptionType =
    (λstate.
       (let
          s =
            if ¬state.CP0.Status.EXL then
              case state.BranchDelay of
                NONE =>
                  (let
                     s = state with CP0 := state.CP0 with EPC := state.PC
                   in
                     s with CP0 := s.CP0 with Cause := s.CP0.Cause with BD := F)
              | SOME NONE =>
                (let
                   s = state with CP0 := state.CP0 with EPC := state.PC
                 in
                   s with CP0 := s.CP0 with Cause := s.CP0.Cause with BD := F)
              | SOME (SOME v3) =>
                (let
                   s = state with CP0 := state.CP0 with EPC := state.PC − 4w
                 in
                   s with CP0 := s.CP0 with Cause := s.CP0.Cause with BD := T)
            else state;
          s0 = ExceptionCode ExceptionType s;
          s0 = s0 with CP0 := s0.CP0 with Status := s0.CP0.Status with EXL := T;
          v0 = if s0.CP0.Status.BEV then 0xFFFFFFFFBFC00200w else 0xFFFFFFFF80000000w
        in
          s0 with
          <|exceptionSignalled := T;
            PC :=
              (63 >< 30) v0 @@
              ((29 >< 0) v0 +
               if (ExceptionType = XTLBRefillL ∨ ExceptionType = XTLBRefillS) ∧ ¬s.CP0.Status.EXL then 128w else 384w) −
              4w; BranchDelay := NONE|>)) -/
def SignalException (ExceptionType : mips.ExceptionType) : mips_state → mips_state :=
  fun state =>
    let s :=
      if ¬StatusRegister.EXL (CP0.Status (mips_state.CP0 state)) then
        match mips_state.BranchDelay state with
        | none =>
          let s := { state with CP0 := { mips_state.CP0 state with EPC := mips_state.PC state } };
          { s with CP0 := { mips_state.CP0 s with Cause := { CP0.Cause (mips_state.CP0 s) with BD := False } } }
        | some v1 =>
          match v1 with
          | none =>
            let s := { state with CP0 := { mips_state.CP0 state with EPC := mips_state.PC state } };
            { s with CP0 := { mips_state.CP0 s with Cause := { CP0.Cause (mips_state.CP0 s) with BD := False } } }
          | some _ =>
            let s := { state with CP0 := { mips_state.CP0 state with EPC := word_sub (mips_state.PC state) (n2w 4) } };
            { s with CP0 := { mips_state.CP0 s with Cause := { CP0.Cause (mips_state.CP0 s) with BD := True } } }
      else state;
    let s0 := ExceptionCode ExceptionType s;
    let s0 :=
      { s0 with CP0 := { mips_state.CP0 s0 with Status := { CP0.Status (mips_state.CP0 s0) with EXL := True } } };
    let v0 :=
      (if StatusRegister.BEV (CP0.Status (mips_state.CP0 s0)) then n2w 18446744072631616000
        else n2w 18446744071562067968 :
        word (Fin 64));
    {
      { { s0 with BranchDelay := none } with
        PC :=
          word_sub
            (word_concat (word_extract 63 30 v0 : word (Fin 34))
              (word_add (word_extract 29 0 v0)
                  (if
                      (ExceptionType = mips.ExceptionType.XTLBRefillL ∨
                          ExceptionType = mips.ExceptionType.XTLBRefillS) ∧
                        ¬StatusRegister.EXL (CP0.Status (mips_state.CP0 s)) then
                    n2w 128
                  else n2w 384) :
                word (Fin 30)))
            (n2w 4) } with
      exceptionSignalled := True }

/- HOL4: ∀MemType AccessLength needAlign vAddr link.
    LoadMemory (MemType,AccessLength,needAlign,vAddr,link) =
    (λstate.
       if needAlign ∧ ¬Aligned (vAddr,MemType) then
         (ARB,SignalException AdEL (state with CP0 := state.CP0 with BadVAddr := vAddr))
       else
         (let
            (pAddr,_) = AddressTranslation (vAddr,LOAD)
          in
            if state.exceptionSignalled then (ARB,state)
            else
              (let
                 (v,s) = AdjustEndian (MemType,pAddr) state;
                 s0 =
                   case link of
                     NONE => s
                   | SOME T => (let s = s with LLbit := SOME T in s with CP0 := s.CP0 with LLAddr := v)
                   | SOME F => s with LLbit := NONE
               in
                 (ReadData v s0,s0)))) -/
def LoadMemory : word (Fin 3) × word (Fin 3) × Prop × word (Fin 64) × Option Prop → mips_state → word (Fin 64) × mips_state
  | (MemType, AccessLength, needAlign, vAddr, link) =>
    fun state =>
      if needAlign ∧ ¬Aligned (vAddr, MemType) then
        (ARB, SignalException ExceptionType.AdEL { state with CP0 := { mips_state.CP0 state with BadVAddr := vAddr } })
      else
        let (pAddr, _) := AddressTranslation (vAddr, LorS.LOAD);
        if mips_state.exceptionSignalled state then (ARB, state)
        else
          let (v, s) := AdjustEndian (MemType, pAddr) state;
          let s0 :=
            match link with
            | none => s
            | some v1 =>
              if v1 then
                let s := { s with LLbit := some True };
                { s with CP0 := { mips_state.CP0 s with LLAddr := v } }
              else { s with LLbit := none };
          (ReadData v s0, s0)

/- HOL4: WORD = 3w -/
def WORD : word (Fin 3) := n2w 3

/- HOL4: ∀state.
    Fetch state =
    (let
       v = state.PC;
       (v0,s) = LoadMemory (WORD,WORD,T,v,NONE) state
     in
       if s.exceptionSignalled then (NONE,s)
       else (let v1 = (2 >< 0) v ⊕ BigEndianCPU s @@ 0w in (SOME ((31 + 8 * w2n v1 >< 8 * w2n v1) v0),s))) -/
def Fetch (state : mips_state) : Option (word (Fin 32)) × mips_state :=
  let v := mips_state.PC state;
  let (v0, s) := LoadMemory (WORD, WORD, True, v, none) state;
  if mips_state.exceptionSignalled s then (none, s)
  else
    let v1 := (word_xor (word_extract 2 0 v) (word_concat (BigEndianCPU s) (n2w 0 : word (Fin 2))) : word (Fin 3));
    (some (word_extract ((31 : Nat) + (8 : Nat) * w2n v1) ((8 : Nat) * w2n v1) v0), s)

/- HOL4: ∀a. FP64_Abs1985 a = if fp64_isNan a then a else fp64_abs a -/
def FP64_Abs1985 (a : word (Fin 64)) : word (Fin 64) := if fp64_isNan a then a else fp64_abs a

/- HOL4: ∀v. PostOpF64 v = (λstate. if state.fcsr.FS ∧ fp64_isSubnormal v then 0w else v) -/
def PostOpF64 (v : word (Fin 64)) : mips_state → word (Fin 64) :=
  fun state => if FCSR.FS (mips_state.fcsr state) ∧ fp64_isSubnormal v then n2w 0 else v

/- HOL4: ∀state.
    SignalCP1UnusableException state =
    SignalException CpU (state with CP0 := state.CP0 with Cause := state.CP0.Cause with CE := 1w) -/
def SignalCP1UnusableException (state : mips_state) : mips_state :=
  SignalException ExceptionType.CpU
    { state with CP0 := { mips_state.CP0 state with Cause := { CP0.Cause (mips_state.CP0 state) with CE := n2w 1 } } }

/- HOL4: ∀fd fs.
    dfn'ABS_D (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else if state.fcsr.ABS2008 then state with FGR := state.FGR⦇fd ↦ fp64_abs (state.FGR fs)⦈
       else state with FGR := state.FGR⦇fd ↦ PostOpF64 (FP64_Abs1985 (state.FGR fs)) state⦈) -/
def dfn'ABS_D : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        if FCSR.ABS2008 (mips_state.fcsr state) then
          { state with FGR := UPDATE fd (fp64_abs (mips_state.FGR state fs)) (mips_state.FGR state) }
        else
          { state with
            FGR := UPDATE fd (PostOpF64 (FP64_Abs1985 (mips_state.FGR state fs)) state) (mips_state.FGR state) }

/- HOL4: ∀a. FP32_Abs1985 a = if fp32_isNan a then a else fp32_abs a -/
def FP32_Abs1985 (a : word (Fin 32)) : word (Fin 32) := if fp32_isNan a then a else fp32_abs a

/- HOL4: ∀v. PostOpF32 v = (λstate. if state.fcsr.FS ∧ fp32_isSubnormal v then 0w else v) -/
def PostOpF32 (v : word (Fin 32)) : mips_state → word (Fin 32) :=
  fun state => if FCSR.FS (mips_state.fcsr state) ∧ fp32_isSubnormal v then n2w 0 else v

/- HOL4: ∀fd fs.
    dfn'ABS_S (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else if state.fcsr.ABS2008 then state with FGR := state.FGR⦇fd ↦ sw2sw (fp32_abs ((31 >< 0) (state.FGR fs)))⦈
       else state with FGR := state.FGR⦇fd ↦ sw2sw (PostOpF32 (FP32_Abs1985 ((31 >< 0) (state.FGR fs))) state)⦈) -/
def dfn'ABS_S : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        if FCSR.ABS2008 (mips_state.fcsr state) then
          { state with
            FGR := UPDATE fd (sw2sw (fp32_abs (word_extract 31 0 (mips_state.FGR state fs)))) (mips_state.FGR state) }
        else
          { state with
            FGR :=
              UPDATE fd (sw2sw (PostOpF32 (FP32_Abs1985 (word_extract 31 0 (mips_state.FGR state fs))) state))
                (mips_state.FGR state) }

/- HOL4: ∀n. GPR n = (λstate. if n = 0w then 0w else state.gpr n) -/
def GPR (n : word (Fin 5)) : mips_state → word (Fin 64) :=
  fun state => if n = n2w 0 then n2w 0 else mips_state.gpr state n

/- HOL4: ∀value. NotWordValue value ⇔ (let top = (63 >< 31) value in top ≠ 0w ∧ top ≠ 0x1FFFFFFFFw) -/
def NotWordValue (value : word (Fin 64)) : Prop :=
  let top := (word_extract 63 31 value : word (Fin 33));
  ¬top = n2w 0 ∧ ¬top = n2w 8589934591

/- HOL4: ∀value n. write'GPR (value,n) = (λstate. if n ≠ 0w then state with gpr := state.gpr⦇n ↦ value⦈ else state) -/
def write'GPR : word (Fin 64) × word (Fin 5) → mips_state → mips_state
  | (value, n) =>
    fun state => if ¬n = n2w 0 then { state with gpr := UPDATE n value (mips_state.gpr state) } else state

/- HOL4: ∀rs rt rd.
    dfn'ADD (rs,rt,rd) =
    (λstate.
       (let
          (v,s) =
            (let
               s0 =
                 if NotWordValue (GPR rs state) ∨ NotWordValue (GPR rt state) then
                   SND (raise'exception (UNPREDICTABLE "ADD: NotWordValue") state)
                 else state
             in
               (GPR rs s0,s0));
          v = (32 >< 0) v + (32 >< 0) (GPR rt s)
        in
          if word_bit 32 v ⇎ word_bit 31 v then SignalException Ov s else write'GPR (sw2sw ((31 >< 0) v),rd) s)) -/
def dfn'ADD : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt, rd) =>
    fun state =>
      let (v, s) :=
        let s0 :=
          if NotWordValue (GPR rs state) ∨ NotWordValue (GPR rt state) then
            Prod.snd (raise'exception (exception.UNPREDICTABLE (lit "ADD: NotWordValue")) state : Unit × mips_state)
          else state;
        (GPR rs s0, s0);
      let v := (word_add (word_extract 32 0 v) (word_extract 32 0 (GPR rt s)) : word (Fin 33));
      if ¬word_bit 32 v = word_bit 31 v then SignalException ExceptionType.Ov s
      else write'GPR (sw2sw (word_extract 31 0 v : word (Fin 32)), rd) s

/- HOL4: ∀rs rt immediate.
    dfn'ADDI (rs,rt,immediate) =
    (λstate.
       (let
          (v,s) =
            (let
               s0 =
                 if NotWordValue (GPR rs state) then SND (raise'exception (UNPREDICTABLE "ADDI: NotWordValue") state)
                 else state
             in
               (GPR rs s0,s0));
          v = (32 >< 0) v + sw2sw immediate
        in
          if word_bit 32 v ⇎ word_bit 31 v then SignalException Ov s else write'GPR (sw2sw ((31 >< 0) v),rt) s)) -/
def dfn'ADDI : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, rt, immediate) =>
    fun state =>
      let (v, s) :=
        let s0 :=
          if NotWordValue (GPR rs state) then
            Prod.snd (raise'exception (exception.UNPREDICTABLE (lit "ADDI: NotWordValue")) state : Unit × mips_state)
          else state;
        (GPR rs s0, s0);
      let v := (word_add (word_extract 32 0 v) (sw2sw immediate) : word (Fin 33));
      if ¬word_bit 32 v = word_bit 31 v then SignalException ExceptionType.Ov s
      else write'GPR (sw2sw (word_extract 31 0 v : word (Fin 32)), rt) s

/- HOL4: ∀rs rt immediate.
    dfn'ADDIU (rs,rt,immediate) =
    (λstate.
       (let
          (v,s) =
            (let
               s0 =
                 if NotWordValue (GPR rs state) then SND (raise'exception (UNPREDICTABLE "ADDIU: NotWordValue") state)
                 else state
             in
               (GPR rs s0,s0))
        in
          write'GPR (sw2sw ((31 >< 0) v + sw2sw immediate),rt) s)) -/
def dfn'ADDIU : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, rt, immediate) =>
    fun state =>
      let (v, s) :=
        let s0 :=
          if NotWordValue (GPR rs state) then
            Prod.snd (raise'exception (exception.UNPREDICTABLE (lit "ADDIU: NotWordValue")) state : Unit × mips_state)
          else state;
        (GPR rs s0, s0);
      write'GPR (sw2sw (word_add (word_extract 31 0 v) (sw2sw immediate) : word (Fin 32)), rt) s

/- HOL4: ∀rs rt rd.
    dfn'ADDU (rs,rt,rd) =
    (λstate.
       (let
          (v,s) =
            (let
               s0 =
                 if NotWordValue (GPR rs state) ∨ NotWordValue (GPR rt state) then
                   SND (raise'exception (UNPREDICTABLE "ADDU: NotWordValue") state)
                 else state
             in
               (GPR rs s0,s0))
        in
          write'GPR (sw2sw ((31 >< 0) v + (31 >< 0) (GPR rt s)),rd) s)) -/
def dfn'ADDU : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt, rd) =>
    fun state =>
      let (v, s) :=
        let s0 :=
          if NotWordValue (GPR rs state) ∨ NotWordValue (GPR rt state) then
            Prod.snd (raise'exception (exception.UNPREDICTABLE (lit "ADDU: NotWordValue")) state : Unit × mips_state)
          else state;
        (GPR rs s0, s0);
      write'GPR (sw2sw (word_add (word_extract 31 0 v) (word_extract 31 0 (GPR rt s)) : word (Fin 32)), rd) s

/- HOL4: ∀state.
    Rounding_Mode state =
    case state.fcsr.RM of
      0w => roundTiesToEven
    | 1w => roundTowardZero
    | 2w => roundTowardPositive
    | 3w => roundTowardNegative
    | v => ARB -/
def Rounding_Mode (state : mips_state) : rounding :=
  if FCSR.RM (mips_state.fcsr state) = n2w 0 then roundTiesToEven
  else
    if FCSR.RM (mips_state.fcsr state) = n2w 1 then roundTowardZero
    else
      if FCSR.RM (mips_state.fcsr state) = n2w 2 then roundTowardPositive
      else if FCSR.RM (mips_state.fcsr state) = n2w 3 then roundTowardNegative else ARB

/- HOL4: ∀fd fs ft.
    dfn'ADD_D (fd,fs,ft) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR := state.FGR⦇fd ↦ PostOpF64 (fp64_add (Rounding_Mode state) (state.FGR fs) (state.FGR ft)) state⦈) -/
def dfn'ADD_D : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs, ft) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (PostOpF64 (fp64_add (Rounding_Mode state) (mips_state.FGR state fs) (mips_state.FGR state ft)) state)
              (mips_state.FGR state) }

/- HOL4: ∀fd fs ft.
    dfn'ADD_S (fd,fs,ft) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR :=
           state.FGR⦇
             fd ↦
               sw2sw
                 (PostOpF32 (fp32_add (Rounding_Mode state) ((31 >< 0) (state.FGR fs)) ((31 >< 0) (state.FGR ft))) state)
           ⦈) -/
def dfn'ADD_S : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs, ft) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (sw2sw
                (PostOpF32
                  (fp32_add (Rounding_Mode state) (word_extract 31 0 (mips_state.FGR state fs))
                    (word_extract 31 0 (mips_state.FGR state ft)))
                  state))
              (mips_state.FGR state) }

/- HOL4: ∀rs rt rd. dfn'AND (rs,rt,rd) = (λstate. write'GPR (GPR rs state && GPR rt state,rd) state) -/
def dfn'AND : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt, rd) => fun state => write'GPR (word_and (GPR rs state) (GPR rt state), rd) state

/- HOL4: ∀rs rt immediate. dfn'ANDI (rs,rt,immediate) = (λstate. write'GPR (GPR rs state && w2w immediate,rt) state) -/
def dfn'ANDI : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, rt, immediate) => fun state => write'GPR (word_and (GPR rs state) (w2w immediate), rt) state

/- HOL4: ∀b offset.
    ConditionalBranch (b,offset) =
    (λstate. state with BranchTo := SOME (if b then (F,state.PC + 4w + sw2sw offset ≪ 2) else (T,state.PC + 4w))) -/
def ConditionalBranch : Prop × word (Fin 16) → mips_state → mips_state
  | (b, offset) =>
    fun state =>
      { state with
        BranchTo :=
          some
            (if b then (False, word_add (word_add (mips_state.PC state) (n2w 4)) (word_lsl (sw2sw offset) 2))
            else (True, word_add (mips_state.PC state) (n2w 4))) }

/- HOL4: ∀i cc.
    dfn'BC1F (i,cc) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else ConditionalBranch (¬word_bit (w2n cc) state.fcsr.FCC,i) state) -/
def dfn'BC1F : word (Fin 16) × word (Fin 3) → mips_state → mips_state
  | (i, cc) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else ConditionalBranch (¬word_bit (w2n cc) (FCSR.FCC (mips_state.fcsr state)), i) state

/- HOL4: ∀b offset.
    ConditionalBranchLikely (b,offset) =
    (λstate.
       if b then state with BranchTo := SOME (F,state.PC + 4w + sw2sw offset ≪ 2)
       else if IS_SOME state.BranchDelay then state with BranchTo := SOME (T,state.PC + 8w)
       else state with PC := state.PC + 4w) -/
def ConditionalBranchLikely : Prop × word (Fin 16) → mips_state → mips_state
  | (b, offset) =>
    fun state =>
      if b then
        { state with
          BranchTo := some (False, word_add (word_add (mips_state.PC state) (n2w 4)) (word_lsl (sw2sw offset) 2)) }
      else
        if IS_SOME (mips_state.BranchDelay state) then
          { state with BranchTo := some (True, word_add (mips_state.PC state) (n2w 8)) }
        else { state with PC := word_add (mips_state.PC state) (n2w 4) }

/- HOL4: ∀i cc.
    dfn'BC1FL (i,cc) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else ConditionalBranchLikely (¬word_bit (w2n cc) state.fcsr.FCC,i) state) -/
def dfn'BC1FL : word (Fin 16) × word (Fin 3) → mips_state → mips_state
  | (i, cc) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else ConditionalBranchLikely (¬word_bit (w2n cc) (FCSR.FCC (mips_state.fcsr state)), i) state

/- HOL4: ∀i cc.
    dfn'BC1T (i,cc) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else ConditionalBranch (word_bit (w2n cc) state.fcsr.FCC,i) state) -/
def dfn'BC1T : word (Fin 16) × word (Fin 3) → mips_state → mips_state
  | (i, cc) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else ConditionalBranch (word_bit (w2n cc) (FCSR.FCC (mips_state.fcsr state)), i) state

/- HOL4: ∀i cc.
    dfn'BC1TL (i,cc) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else ConditionalBranchLikely (word_bit (w2n cc) state.fcsr.FCC,i) state) -/
def dfn'BC1TL : word (Fin 16) × word (Fin 3) → mips_state → mips_state
  | (i, cc) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else ConditionalBranchLikely (word_bit (w2n cc) (FCSR.FCC (mips_state.fcsr state)), i) state

/- HOL4: ∀rs rt offset. dfn'BEQ (rs,rt,offset) = (λstate. ConditionalBranch (GPR rs state = GPR rt state,offset) state) -/
def dfn'BEQ : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, rt, offset) => fun state => ConditionalBranch (GPR rs state = GPR rt state, offset) state

/- HOL4: ∀rs rt offset. dfn'BEQL (rs,rt,offset) = (λstate. ConditionalBranchLikely (GPR rs state = GPR rt state,offset) state) -/
def dfn'BEQL : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, rt, offset) => fun state => ConditionalBranchLikely (GPR rs state = GPR rt state, offset) state

/- HOL4: ∀rs offset. dfn'BGEZ (rs,offset) = (λstate. ConditionalBranch (GPR rs state ≥ 0w,offset) state) -/
def dfn'BGEZ : word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, offset) => fun state => ConditionalBranch (word_ge (GPR rs state) (n2w 0), offset) state

/- HOL4: ∀rs offset.
    dfn'BGEZAL (rs,offset) =
    (λstate. ConditionalBranch (GPR rs state ≥ 0w,offset) (write'GPR (state.PC + 8w,31w) state)) -/
def dfn'BGEZAL : word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, offset) =>
    fun state =>
      ConditionalBranch (word_ge (GPR rs state) (n2w 0), offset)
        (write'GPR (word_add (mips_state.PC state) (n2w 8), n2w 31) state)

/- HOL4: ∀rs offset.
    dfn'BGEZALL (rs,offset) =
    (λstate. ConditionalBranchLikely (GPR rs state ≥ 0w,offset) (write'GPR (state.PC + 8w,31w) state)) -/
def dfn'BGEZALL : word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, offset) =>
    fun state =>
      ConditionalBranchLikely (word_ge (GPR rs state) (n2w 0), offset)
        (write'GPR (word_add (mips_state.PC state) (n2w 8), n2w 31) state)

/- HOL4: ∀rs offset. dfn'BGEZL (rs,offset) = (λstate. ConditionalBranchLikely (GPR rs state ≥ 0w,offset) state) -/
def dfn'BGEZL : word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, offset) => fun state => ConditionalBranchLikely (word_ge (GPR rs state) (n2w 0), offset) state

/- HOL4: ∀rs offset. dfn'BGTZ (rs,offset) = (λstate. ConditionalBranch (GPR rs state > 0w,offset) state) -/
def dfn'BGTZ : word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, offset) => fun state => ConditionalBranch (word_gt (GPR rs state) (n2w 0), offset) state

/- HOL4: ∀rs offset. dfn'BGTZL (rs,offset) = (λstate. ConditionalBranchLikely (GPR rs state > 0w,offset) state) -/
def dfn'BGTZL : word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, offset) => fun state => ConditionalBranchLikely (word_gt (GPR rs state) (n2w 0), offset) state

/- HOL4: ∀rs offset. dfn'BLEZ (rs,offset) = (λstate. ConditionalBranch (GPR rs state ≤ 0w,offset) state) -/
def dfn'BLEZ : word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, offset) => fun state => ConditionalBranch (word_le (GPR rs state) (n2w 0), offset) state

/- HOL4: ∀rs offset. dfn'BLEZL (rs,offset) = (λstate. ConditionalBranchLikely (GPR rs state ≤ 0w,offset) state) -/
def dfn'BLEZL : word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, offset) => fun state => ConditionalBranchLikely (word_le (GPR rs state) (n2w 0), offset) state

/- HOL4: ∀rs offset. dfn'BLTZ (rs,offset) = (λstate. ConditionalBranch (GPR rs state < 0w,offset) state) -/
def dfn'BLTZ : word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, offset) => fun state => ConditionalBranch (word_lt (GPR rs state) (n2w 0), offset) state

/- HOL4: ∀rs offset.
    dfn'BLTZAL (rs,offset) =
    (λstate. ConditionalBranch (GPR rs state < 0w,offset) (write'GPR (state.PC + 8w,31w) state)) -/
def dfn'BLTZAL : word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, offset) =>
    fun state =>
      ConditionalBranch (word_lt (GPR rs state) (n2w 0), offset)
        (write'GPR (word_add (mips_state.PC state) (n2w 8), n2w 31) state)

/- HOL4: ∀rs offset.
    dfn'BLTZALL (rs,offset) =
    (λstate. ConditionalBranchLikely (GPR rs state < 0w,offset) (write'GPR (state.PC + 8w,31w) state)) -/
def dfn'BLTZALL : word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, offset) =>
    fun state =>
      ConditionalBranchLikely (word_lt (GPR rs state) (n2w 0), offset)
        (write'GPR (word_add (mips_state.PC state) (n2w 8), n2w 31) state)

/- HOL4: ∀rs offset. dfn'BLTZL (rs,offset) = (λstate. ConditionalBranchLikely (GPR rs state < 0w,offset) state) -/
def dfn'BLTZL : word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, offset) => fun state => ConditionalBranchLikely (word_lt (GPR rs state) (n2w 0), offset) state

/- HOL4: ∀rs rt offset. dfn'BNE (rs,rt,offset) = (λstate. ConditionalBranch (GPR rs state ≠ GPR rt state,offset) state) -/
def dfn'BNE : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, rt, offset) => fun state => ConditionalBranch (¬GPR rs state = GPR rt state, offset) state

/- HOL4: ∀rs rt offset. dfn'BNEL (rs,rt,offset) = (λstate. ConditionalBranchLikely (GPR rs state ≠ GPR rt state,offset) state) -/
def dfn'BNEL : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, rt, offset) => fun state => ConditionalBranchLikely (¬GPR rs state = GPR rt state, offset) state

/- HOL4: ∀state. dfn'BREAK state = SignalException Bp state -/
def dfn'BREAK (state : mips_state) : mips_state := SignalException ExceptionType.Bp state

/- HOL4: ∀base opn offset. dfn'CACHE (base,opn,offset) = (λstate. SignalException ResI state) -/
def dfn'CACHE : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (base, opn, offset) => fun state => SignalException ExceptionType.ResI state

/- HOL4: ∀v. IntToDWordMIPS v =
      if v > 9223372036854775807 then 0x7FFFFFFFFFFFFFFFw
      else if v < -9223372036854775808 then 0x7FFFFFFFFFFFFFFFw
      else i2w v -/
def IntToDWordMIPS (v : Int) : word (Fin 64) :=
  if v > int_of_num 9223372036854775807 then n2w 9223372036854775807
  else if v < -int_of_num 9223372036854775808 then n2w 9223372036854775807 else i2w v

/- HOL4: ∀fd fs.
    dfn'CEIL_L_D (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR :=
           state.FGR⦇
             fd ↦
               (case fp64_to_int roundTowardPositive (state.FGR fs) of
                  NONE => 0x7FFFFFFFFFFFFFFFw
                | SOME x => IntToDWordMIPS x)
           ⦈) -/
def dfn'CEIL_L_D : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (match fp64_to_int roundTowardPositive (mips_state.FGR state fs) with
              | none => n2w 9223372036854775807
              | some x => IntToDWordMIPS x)
              (mips_state.FGR state) }

/- HOL4: ∀fd fs.
    dfn'CEIL_L_S (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR :=
           state.FGR⦇
             fd ↦
               (case fp32_to_int roundTowardPositive ((31 >< 0) (state.FGR fs)) of
                  NONE => 0x7FFFFFFFFFFFFFFFw
                | SOME x => IntToDWordMIPS x)
           ⦈) -/
def dfn'CEIL_L_S : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (match fp32_to_int roundTowardPositive (word_extract 31 0 (mips_state.FGR state fs)) with
              | none => n2w 9223372036854775807
              | some x => IntToDWordMIPS x)
              (mips_state.FGR state) }

/- HOL4: ∀v. IntToWordMIPS v = if v > 2147483647 then 0x7FFFFFFFw else if v < -2147483648 then 0x7FFFFFFFw else i2w v -/
def IntToWordMIPS (v : Int) : word (Fin 32) :=
  if v > int_of_num 2147483647 then n2w 2147483647 else if v < -int_of_num 2147483648 then n2w 2147483647 else i2w v

/- HOL4: ∀fd fs.
    dfn'CEIL_W_D (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR :=
           state.FGR⦇
             fd ↦
               (case fp64_to_int roundTowardPositive (state.FGR fs) of
                  NONE => 0x7FFFFFFFw
                | SOME x => sw2sw (IntToWordMIPS x))
           ⦈) -/
def dfn'CEIL_W_D : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (match fp64_to_int roundTowardPositive (mips_state.FGR state fs) with
              | none => n2w 2147483647
              | some x => sw2sw (IntToWordMIPS x))
              (mips_state.FGR state) }

/- HOL4: ∀fd fs.
    dfn'CEIL_W_S (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR :=
           state.FGR⦇
             fd ↦
               (case fp32_to_int roundTowardPositive ((31 >< 0) (state.FGR fs)) of
                  NONE => 0x7FFFFFFFw
                | SOME x => sw2sw (IntToWordMIPS x))
           ⦈) -/
def dfn'CEIL_W_S : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (match fp32_to_int roundTowardPositive (word_extract 31 0 (mips_state.FGR state fs)) with
              | none => n2w 2147483647
              | some x => sw2sw (IntToWordMIPS x))
              (mips_state.FGR state) }

/- HOL4: ∀x. reg'FCSR x =
      case x of
        FCSR ABS2008 CauseE CauseI CauseO CauseU CauseV CauseZ EnableI EnableO EnableU EnableV EnableZ FCC FS FlagI
          FlagO FlagU FlagV FlagZ NAN2008 RM fcsr'rst =>
          (7 >< 1) FCC @@ v2w [FS] @@ (0 >< 0) FCC @@ fcsr'rst @@ v2w [ABS2008] @@ v2w [NAN2008] @@ v2w [CauseE] @@
          v2w [CauseV] @@ v2w [CauseZ] @@ v2w [CauseO] @@ v2w [CauseU] @@ v2w [CauseI] @@ v2w [EnableV] @@
          v2w [EnableZ] @@ v2w [EnableO] @@ v2w [EnableU] @@ v2w [EnableI] @@ v2w [FlagV] @@ v2w [FlagZ] @@
          v2w [FlagO] @@ v2w [FlagU] @@ v2w [FlagI] @@ RM -/
def reg'FCSR (x : FCSR) : word (Fin 32) :=
  match x with
  |
  .mk ABS2008 CauseE CauseI CauseO CauseU CauseV CauseZ EnableI EnableO EnableU EnableV EnableZ FCC FS FlagI FlagO FlagU
      FlagV FlagZ NAN2008 RM fcsr'rst =>
    word_concat (word_extract 7 1 FCC : word (Fin 7))
      (word_concat (v2w [FS] : word (Fin 1))
          (word_concat (word_extract 0 0 FCC : word (Fin 1))
              (word_concat fcsr'rst
                  (word_concat (v2w [ABS2008] : word (Fin 1))
                      (word_concat (v2w [NAN2008] : word (Fin 1))
                          (word_concat (v2w [CauseE] : word (Fin 1))
                              (word_concat (v2w [CauseV] : word (Fin 1))
                                  (word_concat (v2w [CauseZ] : word (Fin 1))
                                      (word_concat (v2w [CauseO] : word (Fin 1))
                                          (word_concat (v2w [CauseU] : word (Fin 1))
                                              (word_concat (v2w [CauseI] : word (Fin 1))
                                                  (word_concat (v2w [EnableV] : word (Fin 1))
                                                      (word_concat (v2w [EnableZ] : word (Fin 1))
                                                          (word_concat (v2w [EnableO] : word (Fin 1))
                                                              (word_concat (v2w [EnableU] : word (Fin 1))
                                                                  (word_concat (v2w [EnableI] : word (Fin 1))
                                                                      (word_concat (v2w [FlagV] : word (Fin 1))
                                                                          (word_concat (v2w [FlagZ] : word (Fin 1))
                                                                              (word_concat (v2w [FlagO] : word (Fin 1))
                                                                                  (word_concat
                                                                                      (v2w [FlagU] : word (Fin 1))
                                                                                      (word_concat
                                                                                          (v2w [FlagI] : word (Fin 1))
                                                                                          RM :
                                                                                        word (Fin 3)) :
                                                                                    word (Fin 4)) :
                                                                                word (Fin 5)) :
                                                                            word (Fin 6)) :
                                                                        word (Fin 7)) :
                                                                    word (Fin 8)) :
                                                                word (Fin 9)) :
                                                            word (Fin 10)) :
                                                        word (Fin 11)) :
                                                    word (Fin 12)) :
                                                word (Fin 13)) :
                                            word (Fin 14)) :
                                        word (Fin 15)) :
                                    word (Fin 16)) :
                                word (Fin 17)) :
                            word (Fin 18)) :
                        word (Fin 19)) :
                    word (Fin 20)) :
                word (Fin 23)) :
            word (Fin 24)) :
        word (Fin 25))

/- HOL4: ∀x. reg'FIR x =
      case x of
        FIR ASE D F64 L PS PrID Rev S' W' fir'rst =>
          fir'rst @@ v2w [F64] @@ v2w [L] @@ v2w [W'] @@ v2w [ASE] @@ v2w [PS] @@ v2w [D] @@ v2w [S'] @@ PrID @@ Rev -/
def reg'FIR (x : FIR) : word (Fin 32) :=
  match x with
  | .mk ASE D F64 L PS PrID Rev S' W' fir'rst =>
    word_concat fir'rst
      (word_concat (v2w [F64] : word (Fin 1))
          (word_concat (v2w [L] : word (Fin 1))
              (word_concat (v2w [W'] : word (Fin 1))
                  (word_concat (v2w [ASE] : word (Fin 1))
                      (word_concat (v2w [PS] : word (Fin 1))
                          (word_concat (v2w [D] : word (Fin 1))
                              (word_concat (v2w [S'] : word (Fin 1)) (word_concat PrID Rev : word (Fin 16)) :
                                word (Fin 17)) :
                            word (Fin 18)) :
                        word (Fin 19)) :
                    word (Fin 20)) :
                word (Fin 21)) :
            word (Fin 22)) :
        word (Fin 23))

/- HOL4: ∀rt fs.
    dfn'CFC1 (rt,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         (let
            (v,s) =
              case fs of
                0w => (sw2sw (reg'FIR state.fir),state)
              | 25w => (w2w state.fcsr.FCC,state)
              | 31w => (sw2sw (reg'FCSR state.fcsr),state)
              | v => raise'exception (UNPREDICTABLE "Unsupported floating point control register") state
          in
            write'GPR (v,rt) s)) -/
def dfn'CFC1 : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rt, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        let (v, s) :=
          if fs = n2w 0 then (sw2sw (reg'FIR (mips_state.fir state)), state)
          else
            if fs = n2w 25 then (w2w (FCSR.FCC (mips_state.fcsr state)), state)
            else
              if fs = n2w 31 then (sw2sw (reg'FCSR (mips_state.fcsr state)), state)
              else raise'exception (exception.UNPREDICTABLE (lit "Unsupported floating point control register")) state;
        write'GPR (v, rt) s

/- HOL4: ∀x. rec'FCSR x =
      FCSR (word_bit 19 x) (word_bit 17 x) (word_bit 12 x) (word_bit 14 x) (word_bit 13 x) (word_bit 16 x)
        (word_bit 15 x) (word_bit 7 x) (word_bit 9 x) (word_bit 8 x) (word_bit 11 x) (word_bit 10 x)
        ((31 >< 25) x @@ (23 >< 23) x) (word_bit 24 x) (word_bit 2 x) (word_bit 4 x) (word_bit 3 x) (word_bit 6 x)
        (word_bit 5 x) (word_bit 18 x) ((1 >< 0) x) ((22 >< 20) x) -/
def rec'FCSR (x : word (Fin 32)) : FCSR :=
  {
    ABS2008 := word_bit 19 x, CauseE := word_bit 17 x, CauseI := word_bit 12 x, CauseO := word_bit 14 x,
    CauseU := word_bit 13 x, CauseV := word_bit 16 x, CauseZ := word_bit 15 x, EnableI := word_bit 7 x,
    EnableO := word_bit 9 x, EnableU := word_bit 8 x, EnableV := word_bit 11 x, EnableZ := word_bit 10 x,
    FCC := word_concat (word_extract 31 25 x : word (Fin 7)) (word_extract 23 23 x : word (Fin 1)), FS := word_bit 24 x,
    FlagI := word_bit 2 x, FlagO := word_bit 4 x, FlagU := word_bit 3 x, FlagV := word_bit 6 x, FlagZ := word_bit 5 x,
    NAN2008 := word_bit 18 x, RM := word_extract 1 0 x, fcsr'rst := word_extract 22 20 x }

/- HOL4: ∀_ x. write'reg'FCSR (_,x) = rec'FCSR x -/
def write'reg'FCSR : FCSR × word (Fin 32) → FCSR
  | (_, x) => rec'FCSR x

/- HOL4: ∀rt fs.
    dfn'CTC1 (rt,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         case fs of
           0w => state
         | 25w => state with fcsr := state.fcsr with FCC := (7 >< 0) (GPR rt state)
         | 31w =>
           (let
              s = state with fcsr := write'reg'FCSR (state.fcsr,(31 >< 0) (GPR rt state))
            in
              s with fcsr := s.fcsr with NAN2008 := T)
         | v => SND (raise'exception (UNPREDICTABLE "Unsupported floating point control register") state)) -/
def dfn'CTC1 : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rt, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        if fs = n2w 0 then state
        else
          if fs = n2w 25 then { state with fcsr := { mips_state.fcsr state with FCC := word_extract 7 0 (GPR rt state) } }
          else
            if fs = n2w 31 then
              let s := { state with fcsr := write'reg'FCSR (mips_state.fcsr state, word_extract 31 0 (GPR rt state)) };
              { s with fcsr := { mips_state.fcsr s with NAN2008 := True } }
            else
              Prod.snd
                (raise'exception (exception.UNPREDICTABLE (lit "Unsupported floating point control register")) state :
                  Unit × mips_state)

/- HOL4: ∀fd fs.
    dfn'CVT_D_L (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else state with FGR := state.FGR⦇fd ↦ int_to_fp64 (Rounding_Mode state) (w2i (state.FGR fs))⦈) -/
def dfn'CVT_D_L : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR := UPDATE fd (int_to_fp64 (Rounding_Mode state) (w2i (mips_state.FGR state fs))) (mips_state.FGR state) }

/- HOL4: ∀fd fs.
    dfn'CVT_D_S (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else state with FGR := state.FGR⦇fd ↦ fp32_to_fp64 ((31 >< 0) (state.FGR fs))⦈) -/
def dfn'CVT_D_S : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR := UPDATE fd (fp32_to_fp64 (word_extract 31 0 (mips_state.FGR state fs))) (mips_state.FGR state) }

/- HOL4: ∀fd fs.
    dfn'CVT_D_W (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         (let
            s =
              if NotWordValue (state.FGR fs) then SND (raise'exception (UNPREDICTABLE "CVT.D.W: NotWordValue") state)
              else state
          in
            s with FGR := s.FGR⦇fd ↦ int_to_fp64 (Rounding_Mode s) (w2i ((31 >< 0) (s.FGR fs)))⦈)) -/
def dfn'CVT_D_W : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        let s :=
          if NotWordValue (mips_state.FGR state fs) then
            Prod.snd (raise'exception (exception.UNPREDICTABLE (lit "CVT.D.W: NotWordValue")) state : Unit × mips_state)
          else state;
        { s with
          FGR :=
            UPDATE fd (int_to_fp64 (Rounding_Mode s) (w2i (word_extract 31 0 (mips_state.FGR s fs) : word (Fin 32))))
              (mips_state.FGR s) }

/- HOL4: ∀fd fs.
    dfn'CVT_L_D (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR :=
           state.FGR⦇
             fd ↦
               (case fp64_to_int (Rounding_Mode state) (state.FGR fs) of
                  NONE => 0x7FFFFFFFFFFFFFFFw
                | SOME x => IntToDWordMIPS x)
           ⦈) -/
def dfn'CVT_L_D : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (match fp64_to_int (Rounding_Mode state) (mips_state.FGR state fs) with
              | none => n2w 9223372036854775807
              | some x => IntToDWordMIPS x)
              (mips_state.FGR state) }

/- HOL4: ∀fd fs.
    dfn'CVT_L_S (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR :=
           state.FGR⦇
             fd ↦
               (case fp32_to_int (Rounding_Mode state) ((31 >< 0) (state.FGR fs)) of
                  NONE => 0x7FFFFFFFFFFFFFFFw
                | SOME x => IntToDWordMIPS x)
           ⦈) -/
def dfn'CVT_L_S : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (match fp32_to_int (Rounding_Mode state) (word_extract 31 0 (mips_state.FGR state fs)) with
              | none => n2w 9223372036854775807
              | some x => IntToDWordMIPS x)
              (mips_state.FGR state) }

/- HOL4: ∀fd fs.
    dfn'CVT_S_D (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else state with FGR := state.FGR⦇fd ↦ sw2sw (fp64_to_fp32 (Rounding_Mode state) (state.FGR fs))⦈) -/
def dfn'CVT_S_D : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR := UPDATE fd (sw2sw (fp64_to_fp32 (Rounding_Mode state) (mips_state.FGR state fs))) (mips_state.FGR state) }

/- HOL4: ∀fd fs.
    dfn'CVT_S_L (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else state with FGR := state.FGR⦇fd ↦ sw2sw (int_to_fp32 (Rounding_Mode state) (w2i (state.FGR fs)))⦈) -/
def dfn'CVT_S_L : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd (sw2sw (int_to_fp32 (Rounding_Mode state) (w2i (mips_state.FGR state fs)))) (mips_state.FGR state) }

/- HOL4: ∀fd fs.
    dfn'CVT_S_W (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         (let
            s =
              if NotWordValue (state.FGR fs) then SND (raise'exception (UNPREDICTABLE "CVT.S.W: NotWordValue") state)
              else state
          in
            s with FGR := s.FGR⦇fd ↦ sw2sw (int_to_fp32 (Rounding_Mode s) (w2i ((31 >< 0) (s.FGR fs))))⦈)) -/
def dfn'CVT_S_W : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        let s :=
          if NotWordValue (mips_state.FGR state fs) then
            Prod.snd (raise'exception (exception.UNPREDICTABLE (lit "CVT.S.W: NotWordValue")) state : Unit × mips_state)
          else state;
        { s with
          FGR :=
            UPDATE fd
              (sw2sw (int_to_fp32 (Rounding_Mode s) (w2i (word_extract 31 0 (mips_state.FGR s fs) : word (Fin 32)))))
              (mips_state.FGR s) }

/- HOL4: ∀fd fs.
    dfn'CVT_W_D (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR :=
           state.FGR⦇
             fd ↦
               (case fp64_to_int (Rounding_Mode state) (state.FGR fs) of
                  NONE => 0x7FFFFFFFw
                | SOME x => sw2sw (IntToWordMIPS x))
           ⦈) -/
def dfn'CVT_W_D : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (match fp64_to_int (Rounding_Mode state) (mips_state.FGR state fs) with
              | none => n2w 2147483647
              | some x => sw2sw (IntToWordMIPS x))
              (mips_state.FGR state) }

/- HOL4: ∀fd fs.
    dfn'CVT_W_S (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR :=
           state.FGR⦇
             fd ↦
               (case fp32_to_int (Rounding_Mode state) ((31 >< 0) (state.FGR fs)) of
                  NONE => 0x7FFFFFFFw
                | SOME x => sw2sw (IntToWordMIPS x))
           ⦈) -/
def dfn'CVT_W_S : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (match fp32_to_int (Rounding_Mode state) (word_extract 31 0 (mips_state.FGR state fs)) with
              | none => n2w 2147483647
              | some x => sw2sw (IntToWordMIPS x))
              (mips_state.FGR state) }

/- HOL4: ∀a b. FP64_Unordered (a,b) ⇔ fp64_isNan a ∨ fp64_isNan b -/
def FP64_Unordered : word (Fin 64) × word (Fin 64) → Prop
  | (a, b) => fp64_isNan a ∨ fp64_isNan b

/- HOL4: ∀fs ft cnd cc.
    dfn'C_cond_D (fs,ft,cnd,cc) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         (let
            i = w2n cc;
            (v,s) =
              (let
                 (v,s) =
                   (let
                      (v0,s0) =
                        case cnd of
                          0w => (F,state)
                        | 1w => (FP64_Unordered (state.FGR fs,state.FGR ft),state)
                        | 2w => (fp64_equal (state.FGR fs) (state.FGR ft),state)
                        | 3w =>
                          (fp64_equal (state.FGR fs) (state.FGR ft) ∨ FP64_Unordered (state.FGR fs,state.FGR ft),state)
                        | 4w => (fp64_lessThan (state.FGR fs) (state.FGR ft),state)
                        | 5w => (¬fp64_greaterEqual (state.FGR fs) (state.FGR ft),state)
                        | 6w => (fp64_lessEqual (state.FGR fs) (state.FGR ft),state)
                        | 7w => (¬fp64_greaterThan (state.FGR fs) (state.FGR ft),state)
                        | v => ARB
                    in
                      ((state.fcsr,bit_field_insert i i (v2w [v0]) state.fcsr.FCC),s0))
               in
                 (FST v with FCC := SND v,s))
          in
            s with fcsr := v)) -/
def dfn'C_cond_D : word (Fin 5) × word (Fin 5) × word (Fin 3) × word (Fin 3) → mips_state → mips_state
  | (fs, ft, cnd, cc) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        let i := w2n cc;
        let (v, s) :=
          let (v, s) :=
            let (v0, s0) :=
              if cnd = n2w 0 then (False, state)
              else
                if cnd = n2w 1 then (FP64_Unordered (mips_state.FGR state fs, mips_state.FGR state ft), state)
                else
                  if cnd = n2w 2 then (fp64_equal (mips_state.FGR state fs) (mips_state.FGR state ft), state)
                  else
                    if cnd = n2w 3 then
                      (fp64_equal (mips_state.FGR state fs) (mips_state.FGR state ft) ∨
                          FP64_Unordered (mips_state.FGR state fs, mips_state.FGR state ft),
                        state)
                    else
                      if cnd = n2w 4 then (fp64_lessThan (mips_state.FGR state fs) (mips_state.FGR state ft), state)
                      else
                        if cnd = n2w 5 then
                          (¬fp64_greaterEqual (mips_state.FGR state fs) (mips_state.FGR state ft), state)
                        else
                          if cnd = n2w 6 then (fp64_lessEqual (mips_state.FGR state fs) (mips_state.FGR state ft), state)
                          else
                            if cnd = n2w 7 then
                              (¬fp64_greaterThan (mips_state.FGR state fs) (mips_state.FGR state ft), state)
                            else ARB;
            ((mips_state.fcsr state, bit_field_insert i i (v2w [v0] : word (Fin 1)) (FCSR.FCC (mips_state.fcsr state))),
              s0);
          ({ Prod.fst v with FCC := Prod.snd v }, s);
        { s with fcsr := v }

/- HOL4: ∀a b. FP32_Unordered (a,b) ⇔ fp32_isNan a ∨ fp32_isNan b -/
def FP32_Unordered : word (Fin 32) × word (Fin 32) → Prop
  | (a, b) => fp32_isNan a ∨ fp32_isNan b

/- HOL4: ∀fs ft cnd cc.
    dfn'C_cond_S (fs,ft,cnd,cc) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         (let
            i = w2n cc;
            (v,s) =
              (let
                 (v,s) =
                   (let
                      (v0,s0) =
                        case cnd of
                          0w => (F,state)
                        | 1w => (FP32_Unordered ((31 >< 0) (state.FGR fs),(31 >< 0) (state.FGR ft)),state)
                        | 2w => (fp32_equal ((31 >< 0) (state.FGR fs)) ((31 >< 0) (state.FGR ft)),state)
                        | 3w =>
                          (fp32_equal ((31 >< 0) (state.FGR fs)) ((31 >< 0) (state.FGR ft)) ∨
                           FP32_Unordered ((31 >< 0) (state.FGR fs),(31 >< 0) (state.FGR ft)),state)
                        | 4w => (fp32_lessThan ((31 >< 0) (state.FGR fs)) ((31 >< 0) (state.FGR ft)),state)
                        | 5w => (¬fp32_greaterEqual ((31 >< 0) (state.FGR fs)) ((31 >< 0) (state.FGR ft)),state)
                        | 6w => (fp32_lessEqual ((31 >< 0) (state.FGR fs)) ((31 >< 0) (state.FGR ft)),state)
                        | 7w => (¬fp32_greaterThan ((31 >< 0) (state.FGR fs)) ((31 >< 0) (state.FGR ft)),state)
                        | v => ARB
                    in
                      ((state.fcsr,bit_field_insert i i (v2w [v0]) state.fcsr.FCC),s0))
               in
                 (FST v with FCC := SND v,s))
          in
            s with fcsr := v)) -/
def dfn'C_cond_S : word (Fin 5) × word (Fin 5) × word (Fin 3) × word (Fin 3) → mips_state → mips_state
  | (fs, ft, cnd, cc) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        let i := w2n cc;
        let (v, s) :=
          let (v, s) :=
            let (v0, s0) :=
              if cnd = n2w 0 then (False, state)
              else
                if cnd = n2w 1 then
                  (FP32_Unordered
                      (word_extract 31 0 (mips_state.FGR state fs), word_extract 31 0 (mips_state.FGR state ft)),
                    state)
                else
                  if cnd = n2w 2 then
                    (fp32_equal (word_extract 31 0 (mips_state.FGR state fs))
                        (word_extract 31 0 (mips_state.FGR state ft)),
                      state)
                  else
                    if cnd = n2w 3 then
                      (fp32_equal (word_extract 31 0 (mips_state.FGR state fs))
                            (word_extract 31 0 (mips_state.FGR state ft)) ∨
                          FP32_Unordered
                            (word_extract 31 0 (mips_state.FGR state fs), word_extract 31 0 (mips_state.FGR state ft)),
                        state)
                    else
                      if cnd = n2w 4 then
                        (fp32_lessThan (word_extract 31 0 (mips_state.FGR state fs))
                            (word_extract 31 0 (mips_state.FGR state ft)),
                          state)
                      else
                        if cnd = n2w 5 then
                          (¬fp32_greaterEqual (word_extract 31 0 (mips_state.FGR state fs))
                                (word_extract 31 0 (mips_state.FGR state ft)),
                            state)
                        else
                          if cnd = n2w 6 then
                            (fp32_lessEqual (word_extract 31 0 (mips_state.FGR state fs))
                                (word_extract 31 0 (mips_state.FGR state ft)),
                              state)
                          else
                            if cnd = n2w 7 then
                              (¬fp32_greaterThan (word_extract 31 0 (mips_state.FGR state fs))
                                    (word_extract 31 0 (mips_state.FGR state ft)),
                                state)
                            else ARB;
            ((mips_state.fcsr state, bit_field_insert i i (v2w [v0] : word (Fin 1)) (FCSR.FCC (mips_state.fcsr state))),
              s0);
          ({ Prod.fst v with FCC := Prod.snd v }, s);
        { s with fcsr := v }

/- HOL4: ∀rs rt rd.
    dfn'DADD (rs,rt,rd) =
    (λstate.
       (let
          v = sw2sw (GPR rs state) + sw2sw (GPR rt state)
        in
          if word_bit 64 v ⇎ word_bit 63 v then SignalException Ov state else write'GPR ((63 >< 0) v,rd) state)) -/
def dfn'DADD : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt, rd) =>
    fun state =>
      let v := (word_add (sw2sw (GPR rs state)) (sw2sw (GPR rt state)) : word (Fin 65));
      if ¬word_bit 64 v = word_bit 63 v then SignalException ExceptionType.Ov state
      else write'GPR (word_extract 63 0 v, rd) state

/- HOL4: ∀rs rt immediate.
    dfn'DADDI (rs,rt,immediate) =
    (λstate.
       (let
          v = sw2sw (GPR rs state) + sw2sw immediate
        in
          if word_bit 64 v ⇎ word_bit 63 v then SignalException Ov state else write'GPR ((63 >< 0) v,rt) state)) -/
def dfn'DADDI : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, rt, immediate) =>
    fun state =>
      let v := (word_add (sw2sw (GPR rs state)) (sw2sw immediate) : word (Fin 65));
      if ¬word_bit 64 v = word_bit 63 v then SignalException ExceptionType.Ov state
      else write'GPR (word_extract 63 0 v, rt) state

/- HOL4: ∀rs rt immediate. dfn'DADDIU (rs,rt,immediate) = (λstate. write'GPR (GPR rs state + sw2sw immediate,rt) state) -/
def dfn'DADDIU : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, rt, immediate) => fun state => write'GPR (word_add (GPR rs state) (sw2sw immediate), rt) state

/- HOL4: ∀rs rt rd. dfn'DADDU (rs,rt,rd) = (λstate. write'GPR (GPR rs state + GPR rt state,rd) state) -/
def dfn'DADDU : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt, rd) => fun state => write'GPR (word_add (GPR rs state) (GPR rt state), rd) state

/- HOL4: ∀value. write'HI value = (λstate. state with hi := SOME value) -/
def write'HI (value : word (Fin 64)) : mips_state → mips_state := fun state => { state with hi := some value }

/- HOL4: ∀value. write'LO value = (λstate. state with lo := SOME value) -/
def write'LO (value : word (Fin 64)) : mips_state → mips_state := fun state => { state with lo := some value }

/- HOL4: ∀rs rt.
    dfn'DDIV (rs,rt) =
    (λstate.
       (let
          v = GPR rt state
        in
          if v = 0w then state with <|hi := NONE; lo := NONE|>
          else (let v0 = GPR rs state in write'HI (word_rem v0 v) (write'LO (v0 / v) state)))) -/
def dfn'DDIV : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt) =>
    fun state =>
      let v := GPR rt state;
      if v = n2w 0 then { state with lo := none, hi := none }
      else
        let v0 := GPR rs state;
        write'HI (word_rem v0 v) (write'LO (word_quot v0 v) state)

/- HOL4: ∀rs rt.
    dfn'DDIVU (rs,rt) =
    (λstate.
       (let
          v = GPR rt state
        in
          if v = 0w then state with <|hi := NONE; lo := NONE|>
          else (let v0 = GPR rs state in write'HI (word_mod v0 v) (write'LO (v0 // v) state)))) -/
def dfn'DDIVU : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt) =>
    fun state =>
      let v := GPR rt state;
      if v = n2w 0 then { state with lo := none, hi := none }
      else
        let v0 := GPR rs state;
        write'HI (word_mod v0 v) (write'LO (word_div v0 v) state)

/- HOL4: ∀rs rt.
    dfn'DIV (rs,rt) =
    (λstate.
       (let
          v = GPR rs state;
          v0 = GPR rt state;
          s1 =
            if NotWordValue v ∨ NotWordValue v0 then SND (raise'exception (UNPREDICTABLE "DIV: NotWordValue") state)
            else state
        in
          if v0 = 0w then s1 with <|hi := NONE; lo := NONE|>
          else
            write'HI (sw2sw (word_rem ((31 >< 0) v) ((31 >< 0) v0))) (write'LO (sw2sw ((31 >< 0) v / (31 >< 0) v0)) s1))) -/
def dfn'DIV : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt) =>
    fun state =>
      let v := GPR rs state;
      let v0 := GPR rt state;
      let s1 :=
        if NotWordValue v ∨ NotWordValue v0 then
          Prod.snd (raise'exception (exception.UNPREDICTABLE (lit "DIV: NotWordValue")) state : Unit × mips_state)
        else state;
      if v0 = n2w 0 then { s1 with lo := none, hi := none }
      else
        write'HI (sw2sw (word_rem (word_extract 31 0 v) (word_extract 31 0 v0) : word (Fin 32)))
          (write'LO (sw2sw (word_quot (word_extract 31 0 v) (word_extract 31 0 v0) : word (Fin 32))) s1)

/- HOL4: ∀rs rt.
    dfn'DIVU (rs,rt) =
    (λstate.
       (let
          v = GPR rs state;
          v0 = GPR rt state;
          s1 =
            if NotWordValue v ∨ NotWordValue v0 then SND (raise'exception (UNPREDICTABLE "DIVU: NotWordValue") state)
            else state
        in
          if v0 = 0w then s1 with <|hi := NONE; lo := NONE|>
          else
            write'HI (sw2sw (word_mod ((31 >< 0) v) ((31 >< 0) v0))) (write'LO (sw2sw ((31 >< 0) v // (31 >< 0) v0)) s1))) -/
def dfn'DIVU : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt) =>
    fun state =>
      let v := GPR rs state;
      let v0 := GPR rt state;
      let s1 :=
        if NotWordValue v ∨ NotWordValue v0 then
          Prod.snd (raise'exception (exception.UNPREDICTABLE (lit "DIVU: NotWordValue")) state : Unit × mips_state)
        else state;
      if v0 = n2w 0 then { s1 with lo := none, hi := none }
      else
        write'HI (sw2sw (word_mod (word_extract 31 0 v) (word_extract 31 0 v0) : word (Fin 32)))
          (write'LO (sw2sw (word_div (word_extract 31 0 v) (word_extract 31 0 v0) : word (Fin 32))) s1)

/- HOL4: ∀fd fs ft.
    dfn'DIV_D (fd,fs,ft) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR := state.FGR⦇fd ↦ PostOpF64 (fp64_div (Rounding_Mode state) (state.FGR fs) (state.FGR ft)) state⦈) -/
def dfn'DIV_D : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs, ft) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (PostOpF64 (fp64_div (Rounding_Mode state) (mips_state.FGR state fs) (mips_state.FGR state ft)) state)
              (mips_state.FGR state) }

/- HOL4: ∀fd fs ft.
    dfn'DIV_S (fd,fs,ft) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR :=
           state.FGR⦇
             fd ↦
               sw2sw
                 (PostOpF32 (fp32_div (Rounding_Mode state) ((31 >< 0) (state.FGR fs)) ((31 >< 0) (state.FGR ft))) state)
           ⦈) -/
def dfn'DIV_S : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs, ft) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (sw2sw
                (PostOpF32
                  (fp32_div (Rounding_Mode state) (word_extract 31 0 (mips_state.FGR state fs))
                    (word_extract 31 0 (mips_state.FGR state ft)))
                  state))
              (mips_state.FGR state) }

/- HOL4: ∀x. reg'CauseRegister x =
      case x of
        CauseRegister BD CE ExcCode IP TI causeregister'rst =>
          v2w [BD] @@ v2w [TI] @@ CE @@ (11 >< 0) causeregister'rst @@ IP @@ (12 >< 12) causeregister'rst @@ ExcCode @@
          (14 >< 13) causeregister'rst -/
def reg'CauseRegister (x : CauseRegister) : word (Fin 32) :=
  match x with
  | .mk BD CE ExcCode IP TI causeregister'rst =>
    word_concat (v2w [BD] : word (Fin 1))
      (word_concat (v2w [TI] : word (Fin 1))
          (word_concat CE
              (word_concat (word_extract 11 0 causeregister'rst : word (Fin 12))
                  (word_concat IP
                      (word_concat (word_extract 12 12 causeregister'rst : word (Fin 1))
                          (word_concat ExcCode (word_extract 14 13 causeregister'rst : word (Fin 2)) : word (Fin 7)) :
                        word (Fin 8)) :
                    word (Fin 16)) :
                word (Fin 28)) :
            word (Fin 30)) :
        word (Fin 31))

/- HOL4: ∀x. reg'ConfigRegister x =
      case x of
        ConfigRegister AR AT BE K0 M MT configregister'rst =>
          v2w [M] @@ (14 >< 0) configregister'rst @@ v2w [BE] @@ AT @@ AR @@ MT @@ (18 >< 15) configregister'rst @@ K0 -/
def reg'ConfigRegister (x : ConfigRegister) : word (Fin 32) :=
  match x with
  | .mk AR AT BE K0 M MT configregister'rst =>
    word_concat (v2w [M] : word (Fin 1))
      (word_concat (word_extract 14 0 configregister'rst : word (Fin 15))
          (word_concat (v2w [BE] : word (Fin 1))
              (word_concat AT
                  (word_concat AR
                      (word_concat MT
                          (word_concat (word_extract 18 15 configregister'rst : word (Fin 4)) K0 : word (Fin 7)) :
                        word (Fin 10)) :
                    word (Fin 13)) :
                word (Fin 15)) :
            word (Fin 16)) :
        word (Fin 31))

/- HOL4: ∀x. reg'StatusRegister x =
      case x of
        StatusRegister BEV CU0 CU1 ERL EXL FR IE IM KSU KX RE SX UX statusregister'rst =>
          (1 >< 0) statusregister'rst @@ v2w [CU1] @@ v2w [CU0] @@ (2 >< 2) statusregister'rst @@ v2w [FR] @@
          v2w [RE] @@ (4 >< 3) statusregister'rst @@ v2w [BEV] @@ (10 >< 5) statusregister'rst @@ IM @@ v2w [KX] @@
          v2w [SX] @@ v2w [UX] @@ KSU @@ v2w [ERL] @@ v2w [EXL] @@ v2w [IE] -/
def reg'StatusRegister (x : StatusRegister) : word (Fin 32) :=
  match x with
  | .mk BEV CU0 CU1 ERL EXL FR IE IM KSU KX RE SX UX statusregister'rst =>
    word_concat (word_extract 1 0 statusregister'rst : word (Fin 2))
      (word_concat (v2w [CU1] : word (Fin 1))
          (word_concat (v2w [CU0] : word (Fin 1))
              (word_concat (word_extract 2 2 statusregister'rst : word (Fin 1))
                  (word_concat (v2w [FR] : word (Fin 1))
                      (word_concat (v2w [RE] : word (Fin 1))
                          (word_concat (word_extract 4 3 statusregister'rst : word (Fin 2))
                              (word_concat (v2w [BEV] : word (Fin 1))
                                  (word_concat (word_extract 10 5 statusregister'rst : word (Fin 6))
                                      (word_concat IM
                                          (word_concat (v2w [KX] : word (Fin 1))
                                              (word_concat (v2w [SX] : word (Fin 1))
                                                  (word_concat (v2w [UX] : word (Fin 1))
                                                      (word_concat KSU
                                                          (word_concat (v2w [ERL] : word (Fin 1))
                                                              (word_concat (v2w [EXL] : word (Fin 1))
                                                                  (v2w [IE] : word (Fin 1)) :
                                                                word (Fin 2)) :
                                                            word (Fin 3)) :
                                                        word (Fin 5)) :
                                                    word (Fin 6)) :
                                                word (Fin 7)) :
                                            word (Fin 8)) :
                                        word (Fin 16)) :
                                    word (Fin 22)) :
                                word (Fin 23)) :
                            word (Fin 25)) :
                        word (Fin 26)) :
                    word (Fin 27)) :
                word (Fin 28)) :
            word (Fin 29)) :
        word (Fin 30))

/- HOL4: ∀n reg sel.
    CPR (n,reg,sel) =
    (λstate.
       case (n,reg,sel) of
         (0,8w,0w) => state.CP0.BadVAddr
       | (0,9w,0w) => w2w state.CP0.Count
       | (0,11w,0w) => w2w state.CP0.Compare
       | (0,12w,0w) => w2w (reg'StatusRegister state.CP0.Status)
       | (0,13w,0w) => w2w (reg'CauseRegister state.CP0.Cause)
       | (0,14w,0w) => state.CP0.EPC
       | (0,15w,0w) => w2w state.CP0.PRId
       | (0,16w,0w) => w2w (reg'ConfigRegister state.CP0.Config)
       | (0,17w,0w) => state.CP0.LLAddr
       | (0,23w,0w) => w2w state.CP0.Debug
       | (0,26w,0w) => w2w state.CP0.ErrCtl
       | (0,30w,0w) => state.CP0.ErrorEPC
       | (0,v13,0w) => ARB
       | (0,v6,v10) => ARB
       | (SUC v9,v6,v7) => ARB) -/
def CPR : Nat × word (Fin 5) × word (Fin 3) → mips_state → word (Fin 64)
  | (n, reg, sel) =>
    fun state =>
      match (n, reg, sel) with
      | (v2, v3) =>
        match v3 with
        | (v6, v7) =>
          match v2 with
          | 0 =>
            if v7 = n2w 0 then
              if v6 = n2w 8 then CP0.BadVAddr (mips_state.CP0 state)
              else
                if v6 = n2w 9 then w2w (CP0.Count (mips_state.CP0 state))
                else
                  if v6 = n2w 11 then w2w (CP0.Compare (mips_state.CP0 state))
                  else
                    if v6 = n2w 12 then w2w (reg'StatusRegister (CP0.Status (mips_state.CP0 state)))
                    else
                      if v6 = n2w 13 then w2w (reg'CauseRegister (CP0.Cause (mips_state.CP0 state)))
                      else
                        if v6 = n2w 14 then CP0.EPC (mips_state.CP0 state)
                        else
                          if v6 = n2w 15 then w2w (CP0.PRId (mips_state.CP0 state))
                          else
                            if v6 = n2w 16 then w2w (reg'ConfigRegister (CP0.Config (mips_state.CP0 state)))
                            else
                              if v6 = n2w 17 then CP0.LLAddr (mips_state.CP0 state)
                              else
                                if v6 = n2w 23 then w2w (CP0.Debug (mips_state.CP0 state))
                                else
                                  if v6 = n2w 26 then w2w (CP0.ErrCtl (mips_state.CP0 state))
                                  else if v6 = n2w 30 then CP0.ErrorEPC (mips_state.CP0 state) else ARB
            else ARB
          | _ + 1 => ARB

/- HOL4: ∀state. KernelMode state ⇔ state.CP0.Status.KSU = 0w ∨ state.CP0.Status.EXL ∨ state.CP0.Status.ERL -/
def KernelMode (state : mips_state) : Prop :=
  StatusRegister.KSU (CP0.Status (mips_state.CP0 state)) = n2w 0 ∨
    StatusRegister.EXL (CP0.Status (mips_state.CP0 state)) ∨ StatusRegister.ERL (CP0.Status (mips_state.CP0 state))

/- HOL4: ∀rt rd sel.
    dfn'DMFC0 (rt,rd,sel) =
    (λstate.
       if state.CP0.Status.CU0 ∨ KernelMode state then write'GPR (CPR (0,rd,sel) state,rt) state
       else SignalException CpU state) -/
def dfn'DMFC0 : word (Fin 5) × word (Fin 5) × word (Fin 3) → mips_state → mips_state
  | (rt, rd, sel) =>
    fun state =>
      if StatusRegister.CU0 (CP0.Status (mips_state.CP0 state)) ∨ KernelMode state then
        write'GPR (CPR (0, rd, sel) state, rt) state
      else SignalException ExceptionType.CpU state

/- HOL4: ∀rt fs.
    dfn'DMFC1 (rt,fs) =
    (λstate. if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state else write'GPR (state.FGR fs,rt) state) -/
def dfn'DMFC1 : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rt, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else write'GPR (mips_state.FGR state fs, rt) state

/- HOL4: ∀x. rec'CauseRegister x =
      CauseRegister (word_bit 31 x) ((29 >< 28) x) ((6 >< 2) x) ((15 >< 8) x) (word_bit 30 x)
        ((1 >< 0) x @@ (7 >< 7) x @@ (27 >< 16) x) -/
def rec'CauseRegister (x : word (Fin 32)) : CauseRegister :=
  {
    BD := word_bit 31 x, CE := word_extract 29 28 x, ExcCode := word_extract 6 2 x, IP := word_extract 15 8 x,
    TI := word_bit 30 x,
    causeregister'rst :=
      word_concat (word_extract 1 0 x : word (Fin 2))
        (word_concat (word_extract 7 7 x : word (Fin 1)) (word_extract 27 16 x : word (Fin 12)) : word (Fin 13)) }

/- HOL4: ∀_ x. write'reg'CauseRegister (_,x) = rec'CauseRegister x -/
def write'reg'CauseRegister : CauseRegister × word (Fin 32) → CauseRegister
  | (_, x) => rec'CauseRegister x

/- HOL4: ∀x. rec'ConfigRegister x =
      ConfigRegister ((12 >< 10) x) ((14 >< 13) x) (word_bit 15 x) ((2 >< 0) x) (word_bit 31 x) ((9 >< 7) x)
        ((6 >< 3) x @@ (30 >< 16) x) -/
def rec'ConfigRegister (x : word (Fin 32)) : ConfigRegister :=
  {
    AR := word_extract 12 10 x, AT := word_extract 14 13 x, BE := word_bit 15 x, K0 := word_extract 2 0 x,
    M := word_bit 31 x, MT := word_extract 9 7 x,
    configregister'rst := word_concat (word_extract 6 3 x : word (Fin 4)) (word_extract 30 16 x : word (Fin 15)) }

/- HOL4: ∀_ x. write'reg'ConfigRegister (_,x) = rec'ConfigRegister x -/
def write'reg'ConfigRegister : ConfigRegister × word (Fin 32) → ConfigRegister
  | (_, x) => rec'ConfigRegister x

/- HOL4: ∀x. rec'StatusRegister x =
      StatusRegister (word_bit 22 x) (word_bit 28 x) (word_bit 29 x) (word_bit 2 x) (word_bit 1 x) (word_bit 26 x)
        (word_bit 0 x) ((15 >< 8) x) ((4 >< 3) x) (word_bit 7 x) (word_bit 25 x) (word_bit 6 x) (word_bit 5 x)
        ((21 >< 16) x @@ (24 >< 23) x @@ (27 >< 27) x @@ (31 >< 30) x) -/
def rec'StatusRegister (x : word (Fin 32)) : StatusRegister :=
  {
    BEV := word_bit 22 x, CU0 := word_bit 28 x, CU1 := word_bit 29 x, ERL := word_bit 2 x, EXL := word_bit 1 x,
    FR := word_bit 26 x, IE := word_bit 0 x, IM := word_extract 15 8 x, KSU := word_extract 4 3 x, KX := word_bit 7 x,
    RE := word_bit 25 x, SX := word_bit 6 x, UX := word_bit 5 x,
    statusregister'rst :=
      word_concat (word_extract 21 16 x : word (Fin 6))
        (word_concat (word_extract 24 23 x : word (Fin 2))
            (word_concat (word_extract 27 27 x : word (Fin 1)) (word_extract 31 30 x : word (Fin 2)) : word (Fin 3)) :
          word (Fin 5)) }

/- HOL4: ∀_ x. write'reg'StatusRegister (_,x) = rec'StatusRegister x -/
def write'reg'StatusRegister : StatusRegister × word (Fin 32) → StatusRegister
  | (_, x) => rec'StatusRegister x

/- HOL4: ∀value n reg sel.
    write'CPR (value,n,reg,sel) =
    (λstate.
       case (n,reg,sel) of
         (0,9w,0w) => state with CP0 := state.CP0 with Count := (31 >< 0) value
       | (0,11w,0w) => state with CP0 := state.CP0 with Compare := (31 >< 0) value
       | (0,12w,0w) =>
         state with CP0 := state.CP0 with Status := write'reg'StatusRegister (state.CP0.Status,(31 >< 0) value)
       | (0,13w,0w) =>
         state with CP0 := state.CP0 with Cause := write'reg'CauseRegister (state.CP0.Cause,(31 >< 0) value)
       | (0,14w,0w) => state with CP0 := state.CP0 with EPC := value
       | (0,16w,0w) =>
         state with CP0 := state.CP0 with Config := write'reg'ConfigRegister (state.CP0.Config,(31 >< 0) value)
       | (0,23w,0w) => state with CP0 := state.CP0 with Debug := (31 >< 0) value
       | (0,26w,0w) => state with CP0 := state.CP0 with ErrCtl := (31 >< 0) value
       | (0,30w,0w) => state with CP0 := state.CP0 with ErrorEPC := value
       | (0,v13,0w) => state
       | (0,v6,v10) => state
       | (SUC v9,v6,v7) => state) -/
def write'CPR : word (Fin 64) × Nat × word (Fin 5) × word (Fin 3) → mips_state → mips_state
  | (value, n, reg, sel) =>
    fun state =>
      match (n, reg, sel) with
      | (v2, v3) =>
        match v3 with
        | (v6, v7) =>
          match v2 with
          | 0 =>
            if v7 = n2w 0 then
              if v6 = n2w 9 then { state with CP0 := { mips_state.CP0 state with Count := word_extract 31 0 value } }
              else
                if v6 = n2w 11 then { state with CP0 := { mips_state.CP0 state with Compare := word_extract 31 0 value } }
                else
                  if v6 = n2w 12 then
                    { state with
                      CP0 :=
                        { mips_state.CP0 state with
                          Status :=
                            write'reg'StatusRegister (CP0.Status (mips_state.CP0 state), word_extract 31 0 value) } }
                  else
                    if v6 = n2w 13 then
                      { state with
                        CP0 :=
                          { mips_state.CP0 state with
                            Cause :=
                              write'reg'CauseRegister (CP0.Cause (mips_state.CP0 state), word_extract 31 0 value) } }
                    else
                      if v6 = n2w 14 then { state with CP0 := { mips_state.CP0 state with EPC := value } }
                      else
                        if v6 = n2w 16 then
                          { state with
                            CP0 :=
                              { mips_state.CP0 state with
                                Config :=
                                  write'reg'ConfigRegister
                                    (CP0.Config (mips_state.CP0 state), word_extract 31 0 value) } }
                        else
                          if v6 = n2w 23 then
                            { state with CP0 := { mips_state.CP0 state with Debug := word_extract 31 0 value } }
                          else
                            if v6 = n2w 26 then
                              { state with CP0 := { mips_state.CP0 state with ErrCtl := word_extract 31 0 value } }
                            else
                              if v6 = n2w 30 then { state with CP0 := { mips_state.CP0 state with ErrorEPC := value } }
                              else state
            else state
          | _ + 1 => state

/- HOL4: ∀rt rd sel.
    dfn'DMTC0 (rt,rd,sel) =
    (λstate.
       if state.CP0.Status.CU0 ∨ KernelMode state then write'CPR (GPR rt state,0,rd,sel) state
       else SignalException CpU state) -/
def dfn'DMTC0 : word (Fin 5) × word (Fin 5) × word (Fin 3) → mips_state → mips_state
  | (rt, rd, sel) =>
    fun state =>
      if StatusRegister.CU0 (CP0.Status (mips_state.CP0 state)) ∨ KernelMode state then
        write'CPR (GPR rt state, 0, rd, sel) state
      else SignalException ExceptionType.CpU state

/- HOL4: ∀rt fs.
    dfn'DMTC1 (rt,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else state with FGR := state.FGR⦇fs ↦ GPR rt state⦈) -/
def dfn'DMTC1 : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rt, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else { state with FGR := UPDATE fs (GPR rt state) (mips_state.FGR state) }

/- HOL4: ∀rs rt.
    dfn'DMULT (rs,rt) =
    (λstate.
       (let v = sw2sw (GPR rs state) * sw2sw (GPR rt state) in write'HI ((127 >< 64) v) (write'LO ((63 >< 0) v) state))) -/
def dfn'DMULT : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt) =>
    fun state =>
      let v := (word_mul (sw2sw (GPR rs state)) (sw2sw (GPR rt state)) : word (Fin 128));
      write'HI (word_extract 127 64 v) (write'LO (word_extract 63 0 v) state)

/- HOL4: ∀rs rt.
    dfn'DMULTU (rs,rt) =
    (λstate.
       (let v = w2w (GPR rs state) * w2w (GPR rt state) in write'HI ((127 >< 64) v) (write'LO ((63 >< 0) v) state))) -/
def dfn'DMULTU : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt) =>
    fun state =>
      let v := (word_mul (w2w (GPR rs state)) (w2w (GPR rt state)) : word (Fin 128));
      write'HI (word_extract 127 64 v) (write'LO (word_extract 63 0 v) state)

/- HOL4: ∀rt rd sa. dfn'DSLL (rt,rd,sa) = (λstate. write'GPR (GPR rt state ≪ w2n sa,rd) state) -/
def dfn'DSLL : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rt, rd, sa) => fun state => write'GPR (word_lsl (GPR rt state) (w2n sa), rd) state

/- HOL4: ∀rt rd sa. dfn'DSLL32 (rt,rd,sa) = (λstate. write'GPR (GPR rt state ≪ (w2n sa + 32),rd) state) -/
def dfn'DSLL32 : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rt, rd, sa) => fun state => write'GPR (word_lsl (GPR rt state) (w2n sa + 32), rd) state

/- HOL4: ∀rs rt rd. dfn'DSLLV (rs,rt,rd) = (λstate. write'GPR (GPR rt state ≪ w2n ((5 >< 0) (GPR rs state)),rd) state) -/
def dfn'DSLLV : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt, rd) =>
    fun state => write'GPR (word_lsl (GPR rt state) (w2n (word_extract 5 0 (GPR rs state) : word (Fin 6))), rd) state

/- HOL4: ∀rt rd sa. dfn'DSRA (rt,rd,sa) = (λstate. write'GPR (GPR rt state ≫ w2n sa,rd) state) -/
def dfn'DSRA : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rt, rd, sa) => fun state => write'GPR (word_asr (GPR rt state) (w2n sa), rd) state

/- HOL4: ∀rt rd sa. dfn'DSRA32 (rt,rd,sa) = (λstate. write'GPR (GPR rt state ≫ (w2n sa + 32),rd) state) -/
def dfn'DSRA32 : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rt, rd, sa) => fun state => write'GPR (word_asr (GPR rt state) (w2n sa + 32), rd) state

/- HOL4: ∀rs rt rd. dfn'DSRAV (rs,rt,rd) = (λstate. write'GPR (GPR rt state ≫ w2n ((5 >< 0) (GPR rs state)),rd) state) -/
def dfn'DSRAV : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt, rd) =>
    fun state => write'GPR (word_asr (GPR rt state) (w2n (word_extract 5 0 (GPR rs state) : word (Fin 6))), rd) state

/- HOL4: ∀rt rd sa. dfn'DSRL (rt,rd,sa) = (λstate. write'GPR (GPR rt state ⋙ w2n sa,rd) state) -/
def dfn'DSRL : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rt, rd, sa) => fun state => write'GPR (word_lsr (GPR rt state) (w2n sa), rd) state

/- HOL4: ∀rt rd sa. dfn'DSRL32 (rt,rd,sa) = (λstate. write'GPR (GPR rt state ⋙ (w2n sa + 32),rd) state) -/
def dfn'DSRL32 : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rt, rd, sa) => fun state => write'GPR (word_lsr (GPR rt state) (w2n sa + 32), rd) state

/- HOL4: ∀rs rt rd. dfn'DSRLV (rs,rt,rd) = (λstate. write'GPR (GPR rt state ⋙ w2n ((5 >< 0) (GPR rs state)),rd) state) -/
def dfn'DSRLV : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt, rd) =>
    fun state => write'GPR (word_lsr (GPR rt state) (w2n (word_extract 5 0 (GPR rs state) : word (Fin 6))), rd) state

/- HOL4: ∀rs rt rd.
    dfn'DSUB (rs,rt,rd) =
    (λstate.
       (let
          v = sw2sw (GPR rs state) − sw2sw (GPR rt state)
        in
          if word_bit 64 v ⇎ word_bit 63 v then SignalException Ov state else write'GPR ((63 >< 0) v,rd) state)) -/
def dfn'DSUB : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt, rd) =>
    fun state =>
      let v := (word_sub (sw2sw (GPR rs state)) (sw2sw (GPR rt state)) : word (Fin 65));
      if ¬word_bit 64 v = word_bit 63 v then SignalException ExceptionType.Ov state
      else write'GPR (word_extract 63 0 v, rd) state

/- HOL4: ∀rs rt rd. dfn'DSUBU (rs,rt,rd) = (λstate. write'GPR (GPR rs state − GPR rt state,rd) state) -/
def dfn'DSUBU : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt, rd) => fun state => write'GPR (word_sub (GPR rs state) (GPR rt state), rd) state

/- HOL4: ∀state.
    dfn'ERET state =
    if IS_SOME state.BranchDelay then SND (raise'exception (UNPREDICTABLE "ERET follows branch") state)
    else if state.CP0.Status.CU0 ∨ KernelMode state then
      (if state.CP0.Status.ERL then
         (let
            s = state with PC := state.CP0.ErrorEPC − 4w
          in
            s with CP0 := s.CP0 with Status := s.CP0.Status with ERL := F)
       else
         (let s = state with PC := state.CP0.EPC − 4w in s with CP0 := s.CP0 with Status := s.CP0.Status with EXL := F)) with
      LLbit := SOME F
    else SignalException CpU state -/
def dfn'ERET (state : mips_state) : mips_state :=
  if IS_SOME (mips_state.BranchDelay state) then
    Prod.snd (raise'exception (exception.UNPREDICTABLE (lit "ERET follows branch")) state : Unit × mips_state)
  else
    if StatusRegister.CU0 (CP0.Status (mips_state.CP0 state)) ∨ KernelMode state then
      {
        if StatusRegister.ERL (CP0.Status (mips_state.CP0 state)) then
          let s := { state with PC := word_sub (CP0.ErrorEPC (mips_state.CP0 state)) (n2w 4) };
          { s with CP0 := { mips_state.CP0 s with Status := { CP0.Status (mips_state.CP0 s) with ERL := False } } }
        else
          let s := { state with PC := word_sub (CP0.EPC (mips_state.CP0 state)) (n2w 4) };
          { s with CP0 := { mips_state.CP0 s with Status := { CP0.Status (mips_state.CP0 s) with EXL := False } } } with
        LLbit := some False }
    else SignalException ExceptionType.CpU state

/- HOL4: ∀fd fs.
    dfn'FLOOR_L_D (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR :=
           state.FGR⦇
             fd ↦
               (case fp64_to_int roundTowardNegative (state.FGR fs) of
                  NONE => 0x7FFFFFFFFFFFFFFFw
                | SOME x => IntToDWordMIPS x)
           ⦈) -/
def dfn'FLOOR_L_D : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (match fp64_to_int roundTowardNegative (mips_state.FGR state fs) with
              | none => n2w 9223372036854775807
              | some x => IntToDWordMIPS x)
              (mips_state.FGR state) }

/- HOL4: ∀fd fs.
    dfn'FLOOR_L_S (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR :=
           state.FGR⦇
             fd ↦
               (case fp32_to_int roundTowardNegative ((31 >< 0) (state.FGR fs)) of
                  NONE => 0x7FFFFFFFFFFFFFFFw
                | SOME x => IntToDWordMIPS x)
           ⦈) -/
def dfn'FLOOR_L_S : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (match fp32_to_int roundTowardNegative (word_extract 31 0 (mips_state.FGR state fs)) with
              | none => n2w 9223372036854775807
              | some x => IntToDWordMIPS x)
              (mips_state.FGR state) }

/- HOL4: ∀fd fs.
    dfn'FLOOR_W_D (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR :=
           state.FGR⦇
             fd ↦
               (case fp64_to_int roundTowardNegative (state.FGR fs) of
                  NONE => 0x7FFFFFFFw
                | SOME x => sw2sw (IntToWordMIPS x))
           ⦈) -/
def dfn'FLOOR_W_D : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (match fp64_to_int roundTowardNegative (mips_state.FGR state fs) with
              | none => n2w 2147483647
              | some x => sw2sw (IntToWordMIPS x))
              (mips_state.FGR state) }

/- HOL4: ∀fd fs.
    dfn'FLOOR_W_S (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR :=
           state.FGR⦇
             fd ↦
               (case fp32_to_int roundTowardNegative ((31 >< 0) (state.FGR fs)) of
                  NONE => 0x7FFFFFFFw
                | SOME x => sw2sw (IntToWordMIPS x))
           ⦈) -/
def dfn'FLOOR_W_S : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (match fp32_to_int roundTowardNegative (word_extract 31 0 (mips_state.FGR state fs)) with
              | none => n2w 2147483647
              | some x => sw2sw (IntToWordMIPS x))
              (mips_state.FGR state) }

/- HOL4: ∀instr_index. dfn'J instr_index = (λstate. state with BranchTo := SOME (F,(63 >< 28) state.PC @@ instr_index @@ 0w)) -/
def dfn'J (instr_index : word (Fin 26)) : mips_state → mips_state :=
  fun state =>
    { state with
      BranchTo :=
        some
          (False,
            word_concat (word_extract 63 28 (mips_state.PC state) : word (Fin 36))
              (word_concat instr_index (n2w 0 : word (Fin 2)) : word (Fin 28))) }

/- HOL4: ∀instr_index.
    dfn'JAL instr_index =
    (λstate.
       (let s = write'GPR (state.PC + 8w,31w) state in s with BranchTo := SOME (F,(63 >< 28) s.PC @@ instr_index @@ 0w))) -/
def dfn'JAL (instr_index : word (Fin 26)) : mips_state → mips_state :=
  fun state =>
    let s := write'GPR (word_add (mips_state.PC state) (n2w 8), n2w 31) state;
    { s with
      BranchTo :=
        some
          (False,
            word_concat (word_extract 63 28 (mips_state.PC s) : word (Fin 36))
              (word_concat instr_index (n2w 0 : word (Fin 2)) : word (Fin 28))) }

/- HOL4: ∀rs rd. dfn'JALR (rs,rd) = (λstate. write'GPR (state.PC + 8w,rd) state with BranchTo := SOME (F,GPR rs state)) -/
def dfn'JALR : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rd) =>
    fun state =>
      { write'GPR (word_add (mips_state.PC state) (n2w 8), rd) state with BranchTo := some (False, GPR rs state) }

/- HOL4: ∀rs. dfn'JR rs = (λstate. state with BranchTo := SOME (F,GPR rs state)) -/
def dfn'JR (rs : word (Fin 5)) : mips_state → mips_state :=
  fun state => { state with BranchTo := some (False, GPR rs state) }

/- HOL4: BYTE = 0w -/
def BYTE : word (Fin 3) := n2w 0

/- HOL4: ∀base rt offset unsigned.
    loadByte (base,rt,offset,unsigned) =
    (λstate.
       (let
          v = sw2sw offset + GPR base state;
          (v0,s) = LoadMemory (BYTE,BYTE,F,v,SOME F) state
        in
          if ¬s.exceptionSignalled then
            (let
               v1 = (2 >< 0) v ⊕ word_replicate 3 (BigEndianCPU s);
               membyte = (7 + 8 * w2n v1 >< 8 * w2n v1) v0
             in
               write'GPR (if unsigned then w2w membyte else sw2sw membyte,rt) s)
          else s)) -/
def loadByte : word (Fin 5) × word (Fin 5) × word (Fin 16) × Prop → mips_state → mips_state
  | (base, rt, offset, unsigned) =>
    fun state =>
      let v := word_add (sw2sw offset) (GPR base state);
      let (v0, s) := LoadMemory (BYTE, BYTE, False, v, some False) state;
      if ¬mips_state.exceptionSignalled s then
        let v1 := (word_xor (word_extract 2 0 v) (word_replicate 3 (BigEndianCPU s)) : word (Fin 3));
        let membyte := (word_extract ((7 : Nat) + (8 : Nat) * w2n v1) ((8 : Nat) * w2n v1) v0 : word (Fin 8));
        write'GPR (if unsigned then w2w membyte else sw2sw membyte, rt) s
      else s

/- HOL4: ∀base rt offset. dfn'LB (base,rt,offset) = (λstate. loadByte (base,rt,offset,F) state) -/
def dfn'LB : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (base, rt, offset) => fun state => loadByte (base, rt, offset, False) state

/- HOL4: ∀base rt offset. dfn'LBU (base,rt,offset) = (λstate. loadByte (base,rt,offset,T) state) -/
def dfn'LBU : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (base, rt, offset) => fun state => loadByte (base, rt, offset, True) state

/- HOL4: DOUBLEWORD = 7w -/
def DOUBLEWORD : word (Fin 3) := n2w 7

/- HOL4: ∀link base rt offset.
    loadDoubleword (link,base,rt,offset) =
    (λstate.
       (let
          (v,s) = LoadMemory (DOUBLEWORD,DOUBLEWORD,T,sw2sw offset + GPR base state,SOME link) state
        in
          if ¬s.exceptionSignalled then write'GPR (v,rt) s else s)) -/
def loadDoubleword : Prop × word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (link, base, rt, offset) =>
    fun state =>
      let (v, s) := LoadMemory (DOUBLEWORD, DOUBLEWORD, True, word_add (sw2sw offset) (GPR base state), some link) state;
      if ¬mips_state.exceptionSignalled s then write'GPR (v, rt) s else s

/- HOL4: ∀base rt offset. dfn'LD (base,rt,offset) = (λstate. loadDoubleword (F,base,rt,offset) state) -/
def dfn'LD : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (base, rt, offset) => fun state => loadDoubleword (False, base, rt, offset) state

/- HOL4: ∀ft offset base.
    dfn'LDC1 (ft,offset,base) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         (let
            (v,s) = LoadMemory (DOUBLEWORD,DOUBLEWORD,T,sw2sw offset + GPR base state,SOME F) state
          in
            if ¬s.exceptionSignalled then s with FGR := s.FGR⦇ft ↦ v⦈ else s)) -/
def dfn'LDC1 : word (Fin 5) × word (Fin 16) × word (Fin 5) → mips_state → mips_state
  | (ft, offset, base) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        let (v, s) :=
          LoadMemory (DOUBLEWORD, DOUBLEWORD, True, word_add (sw2sw offset) (GPR base state), some False) state;
        if ¬mips_state.exceptionSignalled s then { s with FGR := UPDATE ft v (mips_state.FGR s) } else s

/- HOL4: ∀base rt offset.
    dfn'LDL (base,rt,offset) =
    (λstate.
       (let
          v = sw2sw offset + GPR base state;
          v0 = (2 >< 0) v ⊕ word_replicate 3 (BigEndianCPU state);
          (v1,s) = LoadMemory (DOUBLEWORD,v0,F,v,SOME F) state
        in
          if ¬s.exceptionSignalled then
            (let
               (v,s) =
                 case v0 of
                   0w => ((7 >< 0) v1 @@ (55 >< 0) (GPR rt s),s)
                 | 1w => ((15 >< 0) v1 @@ (47 >< 0) (GPR rt s),s)
                 | 2w => ((23 >< 0) v1 @@ (39 >< 0) (GPR rt s),s)
                 | 3w => ((31 >< 0) v1 @@ (31 >< 0) (GPR rt s),s)
                 | 4w => ((39 >< 0) v1 @@ (23 >< 0) (GPR rt s),s)
                 | 5w => ((47 >< 0) v1 @@ (15 >< 0) (GPR rt s),s)
                 | 6w => ((55 >< 0) v1 @@ (7 >< 0) (GPR rt s),s)
                 | 7w => ((63 >< 0) v1,s)
                 | v => ARB
             in
               write'GPR (v,rt) s)
          else s)) -/
def dfn'LDL : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (base, rt, offset) =>
    fun state =>
      let v := word_add (sw2sw offset) (GPR base state);
      let v0 := (word_xor (word_extract 2 0 v) (word_replicate 3 (BigEndianCPU state)) : word (Fin 3));
      let (v1, s) := LoadMemory (DOUBLEWORD, v0, False, v, some False) state;
      if ¬mips_state.exceptionSignalled s then
        let (v, s) :=
          (if v0 = n2w 0 then
              (word_concat (word_extract 7 0 v1 : word (Fin 8)) (word_extract 55 0 (GPR rt s) : word (Fin 56)), s)
            else
              if v0 = n2w 1 then
                (word_concat (word_extract 15 0 v1 : word (Fin 16)) (word_extract 47 0 (GPR rt s) : word (Fin 48)), s)
              else
                if v0 = n2w 2 then
                  (word_concat (word_extract 23 0 v1 : word (Fin 24)) (word_extract 39 0 (GPR rt s) : word (Fin 40)), s)
                else
                  if v0 = n2w 3 then
                    (word_concat (word_extract 31 0 v1 : word (Fin 32)) (word_extract 31 0 (GPR rt s) : word (Fin 32)), s)
                  else
                    if v0 = n2w 4 then
                      (word_concat (word_extract 39 0 v1 : word (Fin 40)) (word_extract 23 0 (GPR rt s) : word (Fin 24)),
                        s)
                    else
                      if v0 = n2w 5 then
                        (word_concat (word_extract 47 0 v1 : word (Fin 48))
                            (word_extract 15 0 (GPR rt s) : word (Fin 16)),
                          s)
                      else
                        if v0 = n2w 6 then
                          (word_concat (word_extract 55 0 v1 : word (Fin 56))
                              (word_extract 7 0 (GPR rt s) : word (Fin 8)),
                            s)
                        else if v0 = n2w 7 then (word_extract 63 0 v1, s) else ARB :
            word (Fin 64) × mips_state);
        write'GPR (v, rt) s
      else s

/- HOL4: ∀base rt offset.
    dfn'LDR (base,rt,offset) =
    (λstate.
       (let
          v = sw2sw offset + GPR base state;
          v0 = (2 >< 0) v ⊕ word_replicate 3 (BigEndianCPU state);
          (v1,s) = LoadMemory (DOUBLEWORD,DOUBLEWORD − v0,F,v,SOME F) state
        in
          if ¬s.exceptionSignalled then
            (let
               (v,s) =
                 case v0 of
                   0w => ((63 >< 0) v1,s)
                 | 1w => ((63 >< 56) (GPR rt s) @@ (63 >< 8) v1,s)
                 | 2w => ((63 >< 48) (GPR rt s) @@ (63 >< 16) v1,s)
                 | 3w => ((63 >< 40) (GPR rt s) @@ (63 >< 24) v1,s)
                 | 4w => ((63 >< 32) (GPR rt s) @@ (63 >< 32) v1,s)
                 | 5w => ((63 >< 24) (GPR rt s) @@ (63 >< 40) v1,s)
                 | 6w => ((63 >< 16) (GPR rt s) @@ (63 >< 48) v1,s)
                 | 7w => ((63 >< 8) (GPR rt s) @@ (63 >< 56) v1,s)
                 | v => ARB
             in
               write'GPR (v,rt) s)
          else s)) -/
def dfn'LDR : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (base, rt, offset) =>
    fun state =>
      let v := word_add (sw2sw offset) (GPR base state);
      let v0 := (word_xor (word_extract 2 0 v) (word_replicate 3 (BigEndianCPU state)) : word (Fin 3));
      let (v1, s) := LoadMemory (DOUBLEWORD, word_sub DOUBLEWORD v0, False, v, some False) state;
      if ¬mips_state.exceptionSignalled s then
        let (v, s) :=
          (if v0 = n2w 0 then (word_extract 63 0 v1, s)
            else
              if v0 = n2w 1 then
                (word_concat (word_extract 63 56 (GPR rt s) : word (Fin 8)) (word_extract 63 8 v1 : word (Fin 56)), s)
              else
                if v0 = n2w 2 then
                  (word_concat (word_extract 63 48 (GPR rt s) : word (Fin 16)) (word_extract 63 16 v1 : word (Fin 48)), s)
                else
                  if v0 = n2w 3 then
                    (word_concat (word_extract 63 40 (GPR rt s) : word (Fin 24)) (word_extract 63 24 v1 : word (Fin 40)),
                      s)
                  else
                    if v0 = n2w 4 then
                      (word_concat (word_extract 63 32 (GPR rt s) : word (Fin 32))
                          (word_extract 63 32 v1 : word (Fin 32)),
                        s)
                    else
                      if v0 = n2w 5 then
                        (word_concat (word_extract 63 24 (GPR rt s) : word (Fin 40))
                            (word_extract 63 40 v1 : word (Fin 24)),
                          s)
                      else
                        if v0 = n2w 6 then
                          (word_concat (word_extract 63 16 (GPR rt s) : word (Fin 48))
                              (word_extract 63 48 v1 : word (Fin 16)),
                            s)
                        else
                          if v0 = n2w 7 then
                            (word_concat (word_extract 63 8 (GPR rt s) : word (Fin 56))
                                (word_extract 63 56 v1 : word (Fin 8)),
                              s)
                          else ARB :
            word (Fin 64) × mips_state);
        write'GPR (v, rt) s
      else s

/- HOL4: ∀fd index base.
    dfn'LDXC1 (fd,index,base) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         (let
            (v,s) = LoadMemory (DOUBLEWORD,DOUBLEWORD,T,GPR index state + GPR base state,SOME F) state
          in
            if ¬s.exceptionSignalled then s with FGR := s.FGR⦇fd ↦ v⦈ else s)) -/
def dfn'LDXC1 : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, index, base) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        let (v, s) :=
          LoadMemory (DOUBLEWORD, DOUBLEWORD, True, word_add (GPR index state) (GPR base state), some False) state;
        if ¬mips_state.exceptionSignalled s then { s with FGR := UPDATE fd v (mips_state.FGR s) } else s

/- HOL4: HALFWORD = 1w -/
def HALFWORD : word (Fin 3) := n2w 1

/- HOL4: ∀base rt offset unsigned.
    loadHalf (base,rt,offset,unsigned) =
    (λstate.
       (let
          v = sw2sw offset + GPR base state;
          (v0,s) = LoadMemory (HALFWORD,HALFWORD,T,v,SOME F) state
        in
          if ¬s.exceptionSignalled then
            (let
               v1 = (2 >< 0) v ⊕ word_replicate 2 (BigEndianCPU s) @@ 0w;
               memhalf = (15 + 8 * w2n v1 >< 8 * w2n v1) v0
             in
               write'GPR (if unsigned then w2w memhalf else sw2sw memhalf,rt) s)
          else s)) -/
def loadHalf : word (Fin 5) × word (Fin 5) × word (Fin 16) × Prop → mips_state → mips_state
  | (base, rt, offset, unsigned) =>
    fun state =>
      let v := word_add (sw2sw offset) (GPR base state);
      let (v0, s) := LoadMemory (HALFWORD, HALFWORD, True, v, some False) state;
      if ¬mips_state.exceptionSignalled s then
        let v1 :=
          (word_xor (word_extract 2 0 v)
              (word_concat (word_replicate 2 (BigEndianCPU s) : word (Fin 2)) (n2w 0 : word (Fin 1))) :
            word (Fin 3));
        let memhalf := (word_extract ((15 : Nat) + (8 : Nat) * w2n v1) ((8 : Nat) * w2n v1) v0 : word (Fin 16));
        write'GPR (if unsigned then w2w memhalf else sw2sw memhalf, rt) s
      else s

/- HOL4: ∀base rt offset. dfn'LH (base,rt,offset) = (λstate. loadHalf (base,rt,offset,F) state) -/
def dfn'LH : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (base, rt, offset) => fun state => loadHalf (base, rt, offset, False) state

/- HOL4: ∀base rt offset. dfn'LHU (base,rt,offset) = (λstate. loadHalf (base,rt,offset,T) state) -/
def dfn'LHU : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (base, rt, offset) => fun state => loadHalf (base, rt, offset, True) state

/- HOL4: ∀link base rt offset unsigned.
    loadWord (link,base,rt,offset,unsigned) =
    (λstate.
       (let
          v = sw2sw offset + GPR base state;
          (v0,s) = LoadMemory (WORD,WORD,T,v,SOME link) state
        in
          if ¬s.exceptionSignalled then
            (let
               v1 = (2 >< 0) v ⊕ BigEndianCPU s @@ 0w;
               memword = (31 + 8 * w2n v1 >< 8 * w2n v1) v0
             in
               write'GPR (if unsigned then w2w memword else sw2sw memword,rt) s)
          else s)) -/
def loadWord : Prop × word (Fin 5) × word (Fin 5) × word (Fin 16) × Prop → mips_state → mips_state
  | (link, base, rt, offset, unsigned) =>
    fun state =>
      let v := word_add (sw2sw offset) (GPR base state);
      let (v0, s) := LoadMemory (WORD, WORD, True, v, some link) state;
      if ¬mips_state.exceptionSignalled s then
        let v1 := (word_xor (word_extract 2 0 v) (word_concat (BigEndianCPU s) (n2w 0 : word (Fin 2))) : word (Fin 3));
        let memword := (word_extract ((31 : Nat) + (8 : Nat) * w2n v1) ((8 : Nat) * w2n v1) v0 : word (Fin 32));
        write'GPR (if unsigned then w2w memword else sw2sw memword, rt) s
      else s

/- HOL4: ∀base rt offset. dfn'LL (base,rt,offset) = (λstate. loadWord (T,base,rt,offset,F) state) -/
def dfn'LL : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (base, rt, offset) => fun state => loadWord (True, base, rt, offset, False) state

/- HOL4: ∀base rt offset. dfn'LLD (base,rt,offset) = (λstate. loadDoubleword (T,base,rt,offset) state) -/
def dfn'LLD : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (base, rt, offset) => fun state => loadDoubleword (True, base, rt, offset) state

/- HOL4: ∀rt immediate. dfn'LUI (rt,immediate) = (λstate. write'GPR (sw2sw (immediate @@ 0w),rt) state) -/
def dfn'LUI : word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rt, immediate) =>
    fun state => write'GPR (sw2sw (word_concat immediate (n2w 0 : word (Fin 16)) : word (Fin 32)), rt) state

/- HOL4: ∀base rt offset. dfn'LW (base,rt,offset) = (λstate. loadWord (F,base,rt,offset,F) state) -/
def dfn'LW : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (base, rt, offset) => fun state => loadWord (False, base, rt, offset, False) state

/- HOL4: ∀ft offset base.
    dfn'LWC1 (ft,offset,base) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         (let
            v = sw2sw offset + GPR base state;
            (v0,s) = LoadMemory (WORD,WORD,T,v,SOME F) state
          in
            if ¬s.exceptionSignalled then
              (let
                 v1 = (2 >< 0) v ⊕ BigEndianCPU s @@ 0w
               in
                 s with FGR := s.FGR⦇ft ↦ sw2sw ((31 + 8 * w2n v1 >< 8 * w2n v1) v0)⦈)
            else s)) -/
def dfn'LWC1 : word (Fin 5) × word (Fin 16) × word (Fin 5) → mips_state → mips_state
  | (ft, offset, base) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        let v := word_add (sw2sw offset) (GPR base state);
        let (v0, s) := LoadMemory (WORD, WORD, True, v, some False) state;
        if ¬mips_state.exceptionSignalled s then
          let v1 := (word_xor (word_extract 2 0 v) (word_concat (BigEndianCPU s) (n2w 0 : word (Fin 2))) : word (Fin 3));
          { s with
            FGR :=
              UPDATE ft (sw2sw (word_extract ((31 : Nat) + (8 : Nat) * w2n v1) ((8 : Nat) * w2n v1) v0 : word (Fin 32)))
                (mips_state.FGR s) }
        else s

/- HOL4: ∀base rt offset.
    dfn'LWL (base,rt,offset) =
    (λstate.
       (let
          v = sw2sw offset + GPR base state;
          v0 = (1 >< 0) v ⊕ word_replicate 2 (BigEndianCPU state);
          (v1,s) = LoadMemory (WORD,0w @@ v0,F,v,SOME F) state
        in
          if ¬s.exceptionSignalled then
            (let
               (v,s) =
                 case ((2 >< 2) v ⊕ BigEndianCPU s,v0) of
                   (0w,0w) => ((7 >< 0) v1 @@ (23 >< 0) (GPR rt s),s)
                 | (0w,1w) => ((15 >< 0) v1 @@ (15 >< 0) (GPR rt s),s)
                 | (0w,2w) => ((23 >< 0) v1 @@ (7 >< 0) (GPR rt s),s)
                 | (0w,3w) => ((31 >< 0) v1,s)
                 | (0w,v7) => ARB
                 | (1w,0w) => ((39 >< 32) v1 @@ (23 >< 0) (GPR rt s),s)
                 | (1w,1w) => ((47 >< 32) v1 @@ (15 >< 0) (GPR rt s),s)
                 | (1w,2w) => ((55 >< 32) v1 @@ (7 >< 0) (GPR rt s),s)
                 | (1w,3w) => ((63 >< 32) v1,s)
                 | (1w,v14) => ARB
                 | (v3,v2) => ARB
             in
               write'GPR (sw2sw v,rt) s)
          else s)) -/
def dfn'LWL : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (base, rt, offset) =>
    fun state =>
      let v := word_add (sw2sw offset) (GPR base state);
      let v0 := (word_xor (word_extract 1 0 v) (word_replicate 2 (BigEndianCPU state)) : word (Fin 2));
      let (v1, s) := LoadMemory (WORD, word_concat (n2w 0 : word (Fin 1)) v0, False, v, some False) state;
      if ¬mips_state.exceptionSignalled s then
        let (v, s) :=
          match (word_xor (word_extract 2 2 v) (BigEndianCPU s), v0) with
          | (v, v2) =>
            (if v = n2w 0 then
                if v2 = n2w 0 then
                  (word_concat (word_extract 7 0 v1 : word (Fin 8)) (word_extract 23 0 (GPR rt s) : word (Fin 24)), s)
                else
                  if v2 = n2w 1 then
                    (word_concat (word_extract 15 0 v1 : word (Fin 16)) (word_extract 15 0 (GPR rt s) : word (Fin 16)), s)
                  else
                    if v2 = n2w 2 then
                      (word_concat (word_extract 23 0 v1 : word (Fin 24)) (word_extract 7 0 (GPR rt s) : word (Fin 8)), s)
                    else if v2 = n2w 3 then (word_extract 31 0 v1, s) else ARB
              else
                if v = n2w 1 then
                  if v2 = n2w 0 then
                    (word_concat (word_extract 39 32 v1 : word (Fin 8)) (word_extract 23 0 (GPR rt s) : word (Fin 24)), s)
                  else
                    if v2 = n2w 1 then
                      (word_concat (word_extract 47 32 v1 : word (Fin 16)) (word_extract 15 0 (GPR rt s) : word (Fin 16)),
                        s)
                    else
                      if v2 = n2w 2 then
                        (word_concat (word_extract 55 32 v1 : word (Fin 24)) (word_extract 7 0 (GPR rt s) : word (Fin 8)),
                          s)
                      else if v2 = n2w 3 then (word_extract 63 32 v1, s) else ARB
                else ARB :
              word (Fin 32) × mips_state);
        write'GPR (sw2sw v, rt) s
      else s

/- HOL4: ∀base rt offset.
    dfn'LWR (base,rt,offset) =
    (λstate.
       (let
          v = sw2sw offset + GPR base state;
          v0 = (1 >< 0) v ⊕ word_replicate 2 (BigEndianCPU state);
          (v1,s) = LoadMemory (WORD,WORD − 0w @@ v0,F,v,SOME F) state
        in
          if ¬s.exceptionSignalled then
            (let
               (v,s) =
                 case ((2 >< 2) v ⊕ BigEndianCPU s,v0) of
                   (0w,0w) => ((31 >< 0) v1,s)
                 | (0w,1w) => ((31 >< 24) (GPR rt s) @@ (31 >< 8) v1,s)
                 | (0w,2w) => ((31 >< 16) (GPR rt s) @@ (31 >< 16) v1,s)
                 | (0w,3w) => ((31 >< 8) (GPR rt s) @@ (31 >< 24) v1,s)
                 | (0w,v7) => ARB
                 | (1w,0w) => ((63 >< 32) v1,s)
                 | (1w,1w) => ((31 >< 24) (GPR rt s) @@ (63 >< 40) v1,s)
                 | (1w,2w) => ((31 >< 16) (GPR rt s) @@ (63 >< 48) v1,s)
                 | (1w,3w) => ((31 >< 8) (GPR rt s) @@ (63 >< 56) v1,s)
                 | (1w,v14) => ARB
                 | (v3,v2) => ARB
             in
               write'GPR (sw2sw v,rt) s)
          else s)) -/
def dfn'LWR : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (base, rt, offset) =>
    fun state =>
      let v := word_add (sw2sw offset) (GPR base state);
      let v0 := (word_xor (word_extract 1 0 v) (word_replicate 2 (BigEndianCPU state)) : word (Fin 2));
      let (v1, s) := LoadMemory (WORD, word_sub WORD (word_concat (n2w 0 : word (Fin 1)) v0), False, v, some False) state;
      if ¬mips_state.exceptionSignalled s then
        let (v, s) :=
          match (word_xor (word_extract 2 2 v) (BigEndianCPU s), v0) with
          | (v, v2) =>
            (if v = n2w 0 then
                if v2 = n2w 0 then (word_extract 31 0 v1, s)
                else
                  if v2 = n2w 1 then
                    (word_concat (word_extract 31 24 (GPR rt s) : word (Fin 8)) (word_extract 31 8 v1 : word (Fin 24)), s)
                  else
                    if v2 = n2w 2 then
                      (word_concat (word_extract 31 16 (GPR rt s) : word (Fin 16))
                          (word_extract 31 16 v1 : word (Fin 16)),
                        s)
                    else
                      if v2 = n2w 3 then
                        (word_concat (word_extract 31 8 (GPR rt s) : word (Fin 24))
                            (word_extract 31 24 v1 : word (Fin 8)),
                          s)
                      else ARB
              else
                if v = n2w 1 then
                  if v2 = n2w 0 then (word_extract 63 32 v1, s)
                  else
                    if v2 = n2w 1 then
                      (word_concat (word_extract 31 24 (GPR rt s) : word (Fin 8)) (word_extract 63 40 v1 : word (Fin 24)),
                        s)
                    else
                      if v2 = n2w 2 then
                        (word_concat (word_extract 31 16 (GPR rt s) : word (Fin 16))
                            (word_extract 63 48 v1 : word (Fin 16)),
                          s)
                      else
                        if v2 = n2w 3 then
                          (word_concat (word_extract 31 8 (GPR rt s) : word (Fin 24))
                              (word_extract 63 56 v1 : word (Fin 8)),
                            s)
                        else ARB
                else ARB :
              word (Fin 32) × mips_state);
        write'GPR (sw2sw v, rt) s
      else s

/- HOL4: ∀base rt offset. dfn'LWU (base,rt,offset) = (λstate. loadWord (F,base,rt,offset,T) state) -/
def dfn'LWU : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (base, rt, offset) => fun state => loadWord (False, base, rt, offset, True) state

/- HOL4: ∀ft index base.
    dfn'LWXC1 (ft,index,base) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         (let
            v = GPR index state + GPR base state;
            (v0,s) = LoadMemory (WORD,WORD,T,v,SOME F) state
          in
            if ¬s.exceptionSignalled then
              (let
                 v1 = (2 >< 0) v ⊕ BigEndianCPU s @@ 0w
               in
                 s with FGR := s.FGR⦇ft ↦ sw2sw ((31 + 8 * w2n v1 >< 8 * w2n v1) v0)⦈)
            else s)) -/
def dfn'LWXC1 : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (ft, index, base) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        let v := word_add (GPR index state) (GPR base state);
        let (v0, s) := LoadMemory (WORD, WORD, True, v, some False) state;
        if ¬mips_state.exceptionSignalled s then
          let v1 := (word_xor (word_extract 2 0 v) (word_concat (BigEndianCPU s) (n2w 0 : word (Fin 2))) : word (Fin 3));
          { s with
            FGR :=
              UPDATE ft (sw2sw (word_extract ((31 : Nat) + (8 : Nat) * w2n v1) ((8 : Nat) * w2n v1) v0 : word (Fin 32)))
                (mips_state.FGR s) }
        else s

/- HOL4: ∀state. HI state = case state.hi of NONE => raise'exception (UNPREDICTABLE "HI") state | SOME v => (v,state) -/
def HI (state : mips_state) : word (Fin 64) × mips_state :=
  match mips_state.hi state with
  | none => raise'exception (exception.UNPREDICTABLE (lit "HI")) state
  | some v => (v, state)

/- HOL4: ∀state. LO state = case state.lo of NONE => raise'exception (UNPREDICTABLE "LO") state | SOME v => (v,state) -/
def LO (state : mips_state) : word (Fin 64) × mips_state :=
  match mips_state.lo state with
  | none => raise'exception (exception.UNPREDICTABLE (lit "LO")) state
  | some v => (v, state)

/- HOL4: ∀rs rt.
    dfn'MADD (rs,rt) =
    (λstate.
       (let
          (v,s) =
            HI
              (if NotWordValue (GPR rs state) ∨ NotWordValue (GPR rt state) then
                 SND (raise'exception (UNPREDICTABLE "MADD: NotWordValue") state)
               else state);
          (v,s) =
            (let
               (v,s) = (let (v0,s) = LO s in ((31 >< 0) v @@ (31 >< 0) v0,s))
             in
               (v + sw2sw ((31 >< 0) (GPR rs s)) * sw2sw ((31 >< 0) (GPR rt s)),s))
        in
          write'LO (sw2sw ((31 >< 0) v)) (write'HI (sw2sw ((63 >< 32) v)) s))) -/
def dfn'MADD : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt) =>
    fun state =>
      let (v, s) :=
        HI
          (if NotWordValue (GPR rs state) ∨ NotWordValue (GPR rt state) then
            Prod.snd (raise'exception (exception.UNPREDICTABLE (lit "MADD: NotWordValue")) state : Unit × mips_state)
          else state);
      let (v, s) :=
        let (v, s) :=
          let (v0, s) := LO s;
          ((word_concat (word_extract 31 0 v : word (Fin 32)) (word_extract 31 0 v0 : word (Fin 32)), s) :
            word (Fin 64) × mips_state);
        (word_add v
            (word_mul (sw2sw (word_extract 31 0 (GPR rs s) : word (Fin 32)))
              (sw2sw (word_extract 31 0 (GPR rt s) : word (Fin 32)))),
          s);
      write'LO (sw2sw (word_extract 31 0 v : word (Fin 32))) (write'HI (sw2sw (word_extract 63 32 v : word (Fin 32))) s)

/- HOL4: ∀rs rt.
    dfn'MADDU (rs,rt) =
    (λstate.
       (let
          (v,s) =
            HI
              (if NotWordValue (GPR rs state) ∨ NotWordValue (GPR rt state) then
                 SND (raise'exception (UNPREDICTABLE "MADDU: NotWordValue") state)
               else state);
          (v,s) =
            (let
               (v,s) = (let (v0,s) = LO s in ((31 >< 0) v @@ (31 >< 0) v0,s))
             in
               (v + w2w ((31 >< 0) (GPR rs s)) * w2w ((31 >< 0) (GPR rt s)),s))
        in
          write'LO (sw2sw ((31 >< 0) v)) (write'HI (sw2sw ((63 >< 32) v)) s))) -/
def dfn'MADDU : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt) =>
    fun state =>
      let (v, s) :=
        HI
          (if NotWordValue (GPR rs state) ∨ NotWordValue (GPR rt state) then
            Prod.snd (raise'exception (exception.UNPREDICTABLE (lit "MADDU: NotWordValue")) state : Unit × mips_state)
          else state);
      let (v, s) :=
        let (v, s) :=
          let (v0, s) := LO s;
          ((word_concat (word_extract 31 0 v : word (Fin 32)) (word_extract 31 0 v0 : word (Fin 32)), s) :
            word (Fin 64) × mips_state);
        (word_add v
            (word_mul (w2w (word_extract 31 0 (GPR rs s) : word (Fin 32)))
              (w2w (word_extract 31 0 (GPR rt s) : word (Fin 32)))),
          s);
      write'LO (sw2sw (word_extract 31 0 v : word (Fin 32))) (write'HI (sw2sw (word_extract 63 32 v : word (Fin 32))) s)

/- HOL4: ∀fd fr fs ft.
    dfn'MADD_D (fd,fr,fs,ft) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR :=
           state.FGR⦇
             fd ↦
               PostOpF64
                 (fp64_add (Rounding_Mode state)
                    (PostOpF64 (fp64_mul (Rounding_Mode state) (state.FGR fs) (state.FGR ft)) state) (state.FGR fr))
                 state
           ⦈) -/
def dfn'MADD_D : word (Fin 5) × word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fr, fs, ft) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (PostOpF64
                (fp64_add (Rounding_Mode state)
                  (PostOpF64 (fp64_mul (Rounding_Mode state) (mips_state.FGR state fs) (mips_state.FGR state ft)) state)
                  (mips_state.FGR state fr))
                state)
              (mips_state.FGR state) }

/- HOL4: ∀fd fr fs ft.
    dfn'MADD_S (fd,fr,fs,ft) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR :=
           state.FGR⦇
             fd ↦
               sw2sw
                 (PostOpF32
                    (fp32_add (Rounding_Mode state)
                       (PostOpF32 (fp32_mul (Rounding_Mode state) ((31 >< 0) (state.FGR fs)) ((31 >< 0) (state.FGR ft)))
                          state) ((31 >< 0) (state.FGR fr))) state)
           ⦈) -/
def dfn'MADD_S : word (Fin 5) × word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fr, fs, ft) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (sw2sw
                (PostOpF32
                  (fp32_add (Rounding_Mode state)
                    (PostOpF32
                      (fp32_mul (Rounding_Mode state) (word_extract 31 0 (mips_state.FGR state fs))
                        (word_extract 31 0 (mips_state.FGR state ft)))
                      state)
                    (word_extract 31 0 (mips_state.FGR state fr)))
                  state))
              (mips_state.FGR state) }

/- HOL4: ∀rt rd sel.
    dfn'MFC0 (rt,rd,sel) =
    (λstate.
       if state.CP0.Status.CU0 ∨ KernelMode state then write'GPR (sw2sw ((31 >< 0) (CPR (0,rd,sel) state)),rt) state
       else SignalException CpU state) -/
def dfn'MFC0 : word (Fin 5) × word (Fin 5) × word (Fin 3) → mips_state → mips_state
  | (rt, rd, sel) =>
    fun state =>
      if StatusRegister.CU0 (CP0.Status (mips_state.CP0 state)) ∨ KernelMode state then
        write'GPR (sw2sw (word_extract 31 0 (CPR (0, rd, sel) state) : word (Fin 32)), rt) state
      else SignalException ExceptionType.CpU state

/- HOL4: ∀rt fs.
    dfn'MFC1 (rt,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else write'GPR (sw2sw ((31 >< 0) (state.FGR fs)),rt) state) -/
def dfn'MFC1 : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rt, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else write'GPR (sw2sw (word_extract 31 0 (mips_state.FGR state fs) : word (Fin 32)), rt) state

/- HOL4: ∀rd. dfn'MFHI rd = (λstate. (let (v,s) = HI state in write'GPR (v,rd) s)) -/
def dfn'MFHI (rd : word (Fin 5)) : mips_state → mips_state :=
  fun state =>
    let (v, s) := HI state;
    write'GPR (v, rd) s

/- HOL4: ∀rd. dfn'MFLO rd = (λstate. (let (v,s) = LO state in write'GPR (v,rd) s)) -/
def dfn'MFLO (rd : word (Fin 5)) : mips_state → mips_state :=
  fun state =>
    let (v, s) := LO state;
    write'GPR (v, rd) s

/- HOL4: ∀rd rs cc.
    dfn'MOVF (rd,rs,cc) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else if ¬word_bit (w2n cc) state.fcsr.FCC then write'GPR (GPR rs state,rd) state
       else state) -/
def dfn'MOVF : word (Fin 5) × word (Fin 5) × word (Fin 3) → mips_state → mips_state
  | (rd, rs, cc) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else if ¬word_bit (w2n cc) (FCSR.FCC (mips_state.fcsr state)) then write'GPR (GPR rs state, rd) state else state

/- HOL4: ∀fd fs cc.
    dfn'MOVF_D (fd,fs,cc) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else if ¬word_bit (w2n cc) state.fcsr.FCC then state with FGR := state.FGR⦇fd ↦ state.FGR fs⦈
       else state) -/
def dfn'MOVF_D : word (Fin 5) × word (Fin 5) × word (Fin 3) → mips_state → mips_state
  | (fd, fs, cc) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        if ¬word_bit (w2n cc) (FCSR.FCC (mips_state.fcsr state)) then
          { state with FGR := UPDATE fd (mips_state.FGR state fs) (mips_state.FGR state) }
        else state

/- HOL4: ∀fd fs cc.
    dfn'MOVF_S (fd,fs,cc) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else if ¬word_bit (w2n cc) state.fcsr.FCC then state with FGR := state.FGR⦇fd ↦ sw2sw ((31 >< 0) (state.FGR fs))⦈
       else state) -/
def dfn'MOVF_S : word (Fin 5) × word (Fin 5) × word (Fin 3) → mips_state → mips_state
  | (fd, fs, cc) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        if ¬word_bit (w2n cc) (FCSR.FCC (mips_state.fcsr state)) then
          { state with
            FGR :=
              UPDATE fd (sw2sw (word_extract 31 0 (mips_state.FGR state fs) : word (Fin 32))) (mips_state.FGR state) }
        else state

/- HOL4: ∀rs rt rd. dfn'MOVN (rs,rt,rd) = (λstate. if GPR rt state ≠ 0w then write'GPR (GPR rs state,rd) state else state) -/
def dfn'MOVN : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt, rd) =>
    fun state => if ¬GPR rt state = n2w 0 then write'GPR (GPR rs state, rd) state else state

/- HOL4: ∀fd fs rt.
    dfn'MOVN_D (fd,fs,rt) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else if GPR rt state ≠ 0w then state with FGR := state.FGR⦇fd ↦ state.FGR fs⦈
       else state) -/
def dfn'MOVN_D : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs, rt) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        if ¬GPR rt state = n2w 0 then { state with FGR := UPDATE fd (mips_state.FGR state fs) (mips_state.FGR state) }
        else state

/- HOL4: ∀fd fs rt.
    dfn'MOVN_S (fd,fs,rt) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else if GPR rt state ≠ 0w then state with FGR := state.FGR⦇fd ↦ sw2sw ((31 >< 0) (state.FGR fs))⦈
       else state) -/
def dfn'MOVN_S : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs, rt) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        if ¬GPR rt state = n2w 0 then
          { state with
            FGR :=
              UPDATE fd (sw2sw (word_extract 31 0 (mips_state.FGR state fs) : word (Fin 32))) (mips_state.FGR state) }
        else state

/- HOL4: ∀rd rs cc.
    dfn'MOVT (rd,rs,cc) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else if word_bit (w2n cc) state.fcsr.FCC then write'GPR (GPR rs state,rd) state
       else state) -/
def dfn'MOVT : word (Fin 5) × word (Fin 5) × word (Fin 3) → mips_state → mips_state
  | (rd, rs, cc) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else if word_bit (w2n cc) (FCSR.FCC (mips_state.fcsr state)) then write'GPR (GPR rs state, rd) state else state

/- HOL4: ∀fd fs cc.
    dfn'MOVT_D (fd,fs,cc) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else if word_bit (w2n cc) state.fcsr.FCC then state with FGR := state.FGR⦇fd ↦ state.FGR fs⦈
       else state) -/
def dfn'MOVT_D : word (Fin 5) × word (Fin 5) × word (Fin 3) → mips_state → mips_state
  | (fd, fs, cc) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        if word_bit (w2n cc) (FCSR.FCC (mips_state.fcsr state)) then
          { state with FGR := UPDATE fd (mips_state.FGR state fs) (mips_state.FGR state) }
        else state

/- HOL4: ∀fd fs cc.
    dfn'MOVT_S (fd,fs,cc) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else if word_bit (w2n cc) state.fcsr.FCC then state with FGR := state.FGR⦇fd ↦ sw2sw ((31 >< 0) (state.FGR fs))⦈
       else state) -/
def dfn'MOVT_S : word (Fin 5) × word (Fin 5) × word (Fin 3) → mips_state → mips_state
  | (fd, fs, cc) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        if word_bit (w2n cc) (FCSR.FCC (mips_state.fcsr state)) then
          { state with
            FGR :=
              UPDATE fd (sw2sw (word_extract 31 0 (mips_state.FGR state fs) : word (Fin 32))) (mips_state.FGR state) }
        else state

/- HOL4: ∀rs rt rd. dfn'MOVZ (rs,rt,rd) = (λstate. if GPR rt state = 0w then write'GPR (GPR rs state,rd) state else state) -/
def dfn'MOVZ : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt, rd) => fun state => if GPR rt state = n2w 0 then write'GPR (GPR rs state, rd) state else state

/- HOL4: ∀fd fs rt.
    dfn'MOVZ_D (fd,fs,rt) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else if GPR rt state = 0w then state with FGR := state.FGR⦇fd ↦ state.FGR fs⦈
       else state) -/
def dfn'MOVZ_D : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs, rt) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        if GPR rt state = n2w 0 then { state with FGR := UPDATE fd (mips_state.FGR state fs) (mips_state.FGR state) }
        else state

/- HOL4: ∀fd fs rt.
    dfn'MOVZ_S (fd,fs,rt) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else if GPR rt state = 0w then state with FGR := state.FGR⦇fd ↦ sw2sw ((31 >< 0) (state.FGR fs))⦈
       else state) -/
def dfn'MOVZ_S : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs, rt) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        if GPR rt state = n2w 0 then
          { state with
            FGR :=
              UPDATE fd (sw2sw (word_extract 31 0 (mips_state.FGR state fs) : word (Fin 32))) (mips_state.FGR state) }
        else state

/- HOL4: ∀fd fs.
    dfn'MOV_D (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else state with FGR := state.FGR⦇fd ↦ state.FGR fs⦈) -/
def dfn'MOV_D : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else { state with FGR := UPDATE fd (mips_state.FGR state fs) (mips_state.FGR state) }

/- HOL4: ∀fd fs.
    dfn'MOV_S (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else state with FGR := state.FGR⦇fd ↦ sw2sw ((31 >< 0) (state.FGR fs))⦈) -/
def dfn'MOV_S : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR := UPDATE fd (sw2sw (word_extract 31 0 (mips_state.FGR state fs) : word (Fin 32))) (mips_state.FGR state) }

/- HOL4: ∀rs rt.
    dfn'MSUB (rs,rt) =
    (λstate.
       (let
          (v,s) =
            HI
              (if NotWordValue (GPR rs state) ∨ NotWordValue (GPR rt state) then
                 SND (raise'exception (UNPREDICTABLE "MSUB: NotWordValue") state)
               else state);
          (v,s) =
            (let
               (v,s) = (let (v0,s) = LO s in ((31 >< 0) v @@ (31 >< 0) v0,s))
             in
               (v − sw2sw ((31 >< 0) (GPR rs s)) * sw2sw ((31 >< 0) (GPR rt s)),s))
        in
          write'LO (sw2sw ((31 >< 0) v)) (write'HI (sw2sw ((63 >< 32) v)) s))) -/
def dfn'MSUB : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt) =>
    fun state =>
      let (v, s) :=
        HI
          (if NotWordValue (GPR rs state) ∨ NotWordValue (GPR rt state) then
            Prod.snd (raise'exception (exception.UNPREDICTABLE (lit "MSUB: NotWordValue")) state : Unit × mips_state)
          else state);
      let (v, s) :=
        let (v, s) :=
          let (v0, s) := LO s;
          ((word_concat (word_extract 31 0 v : word (Fin 32)) (word_extract 31 0 v0 : word (Fin 32)), s) :
            word (Fin 64) × mips_state);
        (word_sub v
            (word_mul (sw2sw (word_extract 31 0 (GPR rs s) : word (Fin 32)))
              (sw2sw (word_extract 31 0 (GPR rt s) : word (Fin 32)))),
          s);
      write'LO (sw2sw (word_extract 31 0 v : word (Fin 32))) (write'HI (sw2sw (word_extract 63 32 v : word (Fin 32))) s)

/- HOL4: ∀rs rt.
    dfn'MSUBU (rs,rt) =
    (λstate.
       (let
          (v,s) =
            HI
              (if NotWordValue (GPR rs state) ∨ NotWordValue (GPR rt state) then
                 SND (raise'exception (UNPREDICTABLE "MSUBU: NotWordValue") state)
               else state);
          (v,s) =
            (let
               (v,s) = (let (v0,s) = LO s in ((31 >< 0) v @@ (31 >< 0) v0,s))
             in
               (v − w2w ((31 >< 0) (GPR rs s)) * w2w ((31 >< 0) (GPR rt s)),s))
        in
          write'LO (sw2sw ((31 >< 0) v)) (write'HI (sw2sw ((63 >< 32) v)) s))) -/
def dfn'MSUBU : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt) =>
    fun state =>
      let (v, s) :=
        HI
          (if NotWordValue (GPR rs state) ∨ NotWordValue (GPR rt state) then
            Prod.snd (raise'exception (exception.UNPREDICTABLE (lit "MSUBU: NotWordValue")) state : Unit × mips_state)
          else state);
      let (v, s) :=
        let (v, s) :=
          let (v0, s) := LO s;
          ((word_concat (word_extract 31 0 v : word (Fin 32)) (word_extract 31 0 v0 : word (Fin 32)), s) :
            word (Fin 64) × mips_state);
        (word_sub v
            (word_mul (w2w (word_extract 31 0 (GPR rs s) : word (Fin 32)))
              (w2w (word_extract 31 0 (GPR rt s) : word (Fin 32)))),
          s);
      write'LO (sw2sw (word_extract 31 0 v : word (Fin 32))) (write'HI (sw2sw (word_extract 63 32 v : word (Fin 32))) s)

/- HOL4: ∀fd fr fs ft.
    dfn'MSUB_D (fd,fr,fs,ft) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR :=
           state.FGR⦇
             fd ↦
               PostOpF64
                 (fp64_sub (Rounding_Mode state)
                    (PostOpF64 (fp64_mul (Rounding_Mode state) (state.FGR fs) (state.FGR ft)) state) (state.FGR fr))
                 state
           ⦈) -/
def dfn'MSUB_D : word (Fin 5) × word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fr, fs, ft) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (PostOpF64
                (fp64_sub (Rounding_Mode state)
                  (PostOpF64 (fp64_mul (Rounding_Mode state) (mips_state.FGR state fs) (mips_state.FGR state ft)) state)
                  (mips_state.FGR state fr))
                state)
              (mips_state.FGR state) }

/- HOL4: ∀fd fr fs ft.
    dfn'MSUB_S (fd,fr,fs,ft) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR :=
           state.FGR⦇
             fd ↦
               sw2sw
                 (PostOpF32
                    (fp32_sub (Rounding_Mode state)
                       (PostOpF32 (fp32_mul (Rounding_Mode state) ((31 >< 0) (state.FGR fs)) ((31 >< 0) (state.FGR ft)))
                          state) ((31 >< 0) (state.FGR fr))) state)
           ⦈) -/
def dfn'MSUB_S : word (Fin 5) × word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fr, fs, ft) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (sw2sw
                (PostOpF32
                  (fp32_sub (Rounding_Mode state)
                    (PostOpF32
                      (fp32_mul (Rounding_Mode state) (word_extract 31 0 (mips_state.FGR state fs))
                        (word_extract 31 0 (mips_state.FGR state ft)))
                      state)
                    (word_extract 31 0 (mips_state.FGR state fr)))
                  state))
              (mips_state.FGR state) }

/- HOL4: ∀rt rd sel.
    dfn'MTC0 (rt,rd,sel) =
    (λstate.
       if state.CP0.Status.CU0 ∨ KernelMode state then write'CPR (GPR rt state,0,rd,sel) state
       else SignalException CpU state) -/
def dfn'MTC0 : word (Fin 5) × word (Fin 5) × word (Fin 3) → mips_state → mips_state
  | (rt, rd, sel) =>
    fun state =>
      if StatusRegister.CU0 (CP0.Status (mips_state.CP0 state)) ∨ KernelMode state then
        write'CPR (GPR rt state, 0, rd, sel) state
      else SignalException ExceptionType.CpU state

/- HOL4: ∀rt fs.
    dfn'MTC1 (rt,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else state with FGR := state.FGR⦇fs ↦ sw2sw ((31 >< 0) (GPR rt state))⦈) -/
def dfn'MTC1 : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rt, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with FGR := UPDATE fs (sw2sw (word_extract 31 0 (GPR rt state) : word (Fin 32))) (mips_state.FGR state) }

/- HOL4: ∀rs. dfn'MTHI rs = (λstate. write'HI (GPR rs state) state) -/
def dfn'MTHI (rs : word (Fin 5)) : mips_state → mips_state := fun state => write'HI (GPR rs state) state

/- HOL4: ∀rs. dfn'MTLO rs = (λstate. write'LO (GPR rs state) state) -/
def dfn'MTLO (rs : word (Fin 5)) : mips_state → mips_state := fun state => write'LO (GPR rs state) state

/- HOL4: ∀rs rt rd.
    dfn'MUL (rs,rt,rd) =
    (λstate.
       (let
          (v,s) =
            (let
               s0 =
                 if NotWordValue (GPR rs state) ∨ NotWordValue (GPR rt state) then
                   SND (raise'exception (UNPREDICTABLE "MUL: NotWordValue") state)
                 else state
             in
               (GPR rs s0,s0))
        in
          write'GPR (sw2sw ((31 >< 0) v * (31 >< 0) (GPR rt s)),rd) s with <|hi := NONE; lo := NONE|>)) -/
def dfn'MUL : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt, rd) =>
    fun state =>
      let (v, s) :=
        let s0 :=
          if NotWordValue (GPR rs state) ∨ NotWordValue (GPR rt state) then
            Prod.snd (raise'exception (exception.UNPREDICTABLE (lit "MUL: NotWordValue")) state : Unit × mips_state)
          else state;
        (GPR rs s0, s0);
      { write'GPR (sw2sw (word_mul (word_extract 31 0 v) (word_extract 31 0 (GPR rt s)) : word (Fin 32)), rd) s with
        lo := none, hi := none }

/- HOL4: ∀rs rt.
    dfn'MULT (rs,rt) =
    (λstate.
       (let
          (v,s) =
            (let
               s0 =
                 if NotWordValue (GPR rs state) ∨ NotWordValue (GPR rt state) then
                   SND (raise'exception (UNPREDICTABLE "MULT: NotWordValue") state)
                 else state
             in
               (GPR rs s0,s0));
          v = sw2sw ((31 >< 0) v) * sw2sw ((31 >< 0) (GPR rt s))
        in
          write'HI (sw2sw ((63 >< 32) v)) (write'LO (sw2sw ((31 >< 0) v)) s))) -/
def dfn'MULT : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt) =>
    fun state =>
      let (v, s) :=
        let s0 :=
          if NotWordValue (GPR rs state) ∨ NotWordValue (GPR rt state) then
            Prod.snd (raise'exception (exception.UNPREDICTABLE (lit "MULT: NotWordValue")) state : Unit × mips_state)
          else state;
        (GPR rs s0, s0);
      let v :=
        (word_mul (sw2sw (word_extract 31 0 v : word (Fin 32))) (sw2sw (word_extract 31 0 (GPR rt s) : word (Fin 32))) :
          word (Fin 64));
      write'HI (sw2sw (word_extract 63 32 v : word (Fin 32))) (write'LO (sw2sw (word_extract 31 0 v : word (Fin 32))) s)

/- HOL4: ∀rs rt.
    dfn'MULTU (rs,rt) =
    (λstate.
       (let
          (v,s) =
            (let
               s0 =
                 if NotWordValue (GPR rs state) ∨ NotWordValue (GPR rt state) then
                   SND (raise'exception (UNPREDICTABLE "MULTU: NotWordValue") state)
                 else state
             in
               (GPR rs s0,s0));
          v = w2w ((31 >< 0) v) * w2w ((31 >< 0) (GPR rt s))
        in
          write'HI (sw2sw ((63 >< 32) v)) (write'LO (sw2sw ((31 >< 0) v)) s))) -/
def dfn'MULTU : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt) =>
    fun state =>
      let (v, s) :=
        let s0 :=
          if NotWordValue (GPR rs state) ∨ NotWordValue (GPR rt state) then
            Prod.snd (raise'exception (exception.UNPREDICTABLE (lit "MULTU: NotWordValue")) state : Unit × mips_state)
          else state;
        (GPR rs s0, s0);
      let v :=
        (word_mul (w2w (word_extract 31 0 v : word (Fin 32))) (w2w (word_extract 31 0 (GPR rt s) : word (Fin 32))) :
          word (Fin 64));
      write'HI (sw2sw (word_extract 63 32 v : word (Fin 32))) (write'LO (sw2sw (word_extract 31 0 v : word (Fin 32))) s)

/- HOL4: ∀fd fs ft.
    dfn'MUL_D (fd,fs,ft) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR := state.FGR⦇fd ↦ PostOpF64 (fp64_mul (Rounding_Mode state) (state.FGR fs) (state.FGR ft)) state⦈) -/
def dfn'MUL_D : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs, ft) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (PostOpF64 (fp64_mul (Rounding_Mode state) (mips_state.FGR state fs) (mips_state.FGR state ft)) state)
              (mips_state.FGR state) }

/- HOL4: ∀fd fs ft.
    dfn'MUL_S (fd,fs,ft) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR :=
           state.FGR⦇
             fd ↦
               sw2sw
                 (PostOpF32 (fp32_mul (Rounding_Mode state) ((31 >< 0) (state.FGR fs)) ((31 >< 0) (state.FGR ft))) state)
           ⦈) -/
def dfn'MUL_S : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs, ft) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (sw2sw
                (PostOpF32
                  (fp32_mul (Rounding_Mode state) (word_extract 31 0 (mips_state.FGR state fs))
                    (word_extract 31 0 (mips_state.FGR state ft)))
                  state))
              (mips_state.FGR state) }

/- HOL4: ∀a. FP64_Neg1985 a = if fp64_isNan a then a else fp64_negate a -/
def FP64_Neg1985 (a : word (Fin 64)) : word (Fin 64) := if fp64_isNan a then a else fp64_negate a

/- HOL4: ∀fd fs.
    dfn'NEG_D (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else if state.fcsr.ABS2008 then state with FGR := state.FGR⦇fd ↦ fp64_negate (state.FGR fs)⦈
       else state with FGR := state.FGR⦇fd ↦ PostOpF64 (FP64_Neg1985 (state.FGR fs)) state⦈) -/
def dfn'NEG_D : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        if FCSR.ABS2008 (mips_state.fcsr state) then
          { state with FGR := UPDATE fd (fp64_negate (mips_state.FGR state fs)) (mips_state.FGR state) }
        else
          { state with
            FGR := UPDATE fd (PostOpF64 (FP64_Neg1985 (mips_state.FGR state fs)) state) (mips_state.FGR state) }

/- HOL4: ∀a. FP32_Neg1985 a = if fp32_isNan a then a else fp32_negate a -/
def FP32_Neg1985 (a : word (Fin 32)) : word (Fin 32) := if fp32_isNan a then a else fp32_negate a

/- HOL4: ∀fd fs.
    dfn'NEG_S (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else if state.fcsr.ABS2008 then state with FGR := state.FGR⦇fd ↦ sw2sw (fp32_negate ((31 >< 0) (state.FGR fs)))⦈
       else state with FGR := state.FGR⦇fd ↦ sw2sw (PostOpF32 (FP32_Neg1985 ((31 >< 0) (state.FGR fs))) state)⦈) -/
def dfn'NEG_S : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        if FCSR.ABS2008 (mips_state.fcsr state) then
          { state with
            FGR := UPDATE fd (sw2sw (fp32_negate (word_extract 31 0 (mips_state.FGR state fs)))) (mips_state.FGR state) }
        else
          { state with
            FGR :=
              UPDATE fd (sw2sw (PostOpF32 (FP32_Neg1985 (word_extract 31 0 (mips_state.FGR state fs))) state))
                (mips_state.FGR state) }

/- HOL4: ∀rs rt rd. dfn'NOR (rs,rt,rd) = (λstate. write'GPR (¬(GPR rs state ‖ GPR rt state),rd) state) -/
def dfn'NOR : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt, rd) => fun state => write'GPR (word_1comp (word_or (GPR rs state) (GPR rt state)), rd) state

/- HOL4: ∀rs rt rd. dfn'OR (rs,rt,rd) = (λstate. write'GPR (GPR rs state ‖ GPR rt state,rd) state) -/
def dfn'OR : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt, rd) => fun state => write'GPR (word_or (GPR rs state) (GPR rt state), rd) state

/- HOL4: ∀rs rt immediate. dfn'ORI (rs,rt,immediate) = (λstate. write'GPR (GPR rs state ‖ w2w immediate,rt) state) -/
def dfn'ORI : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, rt, immediate) => fun state => write'GPR (word_or (GPR rs state) (w2w immediate), rt) state

/- HOL4: ∀rt rd. dfn'RDHWR (rt,rd) = (λstate. SignalException ResI state) -/
def dfn'RDHWR : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rt, rd) => fun state => SignalException ExceptionType.ResI state

/- HOL4: ∀fd fs.
    dfn'ROUND_L_D (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR :=
           state.FGR⦇
             fd ↦
               (case fp64_to_int roundTiesToEven (state.FGR fs) of
                  NONE => 0x7FFFFFFFFFFFFFFFw
                | SOME x => IntToDWordMIPS x)
           ⦈) -/
def dfn'ROUND_L_D : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (match fp64_to_int roundTiesToEven (mips_state.FGR state fs) with
              | none => n2w 9223372036854775807
              | some x => IntToDWordMIPS x)
              (mips_state.FGR state) }

/- HOL4: ∀fd fs.
    dfn'ROUND_L_S (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR :=
           state.FGR⦇
             fd ↦
               (case fp32_to_int roundTiesToEven ((31 >< 0) (state.FGR fs)) of
                  NONE => 0x7FFFFFFFFFFFFFFFw
                | SOME x => IntToDWordMIPS x)
           ⦈) -/
def dfn'ROUND_L_S : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (match fp32_to_int roundTiesToEven (word_extract 31 0 (mips_state.FGR state fs)) with
              | none => n2w 9223372036854775807
              | some x => IntToDWordMIPS x)
              (mips_state.FGR state) }

/- HOL4: ∀fd fs.
    dfn'ROUND_W_D (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR :=
           state.FGR⦇
             fd ↦
               (case fp64_to_int roundTiesToEven (state.FGR fs) of
                  NONE => 0x7FFFFFFFw
                | SOME x => sw2sw (IntToWordMIPS x))
           ⦈) -/
def dfn'ROUND_W_D : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (match fp64_to_int roundTiesToEven (mips_state.FGR state fs) with
              | none => n2w 2147483647
              | some x => sw2sw (IntToWordMIPS x))
              (mips_state.FGR state) }

/- HOL4: ∀fd fs.
    dfn'ROUND_W_S (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR :=
           state.FGR⦇
             fd ↦
               (case fp32_to_int roundTiesToEven ((31 >< 0) (state.FGR fs)) of
                  NONE => 0x7FFFFFFFw
                | SOME x => sw2sw (IntToWordMIPS x))
           ⦈) -/
def dfn'ROUND_W_S : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (match fp32_to_int roundTiesToEven (word_extract 31 0 (mips_state.FGR state fs)) with
              | none => n2w 2147483647
              | some x => sw2sw (IntToWordMIPS x))
              (mips_state.FGR state) }

/- HOL4: ∀state. dfn'ReservedInstruction state = SignalException ResI state -/
def dfn'ReservedInstruction (state : mips_state) : mips_state := SignalException ExceptionType.ResI state

/- HOL4: ∀a MemElem l h.
    WriteData (a,MemElem,l,h) =
    (λstate.
       (let
          a = a && ¬7w
        in
          if BigEndianMem state then
            (let
               s = if l ≤ 7 ∧ 7 ≤ h then state with MEM := state.MEM⦇a ↦ (63 >< 56) MemElem⦈ else state;
               s = if l ≤ 6 ∧ 6 ≤ h then s with MEM := s.MEM⦇a + 1w ↦ (55 >< 48) MemElem⦈ else s;
               s = if l ≤ 5 ∧ 5 ≤ h then s with MEM := s.MEM⦇a + 2w ↦ (47 >< 40) MemElem⦈ else s;
               s = if l ≤ 4 ∧ 4 ≤ h then s with MEM := s.MEM⦇a + 3w ↦ (39 >< 32) MemElem⦈ else s;
               s = if l ≤ 3 ∧ 3 ≤ h then s with MEM := s.MEM⦇a + 4w ↦ (31 >< 24) MemElem⦈ else s;
               s = if l ≤ 2 ∧ 2 ≤ h then s with MEM := s.MEM⦇a + 5w ↦ (23 >< 16) MemElem⦈ else s;
               s = if l ≤ 1 ∧ 1 ≤ h then s with MEM := s.MEM⦇a + 6w ↦ (15 >< 8) MemElem⦈ else s
             in
               if l = 0 then s with MEM := s.MEM⦇a + 7w ↦ (7 >< 0) MemElem⦈ else s)
          else
            (let
               s = if l ≤ 7 ∧ 7 ≤ h then state with MEM := state.MEM⦇a ↦ (7 >< 0) MemElem⦈ else state;
               s = if l ≤ 6 ∧ 6 ≤ h then s with MEM := s.MEM⦇a + 1w ↦ (15 >< 8) MemElem⦈ else s;
               s = if l ≤ 5 ∧ 5 ≤ h then s with MEM := s.MEM⦇a + 2w ↦ (23 >< 16) MemElem⦈ else s;
               s = if l ≤ 4 ∧ 4 ≤ h then s with MEM := s.MEM⦇a + 3w ↦ (31 >< 24) MemElem⦈ else s;
               s = if l ≤ 3 ∧ 3 ≤ h then s with MEM := s.MEM⦇a + 4w ↦ (39 >< 32) MemElem⦈ else s;
               s = if l ≤ 2 ∧ 2 ≤ h then s with MEM := s.MEM⦇a + 5w ↦ (47 >< 40) MemElem⦈ else s;
               s = if l ≤ 1 ∧ 1 ≤ h then s with MEM := s.MEM⦇a + 6w ↦ (55 >< 48) MemElem⦈ else s
             in
               if l = 0 then s with MEM := s.MEM⦇a + 7w ↦ (63 >< 56) MemElem⦈ else s))) -/
def WriteData : word (Fin 64) × word (Fin 64) × Nat × Nat → mips_state → mips_state
  | (a, MemElem, l, h) =>
    fun state =>
      let a := word_and a (word_1comp (n2w 7));
      if BigEndianMem state then
        let s :=
          if l ≤ 7 ∧ 7 ≤ h then { state with MEM := UPDATE a (word_extract 63 56 MemElem) (mips_state.MEM state) }
          else state;
        let s :=
          if l ≤ 6 ∧ 6 ≤ h then
            { s with MEM := UPDATE (word_add a (n2w 1)) (word_extract 55 48 MemElem) (mips_state.MEM s) }
          else s;
        let s :=
          if l ≤ 5 ∧ 5 ≤ h then
            { s with MEM := UPDATE (word_add a (n2w 2)) (word_extract 47 40 MemElem) (mips_state.MEM s) }
          else s;
        let s :=
          if l ≤ 4 ∧ 4 ≤ h then
            { s with MEM := UPDATE (word_add a (n2w 3)) (word_extract 39 32 MemElem) (mips_state.MEM s) }
          else s;
        let s :=
          if l ≤ 3 ∧ 3 ≤ h then
            { s with MEM := UPDATE (word_add a (n2w 4)) (word_extract 31 24 MemElem) (mips_state.MEM s) }
          else s;
        let s :=
          if l ≤ 2 ∧ 2 ≤ h then
            { s with MEM := UPDATE (word_add a (n2w 5)) (word_extract 23 16 MemElem) (mips_state.MEM s) }
          else s;
        let s :=
          if l ≤ 1 ∧ 1 ≤ h then
            { s with MEM := UPDATE (word_add a (n2w 6)) (word_extract 15 8 MemElem) (mips_state.MEM s) }
          else s;
        if l = 0 then { s with MEM := UPDATE (word_add a (n2w 7)) (word_extract 7 0 MemElem) (mips_state.MEM s) } else s
      else
        let s :=
          if l ≤ 7 ∧ 7 ≤ h then { state with MEM := UPDATE a (word_extract 7 0 MemElem) (mips_state.MEM state) }
          else state;
        let s :=
          if l ≤ 6 ∧ 6 ≤ h then
            { s with MEM := UPDATE (word_add a (n2w 1)) (word_extract 15 8 MemElem) (mips_state.MEM s) }
          else s;
        let s :=
          if l ≤ 5 ∧ 5 ≤ h then
            { s with MEM := UPDATE (word_add a (n2w 2)) (word_extract 23 16 MemElem) (mips_state.MEM s) }
          else s;
        let s :=
          if l ≤ 4 ∧ 4 ≤ h then
            { s with MEM := UPDATE (word_add a (n2w 3)) (word_extract 31 24 MemElem) (mips_state.MEM s) }
          else s;
        let s :=
          if l ≤ 3 ∧ 3 ≤ h then
            { s with MEM := UPDATE (word_add a (n2w 4)) (word_extract 39 32 MemElem) (mips_state.MEM s) }
          else s;
        let s :=
          if l ≤ 2 ∧ 2 ≤ h then
            { s with MEM := UPDATE (word_add a (n2w 5)) (word_extract 47 40 MemElem) (mips_state.MEM s) }
          else s;
        let s :=
          if l ≤ 1 ∧ 1 ≤ h then
            { s with MEM := UPDATE (word_add a (n2w 6)) (word_extract 55 48 MemElem) (mips_state.MEM s) }
          else s;
        if l = 0 then { s with MEM := UPDATE (word_add a (n2w 7)) (word_extract 63 56 MemElem) (mips_state.MEM s) } else s

/- HOL4: ∀MemType AccessLength needAlign MemElem vAddr cond.
    StoreMemory (MemType,AccessLength,needAlign,MemElem,vAddr,cond) =
    (λstate.
       if needAlign ∧ ¬Aligned (vAddr,MemType) then
         (F,SignalException AdES (state with CP0 := state.CP0 with BadVAddr := vAddr))
       else
         (let
            (pAddr,_) = AddressTranslation (vAddr,STORE)
          in
            if state.exceptionSignalled then (T,state)
            else
              (let
                 (v,s) = AdjustEndian (MemType,pAddr) state;
                 (v0,s) =
                   if ¬cond then (T,s)
                   else
                     case s.LLbit of
                       NONE => raise'exception (UNPREDICTABLE "conditional store: LLbit not set") s
                     | SOME T =>
                       if s.CP0.LLAddr = v then (T,s)
                       else
                         raise'exception (UNPREDICTABLE "conditional store: address doesn't match previous LL address")
                           s
                     | SOME F => (F,s)
               in
                 (v0,
                  (if v0 then
                     (let
                        b = w2n AccessLength + 1;
                        l = 8 − (b + w2n ((2 >< 0) vAddr))
                      in
                        WriteData (v,MemElem,l,l + b − 1) s)
                   else s) with LLbit := NONE)))) -/
def StoreMemory : word (Fin 3) × word (Fin 3) × Prop × word (Fin 64) × word (Fin 64) × Prop → mips_state → Prop × mips_state
  | (MemType, AccessLength, needAlign, MemElem, vAddr, cond) =>
    fun state =>
      if needAlign ∧ ¬Aligned (vAddr, MemType) then
        (False, SignalException ExceptionType.AdES { state with CP0 := { mips_state.CP0 state with BadVAddr := vAddr } })
      else
        let (pAddr, _) := AddressTranslation (vAddr, LorS.STORE);
        if mips_state.exceptionSignalled state then (True, state)
        else
          let (v, s) := AdjustEndian (MemType, pAddr) state;
          let (v0, s) :=
            if ¬cond then (True, s)
            else
              match mips_state.LLbit s with
              | none => raise'exception (exception.UNPREDICTABLE (lit "conditional store: LLbit not set")) s
              | some v1 =>
                if v1 then
                  if CP0.LLAddr (mips_state.CP0 s) = v then (True, s)
                  else
                    raise'exception
                      (exception.UNPREDICTABLE (lit "conditional store: address doesn't match previous LL address")) s
                else (False, s);
          (v0,
            {
              if v0 then
                let b := w2n AccessLength + (1 : Nat);
                let l := (8 : Nat) - (b + w2n (word_extract 2 0 vAddr : word (Fin 3)));
                WriteData (v, MemElem, l, l + b - (1 : Nat)) s
              else s with
              LLbit := none })

/- HOL4: ∀base rt offset.
    dfn'SB (base,rt,offset) =
    (λstate.
       (let
          v = sw2sw offset + GPR base state
        in
          SND
            (StoreMemory (BYTE,BYTE,F,GPR rt state ≪ (8 * w2n ((2 >< 0) v ⊕ word_replicate 3 (BigEndianCPU state))),v,F)
               state))) -/
def dfn'SB : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (base, rt, offset) =>
    fun state =>
      let v := word_add (sw2sw offset) (GPR base state);
      Prod.snd
        (StoreMemory
          (BYTE, BYTE, False,
            word_lsl (GPR rt state)
              ((8 : Nat) * w2n (word_xor (word_extract 2 0 v) (word_replicate 3 (BigEndianCPU state)) : word (Fin 3))),
            v, False)
          state)

/- HOL4: ∀base rt offset cond.
    storeWord (base,rt,offset,cond) =
    (λstate.
       (let
          v = sw2sw offset + GPR base state
        in
          StoreMemory (WORD,WORD,T,GPR rt state ≪ (8 * w2n ((2 >< 0) v ⊕ BigEndianCPU state @@ 0w)),v,cond) state)) -/
def storeWord : word (Fin 5) × word (Fin 5) × word (Fin 16) × Prop → mips_state → Prop × mips_state
  | (base, rt, offset, cond) =>
    fun state =>
      let v := word_add (sw2sw offset) (GPR base state);
      StoreMemory
        (WORD, WORD, True,
          word_lsl (GPR rt state)
            ((8 : Nat) *
              w2n
                (word_xor (word_extract 2 0 v) (word_concat (BigEndianCPU state) (n2w 0 : word (Fin 2))) : word (Fin 3))),
          v, cond)
        state

/- HOL4: ∀base rt offset.
    dfn'SC (base,rt,offset) =
    (λstate.
       (let (v,s) = storeWord (base,rt,offset,T) state in if ¬s.exceptionSignalled then write'GPR (v2w [v],rt) s else s)) -/
def dfn'SC : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (base, rt, offset) =>
    fun state =>
      let (v, s) := storeWord (base, rt, offset, True) state;
      if ¬mips_state.exceptionSignalled s then write'GPR (v2w [v], rt) s else s

/- HOL4: ∀base rt offset cond.
    storeDoubleword (base,rt,offset,cond) =
    (λstate. StoreMemory (DOUBLEWORD,DOUBLEWORD,T,GPR rt state,sw2sw offset + GPR base state,cond) state) -/
def storeDoubleword : word (Fin 5) × word (Fin 5) × word (Fin 16) × Prop → mips_state → Prop × mips_state
  | (base, rt, offset, cond) =>
    fun state =>
      StoreMemory (DOUBLEWORD, DOUBLEWORD, True, GPR rt state, word_add (sw2sw offset) (GPR base state), cond) state

/- HOL4: ∀base rt offset.
    dfn'SCD (base,rt,offset) =
    (λstate.
       (let
          (v,s) = storeDoubleword (base,rt,offset,T) state
        in
          if ¬s.exceptionSignalled then write'GPR (v2w [v],rt) s else s)) -/
def dfn'SCD : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (base, rt, offset) =>
    fun state =>
      let (v, s) := storeDoubleword (base, rt, offset, True) state;
      if ¬mips_state.exceptionSignalled s then write'GPR (v2w [v], rt) s else s

/- HOL4: ∀base rt offset. dfn'SD (base,rt,offset) = (λstate. SND (storeDoubleword (base,rt,offset,F) state)) -/
def dfn'SD : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (base, rt, offset) => fun state => Prod.snd (storeDoubleword (base, rt, offset, False) state)

/- HOL4: ∀ft offset base.
    dfn'SDC1 (ft,offset,base) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else SND (StoreMemory (DOUBLEWORD,DOUBLEWORD,T,state.FGR ft,sw2sw offset + GPR base state,F) state)) -/
def dfn'SDC1 : word (Fin 5) × word (Fin 16) × word (Fin 5) → mips_state → mips_state
  | (ft, offset, base) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        Prod.snd
          (StoreMemory
            (DOUBLEWORD, DOUBLEWORD, True, mips_state.FGR state ft, word_add (sw2sw offset) (GPR base state), False)
            state)

/- HOL4: ∀base rt offset.
    dfn'SDL (base,rt,offset) =
    (λstate.
       (let
          v = sw2sw offset + GPR base state;
          v0 = (2 >< 0) v ⊕ word_replicate 3 (BigEndianCPU state);
          (v1,s) =
            case v0 of
              0w => (w2w ((63 >< 56) (GPR rt state)),state)
            | 1w => (w2w ((63 >< 48) (GPR rt state)),state)
            | 2w => (w2w ((63 >< 40) (GPR rt state)),state)
            | 3w => (w2w ((63 >< 32) (GPR rt state)),state)
            | 4w => (w2w ((63 >< 24) (GPR rt state)),state)
            | 5w => (w2w ((63 >< 16) (GPR rt state)),state)
            | 6w => (w2w ((63 >< 8) (GPR rt state)),state)
            | 7w => (GPR rt state,state)
            | v => ARB
        in
          SND (StoreMemory (DOUBLEWORD,v0,F,v1,v,F) s))) -/
def dfn'SDL : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (base, rt, offset) =>
    fun state =>
      let v := word_add (sw2sw offset) (GPR base state);
      let v0 := (word_xor (word_extract 2 0 v) (word_replicate 3 (BigEndianCPU state)) : word (Fin 3));
      let (v1, s) :=
        if v0 = n2w 0 then (w2w (word_extract 63 56 (GPR rt state) : word (Fin 8)), state)
        else
          if v0 = n2w 1 then (w2w (word_extract 63 48 (GPR rt state) : word (Fin 16)), state)
          else
            if v0 = n2w 2 then (w2w (word_extract 63 40 (GPR rt state) : word (Fin 24)), state)
            else
              if v0 = n2w 3 then (w2w (word_extract 63 32 (GPR rt state) : word (Fin 32)), state)
              else
                if v0 = n2w 4 then (w2w (word_extract 63 24 (GPR rt state) : word (Fin 40)), state)
                else
                  if v0 = n2w 5 then (w2w (word_extract 63 16 (GPR rt state) : word (Fin 48)), state)
                  else
                    if v0 = n2w 6 then (w2w (word_extract 63 8 (GPR rt state) : word (Fin 56)), state)
                    else if v0 = n2w 7 then (GPR rt state, state) else ARB;
      Prod.snd (StoreMemory (DOUBLEWORD, v0, False, v1, v, False) s)

/- HOL4: ∀base rt offset.
    dfn'SDR (base,rt,offset) =
    (λstate.
       (let
          v = sw2sw offset + GPR base state;
          v0 = (2 >< 0) v ⊕ word_replicate 3 (BigEndianCPU state);
          (v1,s) =
            case v0 of
              0w => (GPR rt state,state)
            | 1w => (w2w ((55 >< 0) (GPR rt state)) ≪ 8,state)
            | 2w => (w2w ((47 >< 0) (GPR rt state)) ≪ 16,state)
            | 3w => (w2w ((39 >< 0) (GPR rt state)) ≪ 24,state)
            | 4w => (w2w ((31 >< 0) (GPR rt state)) ≪ 32,state)
            | 5w => (w2w ((23 >< 0) (GPR rt state)) ≪ 40,state)
            | 6w => (w2w ((15 >< 0) (GPR rt state)) ≪ 48,state)
            | 7w => (w2w ((7 >< 0) (GPR rt state)) ≪ 56,state)
            | v => ARB
        in
          SND (StoreMemory (DOUBLEWORD,DOUBLEWORD − v0,F,v1,v,F) s))) -/
def dfn'SDR : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (base, rt, offset) =>
    fun state =>
      let v := word_add (sw2sw offset) (GPR base state);
      let v0 := (word_xor (word_extract 2 0 v) (word_replicate 3 (BigEndianCPU state)) : word (Fin 3));
      let (v1, s) :=
        if v0 = n2w 0 then (GPR rt state, state)
        else
          if v0 = n2w 1 then (word_lsl (w2w (word_extract 55 0 (GPR rt state) : word (Fin 56))) 8, state)
          else
            if v0 = n2w 2 then (word_lsl (w2w (word_extract 47 0 (GPR rt state) : word (Fin 48))) 16, state)
            else
              if v0 = n2w 3 then (word_lsl (w2w (word_extract 39 0 (GPR rt state) : word (Fin 40))) 24, state)
              else
                if v0 = n2w 4 then (word_lsl (w2w (word_extract 31 0 (GPR rt state) : word (Fin 32))) 32, state)
                else
                  if v0 = n2w 5 then (word_lsl (w2w (word_extract 23 0 (GPR rt state) : word (Fin 24))) 40, state)
                  else
                    if v0 = n2w 6 then (word_lsl (w2w (word_extract 15 0 (GPR rt state) : word (Fin 16))) 48, state)
                    else
                      if v0 = n2w 7 then (word_lsl (w2w (word_extract 7 0 (GPR rt state) : word (Fin 8))) 56, state)
                      else ARB;
      Prod.snd (StoreMemory (DOUBLEWORD, word_sub DOUBLEWORD v0, False, v1, v, False) s)

/- HOL4: ∀fs index base.
    dfn'SDXC1 (fs,index,base) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else SND (StoreMemory (DOUBLEWORD,DOUBLEWORD,T,state.FGR fs,GPR index state + GPR base state,F) state)) -/
def dfn'SDXC1 : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fs, index, base) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        Prod.snd
          (StoreMemory
            (DOUBLEWORD, DOUBLEWORD, True, mips_state.FGR state fs, word_add (GPR index state) (GPR base state), False)
            state)

/- HOL4: ∀base rt offset.
    dfn'SH (base,rt,offset) =
    (λstate.
       (let
          v = sw2sw offset + GPR base state
        in
          SND
            (StoreMemory
               (HALFWORD,HALFWORD,T,GPR rt state ≪ (8 * w2n ((2 >< 0) v ⊕ word_replicate 2 (BigEndianCPU state) @@ 0w)),
                v,F) state))) -/
def dfn'SH : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (base, rt, offset) =>
    fun state =>
      let v := word_add (sw2sw offset) (GPR base state);
      Prod.snd
        (StoreMemory
          (HALFWORD, HALFWORD, True,
            word_lsl (GPR rt state)
              ((8 : Nat) *
                w2n
                  (word_xor (word_extract 2 0 v)
                      (word_concat (word_replicate 2 (BigEndianCPU state) : word (Fin 2)) (n2w 0 : word (Fin 1))) :
                    word (Fin 3))),
            v, False)
          state)

/- HOL4: ∀rt rd sa. dfn'SLL (rt,rd,sa) = (λstate. write'GPR (sw2sw ((31 >< 0) (GPR rt state) ≪ w2n sa),rd) state) -/
def dfn'SLL : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rt, rd, sa) =>
    fun state => write'GPR (sw2sw (word_lsl (word_extract 31 0 (GPR rt state)) (w2n sa) : word (Fin 32)), rd) state

/- HOL4: ∀rs rt rd.
    dfn'SLLV (rs,rt,rd) =
    (λstate. write'GPR (sw2sw ((31 >< 0) (GPR rt state) ≪ w2n ((4 >< 0) (GPR rs state))),rd) state) -/
def dfn'SLLV : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt, rd) =>
    fun state =>
      write'GPR
        (sw2sw
            (word_lsl (word_extract 31 0 (GPR rt state)) (w2n (word_extract 4 0 (GPR rs state) : word (Fin 5))) :
              word (Fin 32)),
          rd)
        state

/- HOL4: ∀rs rt rd. dfn'SLT (rs,rt,rd) = (λstate. write'GPR (v2w [GPR rs state < GPR rt state],rd) state) -/
def dfn'SLT : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt, rd) => fun state => write'GPR (v2w [word_lt (GPR rs state) (GPR rt state)], rd) state

/- HOL4: ∀rs rt immediate. dfn'SLTI (rs,rt,immediate) = (λstate. write'GPR (v2w [GPR rs state < sw2sw immediate],rt) state) -/
def dfn'SLTI : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, rt, immediate) =>
    fun state => write'GPR (v2w [word_lt (GPR rs state) (sw2sw immediate)], rt) state

/- HOL4: ∀rs rt immediate. dfn'SLTIU (rs,rt,immediate) = (λstate. write'GPR (v2w [GPR rs state <₊ sw2sw immediate],rt) state) -/
def dfn'SLTIU : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, rt, immediate) =>
    fun state => write'GPR (v2w [word_lo (GPR rs state) (sw2sw immediate)], rt) state

/- HOL4: ∀rs rt rd. dfn'SLTU (rs,rt,rd) = (λstate. write'GPR (v2w [GPR rs state <₊ GPR rt state],rd) state) -/
def dfn'SLTU : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt, rd) => fun state => write'GPR (v2w [word_lo (GPR rs state) (GPR rt state)], rd) state

/- HOL4: ∀fd fs.
    dfn'SQRT_D (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else state with FGR := state.FGR⦇fd ↦ PostOpF64 (fp64_sqrt (Rounding_Mode state) (state.FGR fs)) state⦈) -/
def dfn'SQRT_D : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd (PostOpF64 (fp64_sqrt (Rounding_Mode state) (mips_state.FGR state fs)) state)
              (mips_state.FGR state) }

/- HOL4: ∀fd fs.
    dfn'SQRT_S (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR := state.FGR⦇fd ↦ sw2sw (PostOpF32 (fp32_sqrt (Rounding_Mode state) ((31 >< 0) (state.FGR fs))) state)⦈) -/
def dfn'SQRT_S : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (sw2sw (PostOpF32 (fp32_sqrt (Rounding_Mode state) (word_extract 31 0 (mips_state.FGR state fs))) state))
              (mips_state.FGR state) }

/- HOL4: ∀rt rd sa.
    dfn'SRA (rt,rd,sa) =
    (λstate.
       (let
          (v,s) =
            (let
               s0 =
                 if NotWordValue (GPR rt state) then SND (raise'exception (UNPREDICTABLE "SRA: NotWordValue") state)
                 else state
             in
               (GPR rt s0,s0))
        in
          write'GPR (sw2sw ((31 >< 0) v ≫ w2n sa),rd) s)) -/
def dfn'SRA : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rt, rd, sa) =>
    fun state =>
      let (v, s) :=
        let s0 :=
          if NotWordValue (GPR rt state) then
            Prod.snd (raise'exception (exception.UNPREDICTABLE (lit "SRA: NotWordValue")) state : Unit × mips_state)
          else state;
        (GPR rt s0, s0);
      write'GPR (sw2sw (word_asr (word_extract 31 0 v) (w2n sa) : word (Fin 32)), rd) s

/- HOL4: ∀rs rt rd.
    dfn'SRAV (rs,rt,rd) =
    (λstate.
       (let
          (v,s) =
            (let
               s0 =
                 if NotWordValue (GPR rt state) then SND (raise'exception (UNPREDICTABLE "SRAV: NotWordValue") state)
                 else state
             in
               (GPR rs s0,s0))
        in
          write'GPR (sw2sw ((31 >< 0) (GPR rt s) ≫ w2n ((4 >< 0) v)),rd) s)) -/
def dfn'SRAV : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt, rd) =>
    fun state =>
      let (v, s) :=
        let s0 :=
          if NotWordValue (GPR rt state) then
            Prod.snd (raise'exception (exception.UNPREDICTABLE (lit "SRAV: NotWordValue")) state : Unit × mips_state)
          else state;
        (GPR rs s0, s0);
      write'GPR
        (sw2sw (word_asr (word_extract 31 0 (GPR rt s)) (w2n (word_extract 4 0 v : word (Fin 5))) : word (Fin 32)), rd) s

/- HOL4: ∀rt rd sa.
    dfn'SRL (rt,rd,sa) =
    (λstate.
       (let
          (v,s) =
            (let
               s0 =
                 if NotWordValue (GPR rt state) then SND (raise'exception (UNPREDICTABLE "SRL: NotWordValue") state)
                 else state
             in
               (GPR rt s0,s0))
        in
          write'GPR (sw2sw ((31 >< 0) v ⋙ w2n sa),rd) s)) -/
def dfn'SRL : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rt, rd, sa) =>
    fun state =>
      let (v, s) :=
        let s0 :=
          if NotWordValue (GPR rt state) then
            Prod.snd (raise'exception (exception.UNPREDICTABLE (lit "SRL: NotWordValue")) state : Unit × mips_state)
          else state;
        (GPR rt s0, s0);
      write'GPR (sw2sw (word_lsr (word_extract 31 0 v) (w2n sa) : word (Fin 32)), rd) s

/- HOL4: ∀rs rt rd.
    dfn'SRLV (rs,rt,rd) =
    (λstate.
       (let
          (v,s) =
            (let
               s0 =
                 if NotWordValue (GPR rt state) then SND (raise'exception (UNPREDICTABLE "SRLV: NotWordValue") state)
                 else state
             in
               (GPR rs s0,s0))
        in
          write'GPR (sw2sw ((31 >< 0) (GPR rt s) ⋙ w2n ((4 >< 0) v)),rd) s)) -/
def dfn'SRLV : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt, rd) =>
    fun state =>
      let (v, s) :=
        let s0 :=
          if NotWordValue (GPR rt state) then
            Prod.snd (raise'exception (exception.UNPREDICTABLE (lit "SRLV: NotWordValue")) state : Unit × mips_state)
          else state;
        (GPR rs s0, s0);
      write'GPR
        (sw2sw (word_lsr (word_extract 31 0 (GPR rt s)) (w2n (word_extract 4 0 v : word (Fin 5))) : word (Fin 32)), rd) s

/- HOL4: ∀rs rt rd.
    dfn'SUB (rs,rt,rd) =
    (λstate.
       (let
          (v,s) =
            (let
               s0 =
                 if NotWordValue (GPR rs state) ∨ NotWordValue (GPR rt state) then
                   SND (raise'exception (UNPREDICTABLE "SUB: NotWordValue") state)
                 else state
             in
               (GPR rs s0,s0));
          v = (32 >< 0) v − (32 >< 0) (GPR rt s)
        in
          if word_bit 32 v ⇎ word_bit 31 v then SignalException Ov s else write'GPR (sw2sw ((31 >< 0) v),rd) s)) -/
def dfn'SUB : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt, rd) =>
    fun state =>
      let (v, s) :=
        let s0 :=
          if NotWordValue (GPR rs state) ∨ NotWordValue (GPR rt state) then
            Prod.snd (raise'exception (exception.UNPREDICTABLE (lit "SUB: NotWordValue")) state : Unit × mips_state)
          else state;
        (GPR rs s0, s0);
      let v := (word_sub (word_extract 32 0 v) (word_extract 32 0 (GPR rt s)) : word (Fin 33));
      if ¬word_bit 32 v = word_bit 31 v then SignalException ExceptionType.Ov s
      else write'GPR (sw2sw (word_extract 31 0 v : word (Fin 32)), rd) s

/- HOL4: ∀rs rt rd.
    dfn'SUBU (rs,rt,rd) =
    (λstate.
       (let
          (v,s) =
            (let
               s0 =
                 if NotWordValue (GPR rs state) ∨ NotWordValue (GPR rt state) then
                   SND (raise'exception (UNPREDICTABLE "SUBU: NotWordValue") state)
                 else state
             in
               (GPR rs s0,s0))
        in
          write'GPR (sw2sw ((31 >< 0) v − (31 >< 0) (GPR rt s)),rd) s)) -/
def dfn'SUBU : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt, rd) =>
    fun state =>
      let (v, s) :=
        let s0 :=
          if NotWordValue (GPR rs state) ∨ NotWordValue (GPR rt state) then
            Prod.snd (raise'exception (exception.UNPREDICTABLE (lit "SUBU: NotWordValue")) state : Unit × mips_state)
          else state;
        (GPR rs s0, s0);
      write'GPR (sw2sw (word_sub (word_extract 31 0 v) (word_extract 31 0 (GPR rt s)) : word (Fin 32)), rd) s

/- HOL4: ∀fd fs ft.
    dfn'SUB_D (fd,fs,ft) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR := state.FGR⦇fd ↦ PostOpF64 (fp64_sub (Rounding_Mode state) (state.FGR fs) (state.FGR ft)) state⦈) -/
def dfn'SUB_D : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs, ft) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (PostOpF64 (fp64_sub (Rounding_Mode state) (mips_state.FGR state fs) (mips_state.FGR state ft)) state)
              (mips_state.FGR state) }

/- HOL4: ∀fd fs ft.
    dfn'SUB_S (fd,fs,ft) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR :=
           state.FGR⦇
             fd ↦
               sw2sw
                 (PostOpF32 (fp32_sub (Rounding_Mode state) ((31 >< 0) (state.FGR fs)) ((31 >< 0) (state.FGR ft))) state)
           ⦈) -/
def dfn'SUB_S : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs, ft) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (sw2sw
                (PostOpF32
                  (fp32_sub (Rounding_Mode state) (word_extract 31 0 (mips_state.FGR state fs))
                    (word_extract 31 0 (mips_state.FGR state ft)))
                  state))
              (mips_state.FGR state) }

/- HOL4: ∀base rt offset. dfn'SW (base,rt,offset) = (λstate. SND (storeWord (base,rt,offset,F) state)) -/
def dfn'SW : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (base, rt, offset) => fun state => Prod.snd (storeWord (base, rt, offset, False) state)

/- HOL4: ∀ft offset base.
    dfn'SWC1 (ft,offset,base) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         (let
            v = sw2sw offset + GPR base state
          in
            SND (StoreMemory (WORD,WORD,T,state.FGR ft ≪ (8 * w2n ((2 >< 0) v ⊕ BigEndianCPU state @@ 0w)),v,F) state))) -/
def dfn'SWC1 : word (Fin 5) × word (Fin 16) × word (Fin 5) → mips_state → mips_state
  | (ft, offset, base) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        let v := word_add (sw2sw offset) (GPR base state);
        Prod.snd
          (StoreMemory
            (WORD, WORD, True,
              word_lsl (mips_state.FGR state ft)
                ((8 : Nat) *
                  w2n
                    (word_xor (word_extract 2 0 v) (word_concat (BigEndianCPU state) (n2w 0 : word (Fin 2))) :
                      word (Fin 3))),
              v, False)
            state)

/- HOL4: ∀base rt offset.
    dfn'SWL (base,rt,offset) =
    (λstate.
       (let
          v = sw2sw offset + GPR base state;
          v0 = (1 >< 0) v ⊕ word_replicate 2 (BigEndianCPU state);
          (v2,s0) =
            case v0 of
              0w => (w2w ((31 >< 24) (GPR rt state)),state)
            | 1w => (w2w ((31 >< 16) (GPR rt state)),state)
            | 2w => (w2w ((31 >< 8) (GPR rt state)),state)
            | 3w => (w2w ((31 >< 0) (GPR rt state)),state)
            | v => ARB
        in
          SND (StoreMemory (WORD,w2w v0,F,if (2 >< 2) v ⊕ BigEndianCPU state = 1w then v2 ≪ 32 else v2,v,F) s0))) -/
def dfn'SWL : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (base, rt, offset) =>
    fun state =>
      let v := word_add (sw2sw offset) (GPR base state);
      let v0 := (word_xor (word_extract 1 0 v) (word_replicate 2 (BigEndianCPU state)) : word (Fin 2));
      let (v2, s0) :=
        (if v0 = n2w 0 then (w2w (word_extract 31 24 (GPR rt state) : word (Fin 8)), state)
          else
            if v0 = n2w 1 then (w2w (word_extract 31 16 (GPR rt state) : word (Fin 16)), state)
            else
              if v0 = n2w 2 then (w2w (word_extract 31 8 (GPR rt state) : word (Fin 24)), state)
              else if v0 = n2w 3 then (w2w (word_extract 31 0 (GPR rt state) : word (Fin 32)), state) else ARB :
          word (Fin 64) × mips_state);
      Prod.snd
        (StoreMemory
          (WORD, w2w v0, False, if word_xor (word_extract 2 2 v) (BigEndianCPU state) = n2w 1 then word_lsl v2 32 else v2,
            v, False)
          s0)

/- HOL4: ∀base rt offset.
    dfn'SWR (base,rt,offset) =
    (λstate.
       (let
          v = sw2sw offset + GPR base state;
          v0 = (1 >< 0) v ⊕ word_replicate 2 (BigEndianCPU state);
          (v1,s) =
            case ((2 >< 2) v ⊕ BigEndianCPU state,v0) of
              (0w,0w) => (w2w ((31 >< 0) (GPR rt state)),state)
            | (0w,1w) => (w2w ((23 >< 0) (GPR rt state)) ≪ 8,state)
            | (0w,2w) => (w2w ((15 >< 0) (GPR rt state)) ≪ 16,state)
            | (0w,3w) => (w2w ((7 >< 0) (GPR rt state)) ≪ 24,state)
            | (0w,v6) => ARB
            | (1w,0w) => (w2w ((31 >< 0) (GPR rt state)) ≪ 32,state)
            | (1w,1w) => (w2w ((23 >< 0) (GPR rt state)) ≪ 40,state)
            | (1w,2w) => (w2w ((15 >< 0) (GPR rt state)) ≪ 48,state)
            | (1w,3w) => (w2w ((7 >< 0) (GPR rt state)) ≪ 56,state)
            | (1w,v13) => ARB
            | (v2,v1) => ARB
        in
          SND (StoreMemory (WORD,WORD − w2w v0,F,v1,v,F) s))) -/
def dfn'SWR : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (base, rt, offset) =>
    fun state =>
      let v := word_add (sw2sw offset) (GPR base state);
      let v0 := (word_xor (word_extract 1 0 v) (word_replicate 2 (BigEndianCPU state)) : word (Fin 2));
      let (v1, s) :=
        match (word_xor (word_extract 2 2 v) (BigEndianCPU state), v0) with
        | (v, v1) =>
          (if v = n2w 0 then
              if v1 = n2w 0 then (w2w (word_extract 31 0 (GPR rt state) : word (Fin 32)), state)
              else
                if v1 = n2w 1 then (word_lsl (w2w (word_extract 23 0 (GPR rt state) : word (Fin 24))) 8, state)
                else
                  if v1 = n2w 2 then (word_lsl (w2w (word_extract 15 0 (GPR rt state) : word (Fin 16))) 16, state)
                  else
                    if v1 = n2w 3 then (word_lsl (w2w (word_extract 7 0 (GPR rt state) : word (Fin 8))) 24, state)
                    else ARB
            else
              if v = n2w 1 then
                if v1 = n2w 0 then (word_lsl (w2w (word_extract 31 0 (GPR rt state) : word (Fin 32))) 32, state)
                else
                  if v1 = n2w 1 then (word_lsl (w2w (word_extract 23 0 (GPR rt state) : word (Fin 24))) 40, state)
                  else
                    if v1 = n2w 2 then (word_lsl (w2w (word_extract 15 0 (GPR rt state) : word (Fin 16))) 48, state)
                    else
                      if v1 = n2w 3 then (word_lsl (w2w (word_extract 7 0 (GPR rt state) : word (Fin 8))) 56, state)
                      else ARB
              else ARB :
            word (Fin 64) × mips_state);
      Prod.snd (StoreMemory (WORD, word_sub WORD (w2w v0), False, v1, v, False) s)

/- HOL4: ∀ft index base.
    dfn'SWXC1 (ft,index,base) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         (let
            v = GPR index state + GPR base state
          in
            SND (StoreMemory (WORD,WORD,T,state.FGR ft ≪ (8 * w2n ((2 >< 0) v ⊕ BigEndianCPU state @@ 0w)),v,F) state))) -/
def dfn'SWXC1 : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (ft, index, base) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        let v := word_add (GPR index state) (GPR base state);
        Prod.snd
          (StoreMemory
            (WORD, WORD, True,
              word_lsl (mips_state.FGR state ft)
                ((8 : Nat) *
                  w2n
                    (word_xor (word_extract 2 0 v) (word_concat (BigEndianCPU state) (n2w 0 : word (Fin 2))) :
                      word (Fin 3))),
              v, False)
            state)

/- HOL4: ∀state. dfn'SYSCALL state = SignalException Sys state -/
def dfn'SYSCALL (state : mips_state) : mips_state := SignalException ExceptionType.Sys state

/- HOL4: ∀rs rt. dfn'TEQ (rs,rt) = (λstate. if GPR rs state = GPR rt state then SignalException Tr state else state) -/
def dfn'TEQ : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt) =>
    fun state => if GPR rs state = GPR rt state then SignalException ExceptionType.Tr state else state

/- HOL4: ∀rs immediate.
    dfn'TEQI (rs,immediate) = (λstate. if GPR rs state = sw2sw immediate then SignalException Tr state else state) -/
def dfn'TEQI : word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, immediate) =>
    fun state => if GPR rs state = sw2sw immediate then SignalException ExceptionType.Tr state else state

/- HOL4: ∀rs rt. dfn'TGE (rs,rt) = (λstate. if GPR rs state ≥ GPR rt state then SignalException Tr state else state) -/
def dfn'TGE : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt) =>
    fun state => if word_ge (GPR rs state) (GPR rt state) then SignalException ExceptionType.Tr state else state

/- HOL4: ∀rs immediate.
    dfn'TGEI (rs,immediate) = (λstate. if GPR rs state ≥ sw2sw immediate then SignalException Tr state else state) -/
def dfn'TGEI : word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, immediate) =>
    fun state => if word_ge (GPR rs state) (sw2sw immediate) then SignalException ExceptionType.Tr state else state

/- HOL4: ∀rs immediate.
    dfn'TGEIU (rs,immediate) = (λstate. if GPR rs state ≥₊ sw2sw immediate then SignalException Tr state else state) -/
def dfn'TGEIU : word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, immediate) =>
    fun state => if word_hs (GPR rs state) (sw2sw immediate) then SignalException ExceptionType.Tr state else state

/- HOL4: ∀rs rt. dfn'TGEU (rs,rt) = (λstate. if GPR rs state ≥₊ GPR rt state then SignalException Tr state else state) -/
def dfn'TGEU : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt) =>
    fun state => if word_hs (GPR rs state) (GPR rt state) then SignalException ExceptionType.Tr state else state

/- HOL4: ∀state. dfn'TLBP state = SignalException ResI state -/
def dfn'TLBP (state : mips_state) : mips_state := SignalException ExceptionType.ResI state

/- HOL4: ∀state. dfn'TLBR state = SignalException ResI state -/
def dfn'TLBR (state : mips_state) : mips_state := SignalException ExceptionType.ResI state

/- HOL4: ∀state. dfn'TLBWI state = SignalException ResI state -/
def dfn'TLBWI (state : mips_state) : mips_state := SignalException ExceptionType.ResI state

/- HOL4: ∀state. dfn'TLBWR state = SignalException ResI state -/
def dfn'TLBWR (state : mips_state) : mips_state := SignalException ExceptionType.ResI state

/- HOL4: ∀rs rt. dfn'TLT (rs,rt) = (λstate. if GPR rs state < GPR rt state then SignalException Tr state else state) -/
def dfn'TLT : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt) =>
    fun state => if word_lt (GPR rs state) (GPR rt state) then SignalException ExceptionType.Tr state else state

/- HOL4: ∀rs immediate.
    dfn'TLTI (rs,immediate) = (λstate. if GPR rs state < sw2sw immediate then SignalException Tr state else state) -/
def dfn'TLTI : word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, immediate) =>
    fun state => if word_lt (GPR rs state) (sw2sw immediate) then SignalException ExceptionType.Tr state else state

/- HOL4: ∀rs immediate.
    dfn'TLTIU (rs,immediate) = (λstate. if GPR rs state <₊ sw2sw immediate then SignalException Tr state else state) -/
def dfn'TLTIU : word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, immediate) =>
    fun state => if word_lo (GPR rs state) (sw2sw immediate) then SignalException ExceptionType.Tr state else state

/- HOL4: ∀rs rt. dfn'TLTU (rs,rt) = (λstate. if GPR rs state <₊ GPR rt state then SignalException Tr state else state) -/
def dfn'TLTU : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt) =>
    fun state => if word_lo (GPR rs state) (GPR rt state) then SignalException ExceptionType.Tr state else state

/- HOL4: ∀rs rt. dfn'TNE (rs,rt) = (λstate. if GPR rs state ≠ GPR rt state then SignalException Tr state else state) -/
def dfn'TNE : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt) =>
    fun state => if ¬GPR rs state = GPR rt state then SignalException ExceptionType.Tr state else state

/- HOL4: ∀rs immediate.
    dfn'TNEI (rs,immediate) = (λstate. if GPR rs state ≠ sw2sw immediate then SignalException Tr state else state) -/
def dfn'TNEI : word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, immediate) =>
    fun state => if ¬GPR rs state = sw2sw immediate then SignalException ExceptionType.Tr state else state

/- HOL4: ∀fd fs.
    dfn'TRUNC_L_D (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR :=
           state.FGR⦇
             fd ↦
               (case fp64_to_int roundTowardZero (state.FGR fs) of
                  NONE => 0x7FFFFFFFFFFFFFFFw
                | SOME x => IntToDWordMIPS x)
           ⦈) -/
def dfn'TRUNC_L_D : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (match fp64_to_int roundTowardZero (mips_state.FGR state fs) with
              | none => n2w 9223372036854775807
              | some x => IntToDWordMIPS x)
              (mips_state.FGR state) }

/- HOL4: ∀fd fs.
    dfn'TRUNC_L_S (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR :=
           state.FGR⦇
             fd ↦
               (case fp32_to_int roundTowardZero ((31 >< 0) (state.FGR fs)) of
                  NONE => 0x7FFFFFFFFFFFFFFFw
                | SOME x => IntToDWordMIPS x)
           ⦈) -/
def dfn'TRUNC_L_S : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (match fp32_to_int roundTowardZero (word_extract 31 0 (mips_state.FGR state fs)) with
              | none => n2w 9223372036854775807
              | some x => IntToDWordMIPS x)
              (mips_state.FGR state) }

/- HOL4: ∀fd fs.
    dfn'TRUNC_W_D (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR :=
           state.FGR⦇
             fd ↦
               (case fp64_to_int roundTowardZero (state.FGR fs) of
                  NONE => 0x7FFFFFFFw
                | SOME x => sw2sw (IntToWordMIPS x))
           ⦈) -/
def dfn'TRUNC_W_D : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (match fp64_to_int roundTowardZero (mips_state.FGR state fs) with
              | none => n2w 2147483647
              | some x => sw2sw (IntToWordMIPS x))
              (mips_state.FGR state) }

/- HOL4: ∀fd fs.
    dfn'TRUNC_W_S (fd,fs) =
    (λstate.
       if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state
       else
         state with
         FGR :=
           state.FGR⦇
             fd ↦
               (case fp32_to_int roundTowardZero ((31 >< 0) (state.FGR fs)) of
                  NONE => 0x7FFFFFFFw
                | SOME x => sw2sw (IntToWordMIPS x))
           ⦈) -/
def dfn'TRUNC_W_S : word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (fd, fs) =>
    fun state =>
      if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
      else
        { state with
          FGR :=
            UPDATE fd
              (match fp32_to_int roundTowardZero (word_extract 31 0 (mips_state.FGR state fs)) with
              | none => n2w 2147483647
              | some x => sw2sw (IntToWordMIPS x))
              (mips_state.FGR state) }

/- HOL4: ∀state.
    dfn'UnknownFPInstruction state =
    if ¬state.CP0.Status.CU1 then SignalCP1UnusableException state else SignalException ResI state -/
def dfn'UnknownFPInstruction (state : mips_state) : mips_state :=
  if ¬StatusRegister.CU1 (CP0.Status (mips_state.CP0 state)) then SignalCP1UnusableException state
  else SignalException ExceptionType.ResI state

/- HOL4: ∀state. dfn'Unpredictable state = SND (raise'exception (UNPREDICTABLE "Unpredictable instruction") state) -/
def dfn'Unpredictable (state : mips_state) : mips_state :=
  Prod.snd (raise'exception (exception.UNPREDICTABLE (lit "Unpredictable instruction")) state : Unit × mips_state)

/- HOL4: ∀rs rt rd. dfn'XOR (rs,rt,rd) = (λstate. write'GPR (GPR rs state ⊕ GPR rt state,rd) state) -/
def dfn'XOR : word (Fin 5) × word (Fin 5) × word (Fin 5) → mips_state → mips_state
  | (rs, rt, rd) => fun state => write'GPR (word_xor (GPR rs state) (GPR rt state), rd) state

/- HOL4: ∀rs rt immediate. dfn'XORI (rs,rt,immediate) = (λstate. write'GPR (GPR rs state ⊕ w2w immediate,rt) state) -/
def dfn'XORI : word (Fin 5) × word (Fin 5) × word (Fin 16) → mips_state → mips_state
  | (rs, rt, immediate) => fun state => write'GPR (word_xor (GPR rs state) (w2w immediate), rt) state

/- HOL4: ∀v0.
    Run v0 =
    (λstate.
       case v0 of
         ArithI (ADDI v2) => dfn'ADDI v2 state
       | ArithI (ADDIU v3) => dfn'ADDIU v3 state
       | ArithI (ANDI v4) => dfn'ANDI v4 state
       | ArithI (DADDI v5) => dfn'DADDI v5 state
       | ArithI (DADDIU v6) => dfn'DADDIU v6 state
       | ArithI (LUI v7) => dfn'LUI v7 state
       | ArithI (ORI v8) => dfn'ORI v8 state
       | ArithI (SLTI v9) => dfn'SLTI v9 state
       | ArithI (SLTIU v10) => dfn'SLTIU v10 state
       | ArithI (XORI v11) => dfn'XORI v11 state
       | ArithR (ADD v13) => dfn'ADD v13 state
       | ArithR (ADDU v14) => dfn'ADDU v14 state
       | ArithR (AND v15) => dfn'AND v15 state
       | ArithR (DADD v16) => dfn'DADD v16 state
       | ArithR (DADDU v17) => dfn'DADDU v17 state
       | ArithR (DSUB v18) => dfn'DSUB v18 state
       | ArithR (DSUBU v19) => dfn'DSUBU v19 state
       | ArithR (MOVN v20) => dfn'MOVN v20 state
       | ArithR (MOVZ v21) => dfn'MOVZ v21 state
       | ArithR (NOR v22) => dfn'NOR v22 state
       | ArithR (OR v23) => dfn'OR v23 state
       | ArithR (SLT v24) => dfn'SLT v24 state
       | ArithR (SLTU v25) => dfn'SLTU v25 state
       | ArithR (SUB v26) => dfn'SUB v26 state
       | ArithR (SUBU v27) => dfn'SUBU v27 state
       | ArithR (XOR v28) => dfn'XOR v28 state
       | BREAK => dfn'BREAK state
       | Branch (BEQ v30) => dfn'BEQ v30 state
       | Branch (BEQL v31) => dfn'BEQL v31 state
       | Branch (BGEZ v32) => dfn'BGEZ v32 state
       | Branch (BGEZAL v33) => dfn'BGEZAL v33 state
       | Branch (BGEZALL v34) => dfn'BGEZALL v34 state
       | Branch (BGEZL v35) => dfn'BGEZL v35 state
       | Branch (BGTZ v36) => dfn'BGTZ v36 state
       | Branch (BGTZL v37) => dfn'BGTZL v37 state
       | Branch (BLEZ v38) => dfn'BLEZ v38 state
       | Branch (BLEZL v39) => dfn'BLEZL v39 state
       | Branch (BLTZ v40) => dfn'BLTZ v40 state
       | Branch (BLTZAL v41) => dfn'BLTZAL v41 state
       | Branch (BLTZALL v42) => dfn'BLTZALL v42 state
       | Branch (BLTZL v43) => dfn'BLTZL v43 state
       | Branch (BNE v44) => dfn'BNE v44 state
       | Branch (BNEL v45) => dfn'BNEL v45 state
       | Branch (J v46) => dfn'J v46 state
       | Branch (JAL v47) => dfn'JAL v47 state
       | Branch (JALR v48) => dfn'JALR v48 state
       | Branch (JR v49) => dfn'JR v49 state
       | CACHE v204 => dfn'CACHE v204 state
       | COP1 (ABS_D v51) => dfn'ABS_D v51 state
       | COP1 (ABS_S v52) => dfn'ABS_S v52 state
       | COP1 (ADD_D v53) => dfn'ADD_D v53 state
       | COP1 (ADD_S v54) => dfn'ADD_S v54 state
       | COP1 (BC1F v55) => dfn'BC1F v55 state
       | COP1 (BC1FL v56) => dfn'BC1FL v56 state
       | COP1 (BC1T v57) => dfn'BC1T v57 state
       | COP1 (BC1TL v58) => dfn'BC1TL v58 state
       | COP1 (CEIL_L_D v59) => dfn'CEIL_L_D v59 state
       | COP1 (CEIL_L_S v60) => dfn'CEIL_L_S v60 state
       | COP1 (CEIL_W_D v61) => dfn'CEIL_W_D v61 state
       | COP1 (CEIL_W_S v62) => dfn'CEIL_W_S v62 state
       | COP1 (CFC1 v63) => dfn'CFC1 v63 state
       | COP1 (CTC1 v64) => dfn'CTC1 v64 state
       | COP1 (CVT_D_L v65) => dfn'CVT_D_L v65 state
       | COP1 (CVT_D_S v66) => dfn'CVT_D_S v66 state
       | COP1 (CVT_D_W v67) => dfn'CVT_D_W v67 state
       | COP1 (CVT_L_D v68) => dfn'CVT_L_D v68 state
       | COP1 (CVT_L_S v69) => dfn'CVT_L_S v69 state
       | COP1 (CVT_S_D v70) => dfn'CVT_S_D v70 state
       | COP1 (CVT_S_L v71) => dfn'CVT_S_L v71 state
       | COP1 (CVT_S_W v72) => dfn'CVT_S_W v72 state
       | COP1 (CVT_W_D v73) => dfn'CVT_W_D v73 state
       | COP1 (CVT_W_S v74) => dfn'CVT_W_S v74 state
       | COP1 (C_cond_D v75) => dfn'C_cond_D v75 state
       | COP1 (C_cond_S v76) => dfn'C_cond_S v76 state
       | COP1 (DIV_D v77) => dfn'DIV_D v77 state
       | COP1 (DIV_S v78) => dfn'DIV_S v78 state
       | COP1 (DMFC1 v79) => dfn'DMFC1 v79 state
       | COP1 (DMTC1 v80) => dfn'DMTC1 v80 state
       | COP1 (FLOOR_L_D v81) => dfn'FLOOR_L_D v81 state
       | COP1 (FLOOR_L_S v82) => dfn'FLOOR_L_S v82 state
       | COP1 (FLOOR_W_D v83) => dfn'FLOOR_W_D v83 state
       | COP1 (FLOOR_W_S v84) => dfn'FLOOR_W_S v84 state
       | COP1 (LDC1 v85) => dfn'LDC1 v85 state
       | COP1 (LDXC1 v86) => dfn'LDXC1 v86 state
       | COP1 (LWC1 v87) => dfn'LWC1 v87 state
       | COP1 (LWXC1 v88) => dfn'LWXC1 v88 state
       | COP1 (MADD_D v89) => dfn'MADD_D v89 state
       | COP1 (MADD_S v90) => dfn'MADD_S v90 state
       | COP1 (MFC1 v91) => dfn'MFC1 v91 state
       | COP1 (MOVF v92) => dfn'MOVF v92 state
       | COP1 (MOVF_D v93) => dfn'MOVF_D v93 state
       | COP1 (MOVF_S v94) => dfn'MOVF_S v94 state
       | COP1 (MOVN_D v95) => dfn'MOVN_D v95 state
       | COP1 (MOVN_S v96) => dfn'MOVN_S v96 state
       | COP1 (MOVT v97) => dfn'MOVT v97 state
       | COP1 (MOVT_D v98) => dfn'MOVT_D v98 state
       | COP1 (MOVT_S v99) => dfn'MOVT_S v99 state
       | COP1 (MOVZ_D v100) => dfn'MOVZ_D v100 state
       | COP1 (MOVZ_S v101) => dfn'MOVZ_S v101 state
       | COP1 (MOV_D v102) => dfn'MOV_D v102 state
       | COP1 (MOV_S v103) => dfn'MOV_S v103 state
       | COP1 (MSUB_D v104) => dfn'MSUB_D v104 state
       | COP1 (MSUB_S v105) => dfn'MSUB_S v105 state
       | COP1 (MTC1 v106) => dfn'MTC1 v106 state
       | COP1 (MUL_D v107) => dfn'MUL_D v107 state
       | COP1 (MUL_S v108) => dfn'MUL_S v108 state
       | COP1 (NEG_D v109) => dfn'NEG_D v109 state
       | COP1 (NEG_S v110) => dfn'NEG_S v110 state
       | COP1 (ROUND_L_D v111) => dfn'ROUND_L_D v111 state
       | COP1 (ROUND_L_S v112) => dfn'ROUND_L_S v112 state
       | COP1 (ROUND_W_D v113) => dfn'ROUND_W_D v113 state
       | COP1 (ROUND_W_S v114) => dfn'ROUND_W_S v114 state
       | COP1 (SDC1 v115) => dfn'SDC1 v115 state
       | COP1 (SDXC1 v116) => dfn'SDXC1 v116 state
       | COP1 (SQRT_D v117) => dfn'SQRT_D v117 state
       | COP1 (SQRT_S v118) => dfn'SQRT_S v118 state
       | COP1 (SUB_D v119) => dfn'SUB_D v119 state
       | COP1 (SUB_S v120) => dfn'SUB_S v120 state
       | COP1 (SWC1 v121) => dfn'SWC1 v121 state
       | COP1 (SWXC1 v122) => dfn'SWXC1 v122 state
       | COP1 (TRUNC_L_D v123) => dfn'TRUNC_L_D v123 state
       | COP1 (TRUNC_L_S v124) => dfn'TRUNC_L_S v124 state
       | COP1 (TRUNC_W_D v125) => dfn'TRUNC_W_D v125 state
       | COP1 (TRUNC_W_S v126) => dfn'TRUNC_W_S v126 state
       | COP1 UnknownFPInstruction => dfn'UnknownFPInstruction state
       | CP (DMFC0 v128) => dfn'DMFC0 v128 state
       | CP (DMTC0 v129) => dfn'DMTC0 v129 state
       | CP (MFC0 v130) => dfn'MFC0 v130 state
       | CP (MTC0 v131) => dfn'MTC0 v131 state
       | ERET => dfn'ERET state
       | Load (LB v133) => dfn'LB v133 state
       | Load (LBU v134) => dfn'LBU v134 state
       | Load (LD v135) => dfn'LD v135 state
       | Load (LDL v136) => dfn'LDL v136 state
       | Load (LDR v137) => dfn'LDR v137 state
       | Load (LH v138) => dfn'LH v138 state
       | Load (LHU v139) => dfn'LHU v139 state
       | Load (LL v140) => dfn'LL v140 state
       | Load (LLD v141) => dfn'LLD v141 state
       | Load (LW v142) => dfn'LW v142 state
       | Load (LWL v143) => dfn'LWL v143 state
       | Load (LWR v144) => dfn'LWR v144 state
       | Load (LWU v145) => dfn'LWU v145 state
       | MultDiv (DDIV v147) => dfn'DDIV v147 state
       | MultDiv (DDIVU v148) => dfn'DDIVU v148 state
       | MultDiv ($DIV v149) => dfn'DIV v149 state
       | MultDiv (DIVU v150) => dfn'DIVU v150 state
       | MultDiv (DMULT v151) => dfn'DMULT v151 state
       | MultDiv (DMULTU v152) => dfn'DMULTU v152 state
       | MultDiv (MADD v153) => dfn'MADD v153 state
       | MultDiv (MADDU v154) => dfn'MADDU v154 state
       | MultDiv (MFHI v155) => dfn'MFHI v155 state
       | MultDiv (MFLO v156) => dfn'MFLO v156 state
       | MultDiv (MSUB v157) => dfn'MSUB v157 state
       | MultDiv (MSUBU v158) => dfn'MSUBU v158 state
       | MultDiv (MTHI v159) => dfn'MTHI v159 state
       | MultDiv (MTLO v160) => dfn'MTLO v160 state
       | MultDiv (MUL v161) => dfn'MUL v161 state
       | MultDiv (MULT v162) => dfn'MULT v162 state
       | MultDiv (MULTU v163) => dfn'MULTU v163 state
       | RDHWR v205 => dfn'RDHWR v205 state
       | ReservedInstruction => dfn'ReservedInstruction state
       | SYNC v206 => state
       | SYSCALL => dfn'SYSCALL state
       | Shift (DSLL v165) => dfn'DSLL v165 state
       | Shift (DSLL32 v166) => dfn'DSLL32 v166 state
       | Shift (DSLLV v167) => dfn'DSLLV v167 state
       | Shift (DSRA v168) => dfn'DSRA v168 state
       | Shift (DSRA32 v169) => dfn'DSRA32 v169 state
       | Shift (DSRAV v170) => dfn'DSRAV v170 state
       | Shift (DSRL v171) => dfn'DSRL v171 state
       | Shift (DSRL32 v172) => dfn'DSRL32 v172 state
       | Shift (DSRLV v173) => dfn'DSRLV v173 state
       | Shift (SLL v174) => dfn'SLL v174 state
       | Shift (SLLV v175) => dfn'SLLV v175 state
       | Shift (SRA v176) => dfn'SRA v176 state
       | Shift (SRAV v177) => dfn'SRAV v177 state
       | Shift (SRL v178) => dfn'SRL v178 state
       | Shift (SRLV v179) => dfn'SRLV v179 state
       | Store (SB v181) => dfn'SB v181 state
       | Store (SC v182) => dfn'SC v182 state
       | Store (SCD v183) => dfn'SCD v183 state
       | Store (SD v184) => dfn'SD v184 state
       | Store (SDL v185) => dfn'SDL v185 state
       | Store (SDR v186) => dfn'SDR v186 state
       | Store (SH v187) => dfn'SH v187 state
       | Store (SW v188) => dfn'SW v188 state
       | Store (SWL v189) => dfn'SWL v189 state
       | Store (SWR v190) => dfn'SWR v190 state
       | TLBP => dfn'TLBP state
       | TLBR => dfn'TLBR state
       | TLBWI => dfn'TLBWI state
       | TLBWR => dfn'TLBWR state
       | Trap (TEQ v192) => dfn'TEQ v192 state
       | Trap (TEQI v193) => dfn'TEQI v193 state
       | Trap (TGE v194) => dfn'TGE v194 state
       | Trap (TGEI v195) => dfn'TGEI v195 state
       | Trap (TGEIU v196) => dfn'TGEIU v196 state
       | Trap (TGEU v197) => dfn'TGEU v197 state
       | Trap (TLT v198) => dfn'TLT v198 state
       | Trap (TLTI v199) => dfn'TLTI v199 state
       | Trap (TLTIU v200) => dfn'TLTIU v200 state
       | Trap (TLTU v201) => dfn'TLTU v201 state
       | Trap (TNE v202) => dfn'TNE v202 state
       | Trap (TNEI v203) => dfn'TNEI v203 state
       | Unpredictable => dfn'Unpredictable state
       | WAIT => state) -/
def Run (v0 : instruction) : mips_state → mips_state :=
  fun state =>
    match v0 with
    | .ArithI v =>
      (match v with
      | .ADDI v2 => dfn'ADDI v2 state
      | .ADDIU v3 => dfn'ADDIU v3 state
      | .ANDI v4 => dfn'ANDI v4 state
      | .DADDI v5 => dfn'DADDI v5 state
      | .DADDIU v6 => dfn'DADDIU v6 state
      | .LUI v7 => dfn'LUI v7 state
      | .ORI v8 => dfn'ORI v8 state
      | .SLTI v9 => dfn'SLTI v9 state
      | .SLTIU v10 => dfn'SLTIU v10 state
      | .XORI v11 => dfn'XORI v11 state)
    | .ArithR v207 =>
      (match v207 with
      | .ADD v13 => dfn'ADD v13 state
      | .ADDU v14 => dfn'ADDU v14 state
      | .AND v15 => dfn'AND v15 state
      | .DADD v16 => dfn'DADD v16 state
      | .DADDU v17 => dfn'DADDU v17 state
      | .DSUB v18 => dfn'DSUB v18 state
      | .DSUBU v19 => dfn'DSUBU v19 state
      | .MOVN v20 => dfn'MOVN v20 state
      | .MOVZ v21 => dfn'MOVZ v21 state
      | .NOR v22 => dfn'NOR v22 state
      | .OR v23 => dfn'OR v23 state
      | .SLT v24 => dfn'SLT v24 state
      | .SLTU v25 => dfn'SLTU v25 state
      | .SUB v26 => dfn'SUB v26 state
      | .SUBU v27 => dfn'SUBU v27 state
      | .XOR v28 => dfn'XOR v28 state)
    | .BREAK => dfn'BREAK state
    | .Branch v208 =>
      (match v208 with
      | .BEQ v30 => dfn'BEQ v30 state
      | .BEQL v31 => dfn'BEQL v31 state
      | .BGEZ v32 => dfn'BGEZ v32 state
      | .BGEZAL v33 => dfn'BGEZAL v33 state
      | .BGEZALL v34 => dfn'BGEZALL v34 state
      | .BGEZL v35 => dfn'BGEZL v35 state
      | .BGTZ v36 => dfn'BGTZ v36 state
      | .BGTZL v37 => dfn'BGTZL v37 state
      | .BLEZ v38 => dfn'BLEZ v38 state
      | .BLEZL v39 => dfn'BLEZL v39 state
      | .BLTZ v40 => dfn'BLTZ v40 state
      | .BLTZAL v41 => dfn'BLTZAL v41 state
      | .BLTZALL v42 => dfn'BLTZALL v42 state
      | .BLTZL v43 => dfn'BLTZL v43 state
      | .BNE v44 => dfn'BNE v44 state
      | .BNEL v45 => dfn'BNEL v45 state
      | .J v46 => dfn'J v46 state
      | .JAL v47 => dfn'JAL v47 state
      | .JALR v48 => dfn'JALR v48 state
      | .JR v49 => dfn'JR v49 state)
    | .CACHE v204 => dfn'CACHE v204 state
    | .COP1 v210 =>
      (match v210 with
      | .ABS_D v51 => dfn'ABS_D v51 state
      | .ABS_S v52 => dfn'ABS_S v52 state
      | .ADD_D v53 => dfn'ADD_D v53 state
      | .ADD_S v54 => dfn'ADD_S v54 state
      | .BC1F v55 => dfn'BC1F v55 state
      | .BC1FL v56 => dfn'BC1FL v56 state
      | .BC1T v57 => dfn'BC1T v57 state
      | .BC1TL v58 => dfn'BC1TL v58 state
      | .CEIL_L_D v59 => dfn'CEIL_L_D v59 state
      | .CEIL_L_S v60 => dfn'CEIL_L_S v60 state
      | .CEIL_W_D v61 => dfn'CEIL_W_D v61 state
      | .CEIL_W_S v62 => dfn'CEIL_W_S v62 state
      | .CFC1 v63 => dfn'CFC1 v63 state
      | .CTC1 v64 => dfn'CTC1 v64 state
      | .CVT_D_L v65 => dfn'CVT_D_L v65 state
      | .CVT_D_S v66 => dfn'CVT_D_S v66 state
      | .CVT_D_W v67 => dfn'CVT_D_W v67 state
      | .CVT_L_D v68 => dfn'CVT_L_D v68 state
      | .CVT_L_S v69 => dfn'CVT_L_S v69 state
      | .CVT_S_D v70 => dfn'CVT_S_D v70 state
      | .CVT_S_L v71 => dfn'CVT_S_L v71 state
      | .CVT_S_W v72 => dfn'CVT_S_W v72 state
      | .CVT_W_D v73 => dfn'CVT_W_D v73 state
      | .CVT_W_S v74 => dfn'CVT_W_S v74 state
      | .C_cond_D v75 => dfn'C_cond_D v75 state
      | .C_cond_S v76 => dfn'C_cond_S v76 state
      | .DIV_D v77 => dfn'DIV_D v77 state
      | .DIV_S v78 => dfn'DIV_S v78 state
      | .DMFC1 v79 => dfn'DMFC1 v79 state
      | .DMTC1 v80 => dfn'DMTC1 v80 state
      | .FLOOR_L_D v81 => dfn'FLOOR_L_D v81 state
      | .FLOOR_L_S v82 => dfn'FLOOR_L_S v82 state
      | .FLOOR_W_D v83 => dfn'FLOOR_W_D v83 state
      | .FLOOR_W_S v84 => dfn'FLOOR_W_S v84 state
      | .LDC1 v85 => dfn'LDC1 v85 state
      | .LDXC1 v86 => dfn'LDXC1 v86 state
      | .LWC1 v87 => dfn'LWC1 v87 state
      | .LWXC1 v88 => dfn'LWXC1 v88 state
      | .MADD_D v89 => dfn'MADD_D v89 state
      | .MADD_S v90 => dfn'MADD_S v90 state
      | .MFC1 v91 => dfn'MFC1 v91 state
      | .MOVF v92 => dfn'MOVF v92 state
      | .MOVF_D v93 => dfn'MOVF_D v93 state
      | .MOVF_S v94 => dfn'MOVF_S v94 state
      | .MOVN_D v95 => dfn'MOVN_D v95 state
      | .MOVN_S v96 => dfn'MOVN_S v96 state
      | .MOVT v97 => dfn'MOVT v97 state
      | .MOVT_D v98 => dfn'MOVT_D v98 state
      | .MOVT_S v99 => dfn'MOVT_S v99 state
      | .MOVZ_D v100 => dfn'MOVZ_D v100 state
      | .MOVZ_S v101 => dfn'MOVZ_S v101 state
      | .MOV_D v102 => dfn'MOV_D v102 state
      | .MOV_S v103 => dfn'MOV_S v103 state
      | .MSUB_D v104 => dfn'MSUB_D v104 state
      | .MSUB_S v105 => dfn'MSUB_S v105 state
      | .MTC1 v106 => dfn'MTC1 v106 state
      | .MUL_D v107 => dfn'MUL_D v107 state
      | .MUL_S v108 => dfn'MUL_S v108 state
      | .NEG_D v109 => dfn'NEG_D v109 state
      | .NEG_S v110 => dfn'NEG_S v110 state
      | .ROUND_L_D v111 => dfn'ROUND_L_D v111 state
      | .ROUND_L_S v112 => dfn'ROUND_L_S v112 state
      | .ROUND_W_D v113 => dfn'ROUND_W_D v113 state
      | .ROUND_W_S v114 => dfn'ROUND_W_S v114 state
      | .SDC1 v115 => dfn'SDC1 v115 state
      | .SDXC1 v116 => dfn'SDXC1 v116 state
      | .SQRT_D v117 => dfn'SQRT_D v117 state
      | .SQRT_S v118 => dfn'SQRT_S v118 state
      | .SUB_D v119 => dfn'SUB_D v119 state
      | .SUB_S v120 => dfn'SUB_S v120 state
      | .SWC1 v121 => dfn'SWC1 v121 state
      | .SWXC1 v122 => dfn'SWXC1 v122 state
      | .TRUNC_L_D v123 => dfn'TRUNC_L_D v123 state
      | .TRUNC_L_S v124 => dfn'TRUNC_L_S v124 state
      | .TRUNC_W_D v125 => dfn'TRUNC_W_D v125 state
      | .TRUNC_W_S v126 => dfn'TRUNC_W_S v126 state
      | .UnknownFPInstruction => dfn'UnknownFPInstruction state)
    | .CP v211 =>
      (match v211 with
      | .DMFC0 v128 => dfn'DMFC0 v128 state
      | .DMTC0 v129 => dfn'DMTC0 v129 state
      | .MFC0 v130 => dfn'MFC0 v130 state
      | .MTC0 v131 => dfn'MTC0 v131 state)
    | .ERET => dfn'ERET state
    | .Load v212 =>
      (match v212 with
      | .LB v133 => dfn'LB v133 state
      | .LBU v134 => dfn'LBU v134 state
      | .LD v135 => dfn'LD v135 state
      | .LDL v136 => dfn'LDL v136 state
      | .LDR v137 => dfn'LDR v137 state
      | .LH v138 => dfn'LH v138 state
      | .LHU v139 => dfn'LHU v139 state
      | .LL v140 => dfn'LL v140 state
      | .LLD v141 => dfn'LLD v141 state
      | .LW v142 => dfn'LW v142 state
      | .LWL v143 => dfn'LWL v143 state
      | .LWR v144 => dfn'LWR v144 state
      | .LWU v145 => dfn'LWU v145 state)
    | .MultDiv v213 =>
      (match v213 with
      | .DDIV v147 => dfn'DDIV v147 state
      | .DDIVU v148 => dfn'DDIVU v148 state
      | .DIV v149 => dfn'DIV v149 state
      | .DIVU v150 => dfn'DIVU v150 state
      | .DMULT v151 => dfn'DMULT v151 state
      | .DMULTU v152 => dfn'DMULTU v152 state
      | .MADD v153 => dfn'MADD v153 state
      | .MADDU v154 => dfn'MADDU v154 state
      | .MFHI v155 => dfn'MFHI v155 state
      | .MFLO v156 => dfn'MFLO v156 state
      | .MSUB v157 => dfn'MSUB v157 state
      | .MSUBU v158 => dfn'MSUBU v158 state
      | .MTHI v159 => dfn'MTHI v159 state
      | .MTLO v160 => dfn'MTLO v160 state
      | .MUL v161 => dfn'MUL v161 state
      | .MULT v162 => dfn'MULT v162 state
      | .MULTU v163 => dfn'MULTU v163 state)
    | .RDHWR v205 => dfn'RDHWR v205 state
    | .ReservedInstruction => dfn'ReservedInstruction state
    | .SYSCALL => dfn'SYSCALL state
    | .Shift v216 =>
      (match v216 with
      | .DSLL v165 => dfn'DSLL v165 state
      | .DSLL32 v166 => dfn'DSLL32 v166 state
      | .DSLLV v167 => dfn'DSLLV v167 state
      | .DSRA v168 => dfn'DSRA v168 state
      | .DSRA32 v169 => dfn'DSRA32 v169 state
      | .DSRAV v170 => dfn'DSRAV v170 state
      | .DSRL v171 => dfn'DSRL v171 state
      | .DSRL32 v172 => dfn'DSRL32 v172 state
      | .DSRLV v173 => dfn'DSRLV v173 state
      | .SLL v174 => dfn'SLL v174 state
      | .SLLV v175 => dfn'SLLV v175 state
      | .SRA v176 => dfn'SRA v176 state
      | .SRAV v177 => dfn'SRAV v177 state
      | .SRL v178 => dfn'SRL v178 state
      | .SRLV v179 => dfn'SRLV v179 state)
    | .Store v217 =>
      (match v217 with
      | .SB v181 => dfn'SB v181 state
      | .SC v182 => dfn'SC v182 state
      | .SCD v183 => dfn'SCD v183 state
      | .SD v184 => dfn'SD v184 state
      | .SDL v185 => dfn'SDL v185 state
      | .SDR v186 => dfn'SDR v186 state
      | .SH v187 => dfn'SH v187 state
      | .SW v188 => dfn'SW v188 state
      | .SWL v189 => dfn'SWL v189 state
      | .SWR v190 => dfn'SWR v190 state)
    | .TLBP => dfn'TLBP state
    | .TLBR => dfn'TLBR state
    | .TLBWI => dfn'TLBWI state
    | .TLBWR => dfn'TLBWR state
    | .Trap v218 =>
      (match v218 with
      | .TEQ v192 => dfn'TEQ v192 state
      | .TEQI v193 => dfn'TEQI v193 state
      | .TGE v194 => dfn'TGE v194 state
      | .TGEI v195 => dfn'TGEI v195 state
      | .TGEIU v196 => dfn'TGEIU v196 state
      | .TGEU v197 => dfn'TGEU v197 state
      | .TLT v198 => dfn'TLT v198 state
      | .TLTI v199 => dfn'TLTI v199 state
      | .TLTIU v200 => dfn'TLTIU v200 state
      | .TLTU v201 => dfn'TLTU v201 state
      | .TNE v202 => dfn'TNE v202 state
      | .TNEI v203 => dfn'TNEI v203 state)
    | .Unpredictable => dfn'Unpredictable state
    | _ => state

/- HOL4: ∀state.
    Next state =
    (let
       (v,s) = Fetch state;
       s = case v of NONE => s | SOME w => Run (Decode w) s;
       s =
         (case (s.BranchDelay,s.BranchTo) of
            (NONE,NONE) => s with PC := s.PC + 4w
          | (SOME NONE,NONE) => (let s = s with BranchDelay := NONE in s with PC := s.PC + 4w)
          | (SOME (SOME addr'),NONE) => s with <|PC := addr'; BranchDelay := NONE|>
          | (NONE,SOME (T,addr)) => s with <|PC := addr; BranchTo := NONE; BranchDelay := SOME NONE|>
          | (NONE,SOME (F,addr)) =>
            (let s = s with <|BranchTo := NONE; BranchDelay := SOME (SOME addr)|> in s with PC := s.PC + 4w)
          | (SOME v11,SOME v5) => SND (raise'exception (UNPREDICTABLE "Branch follows branch") s)) with
         exceptionSignalled := F
     in
       s with CP0 := s.CP0 with Count := s.CP0.Count + 1w) -/
def Next (state : mips_state) : mips_state :=
  let (v, s) := Fetch state;
  let s :=
    match v with
    | none => s
    | some w => Run (Decode w) s;
  let s :=
    {
      match (mips_state.BranchDelay s, mips_state.BranchTo s) with
      | (v2, v3) =>
        match v3 with
        | none =>
          (match v2 with
          | none => { s with PC := word_add (mips_state.PC s) (n2w 4) }
          | some v7 =>
            match v7 with
            | none =>
              let s := { s with BranchDelay := none };
              { s with PC := word_add (mips_state.PC s) (n2w 4) }
            | some addr' => { s with BranchDelay := none, PC := addr' })
        | some v5 =>
          match v2 with
          | none =>
            (match v5 with
            | (v14, addr) =>
              if v14 then { s with BranchDelay := some none, BranchTo := none, PC := addr }
              else
                let s := { s with BranchDelay := some (some addr), BranchTo := none };
                { s with PC := word_add (mips_state.PC s) (n2w 4) })
          | some _ =>
            Prod.snd
              (raise'exception (exception.UNPREDICTABLE (lit "Branch follows branch")) s : Unit × mips_state) with
      exceptionSignalled := False };
  { s with CP0 := { mips_state.CP0 s with Count := word_add (CP0.Count (mips_state.CP0 s)) (n2w 1) } }

/- HOL4: ∀j. COP1Encode j =
      case j of
        ABS_D (fd'²⁵',fs'³²') => 17952w @@ fs'³²' @@ fd'²⁵' @@ 5w
      | ABS_S (fd'⁵',fs'¹¹') => 17920w @@ fs'¹¹' @@ fd'⁵' @@ 5w
      | ADD_D (fd'²⁰',fs'²⁷',ft'⁵') => 561w @@ ft'⁵' @@ fs'²⁷' @@ fd'²⁰' @@ 0w
      | ADD_S (fd,fs'⁶',ft) => 560w @@ ft @@ fs'⁶' @@ fd @@ 0w
      | BC1F (i,cc) => 552w @@ cc @@ 0w @@ i
      | BC1FL (i'',cc'') => 552w @@ cc'' @@ 2w @@ i''
      | BC1T (i',cc') => 552w @@ cc' @@ 1w @@ i'
      | BC1TL (i'³',cc'³') => 552w @@ cc'³' @@ 3w @@ i'³'
      | CEIL_L_D (fd'³⁰',fs'³⁷') => 17952w @@ fs'³⁷' @@ fd'³⁰' @@ 10w
      | CEIL_L_S (fd'¹⁰',fs'¹⁶') => 17920w @@ fs'¹⁶' @@ fd'¹⁰' @@ 10w
      | CEIL_W_D (fd'³⁴',fs'⁴¹') => 17952w @@ fs'⁴¹' @@ fd'³⁴' @@ 14w
      | CEIL_W_S (fd'¹⁴',fs'²⁰') => 17920w @@ fs'²⁰' @@ fd'¹⁴' @@ 14w
      | CFC1 (rt'',fs'') => 546w @@ rt'' @@ fs'' @@ 0w
      | CTC1 (rt'⁵',fs'⁵') => 550w @@ rt'⁵' @@ fs'⁵' @@ 0w
      | CVT_D_L (fd'⁴⁵',fs'⁵³') => 18080w @@ fs'⁵³' @@ fd'⁴⁵' @@ 33w
      | CVT_D_S (fd'⁴³',fs'⁵¹') => 17920w @@ fs'⁵¹' @@ fd'⁴³' @@ 33w
      | CVT_D_W (fd'⁴⁴',fs'⁵²') => 18048w @@ fs'⁵²' @@ fd'⁴⁴' @@ 33w
      | CVT_L_D (fd'⁴⁹',fs'⁵⁷') => 17952w @@ fs'⁵⁷' @@ fd'⁴⁹' @@ 37w
      | CVT_L_S (fd'⁴⁸',fs'⁵⁶') => 17920w @@ fs'⁵⁶' @@ fd'⁴⁸' @@ 37w
      | CVT_S_D (fd'⁴⁰',fs'⁴⁸') => 17952w @@ fs'⁴⁸' @@ fd'⁴⁰' @@ 32w
      | CVT_S_L (fd'⁴²',fs'⁵⁰') => 18080w @@ fs'⁵⁰' @@ fd'⁴²' @@ 32w
      | CVT_S_W (fd'⁴¹',fs'⁴⁹') => 18048w @@ fs'⁴⁹' @@ fd'⁴¹' @@ 32w
      | CVT_W_D (fd'⁴⁷',fs'⁵⁵') => 17952w @@ fs'⁵⁵' @@ fd'⁴⁷' @@ 36w
      | CVT_W_S (fd'⁴⁶',fs'⁵⁴') => 17920w @@ fs'⁵⁴' @@ fd'⁴⁶' @@ 36w
      | C_cond_D (fs'⁴⁷',ft'⁹',cnd',cc'⁹') => 561w @@ ft'⁹' @@ fs'⁴⁷' @@ cc'⁹' @@ 6w @@ cnd'
      | C_cond_S (fs'²⁶',ft'⁴',cnd,cc'⁶') => 560w @@ ft'⁴' @@ fs'²⁶' @@ cc'⁶' @@ 6w @@ cnd
      | DIV_D (fd'²³',fs'³⁰',ft'⁸') => 561w @@ ft'⁸' @@ fs'³⁰' @@ fd'²³' @@ 3w
      | DIV_S (fd'³',fs'⁹',ft'³') => 560w @@ ft'³' @@ fs'⁹' @@ fd'³' @@ 3w
      | DMFC1 (rt',fs') => 545w @@ rt' @@ fs' @@ 0w
      | DMTC1 (rt'⁴',fs'⁴') => 549w @@ rt'⁴' @@ fs'⁴' @@ 0w
      | FLOOR_L_D (fd'³¹',fs'³⁸') => 17952w @@ fs'³⁸' @@ fd'³¹' @@ 11w
      | FLOOR_L_S (fd'¹¹',fs'¹⁷') => 17920w @@ fs'¹⁷' @@ fd'¹¹' @@ 11w
      | FLOOR_W_D (fd'³⁵',fs'⁴²') => 17952w @@ fs'⁴²' @@ fd'³⁵' @@ 15w
      | FLOOR_W_S (fd'¹⁵',fs'²¹') => 17920w @@ fs'²¹' @@ fd'¹⁵' @@ 15w
      | LDC1 (base,offset,ft'¹⁰') => 53w @@ base @@ ft'¹⁰' @@ offset
      | LDXC1 (fd'⁵¹',index',base'⁵') => 19w @@ base'⁵' @@ index' @@ 0w @@ fd'⁵¹' @@ 1w
      | LWC1 (base',offset',ft'¹¹') => 49w @@ base' @@ ft'¹¹' @@ offset'
      | LWXC1 (fd'⁵⁰',index,base'⁴') => 19w @@ base'⁴' @@ index @@ 0w @@ fd'⁵⁰' @@ 0w
      | MADD_D (fd'⁵³',fr',fs'⁶¹',ft'¹⁵') => 19w @@ fr' @@ ft'¹⁵' @@ fs'⁶¹' @@ fd'⁵³' @@ 33w
      | MADD_S (fd'⁵²',fr,fs'⁶⁰',ft'¹⁴') => 19w @@ fr @@ ft'¹⁴' @@ fs'⁶⁰' @@ fd'⁵²' @@ 32w
      | MFC1 (rt,fs) => 544w @@ rt @@ fs @@ 0w
      | MOVF (rd,rs,cc'¹⁰') => 0w @@ rs @@ cc'¹⁰' @@ 0w @@ rd @@ 1w
      | MOVF_D (fd'³⁶',fs'⁴³',cc'⁷') => 561w @@ cc'⁷' @@ 0w @@ fs'⁴³' @@ fd'³⁶' @@ 17w
      | MOVF_S (fd'¹⁶',fs'²²',cc'⁴') => 560w @@ cc'⁴' @@ 0w @@ fs'²²' @@ fd'¹⁶' @@ 17w
      | MOVN_D (fd'³⁹',fs'⁴⁶',rt'⁹') => 561w @@ rt'⁹' @@ fs'⁴⁶' @@ fd'³⁹' @@ 19w
      | MOVN_S (fd'¹⁹',fs'²⁵',rt'⁷') => 560w @@ rt'⁷' @@ fs'²⁵' @@ fd'¹⁹' @@ 19w
      | MOVT (rd',rs',cc'¹¹') => 0w @@ rs' @@ cc'¹¹' @@ 1w @@ rd' @@ 1w
      | MOVT_D (fd'³⁷',fs'⁴⁴',cc'⁸') => 561w @@ cc'⁸' @@ 1w @@ fs'⁴⁴' @@ fd'³⁷' @@ 17w
      | MOVT_S (fd'¹⁷',fs'²³',cc'⁵') => 560w @@ cc'⁵' @@ 1w @@ fs'²³' @@ fd'¹⁷' @@ 17w
      | MOVZ_D (fd'³⁸',fs'⁴⁵',rt'⁸') => 561w @@ rt'⁸' @@ fs'⁴⁵' @@ fd'³⁸' @@ 18w
      | MOVZ_S (fd'¹⁸',fs'²⁴',rt'⁶') => 560w @@ rt'⁶' @@ fs'²⁴' @@ fd'¹⁸' @@ 18w
      | MOV_D (fd'²⁶',fs'³³') => 17952w @@ fs'³³' @@ fd'²⁶' @@ 6w
      | MOV_S (fd'⁶',fs'¹²') => 17920w @@ fs'¹²' @@ fd'⁶' @@ 6w
      | MSUB_D (fd'⁵⁵',fr'³',fs'⁶³',ft'¹⁷') => 19w @@ fr'³' @@ ft'¹⁷' @@ fs'⁶³' @@ fd'⁵⁵' @@ 41w
      | MSUB_S (fd'⁵⁴',fr'',fs'⁶²',ft'¹⁶') => 19w @@ fr'' @@ ft'¹⁶' @@ fs'⁶²' @@ fd'⁵⁴' @@ 40w
      | MTC1 (rt'³',fs'³') => 548w @@ rt'³' @@ fs'³' @@ 0w
      | MUL_D (fd'²²',fs'²⁹',ft'⁷') => 561w @@ ft'⁷' @@ fs'²⁹' @@ fd'²²' @@ 2w
      | MUL_S (fd'',fs'⁸',ft'') => 560w @@ ft'' @@ fs'⁸' @@ fd'' @@ 2w
      | NEG_D (fd'²⁷',fs'³⁴') => 17952w @@ fs'³⁴' @@ fd'²⁷' @@ 7w
      | NEG_S (fd'⁷',fs'¹³') => 17920w @@ fs'¹³' @@ fd'⁷' @@ 7w
      | ROUND_L_D (fd'²⁸',fs'³⁵') => 17952w @@ fs'³⁵' @@ fd'²⁸' @@ 8w
      | ROUND_L_S (fd'⁸',fs'¹⁴') => 17920w @@ fs'¹⁴' @@ fd'⁸' @@ 8w
      | ROUND_W_D (fd'³²',fs'³⁹') => 17952w @@ fs'³⁹' @@ fd'³²' @@ 12w
      | ROUND_W_S (fd'¹²',fs'¹⁸') => 17920w @@ fs'¹⁸' @@ fd'¹²' @@ 12w
      | SDC1 (base'',offset'',ft'¹²') => 61w @@ base'' @@ ft'¹²' @@ offset''
      | SDXC1 (fs'⁵⁹',index'³',base'⁷') => 19w @@ base'⁷' @@ index'³' @@ fs'⁵⁹' @@ 9w
      | SQRT_D (fd'²⁴',fs'³¹') => 17952w @@ fs'³¹' @@ fd'²⁴' @@ 4w
      | SQRT_S (fd'⁴',fs'¹⁰') => 17920w @@ fs'¹⁰' @@ fd'⁴' @@ 4w
      | SUB_D (fd'²¹',fs'²⁸',ft'⁶') => 561w @@ ft'⁶' @@ fs'²⁸' @@ fd'²¹' @@ 1w
      | SUB_S (fd',fs'⁷',ft') => 560w @@ ft' @@ fs'⁷' @@ fd' @@ 1w
      | SWC1 (base'³',offset'³',ft'¹³') => 57w @@ base'³' @@ ft'¹³' @@ offset'³'
      | SWXC1 (fs'⁵⁸',index'',base'⁶') => 19w @@ base'⁶' @@ index'' @@ fs'⁵⁸' @@ 8w
      | TRUNC_L_D (fd'²⁹',fs'³⁶') => 17952w @@ fs'³⁶' @@ fd'²⁹' @@ 9w
      | TRUNC_L_S (fd'⁹',fs'¹⁵') => 17920w @@ fs'¹⁵' @@ fd'⁹' @@ 9w
      | TRUNC_W_D (fd'³³',fs'⁴⁰') => 17952w @@ fs'⁴⁰' @@ fd'³³' @@ 13w
      | TRUNC_W_S (fd'¹³',fs'¹⁹') => 17920w @@ fs'¹⁹' @@ fd'¹³' @@ 13w
      | UnknownFPInstruction => ARB -/
def COP1Encode (j : COP1) : word (Fin 32) :=
  match j with
  | .ABS_D v =>
    (match v with
    | (fd''''''''''''''''''''''''', fs'''''''''''''''''''''''''''''''') =>
      word_concat (n2w 17952 : word (Fin 16))
        (word_concat fs''''''''''''''''''''''''''''''''
            (word_concat fd''''''''''''''''''''''''' (n2w 5 : word (Fin 6)) : word (Fin 11)) :
          word (Fin 16)))
  | .ABS_S v1 =>
    (match v1 with
    | (fd''''', fs''''''''''') =>
      word_concat (n2w 17920 : word (Fin 16))
        (word_concat fs''''''''''' (word_concat fd''''' (n2w 5 : word (Fin 6)) : word (Fin 11)) : word (Fin 16)))
  | .ADD_D v2 =>
    (match v2 with
    | (fd'''''''''''''''''''', v81) =>
      match v81 with
      | (fs''''''''''''''''''''''''''', ft''''') =>
        word_concat (n2w 561 : word (Fin 11))
          (word_concat ft'''''
              (word_concat fs'''''''''''''''''''''''''''
                  (word_concat fd'''''''''''''''''''' (n2w 0 : word (Fin 6)) : word (Fin 11)) :
                word (Fin 16)) :
            word (Fin 21)))
  | .ADD_S v3 =>
    (match v3 with
    | (fd, v85) =>
      match v85 with
      | (fs'''''', ft) =>
        word_concat (n2w 560 : word (Fin 11))
          (word_concat ft
              (word_concat fs'''''' (word_concat fd (n2w 0 : word (Fin 6)) : word (Fin 11)) : word (Fin 16)) :
            word (Fin 21)))
  | .BC1F v4 =>
    (match v4 with
    | (i, cc) =>
      word_concat (n2w 552 : word (Fin 11))
        (word_concat cc (word_concat (n2w 0 : word (Fin 2)) i : word (Fin 18)) : word (Fin 21)))
  | .BC1FL v5 =>
    (match v5 with
    | (i'', cc'') =>
      word_concat (n2w 552 : word (Fin 11))
        (word_concat cc'' (word_concat (n2w 2 : word (Fin 2)) i'' : word (Fin 18)) : word (Fin 21)))
  | .BC1T v6 =>
    (match v6 with
    | (i', cc') =>
      word_concat (n2w 552 : word (Fin 11))
        (word_concat cc' (word_concat (n2w 1 : word (Fin 2)) i' : word (Fin 18)) : word (Fin 21)))
  | .BC1TL v7 =>
    (match v7 with
    | (i''', cc''') =>
      word_concat (n2w 552 : word (Fin 11))
        (word_concat cc''' (word_concat (n2w 3 : word (Fin 2)) i''' : word (Fin 18)) : word (Fin 21)))
  | .CEIL_L_D v8 =>
    (match v8 with
    | (fd'''''''''''''''''''''''''''''', fs''''''''''''''''''''''''''''''''''''') =>
      word_concat (n2w 17952 : word (Fin 16))
        (word_concat fs'''''''''''''''''''''''''''''''''''''
            (word_concat fd'''''''''''''''''''''''''''''' (n2w 10 : word (Fin 6)) : word (Fin 11)) :
          word (Fin 16)))
  | .CEIL_L_S v9 =>
    (match v9 with
    | (fd'''''''''', fs'''''''''''''''') =>
      word_concat (n2w 17920 : word (Fin 16))
        (word_concat fs'''''''''''''''' (word_concat fd'''''''''' (n2w 10 : word (Fin 6)) : word (Fin 11)) :
          word (Fin 16)))
  | .CEIL_W_D v10 =>
    (match v10 with
    | (fd'''''''''''''''''''''''''''''''''', fs''''''''''''''''''''''''''''''''''''''''') =>
      word_concat (n2w 17952 : word (Fin 16))
        (word_concat fs'''''''''''''''''''''''''''''''''''''''''
            (word_concat fd'''''''''''''''''''''''''''''''''' (n2w 14 : word (Fin 6)) : word (Fin 11)) :
          word (Fin 16)))
  | .CEIL_W_S v11 =>
    (match v11 with
    | (fd'''''''''''''', fs'''''''''''''''''''') =>
      word_concat (n2w 17920 : word (Fin 16))
        (word_concat fs'''''''''''''''''''' (word_concat fd'''''''''''''' (n2w 14 : word (Fin 6)) : word (Fin 11)) :
          word (Fin 16)))
  | .CFC1 v12 =>
    (match v12 with
    | (rt'', fs'') =>
      word_concat (n2w 546 : word (Fin 11))
        (word_concat rt'' (word_concat fs'' (n2w 0 : word (Fin 11)) : word (Fin 16)) : word (Fin 21)))
  | .CTC1 v13 =>
    (match v13 with
    | (rt''''', fs''''') =>
      word_concat (n2w 550 : word (Fin 11))
        (word_concat rt''''' (word_concat fs''''' (n2w 0 : word (Fin 11)) : word (Fin 16)) : word (Fin 21)))
  | .CVT_D_L v14 =>
    (match v14 with
    | (fd''''''''''''''''''''''''''''''''''''''''''''', fs''''''''''''''''''''''''''''''''''''''''''''''''''''') =>
      word_concat (n2w 18080 : word (Fin 16))
        (word_concat fs'''''''''''''''''''''''''''''''''''''''''''''''''''''
            (word_concat fd''''''''''''''''''''''''''''''''''''''''''''' (n2w 33 : word (Fin 6)) : word (Fin 11)) :
          word (Fin 16)))
  | .CVT_D_S v15 =>
    (match v15 with
    | (fd''''''''''''''''''''''''''''''''''''''''''', fs''''''''''''''''''''''''''''''''''''''''''''''''''') =>
      word_concat (n2w 17920 : word (Fin 16))
        (word_concat fs'''''''''''''''''''''''''''''''''''''''''''''''''''
            (word_concat fd''''''''''''''''''''''''''''''''''''''''''' (n2w 33 : word (Fin 6)) : word (Fin 11)) :
          word (Fin 16)))
  | .CVT_D_W v16 =>
    (match v16 with
    | (fd'''''''''''''''''''''''''''''''''''''''''''', fs'''''''''''''''''''''''''''''''''''''''''''''''''''') =>
      word_concat (n2w 18048 : word (Fin 16))
        (word_concat fs''''''''''''''''''''''''''''''''''''''''''''''''''''
            (word_concat fd'''''''''''''''''''''''''''''''''''''''''''' (n2w 33 : word (Fin 6)) : word (Fin 11)) :
          word (Fin 16)))
  | .CVT_L_D v17 =>
    (match v17 with
    |
    (fd''''''''''''''''''''''''''''''''''''''''''''''''',
        fs''''''''''''''''''''''''''''''''''''''''''''''''''''''''') =>
      word_concat (n2w 17952 : word (Fin 16))
        (word_concat fs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''
            (word_concat fd''''''''''''''''''''''''''''''''''''''''''''''''' (n2w 37 : word (Fin 6)) : word (Fin 11)) :
          word (Fin 16)))
  | .CVT_L_S v18 =>
    (match v18 with
    |
    (fd'''''''''''''''''''''''''''''''''''''''''''''''', fs'''''''''''''''''''''''''''''''''''''''''''''''''''''''') =>
      word_concat (n2w 17920 : word (Fin 16))
        (word_concat fs''''''''''''''''''''''''''''''''''''''''''''''''''''''''
            (word_concat fd'''''''''''''''''''''''''''''''''''''''''''''''' (n2w 37 : word (Fin 6)) : word (Fin 11)) :
          word (Fin 16)))
  | .CVT_S_D v19 =>
    (match v19 with
    | (fd'''''''''''''''''''''''''''''''''''''''', fs'''''''''''''''''''''''''''''''''''''''''''''''') =>
      word_concat (n2w 17952 : word (Fin 16))
        (word_concat fs''''''''''''''''''''''''''''''''''''''''''''''''
            (word_concat fd'''''''''''''''''''''''''''''''''''''''' (n2w 32 : word (Fin 6)) : word (Fin 11)) :
          word (Fin 16)))
  | .CVT_S_L v20 =>
    (match v20 with
    | (fd'''''''''''''''''''''''''''''''''''''''''', fs'''''''''''''''''''''''''''''''''''''''''''''''''') =>
      word_concat (n2w 18080 : word (Fin 16))
        (word_concat fs''''''''''''''''''''''''''''''''''''''''''''''''''
            (word_concat fd'''''''''''''''''''''''''''''''''''''''''' (n2w 32 : word (Fin 6)) : word (Fin 11)) :
          word (Fin 16)))
  | .CVT_S_W v21 =>
    (match v21 with
    | (fd''''''''''''''''''''''''''''''''''''''''', fs''''''''''''''''''''''''''''''''''''''''''''''''') =>
      word_concat (n2w 18048 : word (Fin 16))
        (word_concat fs'''''''''''''''''''''''''''''''''''''''''''''''''
            (word_concat fd''''''''''''''''''''''''''''''''''''''''' (n2w 32 : word (Fin 6)) : word (Fin 11)) :
          word (Fin 16)))
  | .CVT_W_D v22 =>
    (match v22 with
    | (fd''''''''''''''''''''''''''''''''''''''''''''''', fs''''''''''''''''''''''''''''''''''''''''''''''''''''''') =>
      word_concat (n2w 17952 : word (Fin 16))
        (word_concat fs'''''''''''''''''''''''''''''''''''''''''''''''''''''''
            (word_concat fd''''''''''''''''''''''''''''''''''''''''''''''' (n2w 36 : word (Fin 6)) : word (Fin 11)) :
          word (Fin 16)))
  | .CVT_W_S v23 =>
    (match v23 with
    | (fd'''''''''''''''''''''''''''''''''''''''''''''', fs'''''''''''''''''''''''''''''''''''''''''''''''''''''') =>
      word_concat (n2w 17920 : word (Fin 16))
        (word_concat fs''''''''''''''''''''''''''''''''''''''''''''''''''''''
            (word_concat fd'''''''''''''''''''''''''''''''''''''''''''''' (n2w 36 : word (Fin 6)) : word (Fin 11)) :
          word (Fin 16)))
  | .C_cond_D v24 =>
    (match v24 with
    | (fs''''''''''''''''''''''''''''''''''''''''''''''', v129) =>
      match v129 with
      | (ft''''''''', v131) =>
        match v131 with
        | (cnd', cc''''''''') =>
          word_concat (n2w 561 : word (Fin 11))
            (word_concat ft'''''''''
                (word_concat fs'''''''''''''''''''''''''''''''''''''''''''''''
                    (word_concat cc''''''''' (word_concat (n2w 6 : word (Fin 5)) cnd' : word (Fin 8)) : word (Fin 11)) :
                  word (Fin 16)) :
              word (Fin 21)))
  | .C_cond_S v25 =>
    (match v25 with
    | (fs'''''''''''''''''''''''''', v135) =>
      match v135 with
      | (ft'''', v137) =>
        match v137 with
        | (cnd, cc'''''') =>
          word_concat (n2w 560 : word (Fin 11))
            (word_concat ft''''
                (word_concat fs''''''''''''''''''''''''''
                    (word_concat cc'''''' (word_concat (n2w 6 : word (Fin 5)) cnd : word (Fin 8)) : word (Fin 11)) :
                  word (Fin 16)) :
              word (Fin 21)))
  | .DIV_D v26 =>
    (match v26 with
    | (fd''''''''''''''''''''''', v141) =>
      match v141 with
      | (fs'''''''''''''''''''''''''''''', ft'''''''') =>
        word_concat (n2w 561 : word (Fin 11))
          (word_concat ft''''''''
              (word_concat fs''''''''''''''''''''''''''''''
                  (word_concat fd''''''''''''''''''''''' (n2w 3 : word (Fin 6)) : word (Fin 11)) :
                word (Fin 16)) :
            word (Fin 21)))
  | .DIV_S v27 =>
    (match v27 with
    | (fd''', v145) =>
      match v145 with
      | (fs''''''''', ft''') =>
        word_concat (n2w 560 : word (Fin 11))
          (word_concat ft'''
              (word_concat fs''''''''' (word_concat fd''' (n2w 3 : word (Fin 6)) : word (Fin 11)) : word (Fin 16)) :
            word (Fin 21)))
  | .DMFC1 v28 =>
    (match v28 with
    | (rt', fs') =>
      word_concat (n2w 545 : word (Fin 11))
        (word_concat rt' (word_concat fs' (n2w 0 : word (Fin 11)) : word (Fin 16)) : word (Fin 21)))
  | .DMTC1 v29 =>
    (match v29 with
    | (rt'''', fs'''') =>
      word_concat (n2w 549 : word (Fin 11))
        (word_concat rt'''' (word_concat fs'''' (n2w 0 : word (Fin 11)) : word (Fin 16)) : word (Fin 21)))
  | .FLOOR_L_D v30 =>
    (match v30 with
    | (fd''''''''''''''''''''''''''''''', fs'''''''''''''''''''''''''''''''''''''') =>
      word_concat (n2w 17952 : word (Fin 16))
        (word_concat fs''''''''''''''''''''''''''''''''''''''
            (word_concat fd''''''''''''''''''''''''''''''' (n2w 11 : word (Fin 6)) : word (Fin 11)) :
          word (Fin 16)))
  | .FLOOR_L_S v31 =>
    (match v31 with
    | (fd''''''''''', fs''''''''''''''''') =>
      word_concat (n2w 17920 : word (Fin 16))
        (word_concat fs''''''''''''''''' (word_concat fd''''''''''' (n2w 11 : word (Fin 6)) : word (Fin 11)) :
          word (Fin 16)))
  | .FLOOR_W_D v32 =>
    (match v32 with
    | (fd''''''''''''''''''''''''''''''''''', fs'''''''''''''''''''''''''''''''''''''''''') =>
      word_concat (n2w 17952 : word (Fin 16))
        (word_concat fs''''''''''''''''''''''''''''''''''''''''''
            (word_concat fd''''''''''''''''''''''''''''''''''' (n2w 15 : word (Fin 6)) : word (Fin 11)) :
          word (Fin 16)))
  | .FLOOR_W_S v33 =>
    (match v33 with
    | (fd''''''''''''''', fs''''''''''''''''''''') =>
      word_concat (n2w 17920 : word (Fin 16))
        (word_concat fs''''''''''''''''''''' (word_concat fd''''''''''''''' (n2w 15 : word (Fin 6)) : word (Fin 11)) :
          word (Fin 16)))
  | .LDC1 v34 =>
    (match v34 with
    | (base, v161) =>
      match v161 with
      | (offset, ft'''''''''') =>
        word_concat (n2w 53 : word (Fin 6))
          (word_concat base (word_concat ft'''''''''' offset : word (Fin 21)) : word (Fin 26)))
  | .LDXC1 v35 =>
    (match v35 with
    | (fd''''''''''''''''''''''''''''''''''''''''''''''''''', v165) =>
      match v165 with
      | (index', base''''') =>
        word_concat (n2w 19 : word (Fin 6))
          (word_concat base'''''
              (word_concat index'
                  (word_concat (n2w 0 : word (Fin 5))
                      (word_concat fd''''''''''''''''''''''''''''''''''''''''''''''''''' (n2w 1 : word (Fin 6)) :
                        word (Fin 11)) :
                    word (Fin 16)) :
                word (Fin 21)) :
            word (Fin 26)))
  | .LWC1 v36 =>
    (match v36 with
    | (base', v169) =>
      match v169 with
      | (offset', ft''''''''''') =>
        word_concat (n2w 49 : word (Fin 6))
          (word_concat base' (word_concat ft''''''''''' offset' : word (Fin 21)) : word (Fin 26)))
  | .LWXC1 v37 =>
    (match v37 with
    | (fd'''''''''''''''''''''''''''''''''''''''''''''''''', v173) =>
      match v173 with
      | (index, base'''') =>
        word_concat (n2w 19 : word (Fin 6))
          (word_concat base''''
              (word_concat index
                  (word_concat (n2w 0 : word (Fin 5))
                      (word_concat fd'''''''''''''''''''''''''''''''''''''''''''''''''' (n2w 0 : word (Fin 6)) :
                        word (Fin 11)) :
                    word (Fin 16)) :
                word (Fin 21)) :
            word (Fin 26)))
  | .MADD_D v38 =>
    (match v38 with
    | (fd''''''''''''''''''''''''''''''''''''''''''''''''''''', v177) =>
      match v177 with
      | (fr', v179) =>
        match v179 with
        | (fs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', ft''''''''''''''') =>
          word_concat (n2w 19 : word (Fin 6))
            (word_concat fr'
                (word_concat ft'''''''''''''''
                    (word_concat fs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''
                        (word_concat fd''''''''''''''''''''''''''''''''''''''''''''''''''''' (n2w 33 : word (Fin 6)) :
                          word (Fin 11)) :
                      word (Fin 16)) :
                  word (Fin 21)) :
              word (Fin 26)))
  | .MADD_S v39 =>
    (match v39 with
    | (fd'''''''''''''''''''''''''''''''''''''''''''''''''''', v183) =>
      match v183 with
      | (fr, v185) =>
        match v185 with
        | (fs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', ft'''''''''''''') =>
          word_concat (n2w 19 : word (Fin 6))
            (word_concat fr
                (word_concat ft''''''''''''''
                    (word_concat fs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''
                        (word_concat fd'''''''''''''''''''''''''''''''''''''''''''''''''''' (n2w 32 : word (Fin 6)) :
                          word (Fin 11)) :
                      word (Fin 16)) :
                  word (Fin 21)) :
              word (Fin 26)))
  | .MFC1 v40 =>
    (match v40 with
    | (rt, fs) =>
      word_concat (n2w 544 : word (Fin 11))
        (word_concat rt (word_concat fs (n2w 0 : word (Fin 11)) : word (Fin 16)) : word (Fin 21)))
  | .MOVF v41 =>
    (match v41 with
    | (rd, v191) =>
      match v191 with
      | (rs, cc'''''''''') =>
        word_concat (n2w 0 : word (Fin 6))
          (word_concat rs
              (word_concat cc''''''''''
                  (word_concat (n2w 0 : word (Fin 2)) (word_concat rd (n2w 1 : word (Fin 11)) : word (Fin 16)) :
                    word (Fin 18)) :
                word (Fin 21)) :
            word (Fin 26)))
  | .MOVF_D v42 =>
    (match v42 with
    | (fd'''''''''''''''''''''''''''''''''''', v195) =>
      match v195 with
      | (fs''''''''''''''''''''''''''''''''''''''''''', cc''''''') =>
        word_concat (n2w 561 : word (Fin 11))
          (word_concat cc'''''''
              (word_concat (n2w 0 : word (Fin 2))
                  (word_concat fs'''''''''''''''''''''''''''''''''''''''''''
                      (word_concat fd'''''''''''''''''''''''''''''''''''' (n2w 17 : word (Fin 6)) : word (Fin 11)) :
                    word (Fin 16)) :
                word (Fin 18)) :
            word (Fin 21)))
  | .MOVF_S v43 =>
    (match v43 with
    | (fd'''''''''''''''', v199) =>
      match v199 with
      | (fs'''''''''''''''''''''', cc'''') =>
        word_concat (n2w 560 : word (Fin 11))
          (word_concat cc''''
              (word_concat (n2w 0 : word (Fin 2))
                  (word_concat fs''''''''''''''''''''''
                      (word_concat fd'''''''''''''''' (n2w 17 : word (Fin 6)) : word (Fin 11)) :
                    word (Fin 16)) :
                word (Fin 18)) :
            word (Fin 21)))
  | .MOVN_D v44 =>
    (match v44 with
    | (fd''''''''''''''''''''''''''''''''''''''', v203) =>
      match v203 with
      | (fs'''''''''''''''''''''''''''''''''''''''''''''', rt''''''''') =>
        word_concat (n2w 561 : word (Fin 11))
          (word_concat rt'''''''''
              (word_concat fs''''''''''''''''''''''''''''''''''''''''''''''
                  (word_concat fd''''''''''''''''''''''''''''''''''''''' (n2w 19 : word (Fin 6)) : word (Fin 11)) :
                word (Fin 16)) :
            word (Fin 21)))
  | .MOVN_S v45 =>
    (match v45 with
    | (fd''''''''''''''''''', v207) =>
      match v207 with
      | (fs''''''''''''''''''''''''', rt''''''') =>
        word_concat (n2w 560 : word (Fin 11))
          (word_concat rt'''''''
              (word_concat fs'''''''''''''''''''''''''
                  (word_concat fd''''''''''''''''''' (n2w 19 : word (Fin 6)) : word (Fin 11)) :
                word (Fin 16)) :
            word (Fin 21)))
  | .MOVT v46 =>
    (match v46 with
    | (rd', v211) =>
      match v211 with
      | (rs', cc''''''''''') =>
        word_concat (n2w 0 : word (Fin 6))
          (word_concat rs'
              (word_concat cc'''''''''''
                  (word_concat (n2w 1 : word (Fin 2)) (word_concat rd' (n2w 1 : word (Fin 11)) : word (Fin 16)) :
                    word (Fin 18)) :
                word (Fin 21)) :
            word (Fin 26)))
  | .MOVT_D v47 =>
    (match v47 with
    | (fd''''''''''''''''''''''''''''''''''''', v215) =>
      match v215 with
      | (fs'''''''''''''''''''''''''''''''''''''''''''', cc'''''''') =>
        word_concat (n2w 561 : word (Fin 11))
          (word_concat cc''''''''
              (word_concat (n2w 1 : word (Fin 2))
                  (word_concat fs''''''''''''''''''''''''''''''''''''''''''''
                      (word_concat fd''''''''''''''''''''''''''''''''''''' (n2w 17 : word (Fin 6)) : word (Fin 11)) :
                    word (Fin 16)) :
                word (Fin 18)) :
            word (Fin 21)))
  | .MOVT_S v48 =>
    (match v48 with
    | (fd''''''''''''''''', v219) =>
      match v219 with
      | (fs''''''''''''''''''''''', cc''''') =>
        word_concat (n2w 560 : word (Fin 11))
          (word_concat cc'''''
              (word_concat (n2w 1 : word (Fin 2))
                  (word_concat fs'''''''''''''''''''''''
                      (word_concat fd''''''''''''''''' (n2w 17 : word (Fin 6)) : word (Fin 11)) :
                    word (Fin 16)) :
                word (Fin 18)) :
            word (Fin 21)))
  | .MOVZ_D v49 =>
    (match v49 with
    | (fd'''''''''''''''''''''''''''''''''''''', v223) =>
      match v223 with
      | (fs''''''''''''''''''''''''''''''''''''''''''''', rt'''''''') =>
        word_concat (n2w 561 : word (Fin 11))
          (word_concat rt''''''''
              (word_concat fs'''''''''''''''''''''''''''''''''''''''''''''
                  (word_concat fd'''''''''''''''''''''''''''''''''''''' (n2w 18 : word (Fin 6)) : word (Fin 11)) :
                word (Fin 16)) :
            word (Fin 21)))
  | .MOVZ_S v50 =>
    (match v50 with
    | (fd'''''''''''''''''', v227) =>
      match v227 with
      | (fs'''''''''''''''''''''''', rt'''''') =>
        word_concat (n2w 560 : word (Fin 11))
          (word_concat rt''''''
              (word_concat fs''''''''''''''''''''''''
                  (word_concat fd'''''''''''''''''' (n2w 18 : word (Fin 6)) : word (Fin 11)) :
                word (Fin 16)) :
            word (Fin 21)))
  | .MOV_D v51 =>
    (match v51 with
    | (fd'''''''''''''''''''''''''', fs''''''''''''''''''''''''''''''''') =>
      word_concat (n2w 17952 : word (Fin 16))
        (word_concat fs'''''''''''''''''''''''''''''''''
            (word_concat fd'''''''''''''''''''''''''' (n2w 6 : word (Fin 6)) : word (Fin 11)) :
          word (Fin 16)))
  | .MOV_S v52 =>
    (match v52 with
    | (fd'''''', fs'''''''''''') =>
      word_concat (n2w 17920 : word (Fin 16))
        (word_concat fs'''''''''''' (word_concat fd'''''' (n2w 6 : word (Fin 6)) : word (Fin 11)) : word (Fin 16)))
  | .MSUB_D v53 =>
    (match v53 with
    | (fd''''''''''''''''''''''''''''''''''''''''''''''''''''''', v235) =>
      match v235 with
      | (fr''', v237) =>
        match v237 with
        | (fs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', ft''''''''''''''''') =>
          word_concat (n2w 19 : word (Fin 6))
            (word_concat fr'''
                (word_concat ft'''''''''''''''''
                    (word_concat fs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''
                        (word_concat fd''''''''''''''''''''''''''''''''''''''''''''''''''''''' (n2w 41 : word (Fin 6)) :
                          word (Fin 11)) :
                      word (Fin 16)) :
                  word (Fin 21)) :
              word (Fin 26)))
  | .MSUB_S v54 =>
    (match v54 with
    | (fd'''''''''''''''''''''''''''''''''''''''''''''''''''''', v241) =>
      match v241 with
      | (fr'', v243) =>
        match v243 with
        | (fs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', ft'''''''''''''''') =>
          word_concat (n2w 19 : word (Fin 6))
            (word_concat fr''
                (word_concat ft''''''''''''''''
                    (word_concat fs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''
                        (word_concat fd'''''''''''''''''''''''''''''''''''''''''''''''''''''' (n2w 40 : word (Fin 6)) :
                          word (Fin 11)) :
                      word (Fin 16)) :
                  word (Fin 21)) :
              word (Fin 26)))
  | .MTC1 v55 =>
    (match v55 with
    | (rt''', fs''') =>
      word_concat (n2w 548 : word (Fin 11))
        (word_concat rt''' (word_concat fs''' (n2w 0 : word (Fin 11)) : word (Fin 16)) : word (Fin 21)))
  | .MUL_D v56 =>
    (match v56 with
    | (fd'''''''''''''''''''''', v249) =>
      match v249 with
      | (fs''''''''''''''''''''''''''''', ft''''''') =>
        word_concat (n2w 561 : word (Fin 11))
          (word_concat ft'''''''
              (word_concat fs'''''''''''''''''''''''''''''
                  (word_concat fd'''''''''''''''''''''' (n2w 2 : word (Fin 6)) : word (Fin 11)) :
                word (Fin 16)) :
            word (Fin 21)))
  | .MUL_S v57 =>
    (match v57 with
    | (fd'', v253) =>
      match v253 with
      | (fs'''''''', ft'') =>
        word_concat (n2w 560 : word (Fin 11))
          (word_concat ft''
              (word_concat fs'''''''' (word_concat fd'' (n2w 2 : word (Fin 6)) : word (Fin 11)) : word (Fin 16)) :
            word (Fin 21)))
  | .NEG_D v58 =>
    (match v58 with
    | (fd''''''''''''''''''''''''''', fs'''''''''''''''''''''''''''''''''') =>
      word_concat (n2w 17952 : word (Fin 16))
        (word_concat fs''''''''''''''''''''''''''''''''''
            (word_concat fd''''''''''''''''''''''''''' (n2w 7 : word (Fin 6)) : word (Fin 11)) :
          word (Fin 16)))
  | .NEG_S v59 =>
    (match v59 with
    | (fd''''''', fs''''''''''''') =>
      word_concat (n2w 17920 : word (Fin 16))
        (word_concat fs''''''''''''' (word_concat fd''''''' (n2w 7 : word (Fin 6)) : word (Fin 11)) : word (Fin 16)))
  | .ROUND_L_D v60 =>
    (match v60 with
    | (fd'''''''''''''''''''''''''''', fs''''''''''''''''''''''''''''''''''') =>
      word_concat (n2w 17952 : word (Fin 16))
        (word_concat fs'''''''''''''''''''''''''''''''''''
            (word_concat fd'''''''''''''''''''''''''''' (n2w 8 : word (Fin 6)) : word (Fin 11)) :
          word (Fin 16)))
  | .ROUND_L_S v61 =>
    (match v61 with
    | (fd'''''''', fs'''''''''''''') =>
      word_concat (n2w 17920 : word (Fin 16))
        (word_concat fs'''''''''''''' (word_concat fd'''''''' (n2w 8 : word (Fin 6)) : word (Fin 11)) : word (Fin 16)))
  | .ROUND_W_D v62 =>
    (match v62 with
    | (fd'''''''''''''''''''''''''''''''', fs''''''''''''''''''''''''''''''''''''''') =>
      word_concat (n2w 17952 : word (Fin 16))
        (word_concat fs'''''''''''''''''''''''''''''''''''''''
            (word_concat fd'''''''''''''''''''''''''''''''' (n2w 12 : word (Fin 6)) : word (Fin 11)) :
          word (Fin 16)))
  | .ROUND_W_S v63 =>
    (match v63 with
    | (fd'''''''''''', fs'''''''''''''''''') =>
      word_concat (n2w 17920 : word (Fin 16))
        (word_concat fs'''''''''''''''''' (word_concat fd'''''''''''' (n2w 12 : word (Fin 6)) : word (Fin 11)) :
          word (Fin 16)))
  | .SDC1 v64 =>
    (match v64 with
    | (base'', v269) =>
      match v269 with
      | (offset'', ft'''''''''''') =>
        word_concat (n2w 61 : word (Fin 6))
          (word_concat base'' (word_concat ft'''''''''''' offset'' : word (Fin 21)) : word (Fin 26)))
  | .SDXC1 v65 =>
    (match v65 with
    | (fs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v273) =>
      match v273 with
      | (index''', base''''''') =>
        word_concat (n2w 19 : word (Fin 6))
          (word_concat base'''''''
              (word_concat index'''
                  (word_concat fs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''' (n2w 9 : word (Fin 11)) :
                    word (Fin 16)) :
                word (Fin 21)) :
            word (Fin 26)))
  | .SQRT_D v66 =>
    (match v66 with
    | (fd'''''''''''''''''''''''', fs''''''''''''''''''''''''''''''') =>
      word_concat (n2w 17952 : word (Fin 16))
        (word_concat fs'''''''''''''''''''''''''''''''
            (word_concat fd'''''''''''''''''''''''' (n2w 4 : word (Fin 6)) : word (Fin 11)) :
          word (Fin 16)))
  | .SQRT_S v67 =>
    (match v67 with
    | (fd'''', fs'''''''''') =>
      word_concat (n2w 17920 : word (Fin 16))
        (word_concat fs'''''''''' (word_concat fd'''' (n2w 4 : word (Fin 6)) : word (Fin 11)) : word (Fin 16)))
  | .SUB_D v68 =>
    (match v68 with
    | (fd''''''''''''''''''''', v281) =>
      match v281 with
      | (fs'''''''''''''''''''''''''''', ft'''''') =>
        word_concat (n2w 561 : word (Fin 11))
          (word_concat ft''''''
              (word_concat fs''''''''''''''''''''''''''''
                  (word_concat fd''''''''''''''''''''' (n2w 1 : word (Fin 6)) : word (Fin 11)) :
                word (Fin 16)) :
            word (Fin 21)))
  | .SUB_S v69 =>
    (match v69 with
    | (fd', v285) =>
      match v285 with
      | (fs''''''', ft') =>
        word_concat (n2w 560 : word (Fin 11))
          (word_concat ft'
              (word_concat fs''''''' (word_concat fd' (n2w 1 : word (Fin 6)) : word (Fin 11)) : word (Fin 16)) :
            word (Fin 21)))
  | .SWC1 v70 =>
    (match v70 with
    | (base''', v289) =>
      match v289 with
      | (offset''', ft''''''''''''') =>
        word_concat (n2w 57 : word (Fin 6))
          (word_concat base''' (word_concat ft''''''''''''' offset''' : word (Fin 21)) : word (Fin 26)))
  | .SWXC1 v71 =>
    (match v71 with
    | (fs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v293) =>
      match v293 with
      | (index'', base'''''') =>
        word_concat (n2w 19 : word (Fin 6))
          (word_concat base''''''
              (word_concat index''
                  (word_concat fs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''' (n2w 8 : word (Fin 11)) :
                    word (Fin 16)) :
                word (Fin 21)) :
            word (Fin 26)))
  | .TRUNC_L_D v72 =>
    (match v72 with
    | (fd''''''''''''''''''''''''''''', fs'''''''''''''''''''''''''''''''''''') =>
      word_concat (n2w 17952 : word (Fin 16))
        (word_concat fs''''''''''''''''''''''''''''''''''''
            (word_concat fd''''''''''''''''''''''''''''' (n2w 9 : word (Fin 6)) : word (Fin 11)) :
          word (Fin 16)))
  | .TRUNC_L_S v73 =>
    (match v73 with
    | (fd''''''''', fs''''''''''''''') =>
      word_concat (n2w 17920 : word (Fin 16))
        (word_concat fs''''''''''''''' (word_concat fd''''''''' (n2w 9 : word (Fin 6)) : word (Fin 11)) :
          word (Fin 16)))
  | .TRUNC_W_D v74 =>
    (match v74 with
    | (fd''''''''''''''''''''''''''''''''', fs'''''''''''''''''''''''''''''''''''''''') =>
      word_concat (n2w 17952 : word (Fin 16))
        (word_concat fs''''''''''''''''''''''''''''''''''''''''
            (word_concat fd''''''''''''''''''''''''''''''''' (n2w 13 : word (Fin 6)) : word (Fin 11)) :
          word (Fin 16)))
  | .TRUNC_W_S v75 =>
    (match v75 with
    | (fd''''''''''''', fs''''''''''''''''''') =>
      word_concat (n2w 17920 : word (Fin 16))
        (word_concat fs''''''''''''''''''' (word_concat fd''''''''''''' (n2w 13 : word (Fin 6)) : word (Fin 11)) :
          word (Fin 16)))
  | .UnknownFPInstruction => ARB

/- HOL4: ∀rs rt rd imm5 function. form1 (rs,rt,rd,imm5,function) = 0w @@ rs @@ rt @@ rd @@ imm5 @@ function -/
def form1 : word (Fin 5) × word (Fin 5) × word (Fin 5) × word (Fin 5) × word (Fin 6) → word (Fin 32)
  | (rs, rt, rd, imm5, function) =>
    word_concat (n2w 0 : word (Fin 6))
      (word_concat rs
          (word_concat rt (word_concat rd (word_concat imm5 function : word (Fin 11)) : word (Fin 16)) : word (Fin 21)) :
        word (Fin 26))

/- HOL4: ∀rs function imm. form2 (rs,function,imm) = 1w @@ rs @@ function @@ imm -/
def form2 : word (Fin 5) × word (Fin 5) × word (Fin 16) → word (Fin 32)
  | (rs, function, imm) =>
    word_concat (n2w 1 : word (Fin 6)) (word_concat rs (word_concat function imm : word (Fin 21)) : word (Fin 26))

/- HOL4: ∀function rt rd sel. form3 (function,rt,rd,sel) = 16w @@ function @@ rt @@ rd @@ 0w @@ sel -/
def form3 : word (Fin 5) × word (Fin 5) × word (Fin 5) × word (Fin 3) → word (Fin 32)
  | (function, rt, rd, sel) =>
    word_concat (n2w 16 : word (Fin 6))
      (word_concat function
          (word_concat rt (word_concat rd (word_concat (n2w 0 : word (Fin 8)) sel : word (Fin 11)) : word (Fin 16)) :
            word (Fin 21)) :
        word (Fin 26))

/- HOL4: ∀function rs rt imm. form4 (function,rs,rt,imm) = function @@ rs @@ rt @@ imm -/
def form4 : word (Fin 6) × word (Fin 5) × word (Fin 5) × word (Fin 16) → word (Fin 32)
  | (function, rs, rt, imm) =>
    word_concat function (word_concat rs (word_concat rt imm : word (Fin 21)) : word (Fin 26))

/- HOL4: ∀rs rt rd function. form5 (rs,rt,rd,function) = 28w @@ rs @@ rt @@ rd @@ 0w @@ function -/
def form5 : word (Fin 5) × word (Fin 5) × word (Fin 5) × word (Fin 6) → word (Fin 32)
  | (rs, rt, rd, function) =>
    word_concat (n2w 28 : word (Fin 6))
      (word_concat rs
          (word_concat rt (word_concat rd (word_concat (n2w 0 : word (Fin 5)) function : word (Fin 11)) : word (Fin 16)) :
            word (Fin 21)) :
        word (Fin 26))

/- HOL4: ∀rt rd function. form6 (rt,rd,function) = 31w @@ 0w @@ rt @@ rd @@ 0w @@ function -/
def form6 : word (Fin 5) × word (Fin 5) × word (Fin 6) → word (Fin 32)
  | (rt, rd, function) =>
    word_concat (n2w 31 : word (Fin 6))
      (word_concat (n2w 0 : word (Fin 5))
          (word_concat rt (word_concat rd (word_concat (n2w 0 : word (Fin 5)) function : word (Fin 11)) : word (Fin 16)) :
            word (Fin 21)) :
        word (Fin 26))

/- HOL4: ∀i. Encode i =
      case i of
        ArithI (ADDI (rs'⁶³',rt'⁵⁶',imm'²⁰')) => form4 (8w,rs'⁶³',rt'⁵⁶',imm'²⁰')
      | ArithI (ADDIU (rs'⁶⁴',rt'⁵⁷',imm'²¹')) => form4 (9w,rs'⁶⁴',rt'⁵⁷',imm'²¹')
      | ArithI (ANDI (rs'⁶⁷',rt'⁶⁰',imm'²⁴')) => form4 (12w,rs'⁶⁷',rt'⁶⁰',imm'²⁴')
      | ArithI (DADDI (rs'⁷⁴',rt'⁶⁶',imm'³²')) => form4 (24w,rs'⁷⁴',rt'⁶⁶',imm'³²')
      | ArithI (DADDIU (rs'⁷⁵',rt'⁶⁷',imm'³³')) => form4 (25w,rs'⁷⁵',rt'⁶⁷',imm'³³')
      | ArithI (LUI (rt'⁶³',imm'²⁷')) => form4 (15w,0w,rt'⁶³',imm'²⁷')
      | ArithI (ORI (rs'⁶⁸',rt'⁶¹',imm'²⁵')) => form4 (13w,rs'⁶⁸',rt'⁶¹',imm'²⁵')
      | ArithI (SLTI (rs'⁶⁵',rt'⁵⁸',imm'²²')) => form4 (10w,rs'⁶⁵',rt'⁵⁸',imm'²²')
      | ArithI (SLTIU (rs'⁶⁶',rt'⁵⁹',imm'²³')) => form4 (11w,rs'⁶⁶',rt'⁵⁹',imm'²³')
      | ArithI (XORI (rs'⁶⁹',rt'⁶²',imm'²⁶')) => form4 (14w,rs'⁶⁹',rt'⁶²',imm'²⁶')
      | ArithR (ADD (rs'²⁵',rt'²⁴',rd'¹⁵')) => form1 (rs'²⁵',rt'²⁴',rd'¹⁵',0w,32w)
      | ArithR (ADDU (rs'²⁶',rt'²⁵',rd'¹⁶')) => form1 (rs'²⁶',rt'²⁵',rd'¹⁶',0w,33w)
      | ArithR (AND (rs'²⁹',rt'²⁸',rd'¹⁹')) => form1 (rs'²⁹',rt'²⁸',rd'¹⁹',0w,36w)
      | ArithR (DADD (rs'³⁵',rt'³⁴',rd'²⁵')) => form1 (rs'³⁵',rt'³⁴',rd'²⁵',0w,44w)
      | ArithR (DADDU (rs'³⁶',rt'³⁵',rd'²⁶')) => form1 (rs'³⁶',rt'³⁵',rd'²⁶',0w,45w)
      | ArithR (DSUB (rs'³⁷',rt'³⁶',rd'²⁷')) => form1 (rs'³⁷',rt'³⁶',rd'²⁷',0w,46w)
      | ArithR (DSUBU (rs'³⁸',rt'³⁷',rd'²⁸')) => form1 (rs'³⁸',rt'³⁷',rd'²⁸',0w,47w)
      | ArithR (MOVN (rs'²⁴',rt'²³',rd'¹⁴')) => form1 (rs'²⁴',rt'²³',rd'¹⁴',0w,11w)
      | ArithR (MOVZ (rs'²³',rt'²²',rd'¹³')) => form1 (rs'²³',rt'²²',rd'¹³',0w,10w)
      | ArithR (NOR (rs'³²',rt'³¹',rd'²²')) => form1 (rs'³²',rt'³¹',rd'²²',0w,39w)
      | ArithR (OR (rs'³⁰',rt'²⁹',rd'²⁰')) => form1 (rs'³⁰',rt'²⁹',rd'²⁰',0w,37w)
      | ArithR (SLT (rs'³³',rt'³²',rd'²³')) => form1 (rs'³³',rt'³²',rd'²³',0w,42w)
      | ArithR (SLTU (rs'³⁴',rt'³³',rd'²⁴')) => form1 (rs'³⁴',rt'³³',rd'²⁴',0w,43w)
      | ArithR (SUB (rs'²⁷',rt'²⁶',rd'¹⁷')) => form1 (rs'²⁷',rt'²⁶',rd'¹⁷',0w,34w)
      | ArithR (SUBU (rs'²⁸',rt'²⁷',rd'¹⁸')) => form1 (rs'²⁸',rt'²⁷',rd'¹⁸',0w,35w)
      | ArithR (XOR (rs'³¹',rt'³⁰',rd'²¹')) => form1 (rs'³¹',rt'³⁰',rd'²¹',0w,38w)
      | BREAK => w2w 13w
      | Branch (BEQ (rs'⁵⁹',rt'⁵⁴',imm'¹⁶')) => form4 (4w,rs'⁵⁹',rt'⁵⁴',imm'¹⁶')
      | Branch (BEQL (rs'⁷⁰',rt'⁶⁴',imm'²⁸')) => form4 (20w,rs'⁷⁰',rt'⁶⁴',imm'²⁸')
      | Branch (BGEZ (rs'⁴⁶',imm')) => form2 (rs'⁴⁶',1w,imm')
      | Branch (BGEZAL (rs'⁵⁶',imm'¹¹')) => form2 (rs'⁵⁶',17w,imm'¹¹')
      | Branch (BGEZALL (rs'⁵⁸',imm'¹³')) => form2 (rs'⁵⁸',19w,imm'¹³')
      | Branch (BGEZL (rs'⁴⁸',imm'³')) => form2 (rs'⁴⁸',3w,imm'³')
      | Branch (BGTZ (rs'⁶²',imm'¹⁹')) => form4 (7w,rs'⁶²',0w,imm'¹⁹')
      | Branch (BGTZL (rs'⁷³',imm'³¹')) => form4 (23w,rs'⁷³',0w,imm'³¹')
      | Branch (BLEZ (rs'⁶¹',imm'¹⁸')) => form4 (6w,rs'⁶¹',0w,imm'¹⁸')
      | Branch (BLEZL (rs'⁷²',imm'³⁰')) => form4 (22w,rs'⁷²',0w,imm'³⁰')
      | Branch (BLTZ (rs'⁴⁵',imm)) => form2 (rs'⁴⁵',0w,imm)
      | Branch (BLTZAL (rs'⁵⁵',imm'¹⁰')) => form2 (rs'⁵⁵',16w,imm'¹⁰')
      | Branch (BLTZALL (rs'⁵⁷',imm'¹²')) => form2 (rs'⁵⁷',18w,imm'¹²')
      | Branch (BLTZL (rs'⁴⁷',imm'')) => form2 (rs'⁴⁷',2w,imm'')
      | Branch (BNE (rs'⁶⁰',rt'⁵⁵',imm'¹⁷')) => form4 (5w,rs'⁶⁰',rt'⁵⁵',imm'¹⁷')
      | Branch (BNEL (rs'⁷¹',rt'⁶⁵',imm'²⁹')) => form4 (21w,rs'⁷¹',rt'⁶⁵',imm'²⁹')
      | Branch (J imm'¹⁴') => 2w @@ imm'¹⁴'
      | Branch (JAL imm'¹⁵') => 3w @@ imm'¹⁵'
      | Branch (JALR (rs'⁴',rd'⁶')) => form1 (rs'⁴',0w,rd'⁶',0w,9w)
      | Branch (JR rs'³') => form1 (rs'³',0w,0w,0w,8w)
      | CACHE (rs'⁹⁹',opn,imm'⁵⁷') => form4 (47w,rs'⁹⁹',opn,imm'⁵⁷')
      | COP1 j => COP1Encode j
      | CP (DMFC0 (rt'⁵¹',rd'³⁶',sel')) => form3 (1w,rt'⁵¹',rd'³⁶',sel')
      | CP (DMTC0 (rt'⁵³',rd'³⁸',sel'³')) => form3 (5w,rt'⁵³',rd'³⁸',sel'³')
      | CP (MFC0 (rt'⁵⁰',rd'³⁵',sel)) => form3 (0w,rt'⁵⁰',rd'³⁵',sel)
      | CP (MTC0 (rt'⁵²',rd'³⁷',sel'')) => form3 (4w,rt'⁵²',rd'³⁷',sel'')
      | ERET => 0x42000018w
      | Load (LB (rs'⁷⁸',rt'⁷⁰',imm'³⁶')) => form4 (32w,rs'⁷⁸',rt'⁷⁰',imm'³⁶')
      | Load (LBU (rs'⁸²',rt'⁷⁴',imm'⁴⁰')) => form4 (36w,rs'⁸²',rt'⁷⁴',imm'⁴⁰')
      | Load (LD (rs'⁹⁵',rt'⁸⁷',imm'⁵³')) => form4 (55w,rs'⁹⁵',rt'⁸⁷',imm'⁵³')
      | Load (LDL (rs'⁷⁶',rt'⁶⁸',imm'³⁴')) => form4 (26w,rs'⁷⁶',rt'⁶⁸',imm'³⁴')
      | Load (LDR (rs'⁷⁷',rt'⁶⁹',imm'³⁵')) => form4 (27w,rs'⁷⁷',rt'⁶⁹',imm'³⁵')
      | Load (LH (rs'⁷⁹',rt'⁷¹',imm'³⁷')) => form4 (33w,rs'⁷⁹',rt'⁷¹',imm'³⁷')
      | Load (LHU (rs'⁸³',rt'⁷⁵',imm'⁴¹')) => form4 (37w,rs'⁸³',rt'⁷⁵',imm'⁴¹')
      | Load (LL (rs'⁹³',rt'⁸⁵',imm'⁵¹')) => form4 (48w,rs'⁹³',rt'⁸⁵',imm'⁵¹')
      | Load (LLD (rs'⁹⁴',rt'⁸⁶',imm'⁵²')) => form4 (52w,rs'⁹⁴',rt'⁸⁶',imm'⁵²')
      | Load (LW (rs'⁸¹',rt'⁷³',imm'³⁹')) => form4 (35w,rs'⁸¹',rt'⁷³',imm'³⁹')
      | Load (LWL (rs'⁸⁰',rt'⁷²',imm'³⁸')) => form4 (34w,rs'⁸⁰',rt'⁷²',imm'³⁸')
      | Load (LWR (rs'⁸⁴',rt'⁷⁶',imm'⁴²')) => form4 (38w,rs'⁸⁴',rt'⁷⁶',imm'⁴²')
      | Load (LWU (rs'⁸⁵',rt'⁷⁷',imm'⁴³')) => form4 (39w,rs'⁸⁵',rt'⁷⁷',imm'⁴³')
      | MultDiv (DDIV (rs'²¹',rt'²⁰')) => form1 (rs'²¹',rt'²⁰',0w,0w,30w)
      | MultDiv (DDIVU (rs'²²',rt'²¹')) => form1 (rs'²²',rt'²¹',0w,0w,31w)
      | MultDiv ($DIV (rs'¹⁷',rt'¹⁶')) => form1 (rs'¹⁷',rt'¹⁶',0w,0w,26w)
      | MultDiv (DIVU (rs'¹⁸',rt'¹⁷')) => form1 (rs'¹⁸',rt'¹⁷',0w,0w,27w)
      | MultDiv (DMULT (rs'¹⁹',rt'¹⁸')) => form1 (rs'¹⁹',rt'¹⁸',0w,0w,28w)
      | MultDiv (DMULTU (rs'²⁰',rt'¹⁹')) => form1 (rs'²⁰',rt'¹⁹',0w,0w,29w)
      | MultDiv (MADD (rs'¹⁰',rt'⁹')) => form5 (rs'¹⁰',rt'⁹',0w,0w)
      | MultDiv (MADDU (rs'¹¹',rt'¹⁰')) => form5 (rs'¹¹',rt'¹⁰',0w,1w)
      | MultDiv (MFHI rd'⁷') => form1 (0w,0w,rd'⁷',0w,16w)
      | MultDiv (MFLO rd'⁸') => form1 (0w,0w,rd'⁸',0w,18w)
      | MultDiv (MSUB (rs'¹²',rt'¹¹')) => form5 (rs'¹²',rt'¹¹',0w,4w)
      | MultDiv (MSUBU (rs'¹³',rt'¹²')) => form5 (rs'¹³',rt'¹²',0w,5w)
      | MultDiv (MTHI rs'⁵') => form1 (rs'⁵',0w,0w,0w,17w)
      | MultDiv (MTLO rs'⁶') => form1 (rs'⁶',0w,0w,0w,19w)
      | MultDiv (MUL (rs'¹⁴',rt'¹³',rd'¹²')) => form5 (rs'¹⁴',rt'¹³',rd'¹²',2w)
      | MultDiv (MULT (rs'¹⁵',rt'¹⁴')) => form1 (rs'¹⁵',rt'¹⁴',0w,0w,24w)
      | MultDiv (MULTU (rs'¹⁶',rt'¹⁵')) => form1 (rs'¹⁶',rt'¹⁵',0w,0w,25w)
      | RDHWR (rt'⁹¹',rd'³⁹') => form6 (rt'⁹¹',rd'³⁹',59w)
      | ReservedInstruction => 0w
      | SYNC imm5'⁹' => w2w (imm5'⁹' @@ 15w)
      | SYSCALL => w2w 12w
      | Shift (DSLL (rt'⁴⁴',rd'²⁹',imm5'³')) => form1 (0w,rt'⁴⁴',rd'²⁹',imm5'³',56w)
      | Shift (DSLL32 (rt'⁴⁷',rd'³²',imm5'⁶')) => form1 (0w,rt'⁴⁷',rd'³²',imm5'⁶',60w)
      | Shift (DSLLV (rs'⁷',rt'⁶',rd'⁹')) => form1 (rs'⁷',rt'⁶',rd'⁹',0w,20w)
      | Shift (DSRA (rt'⁴⁶',rd'³¹',imm5'⁵')) => form1 (0w,rt'⁴⁶',rd'³¹',imm5'⁵',59w)
      | Shift (DSRA32 (rt'⁴⁹',rd'³⁴',imm5'⁸')) => form1 (0w,rt'⁴⁹',rd'³⁴',imm5'⁸',63w)
      | Shift (DSRAV (rs'⁹',rt'⁸',rd'¹¹')) => form1 (rs'⁹',rt'⁸',rd'¹¹',0w,23w)
      | Shift (DSRL (rt'⁴⁵',rd'³⁰',imm5'⁴')) => form1 (0w,rt'⁴⁵',rd'³⁰',imm5'⁴',58w)
      | Shift (DSRL32 (rt'⁴⁸',rd'³³',imm5'⁷')) => form1 (0w,rt'⁴⁸',rd'³³',imm5'⁷',62w)
      | Shift (DSRLV (rs'⁸',rt'⁷',rd'¹⁰')) => form1 (rs'⁸',rt'⁷',rd'¹⁰',0w,22w)
      | Shift (SLL (rt,rd,imm5)) => form1 (0w,rt,rd,imm5,0w)
      | Shift (SLLV (rs,rt'³',rd'³')) => form1 (rs,rt'³',rd'³',0w,4w)
      | Shift (SRA (rt'',rd'',imm5'')) => form1 (0w,rt'',rd'',imm5'',3w)
      | Shift (SRAV (rs'',rt'⁵',rd'⁵')) => form1 (rs'',rt'⁵',rd'⁵',0w,7w)
      | Shift (SRL (rt',rd',imm5')) => form1 (0w,rt',rd',imm5',2w)
      | Shift (SRLV (rs',rt'⁴',rd'⁴')) => form1 (rs',rt'⁴',rd'⁴',0w,6w)
      | Store (SB (rs'⁸⁶',rt'⁷⁸',imm'⁴⁴')) => form4 (40w,rs'⁸⁶',rt'⁷⁸',imm'⁴⁴')
      | Store (SC (rs'⁹⁶',rt'⁸⁸',imm'⁵⁴')) => form4 (56w,rs'⁹⁶',rt'⁸⁸',imm'⁵⁴')
      | Store (SCD (rs'⁹⁷',rt'⁸⁹',imm'⁵⁵')) => form4 (60w,rs'⁹⁷',rt'⁸⁹',imm'⁵⁵')
      | Store (SD (rs'⁹⁸',rt'⁹⁰',imm'⁵⁶')) => form4 (63w,rs'⁹⁸',rt'⁹⁰',imm'⁵⁶')
      | Store (SDL (rs'⁹⁰',rt'⁸²',imm'⁴⁸')) => form4 (44w,rs'⁹⁰',rt'⁸²',imm'⁴⁸')
      | Store (SDR (rs'⁹¹',rt'⁸³',imm'⁴⁹')) => form4 (45w,rs'⁹¹',rt'⁸³',imm'⁴⁹')
      | Store (SH (rs'⁸⁷',rt'⁷⁹',imm'⁴⁵')) => form4 (41w,rs'⁸⁷',rt'⁷⁹',imm'⁴⁵')
      | Store (SW (rs'⁸⁹',rt'⁸¹',imm'⁴⁷')) => form4 (43w,rs'⁸⁹',rt'⁸¹',imm'⁴⁷')
      | Store (SWL (rs'⁸⁸',rt'⁸⁰',imm'⁴⁶')) => form4 (42w,rs'⁸⁸',rt'⁸⁰',imm'⁴⁶')
      | Store (SWR (rs'⁹²',rt'⁸⁴',imm'⁵⁰')) => form4 (46w,rs'⁹²',rt'⁸⁴',imm'⁵⁰')
      | TLBP => 0x42000008w
      | TLBR => 0x42000001w
      | TLBWI => 0x42000002w
      | TLBWR => 0x42000006w
      | Trap (TEQ (rs'⁴³',rt'⁴²')) => form1 (rs'⁴³',rt'⁴²',0w,0w,52w)
      | Trap (TEQI (rs'⁵³',imm'⁸')) => form2 (rs'⁵³',12w,imm'⁸')
      | Trap (TGE (rs'³⁹',rt'³⁸')) => form1 (rs'³⁹',rt'³⁸',0w,0w,48w)
      | Trap (TGEI (rs'⁴⁹',imm'⁴')) => form2 (rs'⁴⁹',8w,imm'⁴')
      | Trap (TGEIU (rs'⁵⁰',imm'⁵')) => form2 (rs'⁵⁰',9w,imm'⁵')
      | Trap (TGEU (rs'⁴⁰',rt'³⁹')) => form1 (rs'⁴⁰',rt'³⁹',0w,0w,49w)
      | Trap (TLT (rs'⁴¹',rt'⁴⁰')) => form1 (rs'⁴¹',rt'⁴⁰',0w,0w,50w)
      | Trap (TLTI (rs'⁵¹',imm'⁶')) => form2 (rs'⁵¹',10w,imm'⁶')
      | Trap (TLTIU (rs'⁵²',imm'⁷')) => form2 (rs'⁵²',11w,imm'⁷')
      | Trap (TLTU (rs'⁴²',rt'⁴¹')) => form1 (rs'⁴²',rt'⁴¹',0w,0w,51w)
      | Trap (TNE (rs'⁴⁴',rt'⁴³')) => form1 (rs'⁴⁴',rt'⁴³',0w,0w,54w)
      | Trap (TNEI (rs'⁵⁴',imm'⁹')) => form2 (rs'⁵⁴',14w,imm'⁹')
      | Unpredictable => 0x7F00000w
      | WAIT => 0x42000020w -/
def Encode (i : instruction) : word (Fin 32) :=
  match i with
  | .ArithI v =>
    (match v with
    | .ADDI v13 =>
      (match v13 with
      | (rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v24) =>
        match v24 with
        | (rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm'''''''''''''''''''') =>
          form4
            (n2w 8, rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm''''''''''''''''''''))
    | .ADDIU v14 =>
      (match v14 with
      | (rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v28) =>
        match v28 with
        | (rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm''''''''''''''''''''') =>
          form4
            (n2w 9, rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm'''''''''''''''''''''))
    | .ANDI v15 =>
      (match v15 with
      | (rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v32) =>
        match v32 with
        | (rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm'''''''''''''''''''''''') =>
          form4
            (n2w 12, rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm''''''''''''''''''''''''))
    | .DADDI v16 =>
      (match v16 with
      | (rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v36) =>
        match v36 with
        | (rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm'''''''''''''''''''''''''''''''') =>
          form4
            (n2w 24, rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              imm''''''''''''''''''''''''''''''''))
    | .DADDIU v17 =>
      (match v17 with
      | (rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v40) =>
        match v40 with
        |
        (rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm''''''''''''''''''''''''''''''''') =>
          form4
            (n2w 25, rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              imm'''''''''''''''''''''''''''''''''))
    | .LUI v18 =>
      (match v18 with
      | (rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm''''''''''''''''''''''''''') =>
        form4
          (n2w 15, n2w 0, rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
            imm'''''''''''''''''''''''''''))
    | .ORI v19 =>
      (match v19 with
      | (rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v46) =>
        match v46 with
        | (rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm''''''''''''''''''''''''') =>
          form4
            (n2w 13, rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm'''''''''''''''''''''''''))
    | .SLTI v20 =>
      (match v20 with
      | (rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v50) =>
        match v50 with
        | (rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm'''''''''''''''''''''') =>
          form4
            (n2w 10, rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm''''''''''''''''''''''))
    | .SLTIU v21 =>
      (match v21 with
      | (rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v54) =>
        match v54 with
        | (rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm''''''''''''''''''''''') =>
          form4
            (n2w 11, rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm'''''''''''''''''''''''))
    | .XORI v22 =>
      match v22 with
      | (rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v58) =>
        match v58 with
        | (rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm'''''''''''''''''''''''''') =>
          form4
            (n2w 14, rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm''''''''''''''''''''''''''))
  | .ArithR v1 =>
    (match v1 with
    | .ADD v61 =>
      (match v61 with
      | (rs''''''''''''''''''''''''', v78) =>
        match v78 with
        | (rt'''''''''''''''''''''''', rd''''''''''''''') =>
          form1 (rs''''''''''''''''''''''''', rt'''''''''''''''''''''''', rd''''''''''''''', n2w 0, n2w 32))
    | .ADDU v62 =>
      (match v62 with
      | (rs'''''''''''''''''''''''''', v82) =>
        match v82 with
        | (rt''''''''''''''''''''''''', rd'''''''''''''''') =>
          form1 (rs'''''''''''''''''''''''''', rt''''''''''''''''''''''''', rd'''''''''''''''', n2w 0, n2w 33))
    | .AND v63 =>
      (match v63 with
      | (rs''''''''''''''''''''''''''''', v86) =>
        match v86 with
        | (rt'''''''''''''''''''''''''''', rd''''''''''''''''''') =>
          form1 (rs''''''''''''''''''''''''''''', rt'''''''''''''''''''''''''''', rd''''''''''''''''''', n2w 0, n2w 36))
    | .DADD v64 =>
      (match v64 with
      | (rs''''''''''''''''''''''''''''''''''', v90) =>
        match v90 with
        | (rt'''''''''''''''''''''''''''''''''', rd''''''''''''''''''''''''') =>
          form1
            (rs''''''''''''''''''''''''''''''''''', rt'''''''''''''''''''''''''''''''''', rd''''''''''''''''''''''''',
              n2w 0, n2w 44))
    | .DADDU v65 =>
      (match v65 with
      | (rs'''''''''''''''''''''''''''''''''''', v94) =>
        match v94 with
        | (rt''''''''''''''''''''''''''''''''''', rd'''''''''''''''''''''''''') =>
          form1
            (rs'''''''''''''''''''''''''''''''''''', rt''''''''''''''''''''''''''''''''''',
              rd'''''''''''''''''''''''''', n2w 0, n2w 45))
    | .DSUB v66 =>
      (match v66 with
      | (rs''''''''''''''''''''''''''''''''''''', v98) =>
        match v98 with
        | (rt'''''''''''''''''''''''''''''''''''', rd''''''''''''''''''''''''''') =>
          form1
            (rs''''''''''''''''''''''''''''''''''''', rt'''''''''''''''''''''''''''''''''''',
              rd''''''''''''''''''''''''''', n2w 0, n2w 46))
    | .DSUBU v67 =>
      (match v67 with
      | (rs'''''''''''''''''''''''''''''''''''''', v102) =>
        match v102 with
        | (rt''''''''''''''''''''''''''''''''''''', rd'''''''''''''''''''''''''''') =>
          form1
            (rs'''''''''''''''''''''''''''''''''''''', rt''''''''''''''''''''''''''''''''''''',
              rd'''''''''''''''''''''''''''', n2w 0, n2w 47))
    | .MOVN v68 =>
      (match v68 with
      | (rs'''''''''''''''''''''''', v106) =>
        match v106 with
        | (rt''''''''''''''''''''''', rd'''''''''''''') =>
          form1 (rs'''''''''''''''''''''''', rt''''''''''''''''''''''', rd'''''''''''''', n2w 0, n2w 11))
    | .MOVZ v69 =>
      (match v69 with
      | (rs''''''''''''''''''''''', v110) =>
        match v110 with
        | (rt'''''''''''''''''''''', rd''''''''''''') =>
          form1 (rs''''''''''''''''''''''', rt'''''''''''''''''''''', rd''''''''''''', n2w 0, n2w 10))
    | .NOR v70 =>
      (match v70 with
      | (rs'''''''''''''''''''''''''''''''', v114) =>
        match v114 with
        | (rt''''''''''''''''''''''''''''''', rd'''''''''''''''''''''') =>
          form1
            (rs'''''''''''''''''''''''''''''''', rt''''''''''''''''''''''''''''''', rd'''''''''''''''''''''', n2w 0,
              n2w 39))
    | .OR v71 =>
      (match v71 with
      | (rs'''''''''''''''''''''''''''''', v118) =>
        match v118 with
        | (rt''''''''''''''''''''''''''''', rd'''''''''''''''''''') =>
          form1
            (rs'''''''''''''''''''''''''''''', rt''''''''''''''''''''''''''''', rd'''''''''''''''''''', n2w 0, n2w 37))
    | .SLT v72 =>
      (match v72 with
      | (rs''''''''''''''''''''''''''''''''', v122) =>
        match v122 with
        | (rt'''''''''''''''''''''''''''''''', rd''''''''''''''''''''''') =>
          form1
            (rs''''''''''''''''''''''''''''''''', rt'''''''''''''''''''''''''''''''', rd''''''''''''''''''''''', n2w 0,
              n2w 42))
    | .SLTU v73 =>
      (match v73 with
      | (rs'''''''''''''''''''''''''''''''''', v126) =>
        match v126 with
        | (rt''''''''''''''''''''''''''''''''', rd'''''''''''''''''''''''') =>
          form1
            (rs'''''''''''''''''''''''''''''''''', rt''''''''''''''''''''''''''''''''', rd'''''''''''''''''''''''',
              n2w 0, n2w 43))
    | .SUB v74 =>
      (match v74 with
      | (rs''''''''''''''''''''''''''', v130) =>
        match v130 with
        | (rt'''''''''''''''''''''''''', rd''''''''''''''''') =>
          form1 (rs''''''''''''''''''''''''''', rt'''''''''''''''''''''''''', rd''''''''''''''''', n2w 0, n2w 34))
    | .SUBU v75 =>
      (match v75 with
      | (rs'''''''''''''''''''''''''''', v134) =>
        match v134 with
        | (rt''''''''''''''''''''''''''', rd'''''''''''''''''') =>
          form1 (rs'''''''''''''''''''''''''''', rt''''''''''''''''''''''''''', rd'''''''''''''''''', n2w 0, n2w 35))
    | .XOR v76 =>
      match v76 with
      | (rs''''''''''''''''''''''''''''''', v138) =>
        match v138 with
        | (rt'''''''''''''''''''''''''''''', rd''''''''''''''''''''') =>
          form1
            (rs''''''''''''''''''''''''''''''', rt'''''''''''''''''''''''''''''', rd''''''''''''''''''''', n2w 0,
              n2w 38))
  | .BREAK => w2w (n2w 13 : word (Fin 6))
  | .Branch v2 =>
    (match v2 with
    | .BEQ v141 =>
      (match v141 with
      | (rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v162) =>
        match v162 with
        | (rt'''''''''''''''''''''''''''''''''''''''''''''''''''''', imm'''''''''''''''') =>
          form4
            (n2w 4, rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt'''''''''''''''''''''''''''''''''''''''''''''''''''''', imm''''''''''''''''))
    | .BEQL v142 =>
      (match v142 with
      | (rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v166) =>
        match v166 with
        | (rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm'''''''''''''''''''''''''''') =>
          form4
            (n2w 20, rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm''''''''''''''''''''''''''''))
    | .BGEZ v143 =>
      (match v143 with
      | (rs'''''''''''''''''''''''''''''''''''''''''''''', imm') =>
        form2 (rs'''''''''''''''''''''''''''''''''''''''''''''', n2w 1, imm'))
    | .BGEZAL v144 =>
      (match v144 with
      | (rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm''''''''''') =>
        form2 (rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''', n2w 17, imm'''''''''''))
    | .BGEZALL v145 =>
      (match v145 with
      | (rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm''''''''''''') =>
        form2 (rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''', n2w 19, imm'''''''''''''))
    | .BGEZL v146 =>
      (match v146 with
      | (rs'''''''''''''''''''''''''''''''''''''''''''''''', imm''') =>
        form2 (rs'''''''''''''''''''''''''''''''''''''''''''''''', n2w 3, imm'''))
    | .BGTZ v147 =>
      (match v147 with
      | (rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm''''''''''''''''''') =>
        form4 (n2w 7, rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', n2w 0, imm'''''''''''''''''''))
    | .BGTZL v148 =>
      (match v148 with
      |
      (rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
          imm''''''''''''''''''''''''''''''') =>
        form4
          (n2w 23, rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', n2w 0,
            imm'''''''''''''''''''''''''''''''))
    | .BLEZ v149 =>
      (match v149 with
      | (rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm'''''''''''''''''') =>
        form4 (n2w 6, rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', n2w 0, imm''''''''''''''''''))
    | .BLEZL v150 =>
      (match v150 with
      |
      (rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm'''''''''''''''''''''''''''''') =>
        form4
          (n2w 22, rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', n2w 0,
            imm''''''''''''''''''''''''''''''))
    | .BLTZ v151 =>
      (match v151 with
      | (rs''''''''''''''''''''''''''''''''''''''''''''', imm) =>
        form2 (rs''''''''''''''''''''''''''''''''''''''''''''', n2w 0, imm))
    | .BLTZAL v152 =>
      (match v152 with
      | (rs''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm'''''''''') =>
        form2 (rs''''''''''''''''''''''''''''''''''''''''''''''''''''''', n2w 16, imm''''''''''))
    | .BLTZALL v153 =>
      (match v153 with
      | (rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm'''''''''''') =>
        form2 (rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''', n2w 18, imm''''''''''''))
    | .BLTZL v154 =>
      (match v154 with
      | (rs''''''''''''''''''''''''''''''''''''''''''''''', imm'') =>
        form2 (rs''''''''''''''''''''''''''''''''''''''''''''''', n2w 2, imm''))
    | .BNE v155 =>
      (match v155 with
      | (rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v194) =>
        match v194 with
        | (rt''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm''''''''''''''''') =>
          form4
            (n2w 5, rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm'''''''''''''''''))
    | .BNEL v156 =>
      (match v156 with
      | (rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v198) =>
        match v198 with
        | (rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm''''''''''''''''''''''''''''') =>
          form4
            (n2w 21, rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', imm'''''''''''''''''''''''''''''))
    | .J imm'''''''''''''' => word_concat (n2w 2 : word (Fin 6)) imm''''''''''''''
    | .JAL imm''''''''''''''' => word_concat (n2w 3 : word (Fin 6)) imm'''''''''''''''
    | .JALR v159 =>
      (match v159 with
      | (rs'''', rd'''''') => form1 (rs'''', n2w 0, rd'''''', n2w 0, n2w 9))
    | .JR rs''' => form1 (rs''', n2w 0, n2w 0, n2w 0, n2w 8))
  | .CACHE v3 =>
    (match v3 with
    | (rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v204) =>
      match v204 with
      | (opn, imm''''''''''''''''''''''''''''''''''''''''''''''''''''''''') =>
        form4
          (n2w 47,
            rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', opn,
            imm'''''''''''''''''''''''''''''''''''''''''''''''''''''''''))
  | .COP1 j => COP1Encode j
  | .CP v5 =>
    (match v5 with
    | .DMFC0 v207 =>
      (match v207 with
      | (rt''''''''''''''''''''''''''''''''''''''''''''''''''', v212) =>
        match v212 with
        | (rd'''''''''''''''''''''''''''''''''''', sel') =>
          form3
            (n2w 1, rt''''''''''''''''''''''''''''''''''''''''''''''''''', rd'''''''''''''''''''''''''''''''''''',
              sel'))
    | .DMTC0 v208 =>
      (match v208 with
      | (rt''''''''''''''''''''''''''''''''''''''''''''''''''''', v216) =>
        match v216 with
        | (rd'''''''''''''''''''''''''''''''''''''', sel''') =>
          form3
            (n2w 5, rt''''''''''''''''''''''''''''''''''''''''''''''''''''', rd'''''''''''''''''''''''''''''''''''''',
              sel'''))
    | .MFC0 v209 =>
      (match v209 with
      | (rt'''''''''''''''''''''''''''''''''''''''''''''''''', v220) =>
        match v220 with
        | (rd''''''''''''''''''''''''''''''''''', sel) =>
          form3
            (n2w 0, rt'''''''''''''''''''''''''''''''''''''''''''''''''', rd''''''''''''''''''''''''''''''''''', sel))
    | .MTC0 v210 =>
      match v210 with
      | (rt'''''''''''''''''''''''''''''''''''''''''''''''''''', v224) =>
        match v224 with
        | (rd''''''''''''''''''''''''''''''''''''', sel'') =>
          form3
            (n2w 4, rt'''''''''''''''''''''''''''''''''''''''''''''''''''', rd''''''''''''''''''''''''''''''''''''',
              sel''))
  | .ERET => n2w 1107296280
  | .Load v6 =>
    (match v6 with
    | .LB v227 =>
      (match v227 with
      | (rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v241) =>
        match v241 with
        |
        (rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
            imm'''''''''''''''''''''''''''''''''''') =>
          form4
            (n2w 32, rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              imm''''''''''''''''''''''''''''''''''''))
    | .LBU v228 =>
      (match v228 with
      | (rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v245) =>
        match v245 with
        |
        (rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
            imm'''''''''''''''''''''''''''''''''''''''') =>
          form4
            (n2w 36, rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              imm''''''''''''''''''''''''''''''''''''''''))
    | .LD v229 =>
      (match v229 with
      | (rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v249) =>
        match v249 with
        |
        (rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
            imm''''''''''''''''''''''''''''''''''''''''''''''''''''') =>
          form4
            (n2w 55, rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              imm'''''''''''''''''''''''''''''''''''''''''''''''''''''))
    | .LDL v230 =>
      (match v230 with
      | (rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v253) =>
        match v253 with
        |
        (rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
            imm'''''''''''''''''''''''''''''''''') =>
          form4
            (n2w 26, rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              imm''''''''''''''''''''''''''''''''''))
    | .LDR v231 =>
      (match v231 with
      | (rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v257) =>
        match v257 with
        |
        (rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
            imm''''''''''''''''''''''''''''''''''') =>
          form4
            (n2w 27, rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              imm'''''''''''''''''''''''''''''''''''))
    | .LH v232 =>
      (match v232 with
      | (rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v261) =>
        match v261 with
        |
        (rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
            imm''''''''''''''''''''''''''''''''''''') =>
          form4
            (n2w 33, rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              imm'''''''''''''''''''''''''''''''''''''))
    | .LHU v233 =>
      (match v233 with
      | (rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v265) =>
        match v265 with
        |
        (rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
            imm''''''''''''''''''''''''''''''''''''''''') =>
          form4
            (n2w 37, rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              imm'''''''''''''''''''''''''''''''''''''''''))
    | .LL v234 =>
      (match v234 with
      | (rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v269) =>
        match v269 with
        |
        (rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
            imm''''''''''''''''''''''''''''''''''''''''''''''''''') =>
          form4
            (n2w 48, rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              imm'''''''''''''''''''''''''''''''''''''''''''''''''''))
    | .LLD v235 =>
      (match v235 with
      | (rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v273) =>
        match v273 with
        |
        (rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
            imm'''''''''''''''''''''''''''''''''''''''''''''''''''') =>
          form4
            (n2w 52, rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              imm''''''''''''''''''''''''''''''''''''''''''''''''''''))
    | .LW v236 =>
      (match v236 with
      | (rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v277) =>
        match v277 with
        |
        (rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
            imm''''''''''''''''''''''''''''''''''''''') =>
          form4
            (n2w 35, rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              imm'''''''''''''''''''''''''''''''''''''''))
    | .LWL v237 =>
      (match v237 with
      | (rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v281) =>
        match v281 with
        |
        (rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
            imm'''''''''''''''''''''''''''''''''''''') =>
          form4
            (n2w 34, rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              imm''''''''''''''''''''''''''''''''''''''))
    | .LWR v238 =>
      (match v238 with
      | (rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v285) =>
        match v285 with
        |
        (rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
            imm'''''''''''''''''''''''''''''''''''''''''') =>
          form4
            (n2w 38, rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              imm''''''''''''''''''''''''''''''''''''''''''))
    | .LWU v239 =>
      match v239 with
      | (rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v289) =>
        match v289 with
        |
        (rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
            imm''''''''''''''''''''''''''''''''''''''''''') =>
          form4
            (n2w 39, rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              imm'''''''''''''''''''''''''''''''''''''''''''))
  | .MultDiv v7 =>
    (match v7 with
    | .DDIV v292 =>
      (match v292 with
      | (rs''''''''''''''''''''', rt'''''''''''''''''''') =>
        form1 (rs''''''''''''''''''''', rt'''''''''''''''''''', n2w 0, n2w 0, n2w 30))
    | .DDIVU v293 =>
      (match v293 with
      | (rs'''''''''''''''''''''', rt''''''''''''''''''''') =>
        form1 (rs'''''''''''''''''''''', rt''''''''''''''''''''', n2w 0, n2w 0, n2w 31))
    | .DIV v294 =>
      (match v294 with
      | (rs''''''''''''''''', rt'''''''''''''''') =>
        form1 (rs''''''''''''''''', rt'''''''''''''''', n2w 0, n2w 0, n2w 26))
    | .DIVU v295 =>
      (match v295 with
      | (rs'''''''''''''''''', rt''''''''''''''''') =>
        form1 (rs'''''''''''''''''', rt''''''''''''''''', n2w 0, n2w 0, n2w 27))
    | .DMULT v296 =>
      (match v296 with
      | (rs''''''''''''''''''', rt'''''''''''''''''') =>
        form1 (rs''''''''''''''''''', rt'''''''''''''''''', n2w 0, n2w 0, n2w 28))
    | .DMULTU v297 =>
      (match v297 with
      | (rs'''''''''''''''''''', rt''''''''''''''''''') =>
        form1 (rs'''''''''''''''''''', rt''''''''''''''''''', n2w 0, n2w 0, n2w 29))
    | .MADD v298 =>
      (match v298 with
      | (rs'''''''''', rt''''''''') => form5 (rs'''''''''', rt''''''''', n2w 0, n2w 0))
    | .MADDU v299 =>
      (match v299 with
      | (rs''''''''''', rt'''''''''') => form5 (rs''''''''''', rt'''''''''', n2w 0, n2w 1))
    | .MFHI rd''''''' => form1 (n2w 0, n2w 0, rd''''''', n2w 0, n2w 16)
    | .MFLO rd'''''''' => form1 (n2w 0, n2w 0, rd'''''''', n2w 0, n2w 18)
    | .MSUB v302 =>
      (match v302 with
      | (rs'''''''''''', rt''''''''''') => form5 (rs'''''''''''', rt''''''''''', n2w 0, n2w 4))
    | .MSUBU v303 =>
      (match v303 with
      | (rs''''''''''''', rt'''''''''''') => form5 (rs''''''''''''', rt'''''''''''', n2w 0, n2w 5))
    | .MTHI rs''''' => form1 (rs''''', n2w 0, n2w 0, n2w 0, n2w 17)
    | .MTLO rs'''''' => form1 (rs'''''', n2w 0, n2w 0, n2w 0, n2w 19)
    | .MUL v306 =>
      (match v306 with
      | (rs'''''''''''''', v330) =>
        match v330 with
        | (rt''''''''''''', rd'''''''''''') => form5 (rs'''''''''''''', rt''''''''''''', rd'''''''''''', n2w 2))
    | .MULT v307 =>
      (match v307 with
      | (rs''''''''''''''', rt'''''''''''''') => form1 (rs''''''''''''''', rt'''''''''''''', n2w 0, n2w 0, n2w 24))
    | .MULTU v308 =>
      match v308 with
      | (rs'''''''''''''''', rt''''''''''''''') => form1 (rs'''''''''''''''', rt''''''''''''''', n2w 0, n2w 0, n2w 25))
  | .RDHWR v8 =>
    (match v8 with
    |
    (rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
        rd''''''''''''''''''''''''''''''''''''''') =>
      form6
        (rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
          rd''''''''''''''''''''''''''''''''''''''', n2w 59))
  | .ReservedInstruction => n2w 0
  | .SYNC imm5''''''''' => w2w (word_concat imm5''''''''' (n2w 15 : word (Fin 6)) : word (Fin 11))
  | .SYSCALL => w2w (n2w 12 : word (Fin 6))
  | .Shift v10 =>
    (match v10 with
    | .DSLL v339 =>
      (match v339 with
      | (rt'''''''''''''''''''''''''''''''''''''''''''', v355) =>
        match v355 with
        | (rd''''''''''''''''''''''''''''', imm5''') =>
          form1
            (n2w 0, rt'''''''''''''''''''''''''''''''''''''''''''', rd''''''''''''''''''''''''''''', imm5''', n2w 56))
    | .DSLL32 v340 =>
      (match v340 with
      | (rt''''''''''''''''''''''''''''''''''''''''''''''', v359) =>
        match v359 with
        | (rd'''''''''''''''''''''''''''''''', imm5'''''') =>
          form1
            (n2w 0, rt''''''''''''''''''''''''''''''''''''''''''''''', rd'''''''''''''''''''''''''''''''', imm5'''''',
              n2w 60))
    | .DSLLV v341 =>
      (match v341 with
      | (rs''''''', v363) =>
        match v363 with
        | (rt'''''', rd''''''''') => form1 (rs''''''', rt'''''', rd''''''''', n2w 0, n2w 20))
    | .DSRA v342 =>
      (match v342 with
      | (rt'''''''''''''''''''''''''''''''''''''''''''''', v367) =>
        match v367 with
        | (rd''''''''''''''''''''''''''''''', imm5''''') =>
          form1
            (n2w 0, rt'''''''''''''''''''''''''''''''''''''''''''''', rd''''''''''''''''''''''''''''''', imm5''''',
              n2w 59))
    | .DSRA32 v343 =>
      (match v343 with
      | (rt''''''''''''''''''''''''''''''''''''''''''''''''', v371) =>
        match v371 with
        | (rd'''''''''''''''''''''''''''''''''', imm5'''''''') =>
          form1
            (n2w 0, rt''''''''''''''''''''''''''''''''''''''''''''''''', rd'''''''''''''''''''''''''''''''''',
              imm5'''''''', n2w 63))
    | .DSRAV v344 =>
      (match v344 with
      | (rs''''''''', v375) =>
        match v375 with
        | (rt'''''''', rd''''''''''') => form1 (rs''''''''', rt'''''''', rd''''''''''', n2w 0, n2w 23))
    | .DSRL v345 =>
      (match v345 with
      | (rt''''''''''''''''''''''''''''''''''''''''''''', v379) =>
        match v379 with
        | (rd'''''''''''''''''''''''''''''', imm5'''') =>
          form1
            (n2w 0, rt''''''''''''''''''''''''''''''''''''''''''''', rd'''''''''''''''''''''''''''''', imm5'''',
              n2w 58))
    | .DSRL32 v346 =>
      (match v346 with
      | (rt'''''''''''''''''''''''''''''''''''''''''''''''', v383) =>
        match v383 with
        | (rd''''''''''''''''''''''''''''''''', imm5''''''') =>
          form1
            (n2w 0, rt'''''''''''''''''''''''''''''''''''''''''''''''', rd''''''''''''''''''''''''''''''''',
              imm5''''''', n2w 62))
    | .DSRLV v347 =>
      (match v347 with
      | (rs'''''''', v387) =>
        match v387 with
        | (rt''''''', rd'''''''''') => form1 (rs'''''''', rt''''''', rd'''''''''', n2w 0, n2w 22))
    | .SLL v348 =>
      (match v348 with
      | (rt, v391) =>
        match v391 with
        | (rd, imm5) => form1 (n2w 0, rt, rd, imm5, n2w 0))
    | .SLLV v349 =>
      (match v349 with
      | (rs, v395) =>
        match v395 with
        | (rt''', rd''') => form1 (rs, rt''', rd''', n2w 0, n2w 4))
    | .SRA v350 =>
      (match v350 with
      | (rt'', v399) =>
        match v399 with
        | (rd'', imm5'') => form1 (n2w 0, rt'', rd'', imm5'', n2w 3))
    | .SRAV v351 =>
      (match v351 with
      | (rs'', v403) =>
        match v403 with
        | (rt''''', rd''''') => form1 (rs'', rt''''', rd''''', n2w 0, n2w 7))
    | .SRL v352 =>
      (match v352 with
      | (rt', v407) =>
        match v407 with
        | (rd', imm5') => form1 (n2w 0, rt', rd', imm5', n2w 2))
    | .SRLV v353 =>
      match v353 with
      | (rs', v411) =>
        match v411 with
        | (rt'''', rd'''') => form1 (rs', rt'''', rd'''', n2w 0, n2w 6))
  | .Store v11 =>
    (match v11 with
    | .SB v414 =>
      (match v414 with
      | (rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v425) =>
        match v425 with
        |
        (rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
            imm'''''''''''''''''''''''''''''''''''''''''''') =>
          form4
            (n2w 40, rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              imm''''''''''''''''''''''''''''''''''''''''''''))
    | .SC v415 =>
      (match v415 with
      | (rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v429) =>
        match v429 with
        |
        (rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
            imm'''''''''''''''''''''''''''''''''''''''''''''''''''''') =>
          form4
            (n2w 56, rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              imm''''''''''''''''''''''''''''''''''''''''''''''''''''''))
    | .SCD v416 =>
      (match v416 with
      | (rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v433) =>
        match v433 with
        |
        (rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
            imm''''''''''''''''''''''''''''''''''''''''''''''''''''''') =>
          form4
            (n2w 60,
              rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              imm'''''''''''''''''''''''''''''''''''''''''''''''''''''''))
    | .SD v417 =>
      (match v417 with
      | (rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v437) =>
        match v437 with
        |
        (rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
            imm'''''''''''''''''''''''''''''''''''''''''''''''''''''''') =>
          form4
            (n2w 63,
              rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              imm''''''''''''''''''''''''''''''''''''''''''''''''''''''''))
    | .SDL v418 =>
      (match v418 with
      | (rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v441) =>
        match v441 with
        |
        (rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
            imm'''''''''''''''''''''''''''''''''''''''''''''''') =>
          form4
            (n2w 44, rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              imm''''''''''''''''''''''''''''''''''''''''''''''''))
    | .SDR v419 =>
      (match v419 with
      | (rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v445) =>
        match v445 with
        |
        (rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
            imm''''''''''''''''''''''''''''''''''''''''''''''''') =>
          form4
            (n2w 45, rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              imm'''''''''''''''''''''''''''''''''''''''''''''''''))
    | .SH v420 =>
      (match v420 with
      | (rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v449) =>
        match v449 with
        |
        (rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
            imm''''''''''''''''''''''''''''''''''''''''''''') =>
          form4
            (n2w 41, rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              imm'''''''''''''''''''''''''''''''''''''''''''''))
    | .SW v421 =>
      (match v421 with
      | (rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v453) =>
        match v453 with
        |
        (rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
            imm''''''''''''''''''''''''''''''''''''''''''''''') =>
          form4
            (n2w 43, rs''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              imm'''''''''''''''''''''''''''''''''''''''''''''''))
    | .SWL v422 =>
      (match v422 with
      | (rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v457) =>
        match v457 with
        |
        (rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
            imm'''''''''''''''''''''''''''''''''''''''''''''') =>
          form4
            (n2w 42, rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              imm''''''''''''''''''''''''''''''''''''''''''''''))
    | .SWR v423 =>
      match v423 with
      | (rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''', v461) =>
        match v461 with
        |
        (rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
            imm'''''''''''''''''''''''''''''''''''''''''''''''''') =>
          form4
            (n2w 46, rs'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              rt'''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''''',
              imm''''''''''''''''''''''''''''''''''''''''''''''''''))
  | .TLBP => n2w 1107296264
  | .TLBR => n2w 1107296257
  | .TLBWI => n2w 1107296258
  | .TLBWR => n2w 1107296262
  | .Trap v12 =>
    (match v12 with
    | .TEQ v464 =>
      (match v464 with
      | (rs''''''''''''''''''''''''''''''''''''''''''', rt'''''''''''''''''''''''''''''''''''''''''') =>
        form1
          (rs''''''''''''''''''''''''''''''''''''''''''', rt'''''''''''''''''''''''''''''''''''''''''', n2w 0, n2w 0,
            n2w 52))
    | .TEQI v465 =>
      (match v465 with
      | (rs''''''''''''''''''''''''''''''''''''''''''''''''''''', imm'''''''') =>
        form2 (rs''''''''''''''''''''''''''''''''''''''''''''''''''''', n2w 12, imm''''''''))
    | .TGE v466 =>
      (match v466 with
      | (rs''''''''''''''''''''''''''''''''''''''', rt'''''''''''''''''''''''''''''''''''''') =>
        form1
          (rs''''''''''''''''''''''''''''''''''''''', rt'''''''''''''''''''''''''''''''''''''', n2w 0, n2w 0, n2w 48))
    | .TGEI v467 =>
      (match v467 with
      | (rs''''''''''''''''''''''''''''''''''''''''''''''''', imm'''') =>
        form2 (rs''''''''''''''''''''''''''''''''''''''''''''''''', n2w 8, imm''''))
    | .TGEIU v468 =>
      (match v468 with
      | (rs'''''''''''''''''''''''''''''''''''''''''''''''''', imm''''') =>
        form2 (rs'''''''''''''''''''''''''''''''''''''''''''''''''', n2w 9, imm'''''))
    | .TGEU v469 =>
      (match v469 with
      | (rs'''''''''''''''''''''''''''''''''''''''', rt''''''''''''''''''''''''''''''''''''''') =>
        form1
          (rs'''''''''''''''''''''''''''''''''''''''', rt''''''''''''''''''''''''''''''''''''''', n2w 0, n2w 0, n2w 49))
    | .TLT v470 =>
      (match v470 with
      | (rs''''''''''''''''''''''''''''''''''''''''', rt'''''''''''''''''''''''''''''''''''''''') =>
        form1
          (rs''''''''''''''''''''''''''''''''''''''''', rt'''''''''''''''''''''''''''''''''''''''', n2w 0, n2w 0,
            n2w 50))
    | .TLTI v471 =>
      (match v471 with
      | (rs''''''''''''''''''''''''''''''''''''''''''''''''''', imm'''''') =>
        form2 (rs''''''''''''''''''''''''''''''''''''''''''''''''''', n2w 10, imm''''''))
    | .TLTIU v472 =>
      (match v472 with
      | (rs'''''''''''''''''''''''''''''''''''''''''''''''''''', imm''''''') =>
        form2 (rs'''''''''''''''''''''''''''''''''''''''''''''''''''', n2w 11, imm'''''''))
    | .TLTU v473 =>
      (match v473 with
      | (rs'''''''''''''''''''''''''''''''''''''''''', rt''''''''''''''''''''''''''''''''''''''''') =>
        form1
          (rs'''''''''''''''''''''''''''''''''''''''''', rt''''''''''''''''''''''''''''''''''''''''', n2w 0, n2w 0,
            n2w 51))
    | .TNE v474 =>
      (match v474 with
      | (rs'''''''''''''''''''''''''''''''''''''''''''', rt''''''''''''''''''''''''''''''''''''''''''') =>
        form1
          (rs'''''''''''''''''''''''''''''''''''''''''''', rt''''''''''''''''''''''''''''''''''''''''''', n2w 0, n2w 0,
            n2w 54))
    | .TNEI v475 =>
      match v475 with
      | (rs'''''''''''''''''''''''''''''''''''''''''''''''''''''', imm''''''''') =>
        form2 (rs'''''''''''''''''''''''''''''''''''''''''''''''''''''', n2w 14, imm'''''''''))
  | .Unpredictable => n2w 133169152
  | .WAIT => n2w 1107296288

end mips
