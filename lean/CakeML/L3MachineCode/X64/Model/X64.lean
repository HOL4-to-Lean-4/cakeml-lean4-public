import CakeML.Prelude.Hol.IntegerWord
import CakeML.Prelude.Hol.MachineIeee
import CakeML.Prelude.Hol.StateTransformer
import CakeML.Prelude.Hol.Words
import CakeML.Prelude.WordHexString

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace x64
open HOL

inductive Zeflags where | Z_CF | Z_PF | Z_AF | Z_ZF | Z_SF | Z_OF
  deriving Inhabited

structure MXCSR where
  DAZ : Prop
  DE : Prop
  DM : Prop
  FZ : Prop
  IE : Prop
  IM : Prop
  OE : Prop
  OM : Prop
  PE : Prop
  PM : Prop
  RC : word (Fin 2)
  Reserved : word (Fin 16)
  UE : Prop
  UM : Prop
  ZE : Prop
  ZM : Prop
  deriving Inhabited

inductive Zreg where | RAX | RCX | RDX | RBX | RSP | RBP | RSI | RDI | zR8 | zR9 | zR10 | zR11 | zR12 | zR13 | zR14 | zR15
  deriving Inhabited

inductive exception where
  | BadFlagAccess (_ : List char)
  | FAILURE (_ : List char)
  | INTERRUPT_EXCEPTION (_ : word (Fin 8))
  | NoException
  deriving Inhabited

structure x64_state where
  EFLAGS : Zeflags → Option Prop
  MEM : word (Fin 64) → word (Fin 8)
  MXCSR : MXCSR
  REG : Zreg → word (Fin 64)
  RIP : word (Fin 64)
  XMM_REG : word (Fin 3) → word (Fin 128)
  exception : exception
  deriving Inhabited

inductive Zbase where
  | ZnoBase
  | ZregBase (_ : Zreg)
  | ZripBase
  deriving Inhabited

inductive xmm_mem where
  | xmm_mem (_ : Option (word (Fin 2) × Zreg) × Zbase × word (Fin 64))
  | xmm_reg (_ : word (Fin 3))
  deriving Inhabited

inductive sse_compare where | sse_eq_oq | sse_lt_os | sse_le_os | sse_unord_q | sse_neq_uq | sse_nlt_us | sse_nle_us | sse_ord_q
  deriving Inhabited

inductive Zrm where
  | Zm (_ : Option (word (Fin 2) × Zreg) × Zbase × word (Fin 64))
  | Zr (_ : Zreg)
  deriving Inhabited

inductive sse_binop where | sse_add | sse_sub | sse_mul | sse_div | sse_max | sse_min
  deriving Inhabited

inductive sse_logic where | sse_and | sse_andn | sse_or | sse_xor
  deriving Inhabited

inductive SSE where
  | CMPPD (_ : sse_compare × word (Fin 3) × xmm_mem)
  | CMPPS (_ : sse_compare × word (Fin 3) × xmm_mem)
  | CMPSD (_ : sse_compare × word (Fin 3) × xmm_mem)
  | CMPSS (_ : sse_compare × word (Fin 3) × xmm_mem)
  | COMISD (_ : word (Fin 3) × xmm_mem)
  | COMISS (_ : word (Fin 3) × xmm_mem)
  | CVTDQ2PD (_ : word (Fin 3) × xmm_mem)
  | CVTDQ2PS (_ : word (Fin 3) × xmm_mem)
  | CVTPD2DQ (_ : Prop × word (Fin 3) × xmm_mem)
  | CVTPD2PS (_ : word (Fin 3) × xmm_mem)
  | CVTPS2DQ (_ : Prop × word (Fin 3) × xmm_mem)
  | CVTPS2PD (_ : word (Fin 3) × xmm_mem)
  | CVTSD2SI (_ : Prop × Prop × Zreg × xmm_mem)
  | CVTSD2SS (_ : word (Fin 3) × xmm_mem)
  | CVTSI2SD (_ : Prop × word (Fin 3) × Zrm)
  | CVTSI2SS (_ : Prop × word (Fin 3) × Zrm)
  | CVTSS2SD (_ : word (Fin 3) × xmm_mem)
  | CVTSS2SI (_ : Prop × Prop × Zreg × xmm_mem)
  | MOVAP_D_S (_ : Prop × xmm_mem × xmm_mem)
  | MOVQ (_ : xmm_mem × xmm_mem)
  | MOVSD (_ : xmm_mem × xmm_mem)
  | MOVSS (_ : xmm_mem × xmm_mem)
  | MOVUP_D_S (_ : Prop × xmm_mem × xmm_mem)
  | MOV_D_Q (_ : Prop × Prop × word (Fin 3) × Zrm)
  | PCMPEQQ (_ : word (Fin 3) × xmm_mem)
  | PSLLDQ (_ : word (Fin 3) × word (Fin 8))
  | PSLLD_imm (_ : word (Fin 3) × word (Fin 8))
  | PSLLQ_imm (_ : word (Fin 3) × word (Fin 8))
  | PSLLW_imm (_ : word (Fin 3) × word (Fin 8))
  | PSRAD_imm (_ : word (Fin 3) × word (Fin 8))
  | PSRAW_imm (_ : word (Fin 3) × word (Fin 8))
  | PSRLDQ (_ : word (Fin 3) × word (Fin 8))
  | PSRLD_imm (_ : word (Fin 3) × word (Fin 8))
  | PSRLQ_imm (_ : word (Fin 3) × word (Fin 8))
  | PSRLW_imm (_ : word (Fin 3) × word (Fin 8))
  | SQRTPD (_ : word (Fin 3) × xmm_mem)
  | SQRTPS (_ : word (Fin 3) × xmm_mem)
  | SQRTSD (_ : word (Fin 3) × xmm_mem)
  | SQRTSS (_ : word (Fin 3) × xmm_mem)
  | bin_PD (_ : sse_binop × word (Fin 3) × xmm_mem)
  | bin_PS (_ : sse_binop × word (Fin 3) × xmm_mem)
  | bin_SD (_ : sse_binop × word (Fin 3) × xmm_mem)
  | bin_SS (_ : sse_binop × word (Fin 3) × xmm_mem)
  | logic_PD (_ : sse_logic × word (Fin 3) × xmm_mem)
  | logic_PS (_ : sse_logic × word (Fin 3) × xmm_mem)
  deriving Inhabited

inductive Zbinop_name where | Zadd | Zor | Zadc | Zsbb | Zand | Zsub | Zxor | Zcmp | Zrol | Zror | Zrcl | Zrcr | Zshl | Zshr | Ztest | Zsar
  deriving Inhabited

inductive Zsize where
  | Z16
  | Z32
  | Z64
  | Z8 (_ : Prop)
  deriving Inhabited

inductive Zdest_src where
  | Zr_rm (_ : Zreg × Zrm)
  | Zrm_i (_ : Zrm × word (Fin 64))
  | Zrm_r (_ : Zrm × Zreg)
  deriving Inhabited

inductive Zbit_test_name where | Zbt | Zbts | Zbtr | Zbtc
  deriving Inhabited

inductive Zimm_rm where
  | Zimm (_ : word (Fin 64))
  | Zrm (_ : Zrm)
  deriving Inhabited

inductive Zcond where | Z_O | Z_NO | Z_B | Z_NB | Z_E | Z_NE | Z_NA | Z_A | Z_S | Z_NS | Z_P | Z_NP | Z_L | Z_NL | Z_NG | Z_G | Z_ALWAYS
  deriving Inhabited

inductive Zmonop_name where | Zdec | Zinc | Znot | Zneg
  deriving Inhabited

inductive instruction where
  | SSE (_ : SSE)
  | Zbinop (_ : Zbinop_name × Zsize × Zdest_src)
  | Zbit_test (_ : Zbit_test_name × Zsize × Zdest_src)
  | Zcall (_ : Zimm_rm)
  | Zclc
  | Zcmc
  | Zcmpxchg (_ : Zsize × Zrm × Zreg)
  | Zdiv (_ : Zsize × Zrm)
  | Zidiv (_ : Zsize × Zrm)
  | Zimul (_ : Zsize × Zrm)
  | Zimul2 (_ : Zsize × Zreg × Zrm)
  | Zimul3 (_ : Zsize × Zreg × Zrm × word (Fin 64))
  | Zjcc (_ : Zcond × word (Fin 64))
  | Zjmp (_ : Zrm)
  | Zlea (_ : Zsize × Zdest_src)
  | Zleave
  | Zloop (_ : Zcond × word (Fin 64))
  | Zmonop (_ : Zmonop_name × Zsize × Zrm)
  | Zmov (_ : Zcond × Zsize × Zdest_src)
  | Zmovsx (_ : Zsize × Zdest_src × Zsize)
  | Zmovzx (_ : Zsize × Zdest_src × Zsize)
  | Zmul (_ : Zsize × Zrm)
  | Znop (_ : Nat)
  | Zpop (_ : Zrm)
  | Zpush (_ : Zimm_rm)
  | Zret (_ : word (Fin 64))
  | Zset (_ : Zcond × Prop × Zrm)
  | Zstc
  | Zxadd (_ : Zsize × Zrm × Zreg)
  | Zxchg (_ : Zsize × Zrm × Zreg)
  deriving Inhabited

inductive Zinst where
  | Zdec_fail (_ : List char)
  | Zfull_inst (_ : List (word (Fin 8)) × instruction × Option (List (word (Fin 8))))
  deriving Inhabited

/- HOL4: ∀addr. mem8 addr = (λstate. state.MEM addr) -/
def mem8 (addr : word (Fin 64)) : x64_state → word (Fin 8) := fun state => x64_state.MEM state addr

/- HOL4: ∀addr. mem16 addr = (λstate. mem8 (addr + 1w) state @@ mem8 addr state) -/
def mem16 (addr : word (Fin 64)) : x64_state → word (Fin 16) :=
  fun state => word_concat (mem8 (word_add addr (n2w 1)) state) (mem8 addr state)

/- HOL4: ∀addr. mem32 addr = (λstate. mem16 (addr + 2w) state @@ mem16 addr state) -/
def mem32 (addr : word (Fin 64)) : x64_state → word (Fin 32) :=
  fun state => word_concat (mem16 (word_add addr (n2w 2)) state) (mem16 addr state)

/- HOL4: ∀addr. mem64 addr = (λstate. mem32 (addr + 4w) state @@ mem32 addr state) -/
def mem64 (addr : word (Fin 64)) : x64_state → word (Fin 64) :=
  fun state => word_concat (mem32 (word_add addr (n2w 4)) state) (mem32 addr state)

/- HOL4: ∀addr. mem128 addr = (λstate. mem64 (addr + 8w) state @@ mem64 addr state) -/
def mem128 (addr : word (Fin 64)) : x64_state → word (Fin 128) :=
  fun state => word_concat (mem64 (word_add addr (n2w 8)) state) (mem64 addr state)

/- HOL4: ∀base. ea_base base = (λstate. case base of ZnoBase => 0w | ZregBase b => state.REG b | ZripBase => state.RIP) -/
def ea_base (base : Zbase) : x64_state → word (Fin 64) :=
  fun state =>
    match base with
    | .ZnoBase => n2w 0
    | .ZregBase b => x64_state.REG state b
    | .ZripBase => x64_state.RIP state

/- HOL4: ∀index. ea_index index = (λstate. case index of NONE => 0w | SOME (scale,idx) => 1w ≪ w2n scale * state.REG idx) -/
def ea_index (index : Option (word (Fin 2) × Zreg)) : x64_state → word (Fin 64) :=
  fun state =>
    match index with
    | none => n2w 0
    | some v =>
      match v with
      | (scale, idx) => word_mul (word_lsl (n2w 1) (w2n scale)) (x64_state.REG state idx)

/- HOL4: ∀m. mem_addr m =
      (λstate. (let (index,base,displacement) = m in ea_index index state + ea_base base state + displacement)) -/
def mem_addr (m : Option (word (Fin 2) × Zreg) × Zbase × word (Fin 64)) : x64_state → word (Fin 64) :=
  fun state =>
    let (index, (base, displacement)) := m;
    word_add (word_add (ea_index index state) (ea_base base state)) displacement

/- HOL4: ∀xm. XMM xm = (λstate. case xm of xmm_mem m => mem128 (mem_addr m state) state | xmm_reg r => state.XMM_REG r) -/
def XMM (xm : xmm_mem) : x64_state → word (Fin 128) :=
  fun state =>
    match xm with
    | .xmm_mem m => mem128 (mem_addr m state) state
    | .xmm_reg r => x64_state.XMM_REG state r

/- HOL4: ∀e. raise'exception e = (λstate. (ARB,if state.exception = NoException then state with exception := e else state)) -/
def raise'exception {α : Type} [Nonempty α] (e : exception) : x64_state → α × x64_state :=
  fun state => (ARB, if x64_state.exception state = exception.NoException then { state with exception := e } else state)

/- HOL4: ∀state. XM_exception state = SND (raise'exception (INTERRUPT_EXCEPTION 19w) state) -/
def XM_exception (state : x64_state) : x64_state :=
  Prod.snd (raise'exception (exception.INTERRUPT_EXCEPTION (n2w 19)) state : Unit × x64_state)

/- HOL4: ∀invalid.
    initial_ieee_flags invalid =
    <|Underflow_AfterRounding := F; Precision := F; Overflow := F; InvalidOp := invalid; DivideByZero := F|> -/
def initial_ieee_flags (invalid : Prop) : flags :=
  { (ARB : flags) with
    DivideByZero := False, InvalidOp := invalid, Overflow := False, Precision := False,
    Underflow_AfterRounding := False }

/- HOL4: ∀l. process_float_flags l =
      (λstate.
         (let
            s =
              SND
                (FOREACH
                   (l,
                    (λx state.
                       (let
                          (d,flags) = x;
                          s0 = FST state;
                          s0 = s0 with DivideByZero := (s0.DivideByZero ∨ flags.DivideByZero);
                          s0 = s0 with InvalidOp := (s0.InvalidOp ∨ flags.InvalidOp);
                          s0 = s0 with Overflow := (s0.Overflow ∨ flags.Overflow);
                          s0 = s0 with Precision := (s0.Precision ∨ flags.Precision)
                        in
                          ((),
                           s0 with
                           Underflow_AfterRounding := (s0.Underflow_AfterRounding ∨ flags.Underflow_AfterRounding),
                           FST (SND state) ∨ d,SND (SND state))))) (initial_ieee_flags F,F,state));
            s =
              (FST s,
               (let
                  s0 = SND s
                in
                  (FST s0,
                   SND s0 with MXCSR := (SND (SND s)).MXCSR with IE := ((SND (SND s)).MXCSR.IE ∨ (FST s).InvalidOp))));
            s =
              (FST s,
               (let
                  s0 = SND s
                in
                  (FST s0,SND s0 with MXCSR := (SND (SND s)).MXCSR with DE := ((SND (SND s)).MXCSR.DE ∨ FST (SND s)))));
            s =
              (FST s,
               (let
                  s0 = SND s
                in
                  (FST s0,
                   SND s0 with MXCSR := (SND (SND s)).MXCSR with ZE := ((SND (SND s)).MXCSR.ZE ∨ (FST s).DivideByZero))));
            s =
              if
                (FST s).InvalidOp ∧ ¬(SND (SND s)).MXCSR.IM ∨ FST (SND s) ∧ ¬(SND (SND s)).MXCSR.DM ∨
                (FST s).DivideByZero ∧ ¬(SND (SND s)).MXCSR.ZM
              then
                (FST s,FST (SND s),XM_exception (SND (SND s)))
              else s;
            s =
              (FST s,
               (let
                  s0 = SND s
                in
                  (FST s0,
                   SND s0 with MXCSR := (SND (SND s)).MXCSR with OE := ((SND (SND s)).MXCSR.OE ∨ (FST s).Overflow))));
            s =
              (FST s,
               (let
                  s0 = SND s
                in
                  (FST s0,
                   SND s0 with MXCSR := (SND (SND s)).MXCSR with PE := ((SND (SND s)).MXCSR.PE ∨ (FST s).Precision))));
            s =
              (FST s,
               (let
                  s0 = SND s
                in
                  (FST s0,
                   SND s0 with
                   MXCSR := (SND (SND s)).MXCSR with UE := ((SND (SND s)).MXCSR.UE ∨ (FST s).Underflow_AfterRounding))))
          in
            if
              (FST s).Overflow ∧ ¬(SND (SND s)).MXCSR.OM ∨ (FST s).Precision ∧ ¬(SND (SND s)).MXCSR.PM ∨
              (FST s).Underflow_AfterRounding ∧ ¬(SND (SND s)).MXCSR.UM
            then
              XM_exception (SND (SND s))
            else SND (SND s))) -/
def process_float_flags (l : List (Prop × flags)) : x64_state → x64_state :=
  fun state =>
    let s :=
      Prod.snd
        (FOREACH
          (l, fun x state =>
            let (d, flags) := x;
            let s0 := Prod.fst state;
            let s0 := { s0 with DivideByZero := HOL.flags.DivideByZero s0 ∨ HOL.flags.DivideByZero flags };
            let s0 := { s0 with InvalidOp := HOL.flags.InvalidOp s0 ∨ HOL.flags.InvalidOp flags };
            let s0 := { s0 with Overflow := HOL.flags.Overflow s0 ∨ HOL.flags.Overflow flags };
            let s0 := { s0 with Precision := HOL.flags.Precision s0 ∨ HOL.flags.Precision flags };
            (PUnit.unit,
              { s0 with
                Underflow_AfterRounding :=
                  HOL.flags.Underflow_AfterRounding s0 ∨ HOL.flags.Underflow_AfterRounding flags },
              Prod.fst (Prod.snd state) ∨ d, Prod.snd (Prod.snd state)))
          (initial_ieee_flags False, False, state));
    let s :=
      (Prod.fst s,
        let s0 := Prod.snd s;
        (Prod.fst s0,
          { Prod.snd s0 with
            MXCSR :=
              { x64_state.MXCSR (Prod.snd (Prod.snd s)) with
                IE := MXCSR.IE (x64_state.MXCSR (Prod.snd (Prod.snd s))) ∨ flags.InvalidOp (Prod.fst s) } }));
    let s :=
      (Prod.fst s,
        let s0 := Prod.snd s;
        (Prod.fst s0,
          { Prod.snd s0 with
            MXCSR :=
              { x64_state.MXCSR (Prod.snd (Prod.snd s)) with
                DE := MXCSR.DE (x64_state.MXCSR (Prod.snd (Prod.snd s))) ∨ Prod.fst (Prod.snd s) } }));
    let s :=
      (Prod.fst s,
        let s0 := Prod.snd s;
        (Prod.fst s0,
          { Prod.snd s0 with
            MXCSR :=
              { x64_state.MXCSR (Prod.snd (Prod.snd s)) with
                ZE := MXCSR.ZE (x64_state.MXCSR (Prod.snd (Prod.snd s))) ∨ flags.DivideByZero (Prod.fst s) } }));
    let s :=
      if
          flags.InvalidOp (Prod.fst s) ∧ ¬MXCSR.IM (x64_state.MXCSR (Prod.snd (Prod.snd s))) ∨
            Prod.fst (Prod.snd s) ∧ ¬MXCSR.DM (x64_state.MXCSR (Prod.snd (Prod.snd s))) ∨
              flags.DivideByZero (Prod.fst s) ∧ ¬MXCSR.ZM (x64_state.MXCSR (Prod.snd (Prod.snd s))) then
        (Prod.fst s, Prod.fst (Prod.snd s), XM_exception (Prod.snd (Prod.snd s)))
      else s;
    let s :=
      (Prod.fst s,
        let s0 := Prod.snd s;
        (Prod.fst s0,
          { Prod.snd s0 with
            MXCSR :=
              { x64_state.MXCSR (Prod.snd (Prod.snd s)) with
                OE := MXCSR.OE (x64_state.MXCSR (Prod.snd (Prod.snd s))) ∨ flags.Overflow (Prod.fst s) } }));
    let s :=
      (Prod.fst s,
        let s0 := Prod.snd s;
        (Prod.fst s0,
          { Prod.snd s0 with
            MXCSR :=
              { x64_state.MXCSR (Prod.snd (Prod.snd s)) with
                PE := MXCSR.PE (x64_state.MXCSR (Prod.snd (Prod.snd s))) ∨ flags.Precision (Prod.fst s) } }));
    let s :=
      (Prod.fst s,
        let s0 := Prod.snd s;
        (Prod.fst s0,
          { Prod.snd s0 with
            MXCSR :=
              { x64_state.MXCSR (Prod.snd (Prod.snd s)) with
                UE :=
                  MXCSR.UE (x64_state.MXCSR (Prod.snd (Prod.snd s))) ∨ flags.Underflow_AfterRounding (Prod.fst s) } }));
    if
        flags.Overflow (Prod.fst s) ∧ ¬MXCSR.OM (x64_state.MXCSR (Prod.snd (Prod.snd s))) ∨
          flags.Precision (Prod.fst s) ∧ ¬MXCSR.PM (x64_state.MXCSR (Prod.snd (Prod.snd s))) ∨
            flags.Underflow_AfterRounding (Prod.fst s) ∧ ¬MXCSR.UM (x64_state.MXCSR (Prod.snd (Prod.snd s))) then
      XM_exception (Prod.snd (Prod.snd s))
    else Prod.snd (Prod.snd s)

/- HOL4: ∀cmp. sse_compare_signalling cmp ⇔ cmp ∈ {sse_lt_os; sse_le_os; sse_nlt_us; sse_nle_us} -/
def sse_compare_signalling (cmp : sse_compare) : Prop :=
  IN cmp
    (INSERT sse_compare.sse_lt_os
      (INSERT sse_compare.sse_le_os (INSERT sse_compare.sse_nlt_us (INSERT sse_compare.sse_nle_us EMPTY))))

/- HOL4: ∀cmp a b.
    sse_compare64 (cmp,a,b) =
    (let
       unordered = (fp64_compare a b = UN)
     in
       ((fp64_isSubnormal a ∨ fp64_isSubnormal b,
         initial_ieee_flags (fp64_isSignallingNan a ∨ fp64_isSignallingNan b ∨ unordered ∧ sse_compare_signalling cmp)),
        sw2sw
          (v2w
             [case cmp of
                sse_eq_oq => fp64_equal a b
              | sse_lt_os => fp64_lessThan a b
              | sse_le_os => fp64_lessEqual a b
              | sse_unord_q => unordered
              | sse_neq_uq => unordered ∨ ¬fp64_equal a b
              | sse_nlt_us => unordered ∨ ¬fp64_lessThan a b
              | sse_nle_us => unordered ∨ ¬fp64_lessEqual a b
              | sse_ord_q => ¬unordered]))) -/
def sse_compare64 : sse_compare × word (Fin 64) × word (Fin 64) → (Prop × flags) × word (Fin 64)
  | (cmp, a, b) =>
    let unordered := fp64_compare a b = float_compare_t.UN;
    ((fp64_isSubnormal a ∨ fp64_isSubnormal b,
        initial_ieee_flags (fp64_isSignallingNan a ∨ fp64_isSignallingNan b ∨ unordered ∧ sse_compare_signalling cmp)),
      sw2sw
        (v2w
            [match cmp with
              | .sse_eq_oq => fp64_equal a b
              | .sse_lt_os => fp64_lessThan a b
              | .sse_le_os => fp64_lessEqual a b
              | .sse_unord_q => unordered
              | .sse_neq_uq => unordered ∨ ¬fp64_equal a b
              | .sse_nlt_us => unordered ∨ ¬fp64_lessThan a b
              | .sse_nle_us => unordered ∨ ¬fp64_lessEqual a b
              | .sse_ord_q => ¬unordered] :
          word (Fin 1)))

/- HOL4: ∀b addr. write'mem8 (b,addr) = (λstate. state with MEM := state.MEM⦇addr ↦ b⦈) -/
def write'mem8 : word (Fin 8) × word (Fin 64) → x64_state → x64_state
  | (b, addr) => fun state => { state with MEM := UPDATE addr b (x64_state.MEM state) }

/- HOL4: ∀w addr. write'mem16 (w,addr) = (λstate. write'mem8 ((15 >< 8) w,addr + 1w) (write'mem8 ((7 >< 0) w,addr) state)) -/
def write'mem16 : word (Fin 16) × word (Fin 64) → x64_state → x64_state
  | (w, addr) =>
    fun state => write'mem8 (word_extract 15 8 w, word_add addr (n2w 1)) (write'mem8 (word_extract 7 0 w, addr) state)

/- HOL4: ∀w addr. write'mem32 (w,addr) = (λstate. write'mem16 ((31 >< 16) w,addr + 2w) (write'mem16 ((15 >< 0) w,addr) state)) -/
def write'mem32 : word (Fin 32) × word (Fin 64) → x64_state → x64_state
  | (w, addr) =>
    fun state => write'mem16 (word_extract 31 16 w, word_add addr (n2w 2)) (write'mem16 (word_extract 15 0 w, addr) state)

/- HOL4: ∀w addr. write'mem64 (w,addr) = (λstate. write'mem32 ((63 >< 32) w,addr + 4w) (write'mem32 ((31 >< 0) w,addr) state)) -/
def write'mem64 : word (Fin 64) × word (Fin 64) → x64_state → x64_state
  | (w, addr) =>
    fun state => write'mem32 (word_extract 63 32 w, word_add addr (n2w 4)) (write'mem32 (word_extract 31 0 w, addr) state)

/- HOL4: ∀w addr.
    write'mem128 (w,addr) = (λstate. write'mem64 ((127 >< 64) w,addr + 8w) (write'mem64 ((63 >< 0) w,addr) state)) -/
def write'mem128 : word (Fin 128) × word (Fin 64) → x64_state → x64_state
  | (w, addr) =>
    fun state =>
      write'mem64 (word_extract 127 64 w, word_add addr (n2w 8)) (write'mem64 (word_extract 63 0 w, addr) state)

/- HOL4: ∀dqw xm.
    write'XMM (dqw,xm) =
    (λstate.
       case xm of
         xmm_mem m => write'mem128 (dqw,mem_addr m state) state
       | xmm_reg r => state with XMM_REG := state.XMM_REG⦇r ↦ dqw⦈) -/
def write'XMM : word (Fin 128) × xmm_mem → x64_state → x64_state
  | (dqw, xm) =>
    fun state =>
      match xm with
      | .xmm_mem m => write'mem128 (dqw, mem_addr m state) state
      | .xmm_reg r => { state with XMM_REG := UPDATE r dqw (x64_state.XMM_REG state) }

/- HOL4: ∀cmp dst src.
    dfn'CMPPD (cmp,dst,src) =
    (λstate.
       (let
          dst = xmm_reg dst;
          v = XMM dst state;
          v0 = XMM src state;
          (f1,r1) = sse_compare64 (cmp,(127 >< 64) v,(127 >< 64) v0);
          (f2,r2) = sse_compare64 (cmp,(63 >< 0) v,(63 >< 0) v0)
        in
          write'XMM (r1 @@ r2,dst) (process_float_flags [f1; f2] state))) -/
def dfn'CMPPD : sse_compare × word (Fin 3) × xmm_mem → x64_state → x64_state
  | (cmp, dst, src) =>
    fun state =>
      let dst := xmm_mem.xmm_reg dst;
      let v := XMM dst state;
      let v0 := XMM src state;
      let (f1, r1) := sse_compare64 (cmp, word_extract 127 64 v, word_extract 127 64 v0);
      let (f2, r2) := sse_compare64 (cmp, word_extract 63 0 v, word_extract 63 0 v0);
      write'XMM (word_concat r1 r2, dst) (process_float_flags [f1, f2] state)

/- HOL4: ∀cmp a b.
    sse_compare32 (cmp,a,b) =
    (let
       unordered = (fp32_compare a b = UN)
     in
       ((fp32_isSubnormal a ∨ fp32_isSubnormal b,
         initial_ieee_flags (fp32_isSignallingNan a ∨ fp32_isSignallingNan b ∨ unordered ∧ sse_compare_signalling cmp)),
        sw2sw
          (v2w
             [case cmp of
                sse_eq_oq => fp32_equal a b
              | sse_lt_os => fp32_lessThan a b
              | sse_le_os => fp32_lessEqual a b
              | sse_unord_q => unordered
              | sse_neq_uq => unordered ∨ ¬fp32_equal a b
              | sse_nlt_us => unordered ∨ ¬fp32_lessThan a b
              | sse_nle_us => unordered ∨ ¬fp32_lessEqual a b
              | sse_ord_q => ¬unordered]))) -/
def sse_compare32 : sse_compare × word (Fin 32) × word (Fin 32) → (Prop × flags) × word (Fin 32)
  | (cmp, a, b) =>
    let unordered := fp32_compare a b = float_compare_t.UN;
    ((fp32_isSubnormal a ∨ fp32_isSubnormal b,
        initial_ieee_flags (fp32_isSignallingNan a ∨ fp32_isSignallingNan b ∨ unordered ∧ sse_compare_signalling cmp)),
      sw2sw
        (v2w
            [match cmp with
              | .sse_eq_oq => fp32_equal a b
              | .sse_lt_os => fp32_lessThan a b
              | .sse_le_os => fp32_lessEqual a b
              | .sse_unord_q => unordered
              | .sse_neq_uq => unordered ∨ ¬fp32_equal a b
              | .sse_nlt_us => unordered ∨ ¬fp32_lessThan a b
              | .sse_nle_us => unordered ∨ ¬fp32_lessEqual a b
              | .sse_ord_q => ¬unordered] :
          word (Fin 1)))

/- HOL4: ∀cmp dst src.
    dfn'CMPPS (cmp,dst,src) =
    (λstate.
       (let
          dst = xmm_reg dst;
          v = XMM dst state;
          v0 = XMM src state;
          (f1,r1) = sse_compare32 (cmp,(127 >< 96) v,(127 >< 96) v0);
          (f2,r2) = sse_compare32 (cmp,(95 >< 64) v,(95 >< 64) v0);
          (f3,r3) = sse_compare32 (cmp,(63 >< 32) v,(63 >< 32) v0);
          (f4,r4) = sse_compare32 (cmp,(31 >< 0) v,(31 >< 0) v0)
        in
          write'XMM (r1 @@ r2 @@ r3 @@ r4,dst) (process_float_flags [f1; f2; f3; f4] state))) -/
def dfn'CMPPS : sse_compare × word (Fin 3) × xmm_mem → x64_state → x64_state
  | (cmp, dst, src) =>
    fun state =>
      let dst := xmm_mem.xmm_reg dst;
      let v := XMM dst state;
      let v0 := XMM src state;
      let (f1, r1) := sse_compare32 (cmp, word_extract 127 96 v, word_extract 127 96 v0);
      let (f2, r2) := sse_compare32 (cmp, word_extract 95 64 v, word_extract 95 64 v0);
      let (f3, r3) := sse_compare32 (cmp, word_extract 63 32 v, word_extract 63 32 v0);
      let (f4, r4) := sse_compare32 (cmp, word_extract 31 0 v, word_extract 31 0 v0);
      write'XMM (word_concat r1 (word_concat r2 (word_concat r3 r4 : word (Fin 64)) : word (Fin 96)), dst)
        (process_float_flags [f1, f2, f3, f4] state)

/- HOL4: ∀cmp dst src.
    dfn'CMPSD (cmp,dst,src) =
    (λstate.
       (let
          dst = xmm_reg dst;
          (f,r) = sse_compare64 (cmp,(63 >< 0) (XMM dst state),(63 >< 0) (XMM src state));
          (v,s) = (let s0 = process_float_flags [f] state in (XMM dst s0,s0))
        in
          write'XMM (bit_field_insert 63 0 r v,dst) s)) -/
def dfn'CMPSD : sse_compare × word (Fin 3) × xmm_mem → x64_state → x64_state
  | (cmp, dst, src) =>
    fun state =>
      let dst := xmm_mem.xmm_reg dst;
      let (f, r) := sse_compare64 (cmp, word_extract 63 0 (XMM dst state), word_extract 63 0 (XMM src state));
      let (v, s) :=
        let s0 := process_float_flags [f] state;
        (XMM dst s0, s0);
      write'XMM (bit_field_insert 63 0 r v, dst) s

/- HOL4: ∀cmp dst src.
    dfn'CMPSS (cmp,dst,src) =
    (λstate.
       (let
          dst = xmm_reg dst;
          (f,r) = sse_compare32 (cmp,(31 >< 0) (XMM dst state),(31 >< 0) (XMM src state));
          (v,s) = (let s0 = process_float_flags [f] state in (XMM dst s0,s0))
        in
          write'XMM (bit_field_insert 31 0 r v,dst) s)) -/
def dfn'CMPSS : sse_compare × word (Fin 3) × xmm_mem → x64_state → x64_state
  | (cmp, dst, src) =>
    fun state =>
      let dst := xmm_mem.xmm_reg dst;
      let (f, r) := sse_compare32 (cmp, word_extract 31 0 (XMM dst state), word_extract 31 0 (XMM src state));
      let (v, s) :=
        let s0 := process_float_flags [f] state;
        (XMM dst s0, s0);
      write'XMM (bit_field_insert 31 0 r v, dst) s

/- HOL4: ∀b flag. write'Eflag (b,flag) = (λstate. state with EFLAGS := state.EFLAGS⦇flag ↦ SOME b⦈) -/
def write'Eflag : Prop × Zeflags → x64_state → x64_state
  | (b, flag) => fun state => { state with EFLAGS := UPDATE flag (some b) (x64_state.EFLAGS state) }

/- HOL4: ∀b. write'AF b = (λstate. write'Eflag (b,Z_AF) state) -/
def write'AF (b : Prop) : x64_state → x64_state := fun state => write'Eflag (b, Zeflags.Z_AF) state

/- HOL4: ∀b. write'CF b = (λstate. write'Eflag (b,Z_CF) state) -/
def write'CF (b : Prop) : x64_state → x64_state := fun state => write'Eflag (b, Zeflags.Z_CF) state

/- HOL4: ∀b. write'OF b = (λstate. write'Eflag (b,Z_OF) state) -/
def write'OF (b : Prop) : x64_state → x64_state := fun state => write'Eflag (b, Zeflags.Z_OF) state

/- HOL4: ∀b. write'PF b = (λstate. write'Eflag (b,Z_PF) state) -/
def write'PF (b : Prop) : x64_state → x64_state := fun state => write'Eflag (b, Zeflags.Z_PF) state

/- HOL4: ∀b. write'SF b = (λstate. write'Eflag (b,Z_SF) state) -/
def write'SF (b : Prop) : x64_state → x64_state := fun state => write'Eflag (b, Zeflags.Z_SF) state

/- HOL4: ∀b. write'ZF b = (λstate. write'Eflag (b,Z_ZF) state) -/
def write'ZF (b : Prop) : x64_state → x64_state := fun state => write'Eflag (b, Zeflags.Z_ZF) state

/- HOL4: ∀src1 src2.
    dfn'COMISD (src1,src2) =
    (λstate.
       write'SF F
         (write'AF F
            (write'OF F
               (case fp64_compare ((63 >< 0) (XMM (xmm_reg src1) state)) ((63 >< 0) (XMM src2 state)) of
                  LT => write'CF T (write'PF F (write'ZF F state))
                | EQ => write'CF F (write'PF F (write'ZF T state))
                | GT => write'CF F (write'PF F (write'ZF F state))
                | UN => write'CF T (write'PF T (write'ZF T state)))))) -/
def dfn'COMISD : word (Fin 3) × xmm_mem → x64_state → x64_state
  | (src1, src2) =>
    fun state =>
      write'SF False
        (write'AF False
          (write'OF False
            (match
              fp64_compare (word_extract 63 0 (XMM (xmm_mem.xmm_reg src1) state))
                (word_extract 63 0 (XMM src2 state)) with
            | .LT => write'CF True (write'PF False (write'ZF False state))
            | .EQ => write'CF False (write'PF False (write'ZF True state))
            | .GT => write'CF False (write'PF False (write'ZF False state))
            | .UN => write'CF True (write'PF True (write'ZF True state)))))

/- HOL4: ∀src1 src2.
    dfn'COMISS (src1,src2) =
    (λstate.
       write'SF F
         (write'AF F
            (write'OF F
               (case fp32_compare ((31 >< 0) (XMM (xmm_reg src1) state)) ((31 >< 0) (XMM src2 state)) of
                  LT => write'CF T (write'PF F (write'ZF F state))
                | EQ => write'CF F (write'PF F (write'ZF T state))
                | GT => write'CF F (write'PF F (write'ZF F state))
                | UN => write'CF T (write'PF T (write'ZF T state)))))) -/
def dfn'COMISS : word (Fin 3) × xmm_mem → x64_state → x64_state
  | (src1, src2) =>
    fun state =>
      write'SF False
        (write'AF False
          (write'OF False
            (match
              fp32_compare (word_extract 31 0 (XMM (xmm_mem.xmm_reg src1) state))
                (word_extract 31 0 (XMM src2 state)) with
            | .LT => write'CF True (write'PF False (write'ZF False state))
            | .EQ => write'CF False (write'PF False (write'ZF True state))
            | .GT => write'CF False (write'PF False (write'ZF False state))
            | .UN => write'CF True (write'PF True (write'ZF True state)))))

/- HOL4: ∀state.
    RoundingMode state =
    case state.MXCSR.RC of
      0w => roundTiesToEven
    | 1w => roundTowardNegative
    | 2w => roundTowardPositive
    | 3w => roundTowardZero
    | v => ARB -/
def RoundingMode (state : x64_state) : rounding :=
  if MXCSR.RC (x64_state.MXCSR state) = n2w 0 then roundTiesToEven
  else
    if MXCSR.RC (x64_state.MXCSR state) = n2w 1 then roundTowardNegative
    else
      if MXCSR.RC (x64_state.MXCSR state) = n2w 2 then roundTowardPositive
      else if MXCSR.RC (x64_state.MXCSR state) = n2w 3 then roundTowardZero else ARB

/- HOL4: ∀dst src.
    dfn'CVTDQ2PD (dst,src) =
    (λstate.
       (let
          v = XMM src state;
          v0 = RoundingMode state
        in
          write'XMM (int_to_fp64 v0 (w2i ((63 >< 32) v)) @@ int_to_fp64 v0 (w2i ((31 >< 0) v)),xmm_reg dst) state)) -/
def dfn'CVTDQ2PD : word (Fin 3) × xmm_mem → x64_state → x64_state
  | (dst, src) =>
    fun state =>
      let v := XMM src state;
      let v0 := RoundingMode state;
      write'XMM
        (word_concat (int_to_fp64 v0 (w2i (word_extract 63 32 v : word (Fin 32))))
            (int_to_fp64 v0 (w2i (word_extract 31 0 v : word (Fin 32)))),
          xmm_mem.xmm_reg dst)
        state

/- HOL4: ∀flags b. set_precision (flags,b) = flags with Precision := b -/
def set_precision : HOL.flags × Prop → HOL.flags
  | (flags, b) => { flags with Precision := b }

/- HOL4: ∀m w.
    sse_from_int32 (m,w) =
    (let i = w2i w; d = int_to_fp32 m i in (set_precision (initial_ieee_flags F,fp32_to_int m d ≠ SOME i),d)) -/
def sse_from_int32 {N : Type} : rounding × word N → flags × word (Fin 32)
  | (m, w) =>
    let i := w2i w;
    let d := int_to_fp32 m i;
    (set_precision (initial_ieee_flags False, ¬fp32_to_int m d = some i), d)

/- HOL4: ∀dst src.
    dfn'CVTDQ2PS (dst,src) =
    (λstate.
       (let
          v = XMM src state;
          v0 = RoundingMode state;
          (f1,d1) = sse_from_int32 (v0,(127 >< 96) v);
          (f2,d2) = sse_from_int32 (v0,(95 >< 64) v);
          (f3,d3) = sse_from_int32 (v0,(63 >< 32) v);
          (f4,d4) = sse_from_int32 (v0,(31 >< 0) v)
        in
          write'XMM (d1 @@ d2 @@ d3 @@ d4,xmm_reg dst) (process_float_flags [(F,f1); (F,f2); (F,f3); (F,f4)] state))) -/
def dfn'CVTDQ2PS : word (Fin 3) × xmm_mem → x64_state → x64_state
  | (dst, src) =>
    fun state =>
      let v := XMM src state;
      let v0 := RoundingMode state;
      let (f1, d1) := sse_from_int32 ((v0, word_extract 127 96 v) : rounding × word (Fin 32));
      let (f2, d2) := sse_from_int32 ((v0, word_extract 95 64 v) : rounding × word (Fin 32));
      let (f3, d3) := sse_from_int32 ((v0, word_extract 63 32 v) : rounding × word (Fin 32));
      let (f4, d4) := sse_from_int32 ((v0, word_extract 31 0 v) : rounding × word (Fin 32));
      write'XMM (word_concat d1 (word_concat d2 (word_concat d3 d4 : word (Fin 64)) : word (Fin 96)), xmm_mem.xmm_reg dst)
        (process_float_flags [(False, f1), (False, f2), (False, f3), (False, f4)] state)

/- HOL4: ∀m a.
    sse_to_int64 (m,a) =
    case fp64_to_int m a of
      NONE => (initial_ieee_flags T,1w ⇄ 1)
    | SOME i =>
      if -(2 ** (word_len 0w − 1)) ≤ i ∧ i ≤ 2 ** (word_len 0w − 1) − 1 then
        (let w = i2w i in (set_precision (initial_ieee_flags F,¬fp64_equal (int_to_fp64 m (w2i w)) a),w))
      else (initial_ieee_flags T,1w ⇄ 1) -/
def sse_to_int64 {N : Type} : rounding × word (Fin 64) → flags × word N
  | (m, a) =>
    match fp64_to_int m a with
    | none => (initial_ieee_flags True, word_ror (n2w 1) 1)
    | some i =>
      if
          -int_exp (int_of_num 2) (word_len (n2w 0 : word N) - (1 : Nat)) ≤ i ∧
            i ≤ int_exp (int_of_num 2) (word_len (n2w 0 : word N) - (1 : Nat)) - int_of_num 1 then
        let w := (i2w i : word N);
        (set_precision (initial_ieee_flags False, ¬fp64_equal (int_to_fp64 m (w2i w)) a), w)
      else (initial_ieee_flags True, word_ror (n2w 1) 1)

/- HOL4: ∀truncate dst src.
    dfn'CVTPD2DQ (truncate,dst,src) =
    (λstate.
       (let
          v = XMM src state;
          v0 = if truncate then roundTowardZero else RoundingMode state;
          (f1,w1) = sse_to_int64 (v0,(127 >< 64) v);
          (f2,w2) = sse_to_int64 (v0,(63 >< 0) v);
          x = xmm_reg dst;
          (v,s) = (let s0 = process_float_flags [(F,f1); (F,f2)] state in (XMM x s0,s0))
        in
          write'XMM (bit_field_insert 63 0 (w1 @@ w2) v,x) s)) -/
def dfn'CVTPD2DQ : Prop × word (Fin 3) × xmm_mem → x64_state → x64_state
  | (truncate, dst, src) =>
    fun state =>
      let v := XMM src state;
      let v0 := if truncate then roundTowardZero else RoundingMode state;
      let (f1, w1) := (sse_to_int64 (v0, word_extract 127 64 v) : flags × word (Fin 32));
      let (f2, w2) := (sse_to_int64 (v0, word_extract 63 0 v) : flags × word (Fin 32));
      let x := xmm_mem.xmm_reg dst;
      let (v, s) :=
        let s0 := process_float_flags [(False, f1), (False, f2)] state;
        (XMM x s0, s0);
      write'XMM (bit_field_insert 63 0 (word_concat w1 w2 : word (Fin 64)) v, x) s

/- HOL4: ∀dst src.
    dfn'CVTPD2PS (dst,src) =
    (λstate.
       (let
          v = XMM src state;
          q1 = (127 >< 64) v;
          v0 = RoundingMode state;
          (f1,r1) = fp64_to_fp32_with_flags v0 q1;
          (f2,r2) = fp64_to_fp32_with_flags v0 q1;
          x0 = xmm_reg dst;
          (v,s) =
            (let
               s0 = process_float_flags [(fp64_isSubnormal q1,f1); (fp64_isSubnormal ((63 >< 0) v),f2)] state
             in
               (XMM x0 s0,s0))
        in
          write'XMM (bit_field_insert 63 0 (r1 @@ r2) v,x0) s)) -/
def dfn'CVTPD2PS : word (Fin 3) × xmm_mem → x64_state → x64_state
  | (dst, src) =>
    fun state =>
      let v := XMM src state;
      let q1 := (word_extract 127 64 v : word (Fin 64));
      let v0 := RoundingMode state;
      let (f1, r1) := fp64_to_fp32_with_flags v0 q1;
      let (f2, r2) := fp64_to_fp32_with_flags v0 q1;
      let x0 := xmm_mem.xmm_reg dst;
      let (v, s) :=
        let s0 := process_float_flags [(fp64_isSubnormal q1, f1), (fp64_isSubnormal (word_extract 63 0 v), f2)] state;
        (XMM x0 s0, s0);
      write'XMM (bit_field_insert 63 0 (word_concat r1 r2 : word (Fin 64)) v, x0) s

/- HOL4: ∀m a.
    sse_to_int32 (m,a) =
    case fp32_to_int m a of
      NONE => (initial_ieee_flags T,1w ⇄ 1)
    | SOME i =>
      if -(2 ** (word_len 0w − 1)) ≤ i ∧ i ≤ 2 ** (word_len 0w − 1) − 1 then
        (let w = i2w i in (set_precision (initial_ieee_flags F,¬fp32_equal (int_to_fp32 m (w2i w)) a),w))
      else (initial_ieee_flags T,1w ⇄ 1) -/
def sse_to_int32 {N : Type} : rounding × word (Fin 32) → flags × word N
  | (m, a) =>
    match fp32_to_int m a with
    | none => (initial_ieee_flags True, word_ror (n2w 1) 1)
    | some i =>
      if
          -int_exp (int_of_num 2) (word_len (n2w 0 : word N) - (1 : Nat)) ≤ i ∧
            i ≤ int_exp (int_of_num 2) (word_len (n2w 0 : word N) - (1 : Nat)) - int_of_num 1 then
        let w := (i2w i : word N);
        (set_precision (initial_ieee_flags False, ¬fp32_equal (int_to_fp32 m (w2i w)) a), w)
      else (initial_ieee_flags True, word_ror (n2w 1) 1)

/- HOL4: ∀truncate dst src.
    dfn'CVTPS2DQ (truncate,dst,src) =
    (λstate.
       (let
          v = XMM src state;
          v0 = if truncate then roundTowardZero else RoundingMode state;
          (f1,w1) = sse_to_int32 (v0,(127 >< 96) v);
          (f2,w2) = sse_to_int32 (v0,(95 >< 64) v);
          (f3,w3) = sse_to_int32 (v0,(63 >< 32) v);
          (f4,w4) = sse_to_int32 (v0,(31 >< 0) v)
        in
          write'XMM (w1 @@ w2 @@ w3 @@ w4,xmm_reg dst) (process_float_flags [(F,f1); (F,f2); (F,f3); (F,f4)] state))) -/
def dfn'CVTPS2DQ : Prop × word (Fin 3) × xmm_mem → x64_state → x64_state
  | (truncate, dst, src) =>
    fun state =>
      let v := XMM src state;
      let v0 := if truncate then roundTowardZero else RoundingMode state;
      let (f1, w1) := (sse_to_int32 (v0, word_extract 127 96 v) : flags × word (Fin 32));
      let (f2, w2) := (sse_to_int32 (v0, word_extract 95 64 v) : flags × word (Fin 32));
      let (f3, w3) := (sse_to_int32 (v0, word_extract 63 32 v) : flags × word (Fin 32));
      let (f4, w4) := (sse_to_int32 (v0, word_extract 31 0 v) : flags × word (Fin 32));
      write'XMM (word_concat w1 (word_concat w2 (word_concat w3 w4 : word (Fin 64)) : word (Fin 96)), xmm_mem.xmm_reg dst)
        (process_float_flags [(False, f1), (False, f2), (False, f3), (False, f4)] state)

/- HOL4: ∀dst src.
    dfn'CVTPS2PD (dst,src) =
    (λstate.
       (let
          v = XMM src state;
          d1 = (63 >< 32) v;
          d2 = (31 >< 0) v
        in
          write'XMM (fp32_to_fp64 d1 @@ fp32_to_fp64 d2,xmm_reg dst)
            (process_float_flags
               [(fp32_isSubnormal d1,initial_ieee_flags (fp32_isSignallingNan d1));
                (fp32_isSubnormal d2,initial_ieee_flags (fp32_isSignallingNan d2))] state))) -/
def dfn'CVTPS2PD : word (Fin 3) × xmm_mem → x64_state → x64_state
  | (dst, src) =>
    fun state =>
      let v := XMM src state;
      let d1 := word_extract 63 32 v;
      let d2 := word_extract 31 0 v;
      write'XMM (word_concat (fp32_to_fp64 d1) (fp32_to_fp64 d2), xmm_mem.xmm_reg dst)
        (process_float_flags
          [(fp32_isSubnormal d1, initial_ieee_flags (fp32_isSignallingNan d1)),
            (fp32_isSubnormal d2, initial_ieee_flags (fp32_isSignallingNan d2))]
          state)

inductive Zea where
  | Zea_i (_ : Zsize × word (Fin 64))
  | Zea_m (_ : Zsize × word (Fin 64))
  | Zea_r (_ : Zsize × Zreg)
  deriving Inhabited

/- HOL4: Zreg2num RAX = 0 ∧ Zreg2num RCX = 1 ∧ Zreg2num RDX = 2 ∧ Zreg2num RBX = 3 ∧ Zreg2num RSP = 4 ∧ Zreg2num RBP = 5 ∧
  Zreg2num RSI = 6 ∧ Zreg2num RDI = 7 ∧ Zreg2num zR8 = 8 ∧ Zreg2num zR9 = 9 ∧ Zreg2num zR10 = 10 ∧ Zreg2num zR11 = 11 ∧
  Zreg2num zR12 = 12 ∧ Zreg2num zR13 = 13 ∧ Zreg2num zR14 = 14 ∧ Zreg2num zR15 = 15 -/
def Zreg2num : Zreg → Nat
  | Zreg.RAX => 0
  | Zreg.RCX => 1
  | Zreg.RDX => 2
  | Zreg.RBX => 3
  | Zreg.RSP => 4
  | Zreg.RBP => 5
  | Zreg.RSI => 6
  | Zreg.RDI => 7
  | Zreg.zR8 => 8
  | Zreg.zR9 => 9
  | Zreg.zR10 => 10
  | Zreg.zR11 => 11
  | Zreg.zR12 => 12
  | Zreg.zR13 => 13
  | Zreg.zR14 => 14
  | Zreg.zR15 => 15

/- HOL4: num2Zreg 0 = RAX ∧ num2Zreg 1 = RCX ∧ num2Zreg 2 = RDX ∧ num2Zreg 3 = RBX ∧ num2Zreg 4 = RSP ∧ num2Zreg 5 = RBP ∧
  num2Zreg 6 = RSI ∧ num2Zreg 7 = RDI ∧ num2Zreg 8 = zR8 ∧ num2Zreg 9 = zR9 ∧ num2Zreg 10 = zR10 ∧ num2Zreg 11 = zR11 ∧
  num2Zreg 12 = zR12 ∧ num2Zreg 13 = zR13 ∧ num2Zreg 14 = zR14 ∧ num2Zreg 15 = zR15 -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque num2Zreg_unspecified : Nat → Zreg
def num2Zreg : Nat → Zreg
  | 0 => Zreg.RAX
  | 1 => Zreg.RCX
  | 2 => Zreg.RDX
  | 3 => Zreg.RBX
  | 4 => Zreg.RSP
  | 5 => Zreg.RBP
  | 6 => Zreg.RSI
  | 7 => Zreg.RDI
  | 8 => Zreg.zR8
  | 9 => Zreg.zR9
  | 10 => Zreg.zR10
  | 11 => Zreg.zR11
  | 12 => Zreg.zR12
  | 13 => Zreg.zR13
  | 14 => Zreg.zR14
  | 15 => Zreg.zR15
  | x1 => num2Zreg_unspecified x1

/- HOL4: ∀w ea.
    write'EA (w,ea) =
    (λstate.
       case ea of
         Zea_i i => SND (raise'exception (FAILURE "write to constant") state)
       | Zea_m (Z16,a) => write'mem16 ((15 >< 0) w,a) state
       | Zea_m (Z32,a) => write'mem32 ((31 >< 0) w,a) state
       | Zea_m (Z64,a) => write'mem64 (w,a) state
       | Zea_m (Z8 v5,a) => write'mem8 ((7 >< 0) w,a) state
       | Zea_r (Z16,r) => state with REG := state.REG⦇r ↦ bit_field_insert 15 0 ((15 >< 0) w) (state.REG r)⦈
       | Zea_r (Z32,r) => state with REG := state.REG⦇r ↦ w2w ((31 >< 0) w)⦈
       | Zea_r (Z64,r) => state with REG := state.REG⦇r ↦ w⦈
       | Zea_r (Z8 have_rex,r) =>
         if have_rex ∨ r ∉ {RSP; RBP; RSI; RDI} then
           state with REG := state.REG⦇r ↦ bit_field_insert 7 0 ((7 >< 0) w) (state.REG r)⦈
         else
           (let
              x = num2Zreg (Zreg2num r − 4)
            in
              state with REG := state.REG⦇x ↦ bit_field_insert 15 8 ((7 >< 0) w) (state.REG x)⦈)) -/
def write'EA : word (Fin 64) × Zea → x64_state → x64_state
  | (w, ea) =>
    fun state =>
      match ea with
      | .Zea_i _ => Prod.snd (raise'exception (exception.FAILURE (lit "write to constant")) state : Unit × x64_state)
      | .Zea_m v1 =>
        (match v1 with
        | (v3, a) =>
          match v3 with
          | .Z16 => write'mem16 (word_extract 15 0 w, a) state
          | .Z32 => write'mem32 (word_extract 31 0 w, a) state
          | .Z64 => write'mem64 (w, a) state
          | .Z8 _ => write'mem8 (word_extract 7 0 w, a) state)
      | .Zea_r v2 =>
        match v2 with
        | (v6, r) =>
          match v6 with
          | .Z16 =>
            { state with
              REG :=
                UPDATE r (bit_field_insert 15 0 (word_extract 15 0 w : word (Fin 16)) (x64_state.REG state r))
                  (x64_state.REG state) }
          | .Z32 => { state with REG := UPDATE r (w2w (word_extract 31 0 w : word (Fin 32))) (x64_state.REG state) }
          | .Z64 => { state with REG := UPDATE r w (x64_state.REG state) }
          | .Z8 have_rex =>
            if have_rex ∨ ¬IN r (INSERT Zreg.RSP (INSERT Zreg.RBP (INSERT Zreg.RSI (INSERT Zreg.RDI EMPTY)))) then
              { state with
                REG :=
                  UPDATE r (bit_field_insert 7 0 (word_extract 7 0 w : word (Fin 8)) (x64_state.REG state r))
                    (x64_state.REG state) }
            else
              let x := num2Zreg (Zreg2num r - (4 : Nat));
              { state with
                REG :=
                  UPDATE x (bit_field_insert 15 8 (word_extract 7 0 w : word (Fin 8)) (x64_state.REG state x))
                    (x64_state.REG state) }

/- HOL4: ∀truncate quad dst src.
    dfn'CVTSD2SI (truncate,quad,dst,src) =
    (λstate.
       (let
          q = (63 >< 0) (XMM src state);
          v = if truncate then roundTowardZero else RoundingMode state
        in
          if quad then
            (let (f,w) = sse_to_int64 (v,q) in write'EA (w,Zea_r (Z64,dst)) (process_float_flags [(F,f)] state))
          else (let (f,w) = sse_to_int64 (v,q) in write'EA (w2w w,Zea_r (Z32,dst)) (process_float_flags [(F,f)] state)))) -/
def dfn'CVTSD2SI : Prop × Prop × Zreg × xmm_mem → x64_state → x64_state
  | (truncate, quad, dst, src) =>
    fun state =>
      let q := (word_extract 63 0 (XMM src state) : word (Fin 64));
      let v := if truncate then roundTowardZero else RoundingMode state;
      if quad then
        let (f, w) := (sse_to_int64 (v, q) : flags × word (Fin 64));
        write'EA (w, Zea.Zea_r (Zsize.Z64, dst)) (process_float_flags [(False, f)] state)
      else
        let (f, w) := (sse_to_int64 (v, q) : flags × word (Fin 32));
        write'EA (w2w w, Zea.Zea_r (Zsize.Z32, dst)) (process_float_flags [(False, f)] state)

/- HOL4: ∀dst src.
    dfn'CVTSD2SS (dst,src) =
    (λstate.
       (let
          q = (63 >< 0) (XMM src state);
          (f,r) = fp64_to_fp32_with_flags (RoundingMode state) q;
          x = xmm_reg dst;
          (v,s) = (let s0 = process_float_flags [(fp64_isSubnormal q,f)] state in (XMM x s0,s0))
        in
          write'XMM (bit_field_insert 31 0 r v,x) s)) -/
def dfn'CVTSD2SS : word (Fin 3) × xmm_mem → x64_state → x64_state
  | (dst, src) =>
    fun state =>
      let q := word_extract 63 0 (XMM src state);
      let (f, r) := fp64_to_fp32_with_flags (RoundingMode state) q;
      let x := xmm_mem.xmm_reg dst;
      let (v, s) :=
        let s0 := process_float_flags [(fp64_isSubnormal q, f)] state;
        (XMM x s0, s0);
      write'XMM (bit_field_insert 31 0 r v, x) s

/- HOL4: ∀size imm.
    restrictSize (size,imm) =
    case size of Z16 => imm && 65535w | Z32 => imm && 0xFFFFFFFFw | Z64 => imm | Z8 v => imm && 255w -/
def restrictSize : Zsize × word (Fin 64) → word (Fin 64)
  | (size, imm) =>
    match size with
    | .Z16 => word_and imm (n2w 65535)
    | .Z32 => word_and imm (n2w 4294967295)
    | .Z64 => imm
    | .Z8 _ => word_and imm (n2w 255)

/- HOL4: ∀ea.
    EA ea =
    (λstate.
       case ea of
         Zea_i i => restrictSize i
       | Zea_m (Z16,a) => w2w (mem16 a state)
       | Zea_m (Z32,a) => w2w (mem32 a state)
       | Zea_m (Z64,a) => mem64 a state
       | Zea_m (Z8 v5,a) => w2w (mem8 a state)
       | Zea_r (Z16,r) => restrictSize (Z16,state.REG r)
       | Zea_r (Z32,r) => restrictSize (Z32,state.REG r)
       | Zea_r (Z64,r) => restrictSize (Z64,state.REG r)
       | Zea_r (Z8 have_rex,r) =>
         (if have_rex ∨ r ∉ {RSP; RBP; RSI; RDI} then state.REG r else state.REG (num2Zreg (Zreg2num r − 4)) ⋙ 8) &&
         255w) -/
def EA (ea : Zea) : x64_state → word (Fin 64) :=
  fun state =>
    match ea with
    | .Zea_i i => restrictSize i
    | .Zea_m v1 =>
      (match v1 with
      | (v3, a) =>
        match v3 with
        | .Z16 => w2w (mem16 a state)
        | .Z32 => w2w (mem32 a state)
        | .Z64 => mem64 a state
        | .Z8 _ => w2w (mem8 a state))
    | .Zea_r v2 =>
      match v2 with
      | (v6, r) =>
        match v6 with
        | .Z16 => restrictSize (Zsize.Z16, x64_state.REG state r)
        | .Z32 => restrictSize (Zsize.Z32, x64_state.REG state r)
        | .Z64 => restrictSize (Zsize.Z64, x64_state.REG state r)
        | .Z8 have_rex =>
          word_and
            (if have_rex ∨ ¬IN r (INSERT Zreg.RSP (INSERT Zreg.RBP (INSERT Zreg.RSI (INSERT Zreg.RDI EMPTY)))) then
              x64_state.REG state r
            else word_lsr (x64_state.REG state (num2Zreg (Zreg2num r - 4))) 8)
            (n2w 255)

/- HOL4: ∀size rm. ea_Zrm (size,rm) = (λstate. case rm of Zm m => Zea_m (size,mem_addr m state) | Zr r => Zea_r (size,r)) -/
def ea_Zrm : Zsize × Zrm → x64_state → Zea
  | (size, rm) =>
    fun state =>
      match rm with
      | .Zm m => Zea.Zea_m (size, mem_addr m state)
      | .Zr r => Zea.Zea_r (size, r)

/- HOL4: ∀m w.
    sse_from_int64 (m,w) =
    (let i = w2i w; q = int_to_fp64 m i in (set_precision (initial_ieee_flags F,fp64_to_int m q ≠ SOME i),q)) -/
def sse_from_int64 {N : Type} : rounding × word N → flags × word (Fin 64)
  | (m, w) =>
    let i := w2i w;
    let q := int_to_fp64 m i;
    (set_precision (initial_ieee_flags False, ¬fp64_to_int m q = some i), q)

/- HOL4: ∀quad dst src.
    dfn'CVTSI2SD (quad,dst,src) =
    (λstate.
       (let
          (f,q) = sse_from_int64 (RoundingMode state,EA (ea_Zrm (if quad then Z64 else Z32,src) state) state);
          x = xmm_reg dst;
          (v,s) = (let s0 = process_float_flags [(F,f)] state in (XMM x s0,s0))
        in
          write'XMM (bit_field_insert 63 0 q v,x) s)) -/
def dfn'CVTSI2SD : Prop × word (Fin 3) × Zrm → x64_state → x64_state
  | (quad, dst, src) =>
    fun state =>
      let (f, q) :=
        sse_from_int64 (RoundingMode state, EA (ea_Zrm (if quad then Zsize.Z64 else Zsize.Z32, src) state) state);
      let x := xmm_mem.xmm_reg dst;
      let (v, s) :=
        let s0 := process_float_flags [(False, f)] state;
        (XMM x s0, s0);
      write'XMM (bit_field_insert 63 0 q v, x) s

/- HOL4: ∀quad dst src.
    dfn'CVTSI2SS (quad,dst,src) =
    (λstate.
       (let
          (f,d) = sse_from_int32 (RoundingMode state,EA (ea_Zrm (if quad then Z64 else Z32,src) state) state);
          x = xmm_reg dst;
          (v,s) = (let s0 = process_float_flags [(F,f)] state in (XMM x s0,s0))
        in
          write'XMM (bit_field_insert 31 0 d v,x) s)) -/
def dfn'CVTSI2SS : Prop × word (Fin 3) × Zrm → x64_state → x64_state
  | (quad, dst, src) =>
    fun state =>
      let (f, d) :=
        sse_from_int32 (RoundingMode state, EA (ea_Zrm (if quad then Zsize.Z64 else Zsize.Z32, src) state) state);
      let x := xmm_mem.xmm_reg dst;
      let (v, s) :=
        let s0 := process_float_flags [(False, f)] state;
        (XMM x s0, s0);
      write'XMM (bit_field_insert 31 0 d v, x) s

/- HOL4: ∀dst src.
    dfn'CVTSS2SD (dst,src) =
    (λstate.
       (let
          d = (31 >< 0) (XMM src state);
          x = xmm_reg dst;
          (v,s) =
            (let
               s0 = process_float_flags [(fp32_isSubnormal d,initial_ieee_flags (fp32_isSignallingNan d))] state
             in
               (XMM x s0,s0))
        in
          write'XMM (bit_field_insert 63 0 (fp32_to_fp64 d) v,x) s)) -/
def dfn'CVTSS2SD : word (Fin 3) × xmm_mem → x64_state → x64_state
  | (dst, src) =>
    fun state =>
      let d := word_extract 31 0 (XMM src state);
      let x := xmm_mem.xmm_reg dst;
      let (v, s) :=
        let s0 := process_float_flags [(fp32_isSubnormal d, initial_ieee_flags (fp32_isSignallingNan d))] state;
        (XMM x s0, s0);
      write'XMM (bit_field_insert 63 0 (fp32_to_fp64 d) v, x) s

/- HOL4: ∀truncate quad dst src.
    dfn'CVTSS2SI (truncate,quad,dst,src) =
    (λstate.
       (let
          d = (31 >< 0) (XMM src state);
          v = if truncate then roundTowardZero else RoundingMode state
        in
          if quad then
            (let (f,w) = sse_to_int32 (v,d) in write'EA (w,Zea_r (Z64,dst)) (process_float_flags [(F,f)] state))
          else (let (f,w) = sse_to_int32 (v,d) in write'EA (w2w w,Zea_r (Z32,dst)) (process_float_flags [(F,f)] state)))) -/
def dfn'CVTSS2SI : Prop × Prop × Zreg × xmm_mem → x64_state → x64_state
  | (truncate, quad, dst, src) =>
    fun state =>
      let d := (word_extract 31 0 (XMM src state) : word (Fin 32));
      let v := if truncate then roundTowardZero else RoundingMode state;
      if quad then
        let (f, w) := (sse_to_int32 (v, d) : flags × word (Fin 64));
        write'EA (w, Zea.Zea_r (Zsize.Z64, dst)) (process_float_flags [(False, f)] state)
      else
        let (f, w) := (sse_to_int32 (v, d) : flags × word (Fin 32));
        write'EA (w2w w, Zea.Zea_r (Zsize.Z32, dst)) (process_float_flags [(False, f)] state)

/- HOL4: ∀state. GP_exception state = SND (raise'exception (INTERRUPT_EXCEPTION 13w) state) -/
def GP_exception (state : x64_state) : x64_state :=
  Prod.snd (raise'exception (exception.INTERRUPT_EXCEPTION (n2w 13)) state : Unit × x64_state)

/- HOL4: ∀xm n.
    CheckAlignedXMM (xm,n) =
    (λstate.
       case xm of
         xmm_mem m => (let v = mem_addr m state in if v ⋙ n ≪ n ≠ v then GP_exception state else state)
       | xmm_reg r => state) -/
def CheckAlignedXMM : xmm_mem × Nat → x64_state → x64_state
  | (xm, n) =>
    fun state =>
      match xm with
      | .xmm_mem m =>
        let v := mem_addr m state;
        if ¬word_lsl (word_lsr v n) n = v then GP_exception state else state
      | .xmm_reg _ => state

/- HOL4: ∀double dst src.
    dfn'MOVAP_D_S (double,dst,src) =
    (λstate.
       (let
          (v,s) = (let s = CheckAlignedXMM (src,4) (CheckAlignedXMM (dst,4) state) in (XMM src s,s))
        in
          write'XMM (v,dst) s)) -/
def dfn'MOVAP_D_S : Prop × xmm_mem × xmm_mem → x64_state → x64_state
  | (double, dst, src) =>
    fun state =>
      let (v, s) :=
        let s := CheckAlignedXMM (src, 4) (CheckAlignedXMM (dst, 4) state);
        (XMM src s, s);
      write'XMM (v, dst) s

/- HOL4: ∀dst src.
    dfn'MOVQ (dst,src) =
    (λstate.
       case dst of
         xmm_mem m => write'EA ((63 >< 0) (XMM src state),ea_Zrm (Z64,Zm m) state) state
       | xmm_reg v1 => write'XMM (w2w ((63 >< 0) (XMM src state)),dst) state) -/
def dfn'MOVQ : xmm_mem × xmm_mem → x64_state → x64_state
  | (dst, src) =>
    fun state =>
      match dst with
      | .xmm_mem m => write'EA (word_extract 63 0 (XMM src state), ea_Zrm (Zsize.Z64, Zrm.Zm m) state) state
      | .xmm_reg _ => write'XMM (w2w (word_extract 63 0 (XMM src state) : word (Fin 64)), dst) state

/- HOL4: ∀dst src.
    dfn'MOVSD (dst,src) =
    (λstate.
       case src of
         xmm_mem v => write'XMM (w2w ((63 >< 0) (XMM src state)),dst) state
       | xmm_reg v1 => write'XMM (bit_field_insert 63 0 ((63 >< 0) (XMM src state)) (XMM dst state),dst) state) -/
def dfn'MOVSD : xmm_mem × xmm_mem → x64_state → x64_state
  | (dst, src) =>
    fun state =>
      match src with
      | .xmm_mem _ => write'XMM (w2w (word_extract 63 0 (XMM src state) : word (Fin 64)), dst) state
      | .xmm_reg _ =>
        write'XMM (bit_field_insert 63 0 (word_extract 63 0 (XMM src state) : word (Fin 64)) (XMM dst state), dst) state

/- HOL4: ∀dst src.
    dfn'MOVSS (dst,src) =
    (λstate.
       case src of
         xmm_mem v => write'XMM (w2w ((31 >< 0) (XMM src state)),dst) state
       | xmm_reg v1 => write'XMM (bit_field_insert 31 0 ((31 >< 0) (XMM src state)) (XMM dst state),dst) state) -/
def dfn'MOVSS : xmm_mem × xmm_mem → x64_state → x64_state
  | (dst, src) =>
    fun state =>
      match src with
      | .xmm_mem _ => write'XMM (w2w (word_extract 31 0 (XMM src state) : word (Fin 32)), dst) state
      | .xmm_reg _ =>
        write'XMM (bit_field_insert 31 0 (word_extract 31 0 (XMM src state) : word (Fin 32)) (XMM dst state), dst) state

/- HOL4: ∀double dst src. dfn'MOVUP_D_S (double,dst,src) = (λstate. write'XMM (XMM src state,dst) state) -/
def dfn'MOVUP_D_S : Prop × xmm_mem × xmm_mem → x64_state → x64_state
  | (double, dst, src) => fun state => write'XMM (XMM src state, dst) state

/- HOL4: ∀to_xmm quad xmm rm.
    dfn'MOV_D_Q (to_xmm,quad,xmm,rm) =
    (λstate.
       case (to_xmm,quad) of
         (T,T) => write'XMM (w2w (EA (ea_Zrm (Z64,rm) state) state),xmm_reg xmm) state
       | (T,F) => write'XMM (w2w ((31 >< 0) (EA (ea_Zrm (Z32,rm) state) state)),xmm_reg xmm) state
       | (F,T) => write'EA ((63 >< 0) (XMM (xmm_reg xmm) state),ea_Zrm (Z64,rm) state) state
       | (F,F) => write'EA (w2w ((31 >< 0) (XMM (xmm_reg xmm) state)),ea_Zrm (Z32,rm) state) state) -/
def dfn'MOV_D_Q : Prop × Prop × word (Fin 3) × Zrm → x64_state → x64_state
  | (to_xmm, quad, xmm, rm) =>
    fun state =>
      match (to_xmm, quad) with
      | (v, v1) =>
        if v then
          if v1 then write'XMM (w2w (EA (ea_Zrm (Zsize.Z64, rm) state) state), xmm_mem.xmm_reg xmm) state
          else
            write'XMM
              (w2w (word_extract 31 0 (EA (ea_Zrm (Zsize.Z32, rm) state) state) : word (Fin 32)), xmm_mem.xmm_reg xmm)
              state
        else
          if v1 then write'EA (word_extract 63 0 (XMM (xmm_mem.xmm_reg xmm) state), ea_Zrm (Zsize.Z64, rm) state) state
          else
            write'EA
              (w2w (word_extract 31 0 (XMM (xmm_mem.xmm_reg xmm) state) : word (Fin 32)), ea_Zrm (Zsize.Z32, rm) state)
              state

/- HOL4: ∀dst src.
    dfn'PCMPEQQ (dst,src) =
    (λstate.
       (let
          dst = xmm_reg dst;
          v = XMM dst state;
          v0 = XMM src state
        in
          write'XMM
            ((if (127 >< 64) v = (127 >< 64) v0 then -1w else 0w) @@ if (63 >< 0) v = (63 >< 0) v0 then -1w else 0w,dst)
            state)) -/
def dfn'PCMPEQQ : word (Fin 3) × xmm_mem → x64_state → x64_state
  | (dst, src) =>
    fun state =>
      let dst := xmm_mem.xmm_reg dst;
      let v := XMM dst state;
      let v0 := XMM src state;
      write'XMM
        (word_concat
            (if (word_extract 127 64 v : word (Fin 64)) = word_extract 127 64 v0 then word_2comp (n2w 1) else n2w 0 :
              word (Fin 64))
            (if (word_extract 63 0 v : word (Fin 64)) = word_extract 63 0 v0 then word_2comp (n2w 1) else n2w 0 :
              word (Fin 64)),
          dst)
        state

/- HOL4: ∀dst imm.
    dfn'PSLLDQ (dst,imm) =
    (λstate. (let dst = xmm_reg dst in write'XMM (XMM dst state ≪ (MIN 16 (w2n imm) * 8),dst) state)) -/
def dfn'PSLLDQ : word (Fin 3) × word (Fin 8) → x64_state → x64_state
  | (dst, imm) =>
    fun state =>
      let dst := xmm_mem.xmm_reg dst;
      write'XMM (word_lsl (XMM dst state) (MIN 16 (w2n imm) * 8), dst) state

/- HOL4: ∀dst imm.
    dfn'PSLLD_imm (dst,imm) =
    (λstate.
       (let
          dst = xmm_reg dst;
          v = XMM dst state;
          i = w2n imm
        in
          write'XMM (((127 >< 96) v ≪ i) @@ ((95 >< 64) v ≪ i) @@ ((63 >< 32) v ≪ i) @@ ((31 >< 0) v ≪ i),dst) state)) -/
def dfn'PSLLD_imm : word (Fin 3) × word (Fin 8) → x64_state → x64_state
  | (dst, imm) =>
    fun state =>
      let dst := xmm_mem.xmm_reg dst;
      let v := XMM dst state;
      let i := w2n imm;
      write'XMM
        (word_concat (word_lsl (word_extract 127 96 v) i : word (Fin 32))
            (word_concat (word_lsl (word_extract 95 64 v) i : word (Fin 32))
                (word_concat (word_lsl (word_extract 63 32 v) i : word (Fin 32))
                    (word_lsl (word_extract 31 0 v) i : word (Fin 32)) :
                  word (Fin 64)) :
              word (Fin 96)),
          dst)
        state

/- HOL4: ∀dst imm.
    dfn'PSLLQ_imm (dst,imm) =
    (λstate.
       (let
          dst = xmm_reg dst;
          v = XMM dst state;
          i = w2n imm
        in
          write'XMM (((127 >< 64) v ≪ i) @@ ((63 >< 0) v ≪ i),dst) state)) -/
def dfn'PSLLQ_imm : word (Fin 3) × word (Fin 8) → x64_state → x64_state
  | (dst, imm) =>
    fun state =>
      let dst := xmm_mem.xmm_reg dst;
      let v := XMM dst state;
      let i := w2n imm;
      write'XMM
        (word_concat (word_lsl (word_extract 127 64 v) i : word (Fin 64))
            (word_lsl (word_extract 63 0 v) i : word (Fin 64)),
          dst)
        state

/- HOL4: ∀dst imm.
    dfn'PSLLW_imm (dst,imm) =
    (λstate.
       (let
          dst = xmm_reg dst;
          v = XMM dst state;
          i = w2n imm
        in
          write'XMM
            (((127 >< 112) v ≪ i) @@ ((111 >< 96) v ≪ i) @@ ((95 >< 80) v ≪ i) @@ ((79 >< 64) v ≪ i) @@
             ((63 >< 48) v ≪ i) @@ ((47 >< 32) v ≪ i) @@ ((31 >< 16) v ≪ i) @@ ((15 >< 0) v ≪ i),dst) state)) -/
def dfn'PSLLW_imm : word (Fin 3) × word (Fin 8) → x64_state → x64_state
  | (dst, imm) =>
    fun state =>
      let dst := xmm_mem.xmm_reg dst;
      let v := XMM dst state;
      let i := w2n imm;
      write'XMM
        (word_concat (word_lsl (word_extract 127 112 v) i : word (Fin 16))
            (word_concat (word_lsl (word_extract 111 96 v) i : word (Fin 16))
                (word_concat (word_lsl (word_extract 95 80 v) i : word (Fin 16))
                    (word_concat (word_lsl (word_extract 79 64 v) i : word (Fin 16))
                        (word_concat (word_lsl (word_extract 63 48 v) i : word (Fin 16))
                            (word_concat (word_lsl (word_extract 47 32 v) i : word (Fin 16))
                                (word_concat (word_lsl (word_extract 31 16 v) i : word (Fin 16))
                                    (word_lsl (word_extract 15 0 v) i : word (Fin 16)) :
                                  word (Fin 32)) :
                              word (Fin 48)) :
                          word (Fin 64)) :
                      word (Fin 80)) :
                  word (Fin 96)) :
              word (Fin 112)),
          dst)
        state

/- HOL4: ∀dst imm.
    dfn'PSRAD_imm (dst,imm) =
    (λstate.
       (let
          dst = xmm_reg dst;
          v = XMM dst state;
          i = w2n imm
        in
          write'XMM (((127 >< 96) v ≫ i) @@ ((95 >< 64) v ≫ i) @@ ((63 >< 32) v ≫ i) @@ ((31 >< 0) v ≫ i),dst) state)) -/
def dfn'PSRAD_imm : word (Fin 3) × word (Fin 8) → x64_state → x64_state
  | (dst, imm) =>
    fun state =>
      let dst := xmm_mem.xmm_reg dst;
      let v := XMM dst state;
      let i := w2n imm;
      write'XMM
        (word_concat (word_asr (word_extract 127 96 v) i : word (Fin 32))
            (word_concat (word_asr (word_extract 95 64 v) i : word (Fin 32))
                (word_concat (word_asr (word_extract 63 32 v) i : word (Fin 32))
                    (word_asr (word_extract 31 0 v) i : word (Fin 32)) :
                  word (Fin 64)) :
              word (Fin 96)),
          dst)
        state

/- HOL4: ∀dst imm.
    dfn'PSRAW_imm (dst,imm) =
    (λstate.
       (let
          dst = xmm_reg dst;
          v = XMM dst state;
          i = w2n imm
        in
          write'XMM
            (((127 >< 112) v ≫ i) @@ ((111 >< 96) v ≫ i) @@ ((95 >< 80) v ≫ i) @@ ((79 >< 64) v ≫ i) @@
             ((63 >< 48) v ≫ i) @@ ((47 >< 32) v ≫ i) @@ ((31 >< 16) v ≫ i) @@ ((15 >< 0) v ≫ i),dst) state)) -/
def dfn'PSRAW_imm : word (Fin 3) × word (Fin 8) → x64_state → x64_state
  | (dst, imm) =>
    fun state =>
      let dst := xmm_mem.xmm_reg dst;
      let v := XMM dst state;
      let i := w2n imm;
      write'XMM
        (word_concat (word_asr (word_extract 127 112 v) i : word (Fin 16))
            (word_concat (word_asr (word_extract 111 96 v) i : word (Fin 16))
                (word_concat (word_asr (word_extract 95 80 v) i : word (Fin 16))
                    (word_concat (word_asr (word_extract 79 64 v) i : word (Fin 16))
                        (word_concat (word_asr (word_extract 63 48 v) i : word (Fin 16))
                            (word_concat (word_asr (word_extract 47 32 v) i : word (Fin 16))
                                (word_concat (word_asr (word_extract 31 16 v) i : word (Fin 16))
                                    (word_asr (word_extract 15 0 v) i : word (Fin 16)) :
                                  word (Fin 32)) :
                              word (Fin 48)) :
                          word (Fin 64)) :
                      word (Fin 80)) :
                  word (Fin 96)) :
              word (Fin 112)),
          dst)
        state

/- HOL4: ∀dst imm.
    dfn'PSRLDQ (dst,imm) =
    (λstate. (let dst = xmm_reg dst in write'XMM (XMM dst state ⋙ (MIN 16 (w2n imm) * 8),dst) state)) -/
def dfn'PSRLDQ : word (Fin 3) × word (Fin 8) → x64_state → x64_state
  | (dst, imm) =>
    fun state =>
      let dst := xmm_mem.xmm_reg dst;
      write'XMM (word_lsr (XMM dst state) (MIN 16 (w2n imm) * 8), dst) state

/- HOL4: ∀dst imm.
    dfn'PSRLD_imm (dst,imm) =
    (λstate.
       (let
          dst = xmm_reg dst;
          v = XMM dst state;
          i = w2n imm
        in
          write'XMM (((127 >< 96) v ⋙ i) @@ ((95 >< 64) v ⋙ i) @@ ((63 >< 32) v ⋙ i) @@ ((31 >< 0) v ⋙ i),dst) state)) -/
def dfn'PSRLD_imm : word (Fin 3) × word (Fin 8) → x64_state → x64_state
  | (dst, imm) =>
    fun state =>
      let dst := xmm_mem.xmm_reg dst;
      let v := XMM dst state;
      let i := w2n imm;
      write'XMM
        (word_concat (word_lsr (word_extract 127 96 v) i : word (Fin 32))
            (word_concat (word_lsr (word_extract 95 64 v) i : word (Fin 32))
                (word_concat (word_lsr (word_extract 63 32 v) i : word (Fin 32))
                    (word_lsr (word_extract 31 0 v) i : word (Fin 32)) :
                  word (Fin 64)) :
              word (Fin 96)),
          dst)
        state

/- HOL4: ∀dst imm.
    dfn'PSRLQ_imm (dst,imm) =
    (λstate.
       (let
          dst = xmm_reg dst;
          v = XMM dst state;
          i = w2n imm
        in
          write'XMM (((127 >< 64) v ⋙ i) @@ ((63 >< 0) v ⋙ i),dst) state)) -/
def dfn'PSRLQ_imm : word (Fin 3) × word (Fin 8) → x64_state → x64_state
  | (dst, imm) =>
    fun state =>
      let dst := xmm_mem.xmm_reg dst;
      let v := XMM dst state;
      let i := w2n imm;
      write'XMM
        (word_concat (word_lsr (word_extract 127 64 v) i : word (Fin 64))
            (word_lsr (word_extract 63 0 v) i : word (Fin 64)),
          dst)
        state

/- HOL4: ∀dst imm.
    dfn'PSRLW_imm (dst,imm) =
    (λstate.
       (let
          dst = xmm_reg dst;
          v = XMM dst state;
          i = w2n imm
        in
          write'XMM
            (((127 >< 112) v ⋙ i) @@ ((111 >< 96) v ⋙ i) @@ ((95 >< 80) v ⋙ i) @@ ((79 >< 64) v ⋙ i) @@
             ((63 >< 48) v ⋙ i) @@ ((47 >< 32) v ⋙ i) @@ ((31 >< 16) v ⋙ i) @@ ((15 >< 0) v ⋙ i),dst) state)) -/
def dfn'PSRLW_imm : word (Fin 3) × word (Fin 8) → x64_state → x64_state
  | (dst, imm) =>
    fun state =>
      let dst := xmm_mem.xmm_reg dst;
      let v := XMM dst state;
      let i := w2n imm;
      write'XMM
        (word_concat (word_lsr (word_extract 127 112 v) i : word (Fin 16))
            (word_concat (word_lsr (word_extract 111 96 v) i : word (Fin 16))
                (word_concat (word_lsr (word_extract 95 80 v) i : word (Fin 16))
                    (word_concat (word_lsr (word_extract 79 64 v) i : word (Fin 16))
                        (word_concat (word_lsr (word_extract 63 48 v) i : word (Fin 16))
                            (word_concat (word_lsr (word_extract 47 32 v) i : word (Fin 16))
                                (word_concat (word_lsr (word_extract 31 16 v) i : word (Fin 16))
                                    (word_lsr (word_extract 15 0 v) i : word (Fin 16)) :
                                  word (Fin 32)) :
                              word (Fin 48)) :
                          word (Fin 64)) :
                      word (Fin 80)) :
                  word (Fin 96)) :
              word (Fin 112)),
          dst)
        state

/- HOL4: ∀a. zero64 a = if word_msb a then fp64_negZero else fp64_posZero -/
def zero64 (a : word (Fin 64)) : word (Fin 64) := if word_msb a then fp64_negZero else fp64_posZero

/- HOL4: ∀a. denormal_to_zero64 a = (λstate. if state.MXCSR.DAZ ∧ fp64_isSubnormal a then zero64 a else a) -/
def denormal_to_zero64 (a : word (Fin 64)) : x64_state → word (Fin 64) :=
  fun state => if MXCSR.DAZ (x64_state.MXCSR state) ∧ fp64_isSubnormal a then zero64 a else a

/- HOL4: ∀a. sse_sqrt64 a =
      (λstate.
         case fp64_sqrt_with_flags (RoundingMode state) (denormal_to_zero64 a state) of
           (f,r) => ((fp64_isSubnormal a,f),r)) -/
def sse_sqrt64 (a : word (Fin 64)) : x64_state → (Prop × flags) × word (Fin 64) :=
  fun state =>
    match fp64_sqrt_with_flags (RoundingMode state) (denormal_to_zero64 a state) with
    | (f, r) => ((fp64_isSubnormal a, f), r)

/- HOL4: ∀dst src.
    dfn'SQRTPD (dst,src) =
    (λstate.
       (let
          v = XMM src state;
          (f1,r1) = sse_sqrt64 ((127 >< 64) v) state;
          (f2,r2) = sse_sqrt64 ((63 >< 0) v) state
        in
          write'XMM (r1 @@ r2,xmm_reg dst) (process_float_flags [f1; f2] state))) -/
def dfn'SQRTPD : word (Fin 3) × xmm_mem → x64_state → x64_state
  | (dst, src) =>
    fun state =>
      let v := XMM src state;
      let (f1, r1) := sse_sqrt64 (word_extract 127 64 v) state;
      let (f2, r2) := sse_sqrt64 (word_extract 63 0 v) state;
      write'XMM (word_concat r1 r2, xmm_mem.xmm_reg dst) (process_float_flags [f1, f2] state)

/- HOL4: ∀a. zero32 a = if word_msb a then fp32_negZero else fp32_posZero -/
def zero32 (a : word (Fin 32)) : word (Fin 32) := if word_msb a then fp32_negZero else fp32_posZero

/- HOL4: ∀a. denormal_to_zero32 a = (λstate. if state.MXCSR.DAZ ∧ fp32_isSubnormal a then zero32 a else a) -/
def denormal_to_zero32 (a : word (Fin 32)) : x64_state → word (Fin 32) :=
  fun state => if MXCSR.DAZ (x64_state.MXCSR state) ∧ fp32_isSubnormal a then zero32 a else a

/- HOL4: ∀a. sse_sqrt32 a =
      (λstate.
         case fp32_sqrt_with_flags (RoundingMode state) (denormal_to_zero32 a state) of
           (f,r) => ((fp32_isSubnormal a,f),r)) -/
def sse_sqrt32 (a : word (Fin 32)) : x64_state → (Prop × flags) × word (Fin 32) :=
  fun state =>
    match fp32_sqrt_with_flags (RoundingMode state) (denormal_to_zero32 a state) with
    | (f, r) => ((fp32_isSubnormal a, f), r)

/- HOL4: ∀dst src.
    dfn'SQRTPS (dst,src) =
    (λstate.
       (let
          v = XMM src state;
          (f1,r1) = sse_sqrt32 ((127 >< 96) v) state;
          (f2,r2) = sse_sqrt32 ((95 >< 64) v) state;
          (f3,r3) = sse_sqrt32 ((63 >< 32) v) state;
          (f4,r4) = sse_sqrt32 ((31 >< 0) v) state
        in
          write'XMM (r1 @@ r2 @@ r3 @@ r4,xmm_reg dst) (process_float_flags [f1; f2; f3; f4] state))) -/
def dfn'SQRTPS : word (Fin 3) × xmm_mem → x64_state → x64_state
  | (dst, src) =>
    fun state =>
      let v := XMM src state;
      let (f1, r1) := sse_sqrt32 (word_extract 127 96 v) state;
      let (f2, r2) := sse_sqrt32 (word_extract 95 64 v) state;
      let (f3, r3) := sse_sqrt32 (word_extract 63 32 v) state;
      let (f4, r4) := sse_sqrt32 (word_extract 31 0 v) state;
      write'XMM (word_concat r1 (word_concat r2 (word_concat r3 r4 : word (Fin 64)) : word (Fin 96)), xmm_mem.xmm_reg dst)
        (process_float_flags [f1, f2, f3, f4] state)

/- HOL4: ∀dst src.
    dfn'SQRTSD (dst,src) =
    (λstate.
       (let
          (f,r) = sse_sqrt64 ((63 >< 0) (XMM src state)) state;
          x = xmm_reg dst;
          (v,s) = (let s0 = process_float_flags [f] state in (XMM x s0,s0))
        in
          write'XMM (bit_field_insert 63 0 r v,x) s)) -/
def dfn'SQRTSD : word (Fin 3) × xmm_mem → x64_state → x64_state
  | (dst, src) =>
    fun state =>
      let (f, r) := sse_sqrt64 (word_extract 63 0 (XMM src state)) state;
      let x := xmm_mem.xmm_reg dst;
      let (v, s) :=
        let s0 := process_float_flags [f] state;
        (XMM x s0, s0);
      write'XMM (bit_field_insert 63 0 r v, x) s

/- HOL4: ∀dst src.
    dfn'SQRTSS (dst,src) =
    (λstate.
       (let
          (f,r) = sse_sqrt32 ((31 >< 0) (XMM src state)) state;
          x = xmm_reg dst;
          (v,s) = (let s0 = process_float_flags [f] state in (XMM x s0,s0))
        in
          write'XMM (bit_field_insert 31 0 r v,x) s)) -/
def dfn'SQRTSS : word (Fin 3) × xmm_mem → x64_state → x64_state
  | (dst, src) =>
    fun state =>
      let (f, r) := sse_sqrt32 (word_extract 31 0 (XMM src state)) state;
      let x := xmm_mem.xmm_reg dst;
      let (v, s) :=
        let s0 := process_float_flags [f] state;
        (XMM x s0, s0);
      write'XMM (bit_field_insert 31 0 r v, x) s

/- HOL4: ∀size ds.
    ea_Zdest (size,ds) =
    (λstate.
       case ds of
         Zr_rm (r,v4) => Zea_r (size,r)
       | Zrm_i (rm,v6) => ea_Zrm (size,rm) state
       | Zrm_r (rm',v8) => ea_Zrm (size,rm') state) -/
def ea_Zdest : Zsize × Zdest_src → x64_state → Zea
  | (size, ds) =>
    fun state =>
      match ds with
      | .Zr_rm v =>
        (match v with
        | (r, _) => Zea.Zea_r (size, r))
      | .Zrm_i v1 =>
        (match v1 with
        | (rm, _) => ea_Zrm (size, rm) state)
      | .Zrm_r v2 =>
        match v2 with
        | (rm', _) => ea_Zrm (size, rm') state

/- HOL4: ∀size ds.
    ea_Zsrc (size,ds) =
    (λstate.
       case ds of
         Zr_rm (v3,rm) => ea_Zrm (size,rm) state
       | Zrm_i (v5,i) => Zea_i (size,i)
       | Zrm_r (v7,r) => Zea_r (size,r)) -/
def ea_Zsrc : Zsize × Zdest_src → x64_state → Zea
  | (size, ds) =>
    fun state =>
      match ds with
      | .Zr_rm v =>
        (match v with
        | (_, rm) => ea_Zrm (size, rm) state)
      | .Zrm_i v1 =>
        (match v1 with
        | (_, i) => Zea.Zea_i (size, i))
      | .Zrm_r v2 =>
        match v2 with
        | (_, r) => Zea.Zea_r (size, r)

/- HOL4: ∀sd. read_dest_src_ea sd = (λstate. (let v = ea_Zdest sd state in (v,EA v state,EA (ea_Zsrc sd state) state))) -/
def read_dest_src_ea (sd : Zsize × Zdest_src) : x64_state → Zea × word (Fin 64) × word (Fin 64) :=
  fun state =>
    let v := ea_Zdest sd state;
    (v, EA v state, EA (ea_Zsrc sd state) state)

/- HOL4: Zeflags2string Z_CF = "Z_CF" ∧ Zeflags2string Z_PF = "Z_PF" ∧ Zeflags2string Z_AF = "Z_AF" ∧
  Zeflags2string Z_ZF = "Z_ZF" ∧ Zeflags2string Z_SF = "Z_SF" ∧ Zeflags2string Z_OF = "Z_OF" -/
def Zeflags2string : Zeflags → List char
  | Zeflags.Z_CF => lit "Z_CF"
  | Zeflags.Z_PF => lit "Z_PF"
  | Zeflags.Z_AF => lit "Z_AF"
  | Zeflags.Z_ZF => lit "Z_ZF"
  | Zeflags.Z_SF => lit "Z_SF"
  | Zeflags.Z_OF => lit "Z_OF"

/- HOL4: ∀flag.
    Eflag flag =
    (λstate.
       case state.EFLAGS flag of
         NONE => raise'exception (BadFlagAccess (Zeflags2string flag)) state
       | SOME b => (b,state)) -/
def Eflag (flag : Zeflags) : x64_state → Prop × x64_state :=
  fun state =>
    match x64_state.EFLAGS state flag with
    | none => raise'exception (exception.BadFlagAccess (Zeflags2string flag)) state
    | some b => (b, state)

/- HOL4: ∀state. CF state = Eflag Z_CF state -/
def CF (state : x64_state) : Prop × x64_state := Eflag Zeflags.Z_CF state

/- HOL4: ∀flag. FlagUnspecified flag = (λstate. state with EFLAGS := state.EFLAGS⦇flag ↦ NONE⦈) -/
def FlagUnspecified (flag : Zeflags) : x64_state → x64_state :=
  fun state => { state with EFLAGS := UPDATE flag none (x64_state.EFLAGS state) }

/- HOL4: ∀size x y.
    ROL (size,x,y) =
    case size of
      Z16 => w2w ((15 >< 0) x ⇆ w2n ((4 >< 0) y))
    | Z32 => w2w ((31 >< 0) x ⇆ w2n ((4 >< 0) y))
    | Z64 => x ⇆ w2n ((5 >< 0) y)
    | Z8 v => w2w ((7 >< 0) x ⇆ w2n ((4 >< 0) y)) -/
def ROL : Zsize × word (Fin 64) × word (Fin 64) → word (Fin 64)
  | (size, x, y) =>
    match size with
    | .Z16 => w2w (word_rol (word_extract 15 0 x) (w2n (word_extract 4 0 y : word (Fin 5))) : word (Fin 16))
    | .Z32 => w2w (word_rol (word_extract 31 0 x) (w2n (word_extract 4 0 y : word (Fin 5))) : word (Fin 32))
    | .Z64 => word_rol x (w2n (word_extract 5 0 y : word (Fin 6)))
    | .Z8 _ => w2w (word_rol (word_extract 7 0 x) (w2n (word_extract 4 0 y : word (Fin 5))) : word (Fin 8))

/- HOL4: ∀size x y.
    ROR (size,x,y) =
    case size of
      Z16 => w2w ((15 >< 0) x ⇄ w2n ((4 >< 0) y))
    | Z32 => w2w ((31 >< 0) x ⇄ w2n ((4 >< 0) y))
    | Z64 => x ⇄ w2n ((5 >< 0) y)
    | Z8 v => w2w ((7 >< 0) x ⇄ w2n ((4 >< 0) y)) -/
def ROR : Zsize × word (Fin 64) × word (Fin 64) → word (Fin 64)
  | (size, x, y) =>
    match size with
    | .Z16 => w2w (word_ror (word_extract 15 0 x) (w2n (word_extract 4 0 y : word (Fin 5))) : word (Fin 16))
    | .Z32 => w2w (word_ror (word_extract 31 0 x) (w2n (word_extract 4 0 y : word (Fin 5))) : word (Fin 32))
    | .Z64 => word_ror x (w2n (word_extract 5 0 y : word (Fin 6)))
    | .Z8 _ => w2w (word_ror (word_extract 7 0 x) (w2n (word_extract 4 0 y : word (Fin 5))) : word (Fin 8))

/- HOL4: ∀size x y.
    SAR (size,x,y) =
    case size of
      Z16 => w2w ((15 >< 0) x ≫ w2n ((4 >< 0) y))
    | Z32 => w2w ((31 >< 0) x ≫ w2n ((4 >< 0) y))
    | Z64 => x ≫ w2n ((5 >< 0) y)
    | Z8 v => w2w ((7 >< 0) x ≫ w2n ((4 >< 0) y)) -/
def SAR : Zsize × word (Fin 64) × word (Fin 64) → word (Fin 64)
  | (size, x, y) =>
    match size with
    | .Z16 => w2w (word_asr (word_extract 15 0 x) (w2n (word_extract 4 0 y : word (Fin 5))) : word (Fin 16))
    | .Z32 => w2w (word_asr (word_extract 31 0 x) (w2n (word_extract 4 0 y : word (Fin 5))) : word (Fin 32))
    | .Z64 => word_asr x (w2n (word_extract 5 0 y : word (Fin 6)))
    | .Z8 _ => w2w (word_asr (word_extract 7 0 x) (w2n (word_extract 4 0 y : word (Fin 5))) : word (Fin 8))

/- HOL4: Zbinop_name2string Zadd = "Zadd" ∧ Zbinop_name2string Zor = "Zor" ∧ Zbinop_name2string Zadc = "Zadc" ∧
  Zbinop_name2string Zsbb = "Zsbb" ∧ Zbinop_name2string Zand = "Zand" ∧ Zbinop_name2string Zsub = "Zsub" ∧
  Zbinop_name2string Zxor = "Zxor" ∧ Zbinop_name2string Zcmp = "Zcmp" ∧ Zbinop_name2string Zrol = "Zrol" ∧
  Zbinop_name2string Zror = "Zror" ∧ Zbinop_name2string Zrcl = "Zrcl" ∧ Zbinop_name2string Zrcr = "Zrcr" ∧
  Zbinop_name2string Zshl = "Zshl" ∧ Zbinop_name2string Zshr = "Zshr" ∧ Zbinop_name2string Ztest = "Ztest" ∧
  Zbinop_name2string Zsar = "Zsar" -/
def Zbinop_name2string : Zbinop_name → List char
  | Zbinop_name.Zadd => lit "Zadd"
  | Zbinop_name.Zor => lit "Zor"
  | Zbinop_name.Zadc => lit "Zadc"
  | Zbinop_name.Zsbb => lit "Zsbb"
  | Zbinop_name.Zand => lit "Zand"
  | Zbinop_name.Zsub => lit "Zsub"
  | Zbinop_name.Zxor => lit "Zxor"
  | Zbinop_name.Zcmp => lit "Zcmp"
  | Zbinop_name.Zrol => lit "Zrol"
  | Zbinop_name.Zror => lit "Zror"
  | Zbinop_name.Zrcl => lit "Zrcl"
  | Zbinop_name.Zrcr => lit "Zrcr"
  | Zbinop_name.Zshl => lit "Zshl"
  | Zbinop_name.Zshr => lit "Zshr"
  | Zbinop_name.Ztest => lit "Ztest"
  | Zbinop_name.Zsar => lit "Zsar"

/- HOL4: ∀size. Zsize_width size = case size of Z16 => 16 | Z32 => 32 | Z64 => 64 | Z8 v => 8 -/
def Zsize_width (size : Zsize) : Nat :=
  match size with
  | .Z16 => 16
  | .Z32 => 32
  | .Z64 => 64
  | .Z8 _ => 8

/- HOL4: ∀s. value_width s = 2 ** Zsize_width s -/
def value_width (s : Zsize) : Nat := 2 ^ Zsize_width s

/- HOL4: ∀size w. word_size_msb (size,w) ⇔ word_bit (Zsize_width size − 1) w -/
def word_size_msb : Zsize × word (Fin 64) → Prop
  | (size, w) => word_bit (Zsize_width size - 1) w

/- HOL4: ∀size a b.
    word_signed_overflow_add (size,a,b) ⇔
    (word_size_msb (size,a) ⇔ word_size_msb (size,b)) ∧ (word_size_msb (size,a + b) ⇎ word_size_msb (size,a)) -/
def word_signed_overflow_add : Zsize × word (Fin 64) × word (Fin 64) → Prop
  | (size, a, b) =>
    word_size_msb (size, a) = word_size_msb (size, b) ∧ ¬word_size_msb (size, word_add a b) = word_size_msb (size, a)

/- HOL4: ∀size x y.
    add_with_carry_out (size,x,y) = (x + y,value_width size ≤ w2n x + w2n y,word_signed_overflow_add (size,x,y)) -/
def add_with_carry_out : Zsize × word (Fin 64) × word (Fin 64) → word (Fin 64) × Prop × Prop
  | (size, x, y) => (word_add x y, value_width size ≤ w2n x + w2n y, word_signed_overflow_add (size, x, y))

/- HOL4: ∀size w. maskShift (size,w) = if size = Z64 then w2n ((5 >< 0) w) else w2n ((4 >< 0) w) -/
def maskShift : Zsize × word (Fin 64) → Nat
  | (size, w) =>
    if size = Zsize.Z64 then w2n (word_extract 5 0 w : word (Fin 6)) else w2n (word_extract 4 0 w : word (Fin 5))

/- HOL4: ∀size a b.
    word_signed_overflow_sub (size,a,b) ⇔
    (word_size_msb (size,a) ⇎ word_size_msb (size,b)) ∧ (word_size_msb (size,a − b) ⇎ word_size_msb (size,a)) -/
def word_signed_overflow_sub : Zsize × word (Fin 64) × word (Fin 64) → Prop
  | (size, a, b) =>
    ¬word_size_msb (size, a) = word_size_msb (size, b) ∧ ¬word_size_msb (size, word_sub a b) = word_size_msb (size, a)

/- HOL4: ∀size x y. sub_with_borrow (size,x,y) = (x − y,x <₊ y,word_signed_overflow_sub (size,x,y)) -/
def sub_with_borrow : Zsize × word (Fin 64) × word (Fin 64) → word (Fin 64) × Prop × Prop
  | (size, x, y) => (word_sub x y, word_lo x y, word_signed_overflow_sub (size, x, y))

/- HOL4: ∀b. ByteParity b ⇔
      ((if word_bit 7 b then 1 else 0) + (if word_bit 6 b then 1 else 0) + (if word_bit 5 b then 1 else 0) +
       (if word_bit 4 b then 1 else 0) + (if word_bit 3 b then 1 else 0) + (if word_bit 2 b then 1 else 0) +
       (if word_bit 1 b then 1 else 0) + if word_bit 0 b then 1 else 0) MOD 2 =
      0 -/
def ByteParity (b : word (Fin 8)) : Prop :=
  ((((((((if word_bit 7 b then 1 else 0) + if word_bit 6 b then 1 else 0) + if word_bit 5 b then 1 else 0) +
                if word_bit 4 b then 1 else 0) +
              if word_bit 3 b then 1 else 0) +
            if word_bit 2 b then 1 else 0) +
          if word_bit 1 b then 1 else 0) +
        if word_bit 0 b then 1 else 0) %
      2 =
    0

/- HOL4: ∀w. write_PF w = (λstate. write'PF (ByteParity ((7 >< 0) w)) state) -/
def write_PF (w : word (Fin 64)) : x64_state → x64_state :=
  fun state => write'PF (ByteParity (word_extract 7 0 w)) state

/- HOL4: ∀s_w. write_SF s_w = (λstate. write'SF (word_size_msb s_w) state) -/
def write_SF (s_w : Zsize × word (Fin 64)) : x64_state → x64_state :=
  fun state => write'SF (word_size_msb s_w) state

/- HOL4: ∀size w.
    write_ZF (size,w) =
    (λstate. write'ZF (case size of Z16 => w2w w = 0w | Z32 => w2w w = 0w | Z64 => w = 0w | Z8 v => w2w w = 0w) state) -/
def write_ZF : Zsize × word (Fin 64) → x64_state → x64_state
  | (size, w) =>
    fun state =>
      write'ZF
        (match size with
        | .Z16 => (w2w w : word (Fin 16)) = n2w 0
        | .Z32 => (w2w w : word (Fin 32)) = n2w 0
        | .Z64 => w = n2w 0
        | .Z8 _ => (w2w w : word (Fin 8)) = n2w 0)
        state

/- HOL4: ∀size w.
    write_arith_eflags_except_CF_OF (size,w) =
    (λstate. FlagUnspecified Z_AF (write_ZF (size,w) (write_SF (size,w) (write_PF w state)))) -/
def write_arith_eflags_except_CF_OF : Zsize × word (Fin 64) → x64_state → x64_state
  | (size, w) =>
    fun state => FlagUnspecified Zeflags.Z_AF (write_ZF (size, w) (write_SF (size, w) (write_PF w state)))

/- HOL4: ∀size w c x.
    write_arith_eflags (size,w,c,x) = (λstate. write_arith_eflags_except_CF_OF (size,w) (write'OF x (write'CF c state))) -/
def write_arith_eflags : Zsize × word (Fin 64) × Prop × Prop → x64_state → x64_state
  | (size, w, c, x) =>
    fun state => write_arith_eflags_except_CF_OF (size, w) (write'OF x (write'CF c state))

/- HOL4: ∀size r ea. write_arith_result (size,r,ea) = (λstate. write'EA (FST r,ea) (write_arith_eflags (size,r) state)) -/
def write_arith_result : Zsize × (word (Fin 64) × Prop × Prop) × Zea → x64_state → x64_state
  | (size, r, ea) => fun state => write'EA (Prod.fst r, ea) (write_arith_eflags (size, r) state)

/- HOL4: ∀size w ea.
    write_arith_result_no_CF_OF (size,w,ea) = (λstate. write'EA (w,ea) (write_arith_eflags_except_CF_OF (size,w) state)) -/
def write_arith_result_no_CF_OF : Zsize × word (Fin 64) × Zea → x64_state → x64_state
  | (size, w, ea) => fun state => write'EA (w, ea) (write_arith_eflags_except_CF_OF (size, w) state)

/- HOL4: ∀size w. write_logical_eflags (size,w) = (λstate. write_arith_eflags (size,w,F,F) state) -/
def write_logical_eflags : Zsize × word (Fin 64) → x64_state → x64_state
  | (size, w) => fun state => write_arith_eflags (size, w, False, False) state

/- HOL4: ∀size w ea. write_logical_result (size,w,ea) = (λstate. write'EA (w,ea) (write_logical_eflags (size,w) state)) -/
def write_logical_result : Zsize × word (Fin 64) × Zea → x64_state → x64_state
  | (size, w, ea) => fun state => write'EA (w, ea) (write_logical_eflags (size, w) state)

/- HOL4: ∀state. erase_eflags state = state with EFLAGS := K NONE -/
def erase_eflags (state : x64_state) : x64_state := { state with EFLAGS := K none }

/- HOL4: ∀w ea. write_result_erase_eflags (w,ea) = (λstate. write'EA (w,ea) (erase_eflags state)) -/
def write_result_erase_eflags : word (Fin 64) × Zea → x64_state → x64_state
  | (w, ea) => fun state => write'EA (w, ea) (erase_eflags state)

/- HOL4: ∀s bop x y ea.
    write_binop (s,bop,x,y,ea) =
    (λstate.
       case bop of
         Zadd => write_arith_result (s,add_with_carry_out (s,x,y),ea) state
       | Zor => write_logical_result (s,x ‖ y,ea) state
       | Zadc =>
         (let
            (v,s0) = CF state
          in
            write_arith_result_no_CF_OF (s,x + y + v2w [v],ea)
              (FlagUnspecified Z_OF (write'CF (value_width s ≤ w2n x + w2n y + if v then 1 else 0) s0)))
       | Zsbb =>
         (let
            (v,s0) = CF state
          in
            write_arith_result_no_CF_OF (s,x − (y + v2w [v]),ea)
              (FlagUnspecified Z_OF (write'CF (w2n x < w2n y + if v then 1 else 0) s0)))
       | Zand => write_logical_result (s,x && y,ea) state
       | Zsub => write_arith_result (s,sub_with_borrow (s,x,y),ea) state
       | Zxor => write_logical_result (s,x ⊕ y,ea) state
       | Zcmp => write_arith_eflags (s,sub_with_borrow (s,x,y)) state
       | Zrol => write_result_erase_eflags (ROL (s,x,y),ea) state
       | Zror => write_result_erase_eflags (ROR (s,x,y),ea) state
       | Zrcl => SND (raise'exception (FAILURE (STRCAT "Binary op not implemented: " (Zbinop_name2string bop))) state)
       | Zrcr => SND (raise'exception (FAILURE (STRCAT "Binary op not implemented: " (Zbinop_name2string bop))) state)
       | Zshl => write_result_erase_eflags (x ≪ maskShift (s,y),ea) state
       | Zshr => write_result_erase_eflags (x ⋙ maskShift (s,y),ea) state
       | Ztest => write_logical_eflags (s,x && y) state
       | Zsar => write_result_erase_eflags (SAR (s,x,y),ea) state) -/
def write_binop : Zsize × Zbinop_name × word (Fin 64) × word (Fin 64) × Zea → x64_state → x64_state
  | (s, bop, x, y, ea) =>
    fun state =>
      match bop with
      | .Zadd => write_arith_result (s, add_with_carry_out (s, x, y), ea) state
      | .Zor => write_logical_result (s, word_or x y, ea) state
      | .Zadc =>
        let (v, s0) := CF state;
        write_arith_result_no_CF_OF (s, word_add (word_add x y) (v2w [v]), ea)
          (FlagUnspecified Zeflags.Z_OF (write'CF (value_width s ≤ w2n x + w2n y + (if v then 1 else 0 : Nat)) s0))
      | .Zsbb =>
        let (v, s0) := CF state;
        write_arith_result_no_CF_OF (s, word_sub x (word_add y (v2w [v])), ea)
          (FlagUnspecified Zeflags.Z_OF (write'CF (w2n x < w2n y + (if v then 1 else 0 : Nat)) s0))
      | .Zand => write_logical_result (s, word_and x y, ea) state
      | .Zsub => write_arith_result (s, sub_with_borrow (s, x, y), ea) state
      | .Zxor => write_logical_result (s, word_xor x y, ea) state
      | .Zcmp => write_arith_eflags (s, sub_with_borrow (s, x, y)) state
      | .Zrol => write_result_erase_eflags (ROL (s, x, y), ea) state
      | .Zror => write_result_erase_eflags (ROR (s, x, y), ea) state
      | .Zshl => write_result_erase_eflags (word_lsl x (maskShift (s, y)), ea) state
      | .Zshr => write_result_erase_eflags (word_lsr x (maskShift (s, y)), ea) state
      | .Ztest => write_logical_eflags (s, word_and x y) state
      | .Zsar => write_result_erase_eflags (SAR (s, x, y), ea) state
      | _ =>
        Prod.snd
          (raise'exception (exception.FAILURE (APPEND (lit "Binary op not implemented: ") (Zbinop_name2string bop)))
              state :
            Unit × x64_state)

/- HOL4: ∀bop size dst_src.
    dfn'Zbinop (bop,size,dst_src) =
    (λstate.
       (let
          (ea,val_dst,val_src) = read_dest_src_ea (size,dst_src) state
        in
          write_binop (size,bop,val_dst,val_src,ea) state)) -/
def dfn'Zbinop : Zbinop_name × Zsize × Zdest_src → x64_state → x64_state
  | (bop, size, dst_src) =>
    fun state =>
      let (ea, (val_dst, val_src)) := read_dest_src_ea (size, dst_src) state;
      write_binop (size, bop, val_dst, val_src, ea) state

/- HOL4: ∀w size1 size2.
    SignExtension (w,size1,size2) =
    (λstate.
       (let
          (r,s1) =
            (let
               s =
                 case (size1,size2) of
                   (Z16,Z16) => (w,SND (raise'exception (FAILURE "SignExtension") state))
                 | (Z16,Z32) => (bit_field_insert 31 0 (sw2sw ((15 >< 0) w)) w,state)
                 | (Z16,Z64) => (sw2sw ((15 >< 0) w),state)
                 | (Z16,Z8 v7) => (w,SND (raise'exception (FAILURE "SignExtension") state))
                 | (Z32,Z16) => (w,SND (raise'exception (FAILURE "SignExtension") state))
                 | (Z32,Z32) => (w,SND (raise'exception (FAILURE "SignExtension") state))
                 | (Z32,Z64) => (sw2sw ((31 >< 0) w),state)
                 | (Z32,Z8 v9) => (w,SND (raise'exception (FAILURE "SignExtension") state))
                 | (Z64,v3) => (w,SND (raise'exception (FAILURE "SignExtension") state))
                 | (Z8 v5,Z16) => (bit_field_insert 15 0 (sw2sw ((7 >< 0) w)) w,state)
                 | (Z8 v5,Z32) => (bit_field_insert 31 0 (sw2sw ((7 >< 0) w)) w,state)
                 | (Z8 v5,Z64) => (sw2sw ((7 >< 0) w),state)
                 | (Z8 v5,Z8 v11) => (w,SND (raise'exception (FAILURE "SignExtension") state))
             in
               (FST s,s))
        in
          (r,SND s1))) -/
def SignExtension : word (Fin 64) × Zsize × Zsize → x64_state → word (Fin 64) × x64_state
  | (w, size1, size2) =>
    fun state =>
      let (r, s1) :=
        let s :=
          match (size1, size2) with
          | (v2, v3) =>
            match v2 with
            | .Z16 =>
              (match v3 with
              | .Z32 => (bit_field_insert 31 0 (sw2sw (word_extract 15 0 w : word (Fin 16)) : word (Fin 32)) w, state)
              | .Z64 => ((sw2sw (word_extract 15 0 w : word (Fin 16)), state) : word (Fin 64) × x64_state)
              | _ =>
                ((w, Prod.snd (raise'exception (exception.FAILURE (lit "SignExtension")) state : Unit × x64_state)) :
                  word (Fin 64) × x64_state))
            | .Z32 =>
              (match v3 with
              | .Z64 => ((sw2sw (word_extract 31 0 w : word (Fin 32)), state) : word (Fin 64) × x64_state)
              | _ =>
                ((w, Prod.snd (raise'exception (exception.FAILURE (lit "SignExtension")) state : Unit × x64_state)) :
                  word (Fin 64) × x64_state))
            | .Z64 =>
              ((w, Prod.snd (raise'exception (exception.FAILURE (lit "SignExtension")) state : Unit × x64_state)) :
                word (Fin 64) × x64_state)
            | .Z8 _ =>
              match v3 with
              | .Z16 => (bit_field_insert 15 0 (sw2sw (word_extract 7 0 w : word (Fin 8)) : word (Fin 16)) w, state)
              | .Z32 => (bit_field_insert 31 0 (sw2sw (word_extract 7 0 w : word (Fin 8)) : word (Fin 32)) w, state)
              | .Z64 => ((sw2sw (word_extract 7 0 w : word (Fin 8)), state) : word (Fin 64) × x64_state)
              | .Z8 _ =>
                ((w, Prod.snd (raise'exception (exception.FAILURE (lit "SignExtension")) state : Unit × x64_state)) :
                  word (Fin 64) × x64_state);
        (Prod.fst s, s);
      (r, Prod.snd s1)

/- HOL4: ∀w size. SignExtension64 (w,size) = (λstate. if size = Z64 then (w,state) else SignExtension (w,size,Z64) state) -/
def SignExtension64 : word (Fin 64) × Zsize → x64_state → word (Fin 64) × x64_state
  | (w, size) =>
    fun state => if size = Zsize.Z64 then (w, state) else SignExtension (w, size, Zsize.Z64) state

/- HOL4: ∀state. UD_exception state = SND (raise'exception (INTERRUPT_EXCEPTION 6w) state) -/
def UD_exception (state : x64_state) : x64_state :=
  Prod.snd (raise'exception (exception.INTERRUPT_EXCEPTION (n2w 6)) state : Unit × x64_state)

/- HOL4: ∀bt base offset.
    bit_test (bt,base,offset) =
    (λstate.
       (let
          v = word_bit offset (EA base state);
          s = write'CF v state
        in
          case bt of
            Zbt => s
          | Zbts => write'EA (bit_field_insert offset offset 1w (EA base s),base) s
          | Zbtr => write'EA (bit_field_insert offset offset 0w (EA base s),base) s
          | Zbtc => write'EA (bit_field_insert offset offset (v2w [¬v]) (EA base s),base) s)) -/
def bit_test : Zbit_test_name × Zea × Nat → x64_state → x64_state
  | (bt, base, offset) =>
    fun state =>
      let v := word_bit offset (EA base state);
      let s := write'CF v state;
      match bt with
      | .Zbt => s
      | .Zbts => write'EA (bit_field_insert offset offset (n2w 1 : word (Fin 1)) (EA base s), base) s
      | .Zbtr => write'EA (bit_field_insert offset offset (n2w 0 : word (Fin 1)) (EA base s), base) s
      | .Zbtc => write'EA (bit_field_insert offset offset (v2w [¬v] : word (Fin 1)) (EA base s), base) s

/- HOL4: ∀size imm.
    modSize (size,imm) =
    case size of Z16 => word_mod imm 16w | Z32 => word_mod imm 32w | Z64 => word_mod imm 64w | Z8 v => word_mod imm 8w -/
def modSize : Zsize × word (Fin 64) → word (Fin 64)
  | (size, imm) =>
    match size with
    | .Z16 => word_mod imm (n2w 16)
    | .Z32 => word_mod imm (n2w 32)
    | .Z64 => word_mod imm (n2w 64)
    | .Z8 _ => word_mod imm (n2w 8)

/- HOL4: ∀bt size dst_src.
    dfn'Zbit_test (bt,size,dst_src) =
    (λstate.
       (let
          v = EA (ea_Zsrc (size,dst_src) state) state
        in
          case dst_src of
            Zr_rm v1 => UD_exception state
          | Zrm_i (Zm (si,base,disp),v5) =>
            (let
               offset = modSize (size,v)
             in
               bit_test (bt,ea_Zrm (Z8 F,Zm (si,base,disp + word_sdiv offset 8w)) state,w2n (word_smod offset 8w)) state)
          | Zrm_i (Zr v7,v5) => bit_test (bt,ea_Zdest (size,dst_src) state,w2n (modSize (size,v))) state
          | Zrm_r (Zm (si',base',disp'),v13) =>
            (let
               (v,s) = SignExtension64 (v,size) state
             in
               bit_test (bt,ea_Zrm (Z8 F,Zm (si',base',disp' + word_sdiv v 8w)) s,w2n (word_smod v 8w)) s)
          | Zrm_r (Zr v15,v13) => bit_test (bt,ea_Zdest (size,dst_src) state,w2n (modSize (size,v))) state)) -/
def dfn'Zbit_test : Zbit_test_name × Zsize × Zdest_src → x64_state → x64_state
  | (bt, size, dst_src) =>
    fun state =>
      let v := EA (ea_Zsrc (size, dst_src) state) state;
      match dst_src with
      | .Zr_rm _ => UD_exception state
      | .Zrm_i v2 =>
        (match v2 with
        | (v4, _) =>
          match v4 with
          | .Zm v6 =>
            (match v6 with
            | (si, v9) =>
              match v9 with
              | (base, disp) =>
                let offset := modSize (size, v);
                bit_test
                  (bt, ea_Zrm (Zsize.Z8 False, Zrm.Zm (si, base, word_add disp (word_sdiv offset (n2w 8)))) state,
                    w2n (word_smod offset (n2w 8)))
                  state)
          | .Zr _ => bit_test (bt, ea_Zdest (size, dst_src) state, w2n (modSize (size, v))) state)
      | .Zrm_r v3 =>
        match v3 with
        | (v12, _) =>
          match v12 with
          | .Zm v14 =>
            (match v14 with
            | (si', v17) =>
              match v17 with
              | (base', disp') =>
                let (v, s) := SignExtension64 (v, size) state;
                bit_test
                  (bt, ea_Zrm (Zsize.Z8 False, Zrm.Zm (si', base', word_add disp' (word_sdiv v (n2w 8)))) s,
                    w2n (word_smod v (n2w 8)))
                  s)
          | .Zr _ => bit_test (bt, ea_Zdest (size, dst_src) state, w2n (modSize (size, v))) state

/- HOL4: ∀imm_rm. ea_Zimm_rm imm_rm = (λstate. case imm_rm of Zimm imm => Zea_i (Z64,imm) | Zrm rm => ea_Zrm (Z64,rm) state) -/
def ea_Zimm_rm (imm_rm : Zimm_rm) : x64_state → Zea :=
  fun state =>
    match imm_rm with
    | .Zimm imm => Zea.Zea_i (Zsize.Z64, imm)
    | .Zrm rm => ea_Zrm (Zsize.Z64, rm) state

/- HOL4: ∀ea.
    call_dest_from_ea ea =
    (λstate. case ea of Zea_i (v3,i) => state.RIP + i | Zea_m (v5,a) => mem64 a state | Zea_r (v7,r) => state.REG r) -/
def call_dest_from_ea (ea : Zea) : x64_state → word (Fin 64) :=
  fun state =>
    match ea with
    | .Zea_i v =>
      (match v with
      | (_, i) => word_add (x64_state.RIP state) i)
    | .Zea_m v1 =>
      (match v1 with
      | (_, a) => mem64 a state)
    | .Zea_r v2 =>
      match v2 with
      | (_, r) => x64_state.REG state r

/- HOL4: ∀ea. jump_to_ea ea = (λstate. state with RIP := call_dest_from_ea ea state) -/
def jump_to_ea (ea : Zea) : x64_state → x64_state :=
  fun state => { state with RIP := call_dest_from_ea ea state }

/- HOL4: ∀w. x64_push_aux w =
      (λstate. (let v = state.REG RSP − 8w in write'mem64 (w,v) (state with REG := state.REG⦇RSP ↦ v⦈))) -/
def x64_push_aux (w : word (Fin 64)) : x64_state → x64_state :=
  fun state =>
    let v := word_sub (x64_state.REG state Zreg.RSP) (n2w 8);
    write'mem64 (w, v) { state with REG := UPDATE Zreg.RSP v (x64_state.REG state) }

/- HOL4: ∀state. x64_push_rip state = x64_push_aux state.RIP state -/
def x64_push_rip (state : x64_state) : x64_state := x64_push_aux (x64_state.RIP state) state

/- HOL4: ∀imm_rm.
    dfn'Zcall imm_rm = (λstate. (let (v,s) = (let s = x64_push_rip state in (ea_Zimm_rm imm_rm s,s)) in jump_to_ea v s)) -/
def dfn'Zcall (imm_rm : Zimm_rm) : x64_state → x64_state :=
  fun state =>
    let (v, s) :=
      let s := x64_push_rip state;
      (ea_Zimm_rm imm_rm s, s);
    jump_to_ea v s

/- HOL4: ∀state. dfn'Zclc state = write'CF F state -/
def dfn'Zclc (state : x64_state) : x64_state := write'CF False state

/- HOL4: ∀state. dfn'Zcmc state = (let (v,s) = CF state in write'CF (¬v) s) -/
def dfn'Zcmc (state : x64_state) : x64_state :=
  let (v, s) := CF state;
  write'CF (¬v) s

/- HOL4: ∀size rm r.
    dfn'Zcmpxchg (size,rm,r) =
    (λstate.
       (let
          ea_src = Zea_r (size,r);
          v = ea_Zrm (size,rm) state;
          v0 = EA v state;
          v1 = EA ea_src state;
          s = write_binop (size,Zcmp,v1,v0,ea_src) state
        in
          if v1 = v0 then write'EA (EA ea_src s,v) s else write'EA (v0,Zea_r (size,RAX)) s)) -/
def dfn'Zcmpxchg : Zsize × Zrm × Zreg → x64_state → x64_state
  | (size, rm, r) =>
    fun state =>
      let ea_src := Zea.Zea_r (size, r);
      let v := ea_Zrm (size, rm) state;
      let v0 := EA v state;
      let v1 := EA ea_src state;
      let s := write_binop (size, Zbinop_name.Zcmp, v1, v0, ea_src) state;
      if v1 = v0 then write'EA (EA ea_src s, v) s else write'EA (v0, Zea.Zea_r (size, Zreg.RAX)) s

/- HOL4: ∀state. DE_exception state = SND (raise'exception (INTERRUPT_EXCEPTION 0w) state) -/
def DE_exception (state : x64_state) : x64_state :=
  Prod.snd (raise'exception (exception.INTERRUPT_EXCEPTION (n2w 0)) state : Unit × x64_state)

/- HOL4: ∀size rm.
    dfn'Zdiv (size,rm) =
    (λstate.
       (let
          w = value_width size;
          ea_eax = Zea_r (size,RAX);
          ea_edx = Zea_r (size,RDX);
          v0 = w2n (EA ea_edx state) * w + w2n (EA ea_eax state);
          v1 = w2n (EA (ea_Zrm (size,rm) state) state);
          q = v0 DIV v1
        in
          erase_eflags
            (write'EA (n2w (v0 MOD v1),ea_edx)
               (write'EA (n2w q,ea_eax) (if v1 = 0 ∨ w ≤ q then DE_exception state else state))))) -/
def dfn'Zdiv : Zsize × Zrm → x64_state → x64_state
  | (size, rm) =>
    fun state =>
      let w := value_width size;
      let ea_eax := Zea.Zea_r (size, Zreg.RAX);
      let ea_edx := Zea.Zea_r (size, Zreg.RDX);
      let v0 := w2n (EA ea_edx state) * w + w2n (EA ea_eax state);
      let v1 := w2n (EA (ea_Zrm (size, rm) state) state);
      let q := v0 / v1;
      erase_eflags
        (write'EA (n2w (v0 % v1), ea_edx)
          (write'EA (n2w q, ea_eax) (if v1 = 0 ∨ w ≤ q then DE_exception state else state)))

/- HOL4: ∀size rm.
    dfn'Zidiv (size,rm) =
    (λstate.
       (let
          w = &value_width size;
          ea_eax = Zea_r (size,RAX);
          ea_edx = Zea_r (size,RDX);
          (v0,s) =
            (let
               (v,s) =
                 (let (v,s) = (let (v,s) = SignExtension64 (EA ea_edx state,size) state in (w2i v,s)) in (v * w,s))
             in
               (v + &w2n (EA ea_eax s),s));
          (v1,s) = (let (v,s) = SignExtension64 (EA (ea_Zrm (size,rm) state) s,size) s in (w2i v,s));
          q = v0 quot v1
        in
          erase_eflags
            (write'EA (i2w (v0 rem v1),ea_edx)
               (write'EA (i2w q,ea_eax) (if v1 = 0 ∨ q < -(w / 2) ∨ w / 2 ≤ q then DE_exception s else s))))) -/
def dfn'Zidiv : Zsize × Zrm → x64_state → x64_state
  | (size, rm) =>
    fun state =>
      let w := int_of_num (value_width size);
      let ea_eax := Zea.Zea_r (size, Zreg.RAX);
      let ea_edx := Zea.Zea_r (size, Zreg.RDX);
      let (v0, s) :=
        let (v, s) :=
          let (v, s) :=
            let (v, s) := SignExtension64 (EA ea_edx state, size) state;
            (w2i v, s);
          (v * w, s);
        (v + int_of_num (w2n (EA ea_eax s)), s);
      let (v1, s) :=
        let (v, s) := SignExtension64 (EA (ea_Zrm (size, rm) state) s, size) s;
        (w2i v, s);
      let q := int_quot v0 v1;
      erase_eflags
        (write'EA (i2w (int_rem v0 v1), ea_edx)
          (write'EA (i2w q, ea_eax)
            (if v1 = int_of_num 0 ∨ q < -int_div w (int_of_num 2) ∨ int_div w (int_of_num 2) ≤ q then DE_exception s
            else s)))

/- HOL4: ∀size rm.
    dfn'Zimul (size,rm) =
    (λstate.
       (let
          ea_eax = Zea_r (size,RAX);
          (v,s) = SignExtension64 (EA ea_eax state,size) state;
          (v0,s) = SignExtension64 (EA (ea_Zrm (size,rm) s) s,size) s;
          product = w2i v * w2i v0;
          product64 = i2w product;
          s = erase_eflags s;
          (v,s) =
            if size = Z64 then (w2i product64 = product,s)
            else (let (v,s) = SignExtension64 (product64,size) s in (v = product64,s));
          v = ¬v;
          s = write'OF v (write'CF v s)
        in
          case size of
            Z16 => write'EA (i2w (product / &value_width size),Zea_r (size,RDX)) (write'EA (product64,ea_eax) s)
          | Z32 => write'EA (i2w (product / &value_width size),Zea_r (size,RDX)) (write'EA (product64,ea_eax) s)
          | Z64 => write'EA (i2w (product / &value_width size),Zea_r (size,RDX)) (write'EA (product64,ea_eax) s)
          | Z8 v1 => write'EA (product64,Zea_r (Z16,RAX)) s)) -/
def dfn'Zimul : Zsize × Zrm → x64_state → x64_state
  | (size, rm) =>
    fun state =>
      let ea_eax := Zea.Zea_r (size, Zreg.RAX);
      let (v, s) := SignExtension64 (EA ea_eax state, size) state;
      let (v0, s) := SignExtension64 (EA (ea_Zrm (size, rm) s) s, size) s;
      let product := w2i v * w2i v0;
      let product64 := i2w product;
      let s := erase_eflags s;
      let (v, s) :=
        if size = Zsize.Z64 then (w2i product64 = product, s)
        else
          let (v, s) := SignExtension64 (product64, size) s;
          (v = product64, s);
      let v := ¬v;
      let s := write'OF v (write'CF v s);
      match size with
      | .Z8 _ => write'EA (product64, Zea.Zea_r (Zsize.Z16, Zreg.RAX)) s
      | _ =>
        write'EA (i2w (int_div product (int_of_num (value_width size))), Zea.Zea_r (size, Zreg.RDX))
          (write'EA (product64, ea_eax) s)

/- HOL4: ∀size r rm.
    dfn'Zimul2 (size,r,rm) =
    (λstate.
       (let
          ea_dst = Zea_r (size,r);
          (v,s) = SignExtension64 (EA ea_dst state,size) state;
          (v0,s) = SignExtension64 (EA (ea_Zrm (size,rm) s) s,size) s;
          product = w2i v * w2i v0;
          product64 = i2w product;
          s = erase_eflags s;
          (v,s) =
            if size = Z64 then (w2i product64 = product,s)
            else (let (v,s) = SignExtension64 (product64,size) s in (v = product64,s));
          v = ¬v
        in
          write'EA (product64,ea_dst) (write'OF v (write'CF v s)))) -/
def dfn'Zimul2 : Zsize × Zreg × Zrm → x64_state → x64_state
  | (size, r, rm) =>
    fun state =>
      let ea_dst := Zea.Zea_r (size, r);
      let (v, s) := SignExtension64 (EA ea_dst state, size) state;
      let (v0, s) := SignExtension64 (EA (ea_Zrm (size, rm) s) s, size) s;
      let product := w2i v * w2i v0;
      let product64 := i2w product;
      let s := erase_eflags s;
      let (v, s) :=
        if size = Zsize.Z64 then (w2i product64 = product, s)
        else
          let (v, s) := SignExtension64 (product64, size) s;
          (v = product64, s);
      let v := ¬v;
      write'EA (product64, ea_dst) (write'OF v (write'CF v s))

/- HOL4: ∀size r rm imm.
    dfn'Zimul3 (size,r,rm,imm) =
    (λstate.
       (let
          (v,s) = SignExtension64 (EA (ea_Zrm (size,rm) state) state,size) state;
          product = w2i v * w2i imm;
          product64 = i2w product;
          s = erase_eflags s;
          (v,s) =
            if size = Z64 then (w2i product64 = product,s)
            else (let (v,s) = SignExtension64 (product64,size) s in (v = product64,s));
          v = ¬v
        in
          write'EA (product64,Zea_r (size,r)) (write'OF v (write'CF v s)))) -/
def dfn'Zimul3 : Zsize × Zreg × Zrm × word (Fin 64) → x64_state → x64_state
  | (size, r, rm, imm) =>
    fun state =>
      let (v, s) := SignExtension64 (EA (ea_Zrm (size, rm) state) state, size) state;
      let product := w2i v * w2i imm;
      let product64 := i2w product;
      let s := erase_eflags s;
      let (v, s) :=
        if size = Zsize.Z64 then (w2i product64 = product, s)
        else
          let (v, s) := SignExtension64 (product64, size) s;
          (v = product64, s);
      let v := ¬v;
      write'EA (product64, Zea.Zea_r (size, r)) (write'OF v (write'CF v s))

/- HOL4: ∀state. OF state = Eflag Z_OF state -/
def OF (state : x64_state) : Prop × x64_state := Eflag Zeflags.Z_OF state

/- HOL4: ∀state. PF state = Eflag Z_PF state -/
def PF (state : x64_state) : Prop × x64_state := Eflag Zeflags.Z_PF state

/- HOL4: ∀state. SF state = Eflag Z_SF state -/
def SF (state : x64_state) : Prop × x64_state := Eflag Zeflags.Z_SF state

/- HOL4: ∀state. ZF state = Eflag Z_ZF state -/
def ZF (state : x64_state) : Prop × x64_state := Eflag Zeflags.Z_ZF state

/- HOL4: Zcond2string Z_O = "Z_O" ∧ Zcond2string Z_NO = "Z_NO" ∧ Zcond2string Z_B = "Z_B" ∧ Zcond2string Z_NB = "Z_NB" ∧
  Zcond2string Z_E = "Z_E" ∧ Zcond2string Z_NE = "Z_NE" ∧ Zcond2string Z_NA = "Z_NA" ∧ Zcond2string Z_A = "Z_A" ∧
  Zcond2string Z_S = "Z_S" ∧ Zcond2string Z_NS = "Z_NS" ∧ Zcond2string Z_P = "Z_P" ∧ Zcond2string Z_NP = "Z_NP" ∧
  Zcond2string Z_L = "Z_L" ∧ Zcond2string Z_NL = "Z_NL" ∧ Zcond2string Z_NG = "Z_NG" ∧ Zcond2string Z_G = "Z_G" ∧
  Zcond2string Z_ALWAYS = "Z_ALWAYS" -/
def Zcond2string : Zcond → List char
  | Zcond.Z_O => lit "Z_O"
  | Zcond.Z_NO => lit "Z_NO"
  | Zcond.Z_B => lit "Z_B"
  | Zcond.Z_NB => lit "Z_NB"
  | Zcond.Z_E => lit "Z_E"
  | Zcond.Z_NE => lit "Z_NE"
  | Zcond.Z_NA => lit "Z_NA"
  | Zcond.Z_A => lit "Z_A"
  | Zcond.Z_S => lit "Z_S"
  | Zcond.Z_NS => lit "Z_NS"
  | Zcond.Z_P => lit "Z_P"
  | Zcond.Z_NP => lit "Z_NP"
  | Zcond.Z_L => lit "Z_L"
  | Zcond.Z_NL => lit "Z_NL"
  | Zcond.Z_NG => lit "Z_NG"
  | Zcond.Z_G => lit "Z_G"
  | Zcond.Z_ALWAYS => lit "Z_ALWAYS"

/- HOL4: ∀c. read_cond c =
      (λstate.
         case c of
           Z_O => OF state
         | Z_NO => (let (v,s) = OF state in (¬v,s))
         | Z_B => CF state
         | Z_NB => (let (v,s) = CF state in (¬v,s))
         | Z_E => ZF state
         | Z_NE => (let (v,s) = ZF state in (¬v,s))
         | Z_NA =>
           (case (state.EFLAGS Z_CF,state.EFLAGS Z_ZF) of
              (NONE,NONE) => raise'exception (BadFlagAccess (STRCAT "read_cond: " (Zcond2string c))) state
            | (NONE,SOME T) => (T,state)
            | (NONE,SOME F) => raise'exception (BadFlagAccess (STRCAT "read_cond: " (Zcond2string c))) state
            | (SOME T,v3) => (T,state)
            | (SOME F,NONE) => raise'exception (BadFlagAccess (STRCAT "read_cond: " (Zcond2string c))) state
            | (SOME F,SOME T) => (T,state)
            | (SOME F,SOME F) => (F,state))
         | Z_A =>
           (case (state.EFLAGS Z_CF,state.EFLAGS Z_ZF) of
              (NONE,NONE) => raise'exception (BadFlagAccess (STRCAT "read_cond: " (Zcond2string c))) state
            | (NONE,SOME T) => (F,state)
            | (NONE,SOME F) => raise'exception (BadFlagAccess (STRCAT "read_cond: " (Zcond2string c))) state
            | (SOME T,v3) => (F,state)
            | (SOME F,NONE) => raise'exception (BadFlagAccess (STRCAT "read_cond: " (Zcond2string c))) state
            | (SOME F,SOME T) => (F,state)
            | (SOME F,SOME F) => (T,state))
         | Z_S => SF state
         | Z_NS => (let (v,s) = SF state in (¬v,s))
         | Z_P => PF state
         | Z_NP => (let (v,s) = PF state in (¬v,s))
         | Z_L => (let (v,s) = SF state; (v,s) = (let (v0,s) = OF s in (v ⇔ v0,s)) in (¬v,s))
         | Z_NL => (let (v,s) = SF state; (v0,s) = OF s in (v ⇔ v0,s))
         | Z_NG =>
           (case (state.EFLAGS Z_SF,state.EFLAGS Z_OF) of
              (NONE,v4) =>
                (case state.EFLAGS Z_ZF of
                   NONE => raise'exception (BadFlagAccess (STRCAT "read_cond: " (Zcond2string c))) state
                 | SOME T => (T,state)
                 | SOME F => raise'exception (BadFlagAccess (STRCAT "read_cond: " (Zcond2string c))) state)
            | (SOME a,NONE) =>
              (case state.EFLAGS Z_ZF of
                 NONE => raise'exception (BadFlagAccess (STRCAT "read_cond: " (Zcond2string c))) state
               | SOME T => (T,state)
               | SOME F => raise'exception (BadFlagAccess (STRCAT "read_cond: " (Zcond2string c))) state)
            | (SOME a,SOME b) => if a ⇎ b then (T,state) else ZF state)
         | Z_G =>
           (case (state.EFLAGS Z_SF,state.EFLAGS Z_OF) of
              (NONE,v5) =>
                (case state.EFLAGS Z_ZF of
                   NONE => raise'exception (BadFlagAccess (STRCAT "read_cond: " (Zcond2string c))) state
                 | SOME T => (F,state)
                 | SOME F => raise'exception (BadFlagAccess (STRCAT "read_cond: " (Zcond2string c))) state)
            | (SOME a,NONE) =>
              (case state.EFLAGS Z_ZF of
                 NONE => raise'exception (BadFlagAccess (STRCAT "read_cond: " (Zcond2string c))) state
               | SOME T => (F,state)
               | SOME F => raise'exception (BadFlagAccess (STRCAT "read_cond: " (Zcond2string c))) state)
            | (SOME a,SOME b) => if a ⇔ b then (let (v,s) = ZF state in (¬v,s)) else (F,state))
         | Z_ALWAYS => (T,state)) -/
def read_cond (c : Zcond) : x64_state → Prop × x64_state :=
  fun state =>
    match c with
    | .Z_O => OF state
    | .Z_NO =>
      let (v, s) := OF state;
      (¬v, s)
    | .Z_B => CF state
    | .Z_NB =>
      let (v, s) := CF state;
      (¬v, s)
    | .Z_E => ZF state
    | .Z_NE =>
      let (v, s) := ZF state;
      (¬v, s)
    | .Z_NA =>
      (match (x64_state.EFLAGS state Zeflags.Z_CF, x64_state.EFLAGS state Zeflags.Z_ZF) with
      | (v2, v3) =>
        match v2 with
        | none =>
          (match v3 with
          | none => raise'exception (exception.BadFlagAccess (APPEND (lit "read_cond: ") (Zcond2string c))) state
          | some v8 =>
            if v8 then (True, state)
            else raise'exception (exception.BadFlagAccess (APPEND (lit "read_cond: ") (Zcond2string c))) state)
        | some v6 =>
          if v6 then (True, state)
          else
            match v3 with
            | none => raise'exception (exception.BadFlagAccess (APPEND (lit "read_cond: ") (Zcond2string c))) state
            | some v10 => if v10 then (True, state) else (False, state))
    | .Z_A =>
      (match (x64_state.EFLAGS state Zeflags.Z_CF, x64_state.EFLAGS state Zeflags.Z_ZF) with
      | (v2, v3) =>
        match v2 with
        | none =>
          (match v3 with
          | none => raise'exception (exception.BadFlagAccess (APPEND (lit "read_cond: ") (Zcond2string c))) state
          | some v8 =>
            if v8 then (False, state)
            else raise'exception (exception.BadFlagAccess (APPEND (lit "read_cond: ") (Zcond2string c))) state)
        | some v6 =>
          if v6 then (False, state)
          else
            match v3 with
            | none => raise'exception (exception.BadFlagAccess (APPEND (lit "read_cond: ") (Zcond2string c))) state
            | some v10 => if v10 then (False, state) else (True, state))
    | .Z_S => SF state
    | .Z_NS =>
      let (v, s) := SF state;
      (¬v, s)
    | .Z_P => PF state
    | .Z_NP =>
      let (v, s) := PF state;
      (¬v, s)
    | .Z_L =>
      let (v, s) := SF state;
      let (v, s) :=
        let (v0, s) := OF s;
        (v = v0, s);
      (¬v, s)
    | .Z_NL =>
      let (v, s) := SF state;
      let (v0, s) := OF s;
      (v = v0, s)
    | .Z_NG =>
      (match (x64_state.EFLAGS state Zeflags.Z_SF, x64_state.EFLAGS state Zeflags.Z_OF) with
      | (v3, v4) =>
        match v3 with
        | none =>
          (match x64_state.EFLAGS state Zeflags.Z_ZF with
          | none => raise'exception (exception.BadFlagAccess (APPEND (lit "read_cond: ") (Zcond2string c))) state
          | some v1 =>
            if v1 then (True, state)
            else raise'exception (exception.BadFlagAccess (APPEND (lit "read_cond: ") (Zcond2string c))) state)
        | some a =>
          match v4 with
          | none =>
            (match x64_state.EFLAGS state Zeflags.Z_ZF with
            | none => raise'exception (exception.BadFlagAccess (APPEND (lit "read_cond: ") (Zcond2string c))) state
            | some v1 =>
              if v1 then (True, state)
              else raise'exception (exception.BadFlagAccess (APPEND (lit "read_cond: ") (Zcond2string c))) state)
          | some b => if ¬a = b then (True, state) else ZF state)
    | .Z_G =>
      (match (x64_state.EFLAGS state Zeflags.Z_SF, x64_state.EFLAGS state Zeflags.Z_OF) with
      | (v4, v5) =>
        match v4 with
        | none =>
          (match x64_state.EFLAGS state Zeflags.Z_ZF with
          | none => raise'exception (exception.BadFlagAccess (APPEND (lit "read_cond: ") (Zcond2string c))) state
          | some v1 =>
            if v1 then (False, state)
            else raise'exception (exception.BadFlagAccess (APPEND (lit "read_cond: ") (Zcond2string c))) state)
        | some a =>
          match v5 with
          | none =>
            (match x64_state.EFLAGS state Zeflags.Z_ZF with
            | none => raise'exception (exception.BadFlagAccess (APPEND (lit "read_cond: ") (Zcond2string c))) state
            | some v1 =>
              if v1 then (False, state)
              else raise'exception (exception.BadFlagAccess (APPEND (lit "read_cond: ") (Zcond2string c))) state)
          | some b =>
            if a = b then
              let (v, s) := ZF state;
              (¬v, s)
            else (False, state))
    | .Z_ALWAYS => (True, state)

/- HOL4: ∀cond imm.
    dfn'Zjcc (cond,imm) = (λstate. (let (v,s) = read_cond cond state in if v then s with RIP := s.RIP + imm else s)) -/
def dfn'Zjcc : Zcond × word (Fin 64) → x64_state → x64_state
  | (cond, imm) =>
    fun state =>
      let (v, s) := read_cond cond state;
      if v then { s with RIP := word_add (x64_state.RIP s) imm } else s

/- HOL4: ∀rm. dfn'Zjmp rm = (λstate. state with RIP := EA (ea_Zrm (Z64,rm) state) state) -/
def dfn'Zjmp (rm : Zrm) : x64_state → x64_state :=
  fun state => { state with RIP := EA (ea_Zrm (Zsize.Z64, rm) state) state }

/- HOL4: ∀ea. get_ea_address ea = case ea of Zea_i v => 0w | Zea_m (v5,a) => a | Zea_r v2 => 0w -/
def get_ea_address (ea : Zea) : word (Fin 64) :=
  match ea with
  | .Zea_m v1 =>
    (match v1 with
    | (_, a) => a)
  | _ => n2w 0

/- HOL4: ∀size dst_src.
    dfn'Zlea (size,dst_src) =
    (λstate. write'EA (get_ea_address (ea_Zsrc (size,dst_src) state),ea_Zdest (size,dst_src) state) state) -/
def dfn'Zlea : Zsize × Zdest_src → x64_state → x64_state
  | (size, dst_src) =>
    fun state => write'EA (get_ea_address (ea_Zsrc (size, dst_src) state), ea_Zdest (size, dst_src) state) state

/- HOL4: ∀state. x64_pop_aux state = (let v = state.REG RSP in (mem64 v state,state with REG := state.REG⦇RSP ↦ v + 8w⦈)) -/
def x64_pop_aux (state : x64_state) : word (Fin 64) × x64_state :=
  let v := x64_state.REG state Zreg.RSP;
  (mem64 v state, { state with REG := UPDATE Zreg.RSP (word_add v (n2w 8)) (x64_state.REG state) })

/- HOL4: ∀rm. x64_pop rm = (λstate. (let (v0,s) = x64_pop_aux state in write'EA (v0,ea_Zrm (Z64,rm) state) s)) -/
def x64_pop (rm : Zrm) : x64_state → x64_state :=
  fun state =>
    let (v0, s) := x64_pop_aux state;
    write'EA (v0, ea_Zrm (Zsize.Z64, rm) state) s

/- HOL4: ∀state. dfn'Zleave state = x64_pop (Zr RBP) (state with REG := state.REG⦇RSP ↦ state.REG RBP⦈) -/
def dfn'Zleave (state : x64_state) : x64_state :=
  x64_pop (Zrm.Zr Zreg.RBP) { state with REG := UPDATE Zreg.RSP (x64_state.REG state Zreg.RBP) (x64_state.REG state) }

/- HOL4: ∀cond imm.
    dfn'Zloop (cond,imm) =
    (λstate.
       (let
          v = state.REG RCX − 1w;
          s = state with REG := state.REG⦇RCX ↦ v⦈;
          (v,s) = if v ≠ 0w then read_cond cond s else (F,s)
        in
          if v then s with RIP := s.RIP + imm else s)) -/
def dfn'Zloop : Zcond × word (Fin 64) → x64_state → x64_state
  | (cond, imm) =>
    fun state =>
      let v := word_sub (x64_state.REG state Zreg.RCX) (n2w 1);
      let s := { state with REG := UPDATE Zreg.RCX v (x64_state.REG state) };
      let (v, s) := if ¬v = n2w 0 then read_cond cond s else (False, s);
      if v then { s with RIP := word_add (x64_state.RIP s) imm } else s

/- HOL4: ∀s mop x ea.
    write_monop (s,mop,x,ea) =
    (λstate.
       case mop of
         Zdec => write_arith_result_no_CF_OF (s,x − 1w,ea) state
       | Zinc => write_arith_result_no_CF_OF (s,x + 1w,ea) state
       | Znot => write'EA (¬x,ea) state
       | Zneg => FlagUnspecified Z_CF (write_arith_result_no_CF_OF (s,-x,ea) state)) -/
def write_monop : Zsize × Zmonop_name × word (Fin 64) × Zea → x64_state → x64_state
  | (s, mop, x, ea) =>
    fun state =>
      match mop with
      | .Zdec => write_arith_result_no_CF_OF (s, word_sub x (n2w 1), ea) state
      | .Zinc => write_arith_result_no_CF_OF (s, word_add x (n2w 1), ea) state
      | .Znot => write'EA (word_1comp x, ea) state
      | .Zneg => FlagUnspecified Zeflags.Z_CF (write_arith_result_no_CF_OF (s, word_2comp x, ea) state)

/- HOL4: ∀mop size rm.
    dfn'Zmonop (mop,size,rm) = (λstate. (let v = ea_Zrm (size,rm) state in write_monop (size,mop,EA v state,v) state)) -/
def dfn'Zmonop : Zmonop_name × Zsize × Zrm → x64_state → x64_state
  | (mop, size, rm) =>
    fun state =>
      let v := ea_Zrm (size, rm) state;
      write_monop (size, mop, EA v state, v) state

/- HOL4: ∀cond size dst_src.
    dfn'Zmov (cond,size,dst_src) =
    (λstate.
       (let
          (v,s) = read_cond cond state
        in
          if v then write'EA (EA (ea_Zsrc (size,dst_src) s) s,ea_Zdest (size,dst_src) s) s else s)) -/
def dfn'Zmov : Zcond × Zsize × Zdest_src → x64_state → x64_state
  | (cond, size, dst_src) =>
    fun state =>
      let (v, s) := read_cond cond state;
      if v then write'EA (EA (ea_Zsrc (size, dst_src) s) s, ea_Zdest (size, dst_src) s) s else s

/- HOL4: ∀size1 dst_src size2.
    dfn'Zmovsx (size1,dst_src,size2) =
    (λstate.
       (let
          (v,s) =
            (let
               (v0,s) = SignExtension (EA (ea_Zsrc (size1,dst_src) state) state,size1,size2) state
             in
               ((v0,ea_Zdest (size2,dst_src) state),s))
        in
          write'EA v s)) -/
def dfn'Zmovsx : Zsize × Zdest_src × Zsize → x64_state → x64_state
  | (size1, dst_src, size2) =>
    fun state =>
      let (v, s) :=
        let (v0, s) := SignExtension (EA (ea_Zsrc (size1, dst_src) state) state, size1, size2) state;
        ((v0, ea_Zdest (size2, dst_src) state), s);
      write'EA v s

/- HOL4: ∀size1 dst_src size2.
    dfn'Zmovzx (size1,dst_src,size2) =
    (λstate. write'EA (EA (ea_Zsrc (size1,dst_src) state) state,ea_Zdest (size2,dst_src) state) state) -/
def dfn'Zmovzx : Zsize × Zdest_src × Zsize → x64_state → x64_state
  | (size1, dst_src, size2) =>
    fun state => write'EA (EA (ea_Zsrc (size1, dst_src) state) state, ea_Zdest (size2, dst_src) state) state

/- HOL4: ∀size rm.
    dfn'Zmul (size,rm) =
    (λstate.
       (let
          ea_eax = Zea_r (size,RAX);
          v = EA ea_eax state;
          v0 = EA (ea_Zrm (size,rm) state) state
        in
          erase_eflags
            (case size of
               Z16 =>
                 write'EA (n2w (w2n v * w2n v0 DIV value_width size),Zea_r (size,RDX)) (write'EA (v * v0,ea_eax) state)
             | Z32 =>
               write'EA (n2w (w2n v * w2n v0 DIV value_width size),Zea_r (size,RDX)) (write'EA (v * v0,ea_eax) state)
             | Z64 =>
               write'EA (n2w (w2n v * w2n v0 DIV value_width size),Zea_r (size,RDX)) (write'EA (v * v0,ea_eax) state)
             | Z8 v2 => write'EA (v * v0,Zea_r (Z16,RAX)) state))) -/
def dfn'Zmul : Zsize × Zrm → x64_state → x64_state
  | (size, rm) =>
    fun state =>
      let ea_eax := Zea.Zea_r (size, Zreg.RAX);
      let v := EA ea_eax state;
      let v0 := EA (ea_Zrm (size, rm) state) state;
      erase_eflags
        (match size with
        | .Z8 _ => write'EA (word_mul v v0, Zea.Zea_r (Zsize.Z16, Zreg.RAX)) state
        | _ =>
          write'EA (n2w (w2n v * w2n v0 / value_width size), Zea.Zea_r (size, Zreg.RDX))
            (write'EA (word_mul v v0, ea_eax) state))

/- HOL4: ∀rm. dfn'Zpop rm = (λstate. x64_pop rm state) -/
def dfn'Zpop (rm : Zrm) : x64_state → x64_state := fun state => x64_pop rm state

/- HOL4: ∀imm_rm. x64_push imm_rm = (λstate. x64_push_aux (EA (ea_Zimm_rm imm_rm state) state) state) -/
def x64_push (imm_rm : Zimm_rm) : x64_state → x64_state :=
  fun state => x64_push_aux (EA (ea_Zimm_rm imm_rm state) state) state

/- HOL4: ∀imm_rm. dfn'Zpush imm_rm = (λstate. x64_push imm_rm state) -/
def dfn'Zpush (imm_rm : Zimm_rm) : x64_state → x64_state := fun state => x64_push imm_rm state

/- HOL4: ∀imm.
    x64_drop imm =
    (λstate.
       (let
          s = if (7 >< 0) imm ≠ 0w then SND (raise'exception (FAILURE "x64_drop") state) else state
        in
          s with REG := s.REG⦇RSP ↦ s.REG RSP + imm⦈)) -/
def x64_drop (imm : word (Fin 64)) : x64_state → x64_state :=
  fun state =>
    let s :=
      if ¬(word_extract 7 0 imm : word (Fin 8)) = n2w 0 then
        Prod.snd (raise'exception (exception.FAILURE (lit "x64_drop")) state : Unit × x64_state)
      else state;
    { s with REG := UPDATE Zreg.RSP (word_add (x64_state.REG s Zreg.RSP) imm) (x64_state.REG s) }

/- HOL4: ∀state. x64_pop_rip state = (let (v,s) = x64_pop_aux state in s with RIP := v) -/
def x64_pop_rip (state : x64_state) : x64_state :=
  let (v, s) := x64_pop_aux state;
  { s with RIP := v }

/- HOL4: ∀imm. dfn'Zret imm = (λstate. x64_drop imm (x64_pop_rip state)) -/
def dfn'Zret (imm : word (Fin 64)) : x64_state → x64_state := fun state => x64_drop imm (x64_pop_rip state)

/- HOL4: ∀cond have_rex rm.
    dfn'Zset (cond,have_rex,rm) =
    (λstate. (let (v0,s) = read_cond cond state in write'EA (v2w [v0],ea_Zrm (Z8 have_rex,rm) state) s)) -/
def dfn'Zset : Zcond × Prop × Zrm → x64_state → x64_state
  | (cond, have_rex, rm) =>
    fun state =>
      let (v0, s) := read_cond cond state;
      write'EA (v2w [v0], ea_Zrm (Zsize.Z8 have_rex, rm) state) s

/- HOL4: ∀state. dfn'Zstc state = write'CF T state -/
def dfn'Zstc (state : x64_state) : x64_state := write'CF True state

/- HOL4: ∀size rm r.
    dfn'Zxadd (size,rm,r) =
    (λstate.
       (let
          ea_src = Zea_r (size,r);
          v = ea_Zrm (size,rm) state;
          v1 = EA v state
        in
          write_binop (size,Zadd,EA ea_src state,v1,v) (write'EA (v1,ea_src) state))) -/
def dfn'Zxadd : Zsize × Zrm × Zreg → x64_state → x64_state
  | (size, rm, r) =>
    fun state =>
      let ea_src := Zea.Zea_r (size, r);
      let v := ea_Zrm (size, rm) state;
      let v1 := EA v state;
      write_binop (size, Zbinop_name.Zadd, EA ea_src state, v1, v) (write'EA (v1, ea_src) state)

/- HOL4: ∀size rm r.
    dfn'Zxchg (size,rm,r) =
    (λstate.
       (let
          ea_src = Zea_r (size,r);
          v = ea_Zrm (size,rm) state
        in
          write'EA (EA ea_src state,v) (write'EA (EA v state,ea_src) state))) -/
def dfn'Zxchg : Zsize × Zrm × Zreg → x64_state → x64_state
  | (size, rm, r) =>
    fun state =>
      let ea_src := Zea.Zea_r (size, r);
      let v := ea_Zrm (size, rm) state;
      write'EA (EA ea_src state, v) (write'EA (EA v state, ea_src) state)

/- HOL4: ∀a b.
    float_max64 (a,b) =
    (let
       flags = initial_ieee_flags (fp64_compare a b = UN)
     in
       (flags,if flags.InvalidOp ∨ fp64_lessEqual a b then b else a)) -/
def float_max64 : word (Fin 64) × word (Fin 64) → flags × word (Fin 64)
  | (a, b) =>
    let flags := initial_ieee_flags (fp64_compare a b = float_compare_t.UN);
    (flags, if HOL.flags.InvalidOp flags ∨ fp64_lessEqual a b then b else a)

/- HOL4: ∀a b.
    float_min64 (a,b) =
    (let
       flags = initial_ieee_flags (fp64_compare a b = UN)
     in
       (flags,if ¬flags.InvalidOp ∧ fp64_lessThan a b then a else b)) -/
def float_min64 : word (Fin 64) × word (Fin 64) → flags × word (Fin 64)
  | (a, b) =>
    let flags := initial_ieee_flags (fp64_compare a b = float_compare_t.UN);
    (flags, if ¬HOL.flags.InvalidOp flags ∧ fp64_lessThan a b then a else b)

/- HOL4: ∀flags a.
    flush_to_zero64 (flags,a) =
    (λstate.
       if state.MXCSR.FZ ∧ state.MXCSR.UM ∧ flags.Underflow_AfterRounding then (set_precision (flags,T),zero64 a)
       else (flags,a)) -/
def flush_to_zero64 : HOL.flags × word (Fin 64) → x64_state → HOL.flags × word (Fin 64)
  | (flags, a) =>
    fun state =>
      if
          MXCSR.FZ (x64_state.MXCSR state) ∧
            MXCSR.UM (x64_state.MXCSR state) ∧ HOL.flags.Underflow_AfterRounding flags then
        (set_precision (flags, True), zero64 a)
      else (flags, a)

/- HOL4: ∀bop a b.
    sse_binop64 (bop,a,b) =
    (λstate.
       (let
          v = denormal_to_zero64 a state;
          v0 = denormal_to_zero64 b state;
          (v,s) =
            case bop of
              sse_add => (flush_to_zero64 (fp64_add_with_flags (RoundingMode state) v v0) state,state)
            | sse_sub => (flush_to_zero64 (fp64_sub_with_flags (RoundingMode state) v v0) state,state)
            | sse_mul => (flush_to_zero64 (fp64_mul_with_flags (RoundingMode state) v v0) state,state)
            | sse_div => (flush_to_zero64 (fp64_div_with_flags (RoundingMode state) v v0) state,state)
            | sse_max => (float_max64 (v,v0),state)
            | sse_min => (float_min64 (v,v0),state)
        in
          case v of (f,r) => ((fp64_isSubnormal a ∨ fp64_isSubnormal b,f),r))) -/
def sse_binop64 : sse_binop × word (Fin 64) × word (Fin 64) → x64_state → (Prop × flags) × word (Fin 64)
  | (bop, a, b) =>
    fun state =>
      let v := denormal_to_zero64 a state;
      let v0 := denormal_to_zero64 b state;
      let (v, _) :=
        match bop with
        | .sse_add => (flush_to_zero64 (fp64_add_with_flags (RoundingMode state) v v0) state, state)
        | .sse_sub => (flush_to_zero64 (fp64_sub_with_flags (RoundingMode state) v v0) state, state)
        | .sse_mul => (flush_to_zero64 (fp64_mul_with_flags (RoundingMode state) v v0) state, state)
        | .sse_div => (flush_to_zero64 (fp64_div_with_flags (RoundingMode state) v v0) state, state)
        | .sse_max => (float_max64 (v, v0), state)
        | .sse_min => (float_min64 (v, v0), state);
      match v with
      | (f, r) => ((fp64_isSubnormal a ∨ fp64_isSubnormal b, f), r)

/- HOL4: ∀bop dst src.
    dfn'bin_PD (bop,dst,src) =
    (λstate.
       (let
          dst = xmm_reg dst;
          v = XMM dst state;
          v0 = XMM src state;
          (f1,r1) = sse_binop64 (bop,(127 >< 64) v,(127 >< 64) v0) state;
          (f2,r2) = sse_binop64 (bop,(63 >< 0) v,(63 >< 0) v0) state
        in
          write'XMM (r1 @@ r2,dst) (process_float_flags [f1; f2] state))) -/
def dfn'bin_PD : sse_binop × word (Fin 3) × xmm_mem → x64_state → x64_state
  | (bop, dst, src) =>
    fun state =>
      let dst := xmm_mem.xmm_reg dst;
      let v := XMM dst state;
      let v0 := XMM src state;
      let (f1, r1) := sse_binop64 (bop, word_extract 127 64 v, word_extract 127 64 v0) state;
      let (f2, r2) := sse_binop64 (bop, word_extract 63 0 v, word_extract 63 0 v0) state;
      write'XMM (word_concat r1 r2, dst) (process_float_flags [f1, f2] state)

/- HOL4: ∀a b.
    float_max32 (a,b) =
    (let
       flags = initial_ieee_flags (fp32_compare a b = UN)
     in
       (flags,if flags.InvalidOp ∨ fp32_lessEqual a b then b else a)) -/
def float_max32 : word (Fin 32) × word (Fin 32) → flags × word (Fin 32)
  | (a, b) =>
    let flags := initial_ieee_flags (fp32_compare a b = float_compare_t.UN);
    (flags, if HOL.flags.InvalidOp flags ∨ fp32_lessEqual a b then b else a)

/- HOL4: ∀a b.
    float_min32 (a,b) =
    (let
       flags = initial_ieee_flags (fp32_compare a b = UN)
     in
       (flags,if ¬flags.InvalidOp ∧ fp32_lessThan a b then a else b)) -/
def float_min32 : word (Fin 32) × word (Fin 32) → flags × word (Fin 32)
  | (a, b) =>
    let flags := initial_ieee_flags (fp32_compare a b = float_compare_t.UN);
    (flags, if ¬HOL.flags.InvalidOp flags ∧ fp32_lessThan a b then a else b)

/- HOL4: ∀flags a.
    flush_to_zero32 (flags,a) =
    (λstate.
       if state.MXCSR.FZ ∧ state.MXCSR.UM ∧ flags.Underflow_AfterRounding then (set_precision (flags,T),zero32 a)
       else (flags,a)) -/
def flush_to_zero32 : HOL.flags × word (Fin 32) → x64_state → HOL.flags × word (Fin 32)
  | (flags, a) =>
    fun state =>
      if
          MXCSR.FZ (x64_state.MXCSR state) ∧
            MXCSR.UM (x64_state.MXCSR state) ∧ HOL.flags.Underflow_AfterRounding flags then
        (set_precision (flags, True), zero32 a)
      else (flags, a)

/- HOL4: ∀bop a b.
    sse_binop32 (bop,a,b) =
    (λstate.
       (let
          v = denormal_to_zero32 a state;
          v0 = denormal_to_zero32 b state;
          (v,s) =
            case bop of
              sse_add => (flush_to_zero32 (fp32_add_with_flags (RoundingMode state) v v0) state,state)
            | sse_sub => (flush_to_zero32 (fp32_sub_with_flags (RoundingMode state) v v0) state,state)
            | sse_mul => (flush_to_zero32 (fp32_mul_with_flags (RoundingMode state) v v0) state,state)
            | sse_div => (flush_to_zero32 (fp32_div_with_flags (RoundingMode state) v v0) state,state)
            | sse_max => (float_max32 (v,v0),state)
            | sse_min => (float_min32 (v,v0),state)
        in
          case v of (f,r) => ((fp32_isSubnormal a ∨ fp32_isSubnormal b,f),r))) -/
def sse_binop32 : sse_binop × word (Fin 32) × word (Fin 32) → x64_state → (Prop × flags) × word (Fin 32)
  | (bop, a, b) =>
    fun state =>
      let v := denormal_to_zero32 a state;
      let v0 := denormal_to_zero32 b state;
      let (v, _) :=
        match bop with
        | .sse_add => (flush_to_zero32 (fp32_add_with_flags (RoundingMode state) v v0) state, state)
        | .sse_sub => (flush_to_zero32 (fp32_sub_with_flags (RoundingMode state) v v0) state, state)
        | .sse_mul => (flush_to_zero32 (fp32_mul_with_flags (RoundingMode state) v v0) state, state)
        | .sse_div => (flush_to_zero32 (fp32_div_with_flags (RoundingMode state) v v0) state, state)
        | .sse_max => (float_max32 (v, v0), state)
        | .sse_min => (float_min32 (v, v0), state);
      match v with
      | (f, r) => ((fp32_isSubnormal a ∨ fp32_isSubnormal b, f), r)

/- HOL4: ∀bop dst src.
    dfn'bin_PS (bop,dst,src) =
    (λstate.
       (let
          dst = xmm_reg dst;
          v = XMM dst state;
          v0 = XMM src state;
          (f1,r1) = sse_binop32 (bop,(127 >< 96) v,(127 >< 96) v0) state;
          (f2,r2) = sse_binop32 (bop,(95 >< 64) v,(95 >< 64) v0) state;
          (f3,r3) = sse_binop32 (bop,(63 >< 32) v,(63 >< 32) v0) state;
          (f4,r4) = sse_binop32 (bop,(31 >< 0) v,(31 >< 0) v0) state
        in
          write'XMM (r1 @@ r2 @@ r3 @@ r4,dst) (process_float_flags [f1; f2; f3; f4] state))) -/
def dfn'bin_PS : sse_binop × word (Fin 3) × xmm_mem → x64_state → x64_state
  | (bop, dst, src) =>
    fun state =>
      let dst := xmm_mem.xmm_reg dst;
      let v := XMM dst state;
      let v0 := XMM src state;
      let (f1, r1) := sse_binop32 (bop, word_extract 127 96 v, word_extract 127 96 v0) state;
      let (f2, r2) := sse_binop32 (bop, word_extract 95 64 v, word_extract 95 64 v0) state;
      let (f3, r3) := sse_binop32 (bop, word_extract 63 32 v, word_extract 63 32 v0) state;
      let (f4, r4) := sse_binop32 (bop, word_extract 31 0 v, word_extract 31 0 v0) state;
      write'XMM (word_concat r1 (word_concat r2 (word_concat r3 r4 : word (Fin 64)) : word (Fin 96)), dst)
        (process_float_flags [f1, f2, f3, f4] state)

/- HOL4: ∀bop dst src.
    dfn'bin_SD (bop,dst,src) =
    (λstate.
       (let
          dst = xmm_reg dst;
          (f,r) = sse_binop64 (bop,(63 >< 0) (XMM dst state),(63 >< 0) (XMM src state)) state;
          (v,s) = (let s0 = process_float_flags [f] state in (XMM dst s0,s0))
        in
          write'XMM (bit_field_insert 63 0 r v,dst) s)) -/
def dfn'bin_SD : sse_binop × word (Fin 3) × xmm_mem → x64_state → x64_state
  | (bop, dst, src) =>
    fun state =>
      let dst := xmm_mem.xmm_reg dst;
      let (f, r) := sse_binop64 (bop, word_extract 63 0 (XMM dst state), word_extract 63 0 (XMM src state)) state;
      let (v, s) :=
        let s0 := process_float_flags [f] state;
        (XMM dst s0, s0);
      write'XMM (bit_field_insert 63 0 r v, dst) s

/- HOL4: ∀bop dst src.
    dfn'bin_SS (bop,dst,src) =
    (λstate.
       (let
          dst = xmm_reg dst;
          (f,r) = sse_binop32 (bop,(31 >< 0) (XMM dst state),(31 >< 0) (XMM src state)) state;
          (v,s) = (let s0 = process_float_flags [f] state in (XMM dst s0,s0))
        in
          write'XMM (bit_field_insert 31 0 r v,dst) s)) -/
def dfn'bin_SS : sse_binop × word (Fin 3) × xmm_mem → x64_state → x64_state
  | (bop, dst, src) =>
    fun state =>
      let dst := xmm_mem.xmm_reg dst;
      let (f, r) := sse_binop32 (bop, word_extract 31 0 (XMM dst state), word_extract 31 0 (XMM src state)) state;
      let (v, s) :=
        let s0 := process_float_flags [f] state;
        (XMM dst s0, s0);
      write'XMM (bit_field_insert 31 0 r v, dst) s

/- HOL4: ∀bop a b.
    sse_logic (bop,a,b) = case bop of sse_and => a && b | sse_andn => ¬a && b | sse_or => a ‖ b | sse_xor => a ⊕ b -/
def sse_logic_fun {N : Type} : sse_logic × word N × word N → word N
  | (bop, a, b) =>
    match bop with
    | .sse_and => word_and a b
    | .sse_andn => word_and (word_1comp a) b
    | .sse_or => word_or a b
    | .sse_xor => word_xor a b

/- HOL4: ∀bop dst src.
    dfn'logic_PD (bop,dst,src) =
    (λstate.
       (let
          dst = xmm_reg dst;
          v = XMM dst state;
          v0 = XMM src state
        in
          write'XMM (sse_logic (bop,(127 >< 64) v,(127 >< 64) v0) @@ sse_logic (bop,(63 >< 0) v,(63 >< 0) v0),dst) state)) -/
def dfn'logic_PD : sse_logic × word (Fin 3) × xmm_mem → x64_state → x64_state
  | (bop, dst, src) =>
    fun state =>
      let dst := xmm_mem.xmm_reg dst;
      let v := XMM dst state;
      let v0 := XMM src state;
      write'XMM
        (word_concat (sse_logic_fun (bop, word_extract 127 64 v, word_extract 127 64 v0) : word (Fin 64))
            (sse_logic_fun (bop, word_extract 63 0 v, word_extract 63 0 v0) : word (Fin 64)),
          dst)
        state

/- HOL4: ∀bop dst src.
    dfn'logic_PS (bop,dst,src) =
    (λstate.
       (let
          dst = xmm_reg dst;
          v = XMM dst state;
          v0 = XMM src state
        in
          write'XMM
            (sse_logic (bop,(127 >< 96) v,(127 >< 96) v0) @@ sse_logic (bop,(95 >< 64) v,(95 >< 64) v0) @@
             sse_logic (bop,(63 >< 32) v,(63 >< 32) v0) @@ sse_logic (bop,(31 >< 0) v,(31 >< 0) v0),dst) state)) -/
def dfn'logic_PS : sse_logic × word (Fin 3) × xmm_mem → x64_state → x64_state
  | (bop, dst, src) =>
    fun state =>
      let dst := xmm_mem.xmm_reg dst;
      let v := XMM dst state;
      let v0 := XMM src state;
      write'XMM
        (word_concat (sse_logic_fun (bop, word_extract 127 96 v, word_extract 127 96 v0) : word (Fin 32))
            (word_concat (sse_logic_fun (bop, word_extract 95 64 v, word_extract 95 64 v0) : word (Fin 32))
                (word_concat (sse_logic_fun (bop, word_extract 63 32 v, word_extract 63 32 v0) : word (Fin 32))
                    (sse_logic_fun (bop, word_extract 31 0 v, word_extract 31 0 v0) : word (Fin 32)) :
                  word (Fin 64)) :
              word (Fin 96)),
          dst)
        state

/- HOL4: ∀v0.
    Run v0 =
    (λstate.
       case v0 of
         SSE (CMPPD v2) => dfn'CMPPD v2 state
       | SSE (CMPPS v3) => dfn'CMPPS v3 state
       | SSE (CMPSD v4) => dfn'CMPSD v4 state
       | SSE (CMPSS v5) => dfn'CMPSS v5 state
       | SSE (COMISD v6) => dfn'COMISD v6 state
       | SSE (COMISS v7) => dfn'COMISS v7 state
       | SSE (CVTDQ2PD v8) => dfn'CVTDQ2PD v8 state
       | SSE (CVTDQ2PS v9) => dfn'CVTDQ2PS v9 state
       | SSE (CVTPD2DQ v10) => dfn'CVTPD2DQ v10 state
       | SSE (CVTPD2PS v11) => dfn'CVTPD2PS v11 state
       | SSE (CVTPS2DQ v12) => dfn'CVTPS2DQ v12 state
       | SSE (CVTPS2PD v13) => dfn'CVTPS2PD v13 state
       | SSE (CVTSD2SI v14) => dfn'CVTSD2SI v14 state
       | SSE (CVTSD2SS v15) => dfn'CVTSD2SS v15 state
       | SSE (CVTSI2SD v16) => dfn'CVTSI2SD v16 state
       | SSE (CVTSI2SS v17) => dfn'CVTSI2SS v17 state
       | SSE (CVTSS2SD v18) => dfn'CVTSS2SD v18 state
       | SSE (CVTSS2SI v19) => dfn'CVTSS2SI v19 state
       | SSE (MOVAP_D_S v20) => dfn'MOVAP_D_S v20 state
       | SSE (MOVQ v21) => dfn'MOVQ v21 state
       | SSE (MOVSD v22) => dfn'MOVSD v22 state
       | SSE (MOVSS v23) => dfn'MOVSS v23 state
       | SSE (MOVUP_D_S v24) => dfn'MOVUP_D_S v24 state
       | SSE (MOV_D_Q v25) => dfn'MOV_D_Q v25 state
       | SSE (PCMPEQQ v26) => dfn'PCMPEQQ v26 state
       | SSE (PSLLDQ v27) => dfn'PSLLDQ v27 state
       | SSE (PSLLD_imm v28) => dfn'PSLLD_imm v28 state
       | SSE (PSLLQ_imm v29) => dfn'PSLLQ_imm v29 state
       | SSE (PSLLW_imm v30) => dfn'PSLLW_imm v30 state
       | SSE (PSRAD_imm v31) => dfn'PSRAD_imm v31 state
       | SSE (PSRAW_imm v32) => dfn'PSRAW_imm v32 state
       | SSE (PSRLDQ v33) => dfn'PSRLDQ v33 state
       | SSE (PSRLD_imm v34) => dfn'PSRLD_imm v34 state
       | SSE (PSRLQ_imm v35) => dfn'PSRLQ_imm v35 state
       | SSE (PSRLW_imm v36) => dfn'PSRLW_imm v36 state
       | SSE (SQRTPD v37) => dfn'SQRTPD v37 state
       | SSE (SQRTPS v38) => dfn'SQRTPS v38 state
       | SSE (SQRTSD v39) => dfn'SQRTSD v39 state
       | SSE (SQRTSS v40) => dfn'SQRTSS v40 state
       | SSE (bin_PD v41) => dfn'bin_PD v41 state
       | SSE (bin_PS v42) => dfn'bin_PS v42 state
       | SSE (bin_SD v43) => dfn'bin_SD v43 state
       | SSE (bin_SS v44) => dfn'bin_SS v44 state
       | SSE (logic_PD v45) => dfn'logic_PD v45 state
       | SSE (logic_PS v46) => dfn'logic_PS v46 state
       | Zbinop v47 => dfn'Zbinop v47 state
       | Zbit_test v48 => dfn'Zbit_test v48 state
       | Zcall v49 => dfn'Zcall v49 state
       | Zclc => dfn'Zclc state
       | Zcmc => dfn'Zcmc state
       | Zcmpxchg v50 => dfn'Zcmpxchg v50 state
       | Zdiv v51 => dfn'Zdiv v51 state
       | Zidiv v52 => dfn'Zidiv v52 state
       | Zimul v53 => dfn'Zimul v53 state
       | Zimul2 v54 => dfn'Zimul2 v54 state
       | Zimul3 v55 => dfn'Zimul3 v55 state
       | Zjcc v56 => dfn'Zjcc v56 state
       | Zjmp v57 => dfn'Zjmp v57 state
       | Zlea v58 => dfn'Zlea v58 state
       | Zleave => dfn'Zleave state
       | Zloop v59 => dfn'Zloop v59 state
       | Zmonop v60 => dfn'Zmonop v60 state
       | Zmov v61 => dfn'Zmov v61 state
       | Zmovsx v62 => dfn'Zmovsx v62 state
       | Zmovzx v63 => dfn'Zmovzx v63 state
       | Zmul v64 => dfn'Zmul v64 state
       | Znop v65 => state
       | Zpop v66 => dfn'Zpop v66 state
       | Zpush v67 => dfn'Zpush v67 state
       | Zret v68 => dfn'Zret v68 state
       | Zset v69 => dfn'Zset v69 state
       | Zstc => dfn'Zstc state
       | Zxadd v70 => dfn'Zxadd v70 state
       | Zxchg v71 => dfn'Zxchg v71 state) -/
def Run (v0 : instruction) : x64_state → x64_state :=
  fun state =>
    match v0 with
    | .SSE v =>
      (match v with
      | .CMPPD v2 => dfn'CMPPD v2 state
      | .CMPPS v3 => dfn'CMPPS v3 state
      | .CMPSD v4 => dfn'CMPSD v4 state
      | .CMPSS v5 => dfn'CMPSS v5 state
      | .COMISD v6 => dfn'COMISD v6 state
      | .COMISS v7 => dfn'COMISS v7 state
      | .CVTDQ2PD v8 => dfn'CVTDQ2PD v8 state
      | .CVTDQ2PS v9 => dfn'CVTDQ2PS v9 state
      | .CVTPD2DQ v10 => dfn'CVTPD2DQ v10 state
      | .CVTPD2PS v11 => dfn'CVTPD2PS v11 state
      | .CVTPS2DQ v12 => dfn'CVTPS2DQ v12 state
      | .CVTPS2PD v13 => dfn'CVTPS2PD v13 state
      | .CVTSD2SI v14 => dfn'CVTSD2SI v14 state
      | .CVTSD2SS v15 => dfn'CVTSD2SS v15 state
      | .CVTSI2SD v16 => dfn'CVTSI2SD v16 state
      | .CVTSI2SS v17 => dfn'CVTSI2SS v17 state
      | .CVTSS2SD v18 => dfn'CVTSS2SD v18 state
      | .CVTSS2SI v19 => dfn'CVTSS2SI v19 state
      | .MOVAP_D_S v20 => dfn'MOVAP_D_S v20 state
      | .MOVQ v21 => dfn'MOVQ v21 state
      | .MOVSD v22 => dfn'MOVSD v22 state
      | .MOVSS v23 => dfn'MOVSS v23 state
      | .MOVUP_D_S v24 => dfn'MOVUP_D_S v24 state
      | .MOV_D_Q v25 => dfn'MOV_D_Q v25 state
      | .PCMPEQQ v26 => dfn'PCMPEQQ v26 state
      | .PSLLDQ v27 => dfn'PSLLDQ v27 state
      | .PSLLD_imm v28 => dfn'PSLLD_imm v28 state
      | .PSLLQ_imm v29 => dfn'PSLLQ_imm v29 state
      | .PSLLW_imm v30 => dfn'PSLLW_imm v30 state
      | .PSRAD_imm v31 => dfn'PSRAD_imm v31 state
      | .PSRAW_imm v32 => dfn'PSRAW_imm v32 state
      | .PSRLDQ v33 => dfn'PSRLDQ v33 state
      | .PSRLD_imm v34 => dfn'PSRLD_imm v34 state
      | .PSRLQ_imm v35 => dfn'PSRLQ_imm v35 state
      | .PSRLW_imm v36 => dfn'PSRLW_imm v36 state
      | .SQRTPD v37 => dfn'SQRTPD v37 state
      | .SQRTPS v38 => dfn'SQRTPS v38 state
      | .SQRTSD v39 => dfn'SQRTSD v39 state
      | .SQRTSS v40 => dfn'SQRTSS v40 state
      | .bin_PD v41 => dfn'bin_PD v41 state
      | .bin_PS v42 => dfn'bin_PS v42 state
      | .bin_SD v43 => dfn'bin_SD v43 state
      | .bin_SS v44 => dfn'bin_SS v44 state
      | .logic_PD v45 => dfn'logic_PD v45 state
      | .logic_PS v46 => dfn'logic_PS v46 state)
    | .Zbinop v47 => dfn'Zbinop v47 state
    | .Zbit_test v48 => dfn'Zbit_test v48 state
    | .Zcall v49 => dfn'Zcall v49 state
    | .Zclc => dfn'Zclc state
    | .Zcmc => dfn'Zcmc state
    | .Zcmpxchg v50 => dfn'Zcmpxchg v50 state
    | .Zdiv v51 => dfn'Zdiv v51 state
    | .Zidiv v52 => dfn'Zidiv v52 state
    | .Zimul v53 => dfn'Zimul v53 state
    | .Zimul2 v54 => dfn'Zimul2 v54 state
    | .Zimul3 v55 => dfn'Zimul3 v55 state
    | .Zjcc v56 => dfn'Zjcc v56 state
    | .Zjmp v57 => dfn'Zjmp v57 state
    | .Zlea v58 => dfn'Zlea v58 state
    | .Zleave => dfn'Zleave state
    | .Zloop v59 => dfn'Zloop v59 state
    | .Zmonop v60 => dfn'Zmonop v60 state
    | .Zmov v61 => dfn'Zmov v61 state
    | .Zmovsx v62 => dfn'Zmovsx v62 state
    | .Zmovzx v63 => dfn'Zmovzx v63 state
    | .Zmul v64 => dfn'Zmul v64 state
    | .Znop _ => state
    | .Zpop v66 => dfn'Zpop v66 state
    | .Zpush v67 => dfn'Zpush v67 state
    | .Zret v68 => dfn'Zret v68 state
    | .Zset v69 => dfn'Zset v69 state
    | .Zstc => dfn'Zstc state
    | .Zxadd v70 => dfn'Zxadd v70 state
    | .Zxchg v71 => dfn'Zxchg v71 state

structure REX where
  B : Prop
  R : Prop
  W : Prop
  X : Prop
  deriving Inhabited

/- HOL4: ∀have_rex w v override.
    OpSize (have_rex,w,v,override) = if v = 0w then Z8 have_rex else if w then Z64 else if override then Z16 else Z32 -/
def OpSize : Prop × Prop × word (Fin 1) × Prop → Zsize
  | (have_rex, w, v, override) =>
    if v = n2w 0 then Zsize.Z8 have_rex else if w then Zsize.Z64 else if override then Zsize.Z16 else Zsize.Z32

/- HOL4: ∀b r. RexReg (b,r) = num2Zreg (w2n (v2w [b] @@ r)) -/
def RexReg : Prop × word (Fin 3) → Zreg
  | (b, r) => num2Zreg (w2n (word_concat (v2w [b] : word (Fin 1)) r : word (Fin 4)))

/- HOL4: ∀w. boolify3 w = (word_bit 2 w,word_bit 1 w,word_bit 0 w) -/
def boolify3 (w : word (Fin 3)) : Prop × Prop × Prop := (word_bit 2 w, word_bit 1 w, word_bit 0 w)

/- HOL4: ∀w. boolify8 w =
      (word_bit 7 w,word_bit 6 w,word_bit 5 w,word_bit 4 w,word_bit 3 w,word_bit 2 w,word_bit 1 w,word_bit 0 w) -/
def boolify8 (w : word (Fin 8)) : Prop × Prop × Prop × Prop × Prop × Prop × Prop × Prop :=
  (word_bit 7 w, word_bit 6 w, word_bit 5 w, word_bit 4 w, word_bit 3 w, word_bit 2 w, word_bit 1 w, word_bit 0 w)

/- HOL4: ∀strm. immediate16 strm = case strm of [] => (ARB,NONE) | [b1] => (ARB,NONE) | b1::b2::t => (sw2sw (b2 @@ b1),SOME t) -/
def immediate16 (strm : List (word (Fin 8))) : word (Fin 64) × Option (List (word (Fin 8))) :=
  match strm with
  | [] => (ARB, none)
  | b1 :: v3 =>
    match v3 with
    | [] => (ARB, none)
    | b2 :: t => (sw2sw (word_concat b2 b1 : word (Fin 16)), some t)

/- HOL4: ∀strm.
    immediate32 strm =
    case strm of
      [] => (ARB,NONE)
    | [b1] => (ARB,NONE)
    | [b1; b2] => (ARB,NONE)
    | [b1; b2; b3] => (ARB,NONE)
    | b1::b2::b3::b4::t => (sw2sw (b4 @@ b3 @@ b2 @@ b1),SOME t) -/
def immediate32 (strm : List (word (Fin 8))) : word (Fin 64) × Option (List (word (Fin 8))) :=
  match strm with
  | [] => (ARB, none)
  | b1 :: v3 =>
    match v3 with
    | [] => (ARB, none)
    | b2 :: v7 =>
      match v7 with
      | [] => (ARB, none)
      | b3 :: v11 =>
        match v11 with
        | [] => (ARB, none)
        | b4 :: t =>
          (sw2sw (word_concat b4 (word_concat b3 (word_concat b2 b1 : word (Fin 16)) : word (Fin 24)) : word (Fin 32)),
            some t)

/- HOL4: ∀strm. oimmediate8 strm = case strm of NONE => (ARB,NONE) | SOME [] => (ARB,NONE) | SOME (b::t) => (sw2sw b,SOME t) -/
def oimmediate8 (strm : Option (List (word (Fin 8)))) : word (Fin 64) × Option (List (word (Fin 8))) :=
  match strm with
  | none => (ARB, none)
  | some v1 =>
    match v1 with
    | [] => (ARB, none)
    | b :: t => (sw2sw b, some t)

/- HOL4: ∀strm. immediate8 strm = oimmediate8 (SOME strm) -/
def immediate8 (strm : List (word (Fin 8))) : word (Fin 64) × Option (List (word (Fin 8))) :=
  oimmediate8 (some strm)

/- HOL4: ∀size strm.
    immediate (size,strm) =
    case size of Z16 => immediate16 strm | Z32 => immediate32 strm | Z64 => immediate32 strm | Z8 v1 => immediate8 strm -/
def immediate : Zsize × List (word (Fin 8)) → word (Fin 64) × Option (List (word (Fin 8)))
  | (size, strm) =>
    match size with
    | .Z16 => immediate16 strm
    | .Z8 _ => immediate8 strm
    | _ => immediate32 strm

/- HOL4: ∀strm.
    immediate64 strm =
    case strm of
      [] => (ARB,NONE)
    | [b1] => (ARB,NONE)
    | [b1; b2] => (ARB,NONE)
    | [b1; b2; b3] => (ARB,NONE)
    | [b1; b2; b3; b4] => (ARB,NONE)
    | [b1; b2; b3; b4; b5] => (ARB,NONE)
    | [b1; b2; b3; b4; b5; b6] => (ARB,NONE)
    | [b1; b2; b3; b4; b5; b6; b7] => (ARB,NONE)
    | b1::b2::b3::b4::b5::b6::b7::b8::t => (b8 @@ b7 @@ b6 @@ b5 @@ b4 @@ b3 @@ b2 @@ b1,SOME t) -/
def immediate64 (strm : List (word (Fin 8))) : word (Fin 64) × Option (List (word (Fin 8))) :=
  match strm with
  | [] => (ARB, none)
  | b1 :: v3 =>
    match v3 with
    | [] => (ARB, none)
    | b2 :: v7 =>
      match v7 with
      | [] => (ARB, none)
      | b3 :: v11 =>
        match v11 with
        | [] => (ARB, none)
        | b4 :: v15 =>
          match v15 with
          | [] => (ARB, none)
          | b5 :: v19 =>
            match v19 with
            | [] => (ARB, none)
            | b6 :: v23 =>
              match v23 with
              | [] => (ARB, none)
              | b7 :: v27 =>
                match v27 with
                | [] => (ARB, none)
                | b8 :: t =>
                  (word_concat b8
                      (word_concat b7
                          (word_concat b6
                              (word_concat b5
                                  (word_concat b4 (word_concat b3 (word_concat b2 b1 : word (Fin 16)) : word (Fin 24)) :
                                    word (Fin 32)) :
                                word (Fin 40)) :
                            word (Fin 48)) :
                        word (Fin 56)),
                    some t)

/- HOL4: ∀size strm. full_immediate (size,strm) = if size = Z64 then immediate64 strm else immediate (size,strm) -/
def full_immediate : Zsize × List (word (Fin 8)) → word (Fin 64) × Option (List (word (Fin 8)))
  | (size, strm) => if size = Zsize.Z64 then immediate64 strm else immediate (size, strm)

/- HOL4: ∀rm. isZm rm ⇔ case rm of Zm v2 => T | Zr v3 => F -/
def isZm (rm : Zrm) : Prop :=
  match rm with
  | .Zm _ => True
  | .Zr _ => False

/- HOL4: num2Zbinop_name 0 = Zadd ∧ num2Zbinop_name 1 = Zor ∧ num2Zbinop_name 2 = Zadc ∧ num2Zbinop_name 3 = Zsbb ∧
  num2Zbinop_name 4 = Zand ∧ num2Zbinop_name 5 = Zsub ∧ num2Zbinop_name 6 = Zxor ∧ num2Zbinop_name 7 = Zcmp ∧
  num2Zbinop_name 8 = Zrol ∧ num2Zbinop_name 9 = Zror ∧ num2Zbinop_name 10 = Zrcl ∧ num2Zbinop_name 11 = Zrcr ∧
  num2Zbinop_name 12 = Zshl ∧ num2Zbinop_name 13 = Zshr ∧ num2Zbinop_name 14 = Ztest ∧ num2Zbinop_name 15 = Zsar -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque num2Zbinop_name_unspecified : Nat → Zbinop_name
def num2Zbinop_name : Nat → Zbinop_name
  | 0 => Zbinop_name.Zadd
  | 1 => Zbinop_name.Zor
  | 2 => Zbinop_name.Zadc
  | 3 => Zbinop_name.Zsbb
  | 4 => Zbinop_name.Zand
  | 5 => Zbinop_name.Zsub
  | 6 => Zbinop_name.Zxor
  | 7 => Zbinop_name.Zcmp
  | 8 => Zbinop_name.Zrol
  | 9 => Zbinop_name.Zror
  | 10 => Zbinop_name.Zrcl
  | 11 => Zbinop_name.Zrcr
  | 12 => Zbinop_name.Zshl
  | 13 => Zbinop_name.Zshr
  | 14 => Zbinop_name.Ztest
  | 15 => Zbinop_name.Zsar
  | x1 => num2Zbinop_name_unspecified x1

/- HOL4: num2Zbit_test_name 0 = Zbt ∧ num2Zbit_test_name 1 = Zbts ∧ num2Zbit_test_name 2 = Zbtr ∧ num2Zbit_test_name 3 = Zbtc -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque num2Zbit_test_name_unspecified : Nat → Zbit_test_name
def num2Zbit_test_name : Nat → Zbit_test_name
  | 0 => Zbit_test_name.Zbt
  | 1 => Zbit_test_name.Zbts
  | 2 => Zbit_test_name.Zbtr
  | 3 => Zbit_test_name.Zbtc
  | x1 => num2Zbit_test_name_unspecified x1

/- HOL4: num2Zcond 0 = Z_O ∧ num2Zcond 1 = Z_NO ∧ num2Zcond 2 = Z_B ∧ num2Zcond 3 = Z_NB ∧ num2Zcond 4 = Z_E ∧
  num2Zcond 5 = Z_NE ∧ num2Zcond 6 = Z_NA ∧ num2Zcond 7 = Z_A ∧ num2Zcond 8 = Z_S ∧ num2Zcond 9 = Z_NS ∧
  num2Zcond 10 = Z_P ∧ num2Zcond 11 = Z_NP ∧ num2Zcond 12 = Z_L ∧ num2Zcond 13 = Z_NL ∧ num2Zcond 14 = Z_NG ∧
  num2Zcond 15 = Z_G ∧ num2Zcond 16 = Z_ALWAYS -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque num2Zcond_unspecified : Nat → Zcond
def num2Zcond : Nat → Zcond
  | 0 => Zcond.Z_O
  | 1 => Zcond.Z_NO
  | 2 => Zcond.Z_B
  | 3 => Zcond.Z_NB
  | 4 => Zcond.Z_E
  | 5 => Zcond.Z_NE
  | 6 => Zcond.Z_NA
  | 7 => Zcond.Z_A
  | 8 => Zcond.Z_S
  | 9 => Zcond.Z_NS
  | 10 => Zcond.Z_P
  | 11 => Zcond.Z_NP
  | 12 => Zcond.Z_L
  | 13 => Zcond.Z_NL
  | 14 => Zcond.Z_NG
  | 15 => Zcond.Z_G
  | 16 => Zcond.Z_ALWAYS
  | x1 => num2Zcond_unspecified x1

/- HOL4: num2sse_compare 0 = sse_eq_oq ∧ num2sse_compare 1 = sse_lt_os ∧ num2sse_compare 2 = sse_le_os ∧
  num2sse_compare 3 = sse_unord_q ∧ num2sse_compare 4 = sse_neq_uq ∧ num2sse_compare 5 = sse_nlt_us ∧
  num2sse_compare 6 = sse_nle_us ∧ num2sse_compare 7 = sse_ord_q -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque num2sse_compare_unspecified : Nat → sse_compare
def num2sse_compare : Nat → sse_compare
  | 0 => sse_compare.sse_eq_oq
  | 1 => sse_compare.sse_lt_os
  | 2 => sse_compare.sse_le_os
  | 3 => sse_compare.sse_unord_q
  | 4 => sse_compare.sse_neq_uq
  | 5 => sse_compare.sse_nlt_us
  | 6 => sse_compare.sse_nle_us
  | 7 => sse_compare.sse_ord_q
  | x1 => num2sse_compare_unspecified x1

/- HOL4: num2sse_logic 0 = sse_and ∧ num2sse_logic 1 = sse_andn ∧ num2sse_logic 2 = sse_or ∧ num2sse_logic 3 = sse_xor -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque num2sse_logic_unspecified : Nat → sse_logic
def num2sse_logic : Nat → sse_logic
  | 0 => sse_logic.sse_and
  | 1 => sse_logic.sse_andn
  | 2 => sse_logic.sse_or
  | 3 => sse_logic.sse_xor
  | x1 => num2sse_logic_unspecified x1

/- HOL4: ∀size strm. oimmediate (size,strm) = case strm of NONE => (ARB,NONE) | SOME s => immediate (size,s) -/
def oimmediate : Zsize × Option (List (word (Fin 8))) → word (Fin 64) × Option (List (word (Fin 8)))
  | (size, strm) =>
    match strm with
    | none => (ARB, none)
    | some s => immediate (size, s)

/- HOL4: ∀Mod strm.
    readDisplacement (Mod,strm) =
    if Mod = 1w then immediate8 strm else if Mod = 2w then immediate32 strm else (0w,SOME strm) -/
def readDisplacement : word (Fin 2) × List (word (Fin 8)) → word (Fin 64) × Option (List (word (Fin 8)))
  | (Mod, strm) =>
    if Mod = n2w 1 then immediate8 strm else if Mod = n2w 2 then immediate32 strm else (n2w 0, some strm)

/- HOL4: ∀Mod strm. readSibDisplacement (Mod,strm) = if Mod = 1w then immediate8 strm else immediate32 strm -/
def readSibDisplacement : word (Fin 2) × List (word (Fin 8)) → word (Fin 64) × Option (List (word (Fin 8)))
  | (Mod, strm) => if Mod = n2w 1 then immediate8 strm else immediate32 strm

/- HOL4: ∀REX Mod strm.
    readSIB (REX,Mod,strm) =
    case strm of
      [] => (ARB,NONE)
    | $var$(v#0):: $var$(v#1) =>
      case (boolify8 $var$(v#0),$var$(v#1)) of
        ((SS'1,SS'0,Index'2,Index'1,Index'0,Base'2,Base'1,Base'0),strm1) =>
          (let
             base = RexReg (REX.B,v2w [Base'2; Base'1; Base'0]);
             index = RexReg (REX.X,v2w [Index'2; Index'1; Index'0]);
             scaled_index = if index = RSP then NONE else SOME (v2w [SS'1; SS'0],index)
           in
             if base = RBP then
               (let
                  (displacement,strm2) = readSibDisplacement (Mod,strm1)
                in
                  (Zm (scaled_index,if Mod = 0w then ZnoBase else ZregBase base,displacement),strm2))
             else
               (let
                  (displacement,strm2) = readDisplacement (Mod,strm1)
                in
                  (Zm (scaled_index,ZregBase base,displacement),strm2))) -/
def readSIB : x64.REX × word (Fin 2) × List (word (Fin 8)) → Zrm × Option (List (word (Fin 8)))
  | (REX, Mod, strm) =>
    match strm with
    | [] => (ARB, none)
    | «v#0» :: «v#1» =>
      match (boolify8 «v#0», «v#1») with
      | (v, strm1) =>
        match v with
        | (SS'1, v3) =>
          match v3 with
          | (SS'0, v5) =>
            match v5 with
            | (Index'2, v7) =>
              match v7 with
              | (Index'1, v9) =>
                match v9 with
                | (Index'0, v11) =>
                  match v11 with
                  | (Base'2, v13) =>
                    match v13 with
                    | (Base'1, Base'0) =>
                      let base := RexReg (x64.REX.B REX, v2w [Base'2, Base'1, Base'0]);
                      let index := RexReg (x64.REX.X REX, v2w [Index'2, Index'1, Index'0]);
                      let scaled_index := if index = Zreg.RSP then none else some (v2w [SS'1, SS'0], index);
                      if base = Zreg.RBP then
                        let (displacement, strm2) := readSibDisplacement (Mod, strm1);
                        (Zrm.Zm (scaled_index, if Mod = n2w 0 then Zbase.ZnoBase else Zbase.ZregBase base, displacement),
                          strm2)
                      else
                        let (displacement, strm2) := readDisplacement (Mod, strm1);
                        (Zrm.Zm (scaled_index, Zbase.ZregBase base, displacement), strm2)

/- HOL4: ∀REX strm.
    readModRM (REX,strm) =
    case strm of
      [] => (ARB,ARB,NONE)
    | $var$(v#0):: $var$(v#1) =>
      case (boolify8 $var$(v#0),$var$(v#1)) of
        ((T,T,RegOpc'2,RegOpc'1,RegOpc'0,RM'2,RM'1,RM'0),strm1) =>
          (RexReg (REX.R,v2w [RegOpc'2; RegOpc'1; RegOpc'0]),Zr (RexReg (REX.B,v2w [RM'2; RM'1; RM'0])),SOME strm1)
      | ((F,T,RegOpc'2,RegOpc'1,RegOpc'0,RM'2,T,RM'0),strm1) =>
        (let
           (displacement,strm2) = readDisplacement (v2w [F; T],strm1)
         in
           (RexReg (REX.R,v2w [RegOpc'2; RegOpc'1; RegOpc'0]),
            Zm (NONE,ZregBase (RexReg (REX.B,v2w [RM'2; T; RM'0])),displacement),strm2))
      | ((F,T,RegOpc'2,RegOpc'1,RegOpc'0,RM'2,F,T),strm1) =>
        (let
           (displacement,strm2) = readDisplacement (v2w [F; T],strm1)
         in
           (RexReg (REX.R,v2w [RegOpc'2; RegOpc'1; RegOpc'0]),
            Zm (NONE,ZregBase (RexReg (REX.B,v2w [RM'2; F; T])),displacement),strm2))
      | ((F,T,RegOpc'2,RegOpc'1,RegOpc'0,T,F,F),strm1) =>
        (let
           (sib,strm2) = readSIB (REX,v2w [F; T],strm1)
         in
           (RexReg (REX.R,v2w [RegOpc'2; RegOpc'1; RegOpc'0]),sib,strm2))
      | ((F,T,RegOpc'2,RegOpc'1,RegOpc'0,F,F,F),strm1) =>
        (let
           (displacement,strm2) = readDisplacement (v2w [F; T],strm1)
         in
           (RexReg (REX.R,v2w [RegOpc'2; RegOpc'1; RegOpc'0]),
            Zm (NONE,ZregBase (RexReg (REX.B,v2w [F; F; F])),displacement),strm2))
      | ((v2,F,RegOpc'2,RegOpc'1,RegOpc'0,RM'2,T,RM'0),strm1) =>
        (let
           (displacement,strm2) = readDisplacement (v2w [v2; F],strm1)
         in
           (RexReg (REX.R,v2w [RegOpc'2; RegOpc'1; RegOpc'0]),
            Zm (NONE,ZregBase (RexReg (REX.B,v2w [RM'2; T; RM'0])),displacement),strm2))
      | ((T,F,RegOpc'2,RegOpc'1,RegOpc'0,T,F,T),strm1) =>
        (let
           (displacement,strm2) = readDisplacement (v2w [T; F],strm1)
         in
           (RexReg (REX.R,v2w [RegOpc'2; RegOpc'1; RegOpc'0]),
            Zm (NONE,ZregBase (RexReg (REX.B,v2w [T; F; T])),displacement),strm2))
      | ((F,F,RegOpc'2,RegOpc'1,RegOpc'0,T,F,T),strm1) =>
        (let
           (displacement,strm2) = immediate32 strm1
         in
           (RexReg (REX.R,v2w [RegOpc'2; RegOpc'1; RegOpc'0]),Zm (NONE,ZripBase,displacement),strm2))
      | ((v2,F,RegOpc'2,RegOpc'1,RegOpc'0,F,F,T),strm1) =>
        (let
           (displacement,strm2) = readDisplacement (v2w [v2; F],strm1)
         in
           (RexReg (REX.R,v2w [RegOpc'2; RegOpc'1; RegOpc'0]),
            Zm (NONE,ZregBase (RexReg (REX.B,v2w [F; F; T])),displacement),strm2))
      | ((v2,F,RegOpc'2,RegOpc'1,RegOpc'0,T,F,F),strm1) =>
        (let
           (sib,strm2) = readSIB (REX,v2w [v2; F],strm1)
         in
           (RexReg (REX.R,v2w [RegOpc'2; RegOpc'1; RegOpc'0]),sib,strm2))
      | ((v2,F,RegOpc'2,RegOpc'1,RegOpc'0,F,F,F),strm1) =>
        (let
           (displacement,strm2) = readDisplacement (v2w [v2; F],strm1)
         in
           (RexReg (REX.R,v2w [RegOpc'2; RegOpc'1; RegOpc'0]),
            Zm (NONE,ZregBase (RexReg (REX.B,v2w [F; F; F])),displacement),strm2)) -/
def readModRM : x64.REX × List (word (Fin 8)) → Zreg × Zrm × Option (List (word (Fin 8)))
  | (REX, strm) =>
    match strm with
    | [] => (ARB, ARB, none)
    | «v#0» :: «v#1» =>
      match (boolify8 «v#0», «v#1») with
      | (v, strm1) =>
        match v with
        | (v2, v3) =>
          match v3 with
          | (v4, v5) =>
            match v5 with
            | (RegOpc'2, v7) =>
              match v7 with
              | (RegOpc'1, v9) =>
                match v9 with
                | (RegOpc'0, v11) =>
                  match v11 with
                  | (RM'2, v13) =>
                    match v13 with
                    | (RM'1, RM'0) =>
                      if v4 then
                        if v2 then
                          (RexReg (x64.REX.R REX, v2w [RegOpc'2, RegOpc'1, RegOpc'0]),
                            Zrm.Zr (RexReg (x64.REX.B REX, v2w [RM'2, RM'1, RM'0])), some strm1)
                        else
                          if RM'1 then
                            let (displacement, strm2) := readDisplacement (v2w [False, True], strm1);
                            (RexReg (x64.REX.R REX, v2w [RegOpc'2, RegOpc'1, RegOpc'0]),
                              Zrm.Zm
                                (none, Zbase.ZregBase (RexReg (x64.REX.B REX, v2w [RM'2, True, RM'0])), displacement),
                              strm2)
                          else
                            if RM'0 then
                              let (displacement, strm2) := readDisplacement (v2w [False, True], strm1);
                              (RexReg (x64.REX.R REX, v2w [RegOpc'2, RegOpc'1, RegOpc'0]),
                                Zrm.Zm
                                  (none, Zbase.ZregBase (RexReg (x64.REX.B REX, v2w [RM'2, False, True])), displacement),
                                strm2)
                            else
                              if RM'2 then
                                let (sib, strm2) := readSIB (REX, v2w [False, True], strm1);
                                (RexReg (x64.REX.R REX, v2w [RegOpc'2, RegOpc'1, RegOpc'0]), sib, strm2)
                              else
                                let (displacement, strm2) := readDisplacement (v2w [False, True], strm1);
                                (RexReg (x64.REX.R REX, v2w [RegOpc'2, RegOpc'1, RegOpc'0]),
                                  Zrm.Zm
                                    (none, Zbase.ZregBase (RexReg (x64.REX.B REX, v2w [False, False, False])),
                                      displacement),
                                  strm2)
                      else
                        if RM'1 then
                          let (displacement, strm2) := readDisplacement (v2w [v2, False], strm1);
                          (RexReg (x64.REX.R REX, v2w [RegOpc'2, RegOpc'1, RegOpc'0]),
                            Zrm.Zm (none, Zbase.ZregBase (RexReg (x64.REX.B REX, v2w [RM'2, True, RM'0])), displacement),
                            strm2)
                        else
                          if RM'0 then
                            if RM'2 then
                              if v2 then
                                let (displacement, strm2) := readDisplacement (v2w [True, False], strm1);
                                (RexReg (x64.REX.R REX, v2w [RegOpc'2, RegOpc'1, RegOpc'0]),
                                  Zrm.Zm
                                    (none, Zbase.ZregBase (RexReg (x64.REX.B REX, v2w [True, False, True])),
                                      displacement),
                                  strm2)
                              else
                                let (displacement, strm2) := immediate32 strm1;
                                (RexReg (x64.REX.R REX, v2w [RegOpc'2, RegOpc'1, RegOpc'0]),
                                  Zrm.Zm (none, Zbase.ZripBase, displacement), strm2)
                            else
                              let (displacement, strm2) := readDisplacement (v2w [v2, False], strm1);
                              (RexReg (x64.REX.R REX, v2w [RegOpc'2, RegOpc'1, RegOpc'0]),
                                Zrm.Zm
                                  (none, Zbase.ZregBase (RexReg (x64.REX.B REX, v2w [False, False, True])), displacement),
                                strm2)
                          else
                            if RM'2 then
                              let (sib, strm2) := readSIB (REX, v2w [v2, False], strm1);
                              (RexReg (x64.REX.R REX, v2w [RegOpc'2, RegOpc'1, RegOpc'0]), sib, strm2)
                            else
                              let (displacement, strm2) := readDisplacement (v2w [v2, False], strm1);
                              (RexReg (x64.REX.R REX, v2w [RegOpc'2, RegOpc'1, RegOpc'0]),
                                Zrm.Zm
                                  (none, Zbase.ZregBase (RexReg (x64.REX.B REX, v2w [False, False, False])),
                                    displacement),
                                strm2)

/- HOL4: ∀REX strm.
    readOpcodeModRM (REX,strm) =
    (let (opcode,rm,strm1) = readModRM (REX,strm) in (n2w (Zreg2num opcode MOD 8),rm,strm1)) -/
def readOpcodeModRM : x64.REX × List (word (Fin 8)) → word (Fin 3) × Zrm × Option (List (word (Fin 8)))
  | (REX, strm) =>
    let (opcode, (rm, strm1)) := readModRM (REX, strm);
    (n2w (Zreg2num opcode % 8), rm, strm1)

/- HOL4: ∀b. prefixGroup b =
      case b of
        240w => 1
      | 242w => 1
      | 243w => 1
      | 38w => 2
      | 46w => 2
      | 54w => 2
      | 62w => 2
      | 100w => 2
      | 101w => 2
      | 102w => 3
      | 103w => 4
      | v => if (7 >< 4) b = 4w then 5 else 0 -/
def prefixGroup (b : word (Fin 8)) : Nat :=
  if b = n2w 240 then 1
  else
    if b = n2w 242 then 1
    else
      if b = n2w 243 then 1
      else
        if b = n2w 38 then 2
        else
          if b = n2w 46 then 2
          else
            if b = n2w 54 then 2
            else
              if b = n2w 62 then 2
              else
                if b = n2w 100 then 2
                else
                  if b = n2w 101 then 2
                  else
                    if b = n2w 102 then 3
                    else if b = n2w 103 then 4 else if (word_extract 7 4 b : word (Fin 4)) = n2w 4 then 5 else 0

/- HOL4: ∀x. rec'REX x = REX (word_bit 0 x) (word_bit 2 x) (word_bit 3 x) (word_bit 1 x) -/
def rec'REX (x : word (Fin 4)) : REX :=
  { B := word_bit 0 x, R := word_bit 2 x, W := word_bit 3 x, X := word_bit 1 x }

/- HOL4: ∀strm s p.
    readPrefix (s,p,strm) =
    case strm of
      [] => SOME (p,F,ARB,strm)
    | h::strm1 =>
      (let
         group = prefixGroup h
       in
         if group = 0 then SOME (p,F,rec'REX 0w,strm)
         else if group = 5 then SOME (p,T,rec'REX ((3 >< 0) h),strm1)
         else if group ∈ s then NONE
         else readPrefix (group INSERT s,h::p,strm1)) -/
def readPrefix : (Nat → Prop) × List (word (Fin 8)) × List (word (Fin 8)) → Option (List (word (Fin 8)) × Prop × REX × List (word (Fin 8)))
  | (s, p, strm) =>
    match hm : strm with
    | [] => some (p, False, ARB, strm)
    | h :: strm1 =>
      let group := prefixGroup h;
      if group = 0 then some (p, False, rec'REX (n2w 0), strm)
      else
        if group = 5 then some (p, True, rec'REX (word_extract 3 0 h), strm1)
        else if IN group s then none else readPrefix (INSERT group s, h :: p, strm1)
  termination_by x => sizeOf x.2.2
  decreasing_by all_goals hol_decreasing

/- HOL4: ∀strm. readPrefixes strm = readPrefix (∅,[],strm) -/
def readPrefixes (strm : List (word (Fin 8))) : Option (List (word (Fin 8)) × Prop × REX × List (word (Fin 8))) :=
  readPrefix (EMPTY, [], strm)

/- HOL4: ∀rm. rm_to_xmm_mem rm = case rm of Zm m => xmm_mem m | Zr r => xmm_reg (n2w (Zreg2num r)) -/
def rm_to_xmm_mem (rm : Zrm) : xmm_mem :=
  match rm with
  | .Zm m => xmm_mem.xmm_mem m
  | .Zr r => xmm_mem.xmm_reg (n2w (Zreg2num r))

/- HOL4: ∀strm.
    x64_decode strm =
    case readPrefixes strm of
      NONE => Zdec_fail "Bad prefix"
    | SOME (p,have_rex,REX,strm1) =>
      (let
         prefixes = set p;
         op_size_override = (102w ∈ prefixes)
       in
         if 103w ∈ prefixes then Zdec_fail "address override prefix not supported"
         else
           case strm1 of
             [] => Zdec_fail "No opcode"
           | $var$(v#0):: $var$(v#1) =>
             case (boolify8 $var$(v#0),$var$(v#1)) of
               ((T,T,T,T,T,T,T,T),strm2) =>
                 (let
                    size = OpSize (have_rex,REX.W,1w,op_size_override);
                    (opcode,rm,strm3) = readOpcodeModRM (REX,strm2)
                  in
                    case opcode of
                      0w => Zfull_inst (p,Zmonop (Zinc,size,rm),strm3)
                    | 1w => Zfull_inst (p,Zmonop (Zdec,size,rm),strm3)
                    | 2w => Zfull_inst (p,Zcall (Zrm rm),strm3)
                    | 4w => Zfull_inst (p,Zjmp rm,strm3)
                    | 6w => Zfull_inst (p,Zpush (Zrm rm),strm3)
                    | v => Zdec_fail "Unsupported opcode: INC/DEC Group 5")
             | ((T,T,T,T,T,T,T,F),strm2) =>
               (let
                  (opcode,rm,strm3) = readOpcodeModRM (REX,strm2)
                in
                  if opcode = 0w then Zfull_inst (p,Zmonop (Zinc,Z8 have_rex,rm),strm3)
                  else if opcode = 1w then Zfull_inst (p,Zmonop (Zdec,Z8 have_rex,rm),strm3)
                  else Zdec_fail "Unsupported opcode: INC/DEC Group 4")
             | ((T,T,T,T,T,T,F,v28),strm2) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [T; T; T; T; T; T; F; v28])))
             | ((T,T,T,T,T,F,T,v30),strm2) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [T; T; T; T; T; F; T; v30])))
             | ((T,T,T,T,T,F,F,T),strm2) => Zfull_inst (p,Zstc,SOME strm2)
             | ((T,T,T,T,T,F,F,F),strm2) => Zfull_inst (p,Zclc,SOME strm2)
             | ((T,T,T,T,F,T,T,v'0'¹⁰'),strm2) =>
               (let
                  size = OpSize (have_rex,REX.W,v2w [v'0'¹⁰'],op_size_override);
                  (opcode,rm,strm3) = readOpcodeModRM (REX,strm2)
                in
                  case opcode of
                    0w =>
                      (let
                         (imm,strm4) = oimmediate (size,strm3)
                       in
                         Zfull_inst (p,Zbinop (Ztest,size,Zrm_i (rm,imm)),strm4))
                  | 2w => Zfull_inst (p,Zmonop (Znot,size,rm),strm3)
                  | 3w => Zfull_inst (p,Zmonop (Zneg,size,rm),strm3)
                  | 4w => Zfull_inst (p,Zmul (size,rm),strm3)
                  | 5w => Zfull_inst (p,Zimul (size,rm),strm3)
                  | 6w => Zfull_inst (p,Zdiv (size,rm),strm3)
                  | 7w => Zfull_inst (p,Zidiv (size,rm),strm3)
                  | v => Zdec_fail "Unsupported opcode: Unary Group 3")
             | ((T,T,T,T,F,T,F,T),strm2) => Zfull_inst (p,Zcmc,SOME strm2)
             | ((T,T,T,T,F,T,F,F),strm2) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [T; T; T; T; F; T; F; F])))
             | ((T,T,T,T,F,F,v36,v37),strm2) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [T; T; T; T; F; F; v36; v37])))
             | ((T,T,T,F,T,T,v42,v46),strm2) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [T; T; T; F; T; T; v42; v46])))
             | ((T,T,T,F,T,F,b'0'⁴',T),strm2) =>
               (let
                  (imm,strm3) = if v2w [b'0'⁴'] = 0w then immediate32 strm2 else immediate8 strm2
                in
                  Zfull_inst (p,Zjcc (Z_ALWAYS,imm),strm3))
             | ((T,T,T,F,T,F,T,F),strm2) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [T; T; T; F; T; F; T; F])))
             | ((T,T,T,F,T,F,F,F),strm2) =>
               (let (imm,strm3) = immediate32 strm2 in Zfull_inst (p,Zcall (Zimm imm),strm3))
             | ((T,T,T,F,F,T,v51,v55),strm2) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [T; T; T; F; F; T; v51; v55])))
             | ((T,T,T,F,F,F,T,T),strm2) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [T; T; T; F; F; F; T; T])))
             | ((T,T,T,F,F,F,T,F),strm2) =>
               (let (imm,strm3) = immediate8 strm2 in Zfull_inst (p,Zloop (Z_ALWAYS,imm),strm3))
             | ((T,T,T,F,F,F,F,b'0'³'),strm2) =>
               (let
                  (imm,strm3) = immediate8 strm2
                in
                  Zfull_inst (p,Zloop (if v2w [b'0'³'] = 0w then Z_NE else Z_E,imm),strm3))
             | ((T,T,F,T,T,v65,v67,v68),strm2) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [T; T; F; T; T; v65; v67; v68])))
             | ((T,T,F,T,F,T,v74,v75),strm2) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [T; T; F; T; F; T; v74; v75])))
             | ((T,T,F,T,F,F,b'0'',v'0'⁹'),strm2) =>
               (let
                  (opcode,rm,strm3) = readOpcodeModRM (REX,strm2)
                in
                  if opcode = 6w then Zdec_fail "Unsupported opcode: Shift Group 2"
                  else
                    Zfull_inst
                      (p,
                       Zbinop
                         (num2Zbinop_name (w2n opcode + 8),OpSize (have_rex,REX.W,v2w [v'0'⁹'],op_size_override),
                          if v2w [b'0''] = 0w then Zrm_i (rm,1w) else Zrm_r (rm,RCX)),strm3))
             | ((T,T,F,F,T,T,v85,v86),strm2) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [T; T; F; F; T; T; v85; v86])))
             | ((T,T,F,F,T,F,T,v91),strm2) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [T; T; F; F; T; F; T; v91])))
             | ((T,T,F,F,T,F,F,T),strm2) => Zfull_inst (p,Zleave,SOME strm2)
             | ((T,T,F,F,T,F,F,F),strm2) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [T; T; F; F; T; F; F; F])))
             | ((T,T,F,F,F,T,T,v'0'⁸'),strm2) =>
               (let
                  size = OpSize (have_rex,REX.W,v2w [v'0'⁸'],op_size_override);
                  (opcode,rm,strm3) = readOpcodeModRM (REX,strm2);
                  (imm,strm4) = oimmediate (size,strm3)
                in
                  if opcode = 0w then Zfull_inst (p,Zmov (Z_ALWAYS,size,Zrm_i (rm,imm)),strm4)
                  else Zdec_fail "Unsupported opcode: Group 11")
             | ((T,T,F,F,F,T,F,v'0'⁸'),strm2) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [T; T; F; F; F; T; F; v'0'⁸'])))
             | ((T,T,F,F,F,F,T,v'0'⁷'),strm2) =>
               if v2w [v'0'⁷'] = 0w then (let (imm,strm3) = immediate16 strm2 in Zfull_inst (p,Zret imm,strm3))
               else Zfull_inst (p,Zret 0w,SOME strm2)
             | ((T,T,F,F,F,F,F,v'0'⁷'),strm2) =>
               (let
                  (opcode,rm,strm3) = readOpcodeModRM (REX,strm2);
                  (imm,strm4) = oimmediate8 strm3
                in
                  if opcode = 6w then Zdec_fail "Unsupported opcode: Shift Group 2"
                  else
                    Zfull_inst
                      (p,
                       Zbinop
                         (num2Zbinop_name (w2n opcode + 8),OpSize (have_rex,REX.W,v2w [v'0'⁷'],op_size_override),
                          Zrm_i (rm,imm)),strm4))
             | ((T,F,T,T,v'0'⁶',r'2'',r'1'',r'0''),strm2) =>
               (let
                  size = OpSize (have_rex,REX.W,v2w [v'0'⁶'],op_size_override);
                  (imm,strm3) = full_immediate (size,strm2)
                in
                  Zfull_inst (p,Zmov (Z_ALWAYS,size,Zrm_i (Zr (RexReg (REX.B,v2w [r'2''; r'1''; r'0''])),imm)),strm3))
             | ((T,F,T,F,T,T,v118,v119),strm2) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [T; F; T; F; T; T; v118; v119])))
             | ((T,F,T,F,T,F,T,v'0'⁵'),strm2) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [T; F; T; F; T; F; T; v'0'⁵'])))
             | ((T,F,T,F,T,F,F,v'0'⁵'),strm2) =>
               (let
                  size = OpSize (T,REX.W,v2w [v'0'⁵'],op_size_override);
                  (imm,strm3) = immediate (size,strm2)
                in
                  Zfull_inst (p,Zbinop (Ztest,size,Zrm_i (Zr RAX,imm)),strm3))
             | ((T,F,T,F,F,v122,v124,v125),strm2) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [T; F; T; F; F; v122; v124; v125])))
             | ((T,F,F,T,T,v130,v132,v133),strm2) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [T; F; F; T; T; v130; v132; v133])))
             | ((T,F,F,T,F,$var$(r'2'),$var$(r'1'),$var$(r'0')),strm2) =>
               (let
                  reg = RexReg (REX.B,v2w [$var$(r'2'); $var$(r'1'); $var$(r'0')])
                in
                  if reg = RAX then Zfull_inst (p,Znop (LENGTH strm),SOME strm2)
                  else Zfull_inst (p,Zxchg (OpSize (T,REX.W,1w,op_size_override),Zr RAX,reg),SOME strm2))
             | ((T,F,F,F,T,T,T,T),strm2) =>
               (let
                  (opcode,rm,strm3) = readOpcodeModRM (REX,strm2)
                in
                  if opcode = 0w then Zfull_inst (p,Zpop rm,strm3) else Zdec_fail "Unsupported opcode: Group 1a")
             | ((T,F,F,F,T,T,T,F),strm2) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [T; F; F; F; T; T; T; F])))
             | ((T,F,F,F,T,T,F,T),strm2) =>
               (let
                  (reg,rm,strm3) = readModRM (REX,strm2)
                in
                  if isZm rm then Zfull_inst (p,Zlea (OpSize (T,REX.W,1w,op_size_override),Zr_rm (reg,rm)),strm3)
                  else Zdec_fail "LEA with register argument")
             | ((T,F,F,F,T,T,F,F),strm2) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [T; F; F; F; T; T; F; F])))
             | ((T,F,F,F,T,F,$var$(x'0'),v'0'⁴'),strm2) =>
               (let
                  (reg,rm,strm3) = readModRM (REX,strm2)
                in
                  Zfull_inst
                    (p,
                     Zmov
                       (Z_ALWAYS,OpSize (have_rex,REX.W,v2w [v'0'⁴'],op_size_override),
                        if v2w [$var$(x'0')] = 0w then Zrm_r (rm,reg) else Zr_rm (reg,rm)),strm3))
             | ((T,F,F,F,F,T,T,v'0'³'),strm2) =>
               (let
                  (reg,rm,strm3) = readModRM (REX,strm2)
                in
                  Zfull_inst (p,Zxchg (OpSize (have_rex,REX.W,v2w [v'0'³'],op_size_override),rm,reg),strm3))
             | ((T,F,F,F,F,T,F,v'0'³'),strm2) =>
               (let
                  (reg,rm,strm3) = readModRM (REX,strm2)
                in
                  Zfull_inst
                    (p,Zbinop (Ztest,OpSize (have_rex,REX.W,v2w [v'0'³'],op_size_override),Zrm_r (rm,reg)),strm3))
             | ((T,F,F,F,F,F,T,T),strm2) =>
               (let
                  (opcode,rm,strm3) = readOpcodeModRM (REX,strm2);
                  (imm,strm4) = oimmediate8 strm3
                in
                  Zfull_inst
                    (p,Zbinop (num2Zbinop_name (w2n opcode),OpSize (F,REX.W,1w,op_size_override),Zrm_i (rm,imm)),strm4))
             | ((T,F,F,F,F,F,T,F),strm2) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [T; F; F; F; F; F; T; F])))
             | ((T,F,F,F,F,F,F,v'0''),strm2) =>
               (let
                  size = OpSize (have_rex,REX.W,v2w [v'0''],op_size_override);
                  (opcode,rm,strm3) = readOpcodeModRM (REX,strm2);
                  (imm,strm4) = oimmediate (size,strm3)
                in
                  Zfull_inst (p,Zbinop (num2Zbinop_name (w2n opcode),size,Zrm_i (rm,imm)),strm4))
             | ((F,T,T,T,c'3,c'2,c'1,c'0),strm2) =>
               (let
                  (imm,strm3) = immediate8 strm2
                in
                  Zfull_inst (p,Zjcc (num2Zcond (w2n (v2w [c'3; c'2; c'1; c'0])),imm),strm3))
             | ((F,T,T,F,T,T,v168,v169),strm2) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [F; T; T; F; T; T; v168; v169])))
             | ((F,T,T,F,T,F,$var$(b'0'),T),strm2) =>
               (let
                  (reg,rm,strm3) = readModRM (REX,strm2)
                in
                  case strm3 of
                    NONE => Zdec_fail "not enough bytes"
                  | SOME s =>
                    (let
                       (imm,strm4) = if v2w [$var$(b'0')] = 1w then immediate8 s else immediate32 s
                     in
                       Zfull_inst (p,Zimul3 (OpSize (have_rex,REX.W,1w,op_size_override),reg,rm,imm),strm4)))
             | ((F,T,T,F,T,F,$var$(b'0'),F),strm2) =>
               (let
                  (imm,strm3) = if v2w [$var$(b'0')] = 1w then immediate8 strm2 else immediate32 strm2
                in
                  Zfull_inst (p,Zpush (Zimm imm),strm3))
             | ((F,T,T,F,F,T,v174,v175),strm2) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [F; T; T; F; F; T; v174; v175])))
             | ((F,T,T,F,F,F,T,T),strm2) =>
               (let (reg,rm,strm3) = readModRM (REX,strm2) in Zfull_inst (p,Zmovsx (Z32,Zr_rm (reg,rm),Z64),strm3))
             | ((F,T,T,F,F,F,T,F),strm2) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [F; T; T; F; F; F; T; F])))
             | ((F,T,T,F,F,F,F,v177),strm2) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [F; T; T; F; F; F; F; v177])))
             | ((F,T,F,T,b'0,r'2,r'1,r'0),strm2) =>
               (let
                  reg = Zr (num2Zreg (w2n (v2w [REX.B] @@ v2w [r'2; r'1; r'0])))
                in
                  Zfull_inst (p,if v2w [b'0] = 0w then Zpush (Zrm reg) else Zpop reg,SOME strm2))
             | ((F,T,F,F,v186,v188,v190,v191),strm2) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [F; T; F; F; v186; v188; v190; v191])))
             | ((F,F,opc'2,opc'1,opc'0,T,T,$var$(v'0')),[]) =>
               Zdec_fail
                 (STRCAT "Unsupported opcode: "
                    (word_to_hex_string (v2w [F; F; opc'2; opc'1; opc'0; T; T; $var$(v'0')])))
             | ((F,F,opc'2,T,T,T,T,T),v204::v205) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [F; F; opc'2; T; T; T; T; T])))
             | ((F,F,T,F,T,T,T,T),v204::v205) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [F; F; T; F; T; T; T; T])))
             | ((F,F,F,F,T,T,T,T),[v204]) =>
               (let
                  (b'7,b'6,b'5,b'4,b'3,b'2,b'1,b'0) = boolify8 v204
                in
                  if b'5 then
                    if b'7 then
                      if ¬b'6 ∧ ¬b'2 ∧ b'1 ∧ b'0 then
                        (let
                           (reg,rm,strm3) = readModRM (REX,[])
                         in
                           Zfull_inst
                             (p,
                              Zbit_test
                                (num2Zbit_test_name (w2n (v2w [b'4; b'3])),OpSize (have_rex,REX.W,1w,op_size_override),
                                 Zrm_r (rm,reg)),strm3))
                      else if ¬b'6 ∧ b'4 ∧ b'3 ∧ ¬b'2 ∧ b'1 ∧ ¬b'0 then
                        (let
                           (opcode,rm,strm3) = readOpcodeModRM (REX,[]);
                           (imm,strm4) = oimmediate8 strm3
                         in
                           case boolify3 opcode of
                             (T,x'1,x'0) =>
                               Zfull_inst
                                 (p,
                                  Zbit_test
                                    (num2Zbit_test_name (w2n (v2w [x'1; x'0])),
                                     OpSize (have_rex,REX.W,1w,op_size_override),Zrm_i (rm,imm)),strm4)
                           | (F,v1) => Zdec_fail "Unsupported opcode: Group 8")
                      else if ¬b'6 ∧ ¬b'4 ∧ b'3 ∧ b'2 ∧ b'1 ∧ b'0 then
                        (let
                           (reg,rm,strm3) = readModRM (REX,[])
                         in
                           Zfull_inst (p,Zimul2 (OpSize (have_rex,REX.W,1w,op_size_override),reg,rm),strm3))
                      else if ¬b'6 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 then
                        (let
                           (reg,rm,strm3) = readModRM (REX,[])
                         in
                           Zfull_inst (p,Zcmpxchg (OpSize (have_rex,REX.W,v2w [b'0],op_size_override),rm,reg),strm3))
                      else if ¬b'6 ∧ b'4 ∧ b'2 ∧ b'1 then
                        (let
                           (reg,rm,strm3) = readModRM (REX,[]);
                           (arg0,arg1,arg2) =
                             (if v2w [b'0] = 1w then Z16 else Z8 have_rex,Zr_rm (reg,rm),
                              OpSize (have_rex,REX.W,1w,op_size_override))
                         in
                           Zfull_inst
                             (p,if v2w [b'3] = 1w then Zmovsx (arg0,arg1,arg2) else Zmovzx (arg0,arg1,arg2),strm3))
                      else if b'6 ∧ ¬b'4 ∧ ¬b'3 ∧ b'2 ∧ b'1 ∧ ¬b'0 then
                        (let
                           (reg,rm,strm3) = readOpcodeModRM (REX,[]);
                           a1 = rm_to_xmm_mem rm
                         in
                           case p of
                             [] => Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string v204))
                           | [102w] => Zfull_inst (p,SSE (CVTPD2DQ (T,reg,a1)),strm3)
                           | [243w] => Zfull_inst (p,SSE (CVTDQ2PD (reg,a1)),strm3)
                           | [242w] => Zfull_inst (p,SSE (CVTPD2DQ (F,reg,a1)),strm3)
                           | [v8] => Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string v204))
                           | v2::v6::v7 => Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string v204)))
                      else Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v204))
                    else if b'1 then
                      if ¬b'6 ∧ ¬b'4 ∧ b'3 ∧ ¬b'2 ∧ ¬b'0 then
                        (let
                           (reg,rm,strm3) = readOpcodeModRM (REX,[]);
                           a0 = REX.W
                         in
                           case p of
                             [] => Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v204))
                           | [243w] => Zfull_inst (p,SSE (CVTSI2SS (a0,reg,rm)),strm3)
                           | [242w] => Zfull_inst (p,SSE (CVTSI2SD (a0,reg,rm)),strm3)
                           | [v8] => Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v204))
                           | v2::v6::v7 => Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v204)))
                      else if ¬b'6 ∧ ¬b'4 ∧ b'3 ∧ b'2 ∧ b'0 then
                        (let
                           (reg,rm,strm3) = readOpcodeModRM (REX,[]);
                           a1 = rm_to_xmm_mem rm
                         in
                           case p of
                             [] => Zfull_inst (p,SSE (COMISS (reg,a1)),strm3)
                           | [102w] => Zfull_inst (p,SSE (COMISD (reg,a1)),strm3)
                           | 102w::v9::v10 => Zfull_inst (p,SSE (COMISS (reg,a1)),strm3)
                           | v4::v3 => Zfull_inst (p,SSE (COMISS (reg,a1)),strm3))
                      else if b'6 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'0 then
                        if p = [102w] then
                          (let
                             (opcode,rm,strm3) = readOpcodeModRM (REX,[]);
                             (imm,strm4) = oimmediate8 strm3
                           in
                             case (opcode,rm) of
                               (v2,Zm v6) => Zdec_fail "Unsupported group 13 opcode: 0F 72"
                             | (2w,Zr r) => Zfull_inst (p,SSE (PSRLD_imm (n2w (Zreg2num r),w2w imm)),strm4)
                             | (4w,Zr r) => Zfull_inst (p,SSE (PSRAD_imm (n2w (Zreg2num r),w2w imm)),strm4)
                             | (6w,Zr r) => Zfull_inst (p,SSE (PSLLD_imm (n2w (Zreg2num r),w2w imm)),strm4)
                             | (v8,Zr r) => Zdec_fail "Unsupported group 13 opcode: 0F 72")
                        else Zdec_fail "Unsupported group 13 opcode: 0F 71"
                      else if b'6 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ b'0 then
                        if p = [102w] then
                          (let
                             (opcode,rm,strm3) = readOpcodeModRM (REX,[]);
                             (imm,strm4) = oimmediate8 strm3
                           in
                             case (opcode,rm) of
                               (v2,Zm v6) => Zdec_fail "Unsupported group 14 opcode: 0F 73"
                             | (2w,Zr r) => Zfull_inst (p,SSE (PSRLQ_imm (n2w (Zreg2num r),w2w imm)),strm4)
                             | (3w,Zr r) => Zfull_inst (p,SSE (PSRLDQ (n2w (Zreg2num r),w2w imm)),strm4)
                             | (6w,Zr r) => Zfull_inst (p,SSE (PSLLQ_imm (n2w (Zreg2num r),w2w imm)),strm4)
                             | (7w,Zr r) => Zfull_inst (p,SSE (PSLLDQ (n2w (Zreg2num r),w2w imm)),strm4)
                             | (v8,Zr r) => Zdec_fail "Unsupported group 14 opcode: 0F 73")
                        else Zdec_fail "Unsupported group 14 opcode: 0F 71"
                      else if b'6 ∧ b'3 ∧ b'2 ∧ ¬b'0 then
                        (let
                           b = v2w [b'4];
                           (reg,rm,strm3) = readOpcodeModRM (REX,[])
                         in
                           case p of
                             [] => Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v204))
                           | [102w] => Zfull_inst (p,SSE (MOV_D_Q (¬(b ≠ 0w),REX.W,reg,rm)),strm3)
                           | [243w] =>
                             if b = 1w then Zfull_inst (p,SSE (MOVQ (xmm_reg reg,rm_to_xmm_mem rm)),strm3)
                             else Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v204))
                           | [v8] => Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v204))
                           | v2::v6::v7 => Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v204)))
                      else Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v204))
                    else if ¬b'6 ∧ ¬b'4 ∧ b'3 ∧ ¬b'2 ∧ ¬b'0 then
                      (let
                         (reg,rm,strm3) = readOpcodeModRM (REX,[])
                       in
                         Zfull_inst (p,SSE (MOVAP_D_S (p = [102w],xmm_reg reg,rm_to_xmm_mem rm)),strm3))
                    else if ¬b'6 ∧ ¬b'4 ∧ b'3 ∧ ¬b'2 ∧ b'0 then
                      (let
                         (reg,rm,strm3) = readOpcodeModRM (REX,[])
                       in
                         Zfull_inst (p,SSE (MOVAP_D_S (p = [102w],rm_to_xmm_mem rm,xmm_reg reg)),strm3))
                    else if ¬b'6 ∧ ¬b'4 ∧ b'3 ∧ b'2 then
                      (let
                         (reg,rm,strm3) = readModRM (REX,[]);
                         (a0,a1,a3) = (¬(v2w [b'0] ≠ 0w),REX.W,rm_to_xmm_mem rm)
                       in
                         case p of
                           [] => Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v204))
                         | [243w] => Zfull_inst (p,SSE (CVTSS2SI (a0,a1,reg,a3)),strm3)
                         | [242w] => Zfull_inst (p,SSE (CVTSD2SI (a0,a1,reg,a3)),strm3)
                         | [v8] => Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v204))
                         | v2::v6::v7 => Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v204)))
                    else if b'6 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ b'0 then
                      if p = [102w] then
                        (let
                           (opcode,rm,strm3) = readOpcodeModRM (REX,[]);
                           (imm,strm4) = oimmediate8 strm3
                         in
                           case (opcode,rm) of
                             (v2,Zm v6) => Zdec_fail "Unsupported group 12 opcode: 0F 71"
                           | (2w,Zr r) => Zfull_inst (p,SSE (PSRLW_imm (n2w (Zreg2num r),w2w imm)),strm4)
                           | (4w,Zr r) => Zfull_inst (p,SSE (PSRAW_imm (n2w (Zreg2num r),w2w imm)),strm4)
                           | (6w,Zr r) => Zfull_inst (p,SSE (PSLLW_imm (n2w (Zreg2num r),w2w imm)),strm4)
                           | (v8,Zr r) => Zdec_fail "Unsupported group 12 opcode: 0F 71")
                      else Zdec_fail "Unsupported group 12 opcode: 0F 71"
                    else Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v204))
                  else if b'7 then
                    if b'6 ∧ b'4 ∧ ¬b'3 ∧ b'2 ∧ b'1 ∧ ¬b'0 then
                      (let
                         (reg,rm,strm3) = readOpcodeModRM (REX,[])
                       in
                         case p of
                           [] => Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v204))
                         | [102w] => Zfull_inst (p,SSE (MOVQ (rm_to_xmm_mem rm,xmm_reg reg)),strm3)
                         | 102w::v9::v10 => Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v204))
                         | v4::v3 => Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v204)))
                    else if ¬b'6 ∧ ¬b'4 then
                      (let
                         (imm,strm3) = immediate32 []
                       in
                         Zfull_inst (p,Zjcc (num2Zcond (w2n (v2w [b'3; b'2; b'1; b'0])),imm),strm3))
                    else if ¬b'6 ∧ b'4 then
                      (let
                         (_,rm,strm3) = readModRM (REX,[])
                       in
                         Zfull_inst (p,Zset (num2Zcond (w2n (v2w [b'3; b'2; b'1; b'0])),have_rex,rm),strm3))
                    else if b'6 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 then
                      (let
                         (reg,rm,strm3) = readModRM (REX,[])
                       in
                         Zfull_inst (p,Zxadd (OpSize (have_rex,REX.W,v2w [b'0],op_size_override),rm,reg),strm3))
                    else if b'6 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ b'1 ∧ ¬b'0 then
                      (let
                         (reg,rm,strm3) = readOpcodeModRM (REX,[]);
                         (imm,strm4) = oimmediate8 strm3;
                         (a0,a2) = (num2sse_compare (w2n imm),rm_to_xmm_mem rm)
                       in
                         case p of
                           [] => Zfull_inst (p,SSE (CMPPS (a0,reg,a2)),strm4)
                         | [102w] => Zfull_inst (p,SSE (CMPPD (a0,reg,a2)),strm4)
                         | [243w] => Zfull_inst (p,SSE (CMPSS (a0,reg,a2)),strm4)
                         | [242w] => Zfull_inst (p,SSE (CMPSD (a0,reg,a2)),strm4)
                         | [v8] => Zfull_inst (p,SSE (CMPPS (a0,reg,a2)),strm4)
                         | v2::v6::v7 => Zfull_inst (p,SSE (CMPPS (a0,reg,a2)),strm4))
                    else Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v204))
                  else if ¬b'6 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0 then
                    (let
                       (reg,rm,strm3) = readOpcodeModRM (REX,[]);
                       (a0,a1) = (xmm_reg reg,rm_to_xmm_mem rm)
                     in
                       case p of
                         [] => Zfull_inst (p,SSE (MOVUP_D_S (F,a0,a1)),strm3)
                       | [102w] => Zfull_inst (p,SSE (MOVUP_D_S (T,a0,a1)),strm3)
                       | [242w] => Zfull_inst (p,SSE (MOVSD (a0,a1)),strm3)
                       | [243w] => Zfull_inst (p,SSE (MOVSS (a0,a1)),strm3)
                       | [v8] => Zfull_inst (p,SSE (MOVUP_D_S (F,a0,a1)),strm3)
                       | v2::v6::v7 => Zfull_inst (p,SSE (MOVUP_D_S (F,a0,a1)),strm3))
                  else if ¬b'6 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ b'0 then
                    (let
                       (reg,rm,strm3) = readOpcodeModRM (REX,[]);
                       (a0,a1) = (rm_to_xmm_mem rm,xmm_reg reg)
                     in
                       case p of
                         [] => Zfull_inst (p,SSE (MOVUP_D_S (F,a0,a1)),strm3)
                       | [102w] => Zfull_inst (p,SSE (MOVUP_D_S (T,a0,a1)),strm3)
                       | [242w] => Zfull_inst (p,SSE (MOVSD (a0,a1)),strm3)
                       | [243w] => Zfull_inst (p,SSE (MOVSS (a0,a1)),strm3)
                       | [v8] => Zfull_inst (p,SSE (MOVUP_D_S (F,a0,a1)),strm3)
                       | v2::v6::v7 => Zfull_inst (p,SSE (MOVUP_D_S (F,a0,a1)),strm3))
                  else if ¬b'6 ∧ b'4 ∧ b'3 ∧ b'2 ∧ b'1 ∧ b'0 then
                    (let (_,_1,strm3) = readOpcodeModRM (REX,[]) in Zfull_inst (p,Znop (LENGTH strm),strm3))
                  else if b'6 ∧ ¬b'4 then
                    (let
                       (reg,rm,strm3) = readModRM (REX,[])
                     in
                       Zfull_inst
                         (p,
                          Zmov
                            (num2Zcond (w2n (v2w [b'3; b'2; b'1; b'0])),OpSize (T,REX.W,1w,op_size_override),
                             Zr_rm (reg,rm)),strm3))
                  else if b'6 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ b'0 then
                    (let
                       (reg,rm,strm3) = readOpcodeModRM (REX,[]);
                       a1 = rm_to_xmm_mem rm
                     in
                       case p of
                         [] => Zfull_inst (p,SSE (SQRTPS (reg,a1)),strm3)
                       | [102w] => Zfull_inst (p,SSE (SQRTPD (reg,a1)),strm3)
                       | [243w] => Zfull_inst (p,SSE (SQRTSS (reg,a1)),strm3)
                       | [242w] => Zfull_inst (p,SSE (SQRTSD (reg,a1)),strm3)
                       | [v8] => Zfull_inst (p,SSE (SQRTPS (reg,a1)),strm3)
                       | v2::v6::v7 => Zfull_inst (p,SSE (SQRTPS (reg,a1)),strm3))
                  else if b'6 ∧ b'4 ∧ ¬b'3 ∧ b'2 then
                    (let
                       (reg,rm,strm3) = readOpcodeModRM (REX,[]);
                       (a0,a2) = (num2sse_logic (w2n (v2w [b'1; b'0])),rm_to_xmm_mem rm)
                     in
                       case p of
                         [] => Zfull_inst (p,SSE (logic_PS (a0,reg,a2)),strm3)
                       | [102w] => Zfull_inst (p,SSE (logic_PD (a0,reg,a2)),strm3)
                       | 102w::v9::v10 => Zfull_inst (p,SSE (logic_PS (a0,reg,a2)),strm3)
                       | v4::v3 => Zfull_inst (p,SSE (logic_PS (a0,reg,a2)),strm3))
                  else if b'6 ∧ b'4 ∧ b'3 then
                    (let
                       (reg,rm,strm3) = readOpcodeModRM (REX,[]);
                       a1 = rm_to_xmm_mem rm
                     in
                       case (v2w [b'2; b'1; b'0],p) of
                         (0w,[]) => Zfull_inst (p,SSE (bin_PS (sse_add,reg,a1)),strm3)
                       | (1w,[]) => Zfull_inst (p,SSE (bin_PS (sse_mul,reg,a1)),strm3)
                       | (2w,[]) => Zfull_inst (p,SSE (CVTPS2PD (reg,a1)),strm3)
                       | (3w,[]) => Zfull_inst (p,SSE (CVTDQ2PS (reg,a1)),strm3)
                       | (4w,[]) => Zfull_inst (p,SSE (bin_PS (sse_sub,reg,a1)),strm3)
                       | (5w,[]) => Zfull_inst (p,SSE (bin_PS (sse_min,reg,a1)),strm3)
                       | (6w,[]) => Zfull_inst (p,SSE (bin_PS (sse_div,reg,a1)),strm3)
                       | (7w,[]) => Zfull_inst (p,SSE (bin_PS (sse_max,reg,a1)),strm3)
                       | (v20,[]) => ARB
                       | (0w,[102w]) => Zfull_inst (p,SSE (bin_PD (sse_add,reg,a1)),strm3)
                       | (0w,[243w]) => Zfull_inst (p,SSE (bin_SS (sse_add,reg,a1)),strm3)
                       | (0w,[242w]) => Zfull_inst (p,SSE (bin_SD (sse_add,reg,a1)),strm3)
                       | (0w,[v45]) => Zfull_inst (p,SSE (bin_PS (sse_add,reg,a1)),strm3)
                       | (0w,v18::v43::v44) => Zfull_inst (p,SSE (bin_PS (sse_add,reg,a1)),strm3)
                       | (1w,[102w]) => Zfull_inst (p,SSE (bin_PD (sse_mul,reg,a1)),strm3)
                       | (1w,[243w]) => Zfull_inst (p,SSE (bin_SS (sse_mul,reg,a1)),strm3)
                       | (1w,[242w]) => Zfull_inst (p,SSE (bin_SD (sse_mul,reg,a1)),strm3)
                       | (1w,[v54]) => Zfull_inst (p,SSE (bin_PS (sse_mul,reg,a1)),strm3)
                       | (1w,v18::v52::v53) => Zfull_inst (p,SSE (bin_PS (sse_mul,reg,a1)),strm3)
                       | (2w,[102w]) => Zfull_inst (p,SSE (CVTPD2PS (reg,a1)),strm3)
                       | (2w,[243w]) => Zfull_inst (p,SSE (CVTSS2SD (reg,a1)),strm3)
                       | (2w,[242w]) => Zfull_inst (p,SSE (CVTSD2SS (reg,a1)),strm3)
                       | (2w,[v63]) => Zfull_inst (p,SSE (CVTPS2PD (reg,a1)),strm3)
                       | (2w,v18::v61::v62) => Zfull_inst (p,SSE (CVTPS2PD (reg,a1)),strm3)
                       | (3w,[102w]) => Zfull_inst (p,SSE (CVTPS2DQ (F,reg,a1)),strm3)
                       | (3w,[243w]) => Zfull_inst (p,SSE (CVTPS2DQ (T,reg,a1)),strm3)
                       | (3w,[242w]) => Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v204))
                       | (3w,[v72]) => Zfull_inst (p,SSE (CVTDQ2PS (reg,a1)),strm3)
                       | (3w,v18::v70::v71) => Zfull_inst (p,SSE (CVTDQ2PS (reg,a1)),strm3)
                       | (4w,[102w]) => Zfull_inst (p,SSE (bin_PD (sse_sub,reg,a1)),strm3)
                       | (4w,[243w]) => Zfull_inst (p,SSE (bin_SS (sse_sub,reg,a1)),strm3)
                       | (4w,[242w]) => Zfull_inst (p,SSE (bin_SD (sse_sub,reg,a1)),strm3)
                       | (4w,[v81]) => Zfull_inst (p,SSE (bin_PS (sse_sub,reg,a1)),strm3)
                       | (4w,v18::v79::v80) => Zfull_inst (p,SSE (bin_PS (sse_sub,reg,a1)),strm3)
                       | (5w,[102w]) => Zfull_inst (p,SSE (bin_PD (sse_min,reg,a1)),strm3)
                       | (5w,[243w]) => Zfull_inst (p,SSE (bin_SS (sse_min,reg,a1)),strm3)
                       | (5w,[242w]) => Zfull_inst (p,SSE (bin_SD (sse_min,reg,a1)),strm3)
                       | (5w,[v90]) => Zfull_inst (p,SSE (bin_PS (sse_min,reg,a1)),strm3)
                       | (5w,v18::v88::v89) => Zfull_inst (p,SSE (bin_PS (sse_min,reg,a1)),strm3)
                       | (6w,[102w]) => Zfull_inst (p,SSE (bin_PD (sse_div,reg,a1)),strm3)
                       | (6w,[243w]) => Zfull_inst (p,SSE (bin_SS (sse_div,reg,a1)),strm3)
                       | (6w,[242w]) => Zfull_inst (p,SSE (bin_SD (sse_div,reg,a1)),strm3)
                       | (6w,[v99]) => Zfull_inst (p,SSE (bin_PS (sse_div,reg,a1)),strm3)
                       | (6w,v18::v97::v98) => Zfull_inst (p,SSE (bin_PS (sse_div,reg,a1)),strm3)
                       | (7w,[102w]) => Zfull_inst (p,SSE (bin_PD (sse_max,reg,a1)),strm3)
                       | (7w,[243w]) => Zfull_inst (p,SSE (bin_SS (sse_max,reg,a1)),strm3)
                       | (7w,[242w]) => Zfull_inst (p,SSE (bin_SD (sse_max,reg,a1)),strm3)
                       | (7w,[v108]) => Zfull_inst (p,SSE (bin_PS (sse_max,reg,a1)),strm3)
                       | (7w,v18::v106::v107) => Zfull_inst (p,SSE (bin_PS (sse_max,reg,a1)),strm3)
                       | (v31,v18::v19) => ARB)
                  else Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v204)))
             | ((F,F,F,F,T,T,T,T),56w::opc::strm2') =>
               (case opc of
                  41w =>
                    if p = [102w] then
                      (let
                         (reg,rm,strm3) = readOpcodeModRM (REX,strm2')
                       in
                         Zfull_inst (p,SSE (PCMPEQQ (reg,rm_to_xmm_mem rm)),strm3))
                    else Zdec_fail (STRCAT "Unsupported opcode: 0F 38 " (word_to_hex_string opc))
                | v => Zdec_fail (STRCAT "Unsupported opcode: 0F 38 " (word_to_hex_string opc)))
             | ((F,F,F,F,T,T,T,T),58w::opc::strm2') =>
               Zdec_fail (STRCAT "Unsupported opcode: 0F 3A " (word_to_hex_string opc))
             | ((F,F,F,F,T,T,T,T),v212::opc::strm2') =>
               (let
                  (b'7,b'6,b'5,b'4,b'3,b'2,b'1,b'0) = boolify8 v212
                in
                  if b'5 then
                    if b'7 then
                      if ¬b'6 ∧ ¬b'2 ∧ b'1 ∧ b'0 then
                        (let
                           (reg,rm,strm3) = readModRM (REX,opc::strm2')
                         in
                           Zfull_inst
                             (p,
                              Zbit_test
                                (num2Zbit_test_name (w2n (v2w [b'4; b'3])),OpSize (have_rex,REX.W,1w,op_size_override),
                                 Zrm_r (rm,reg)),strm3))
                      else if ¬b'6 ∧ b'4 ∧ b'3 ∧ ¬b'2 ∧ b'1 ∧ ¬b'0 then
                        (let
                           (opcode,rm,strm3) = readOpcodeModRM (REX,opc::strm2');
                           (imm,strm4) = oimmediate8 strm3
                         in
                           case boolify3 opcode of
                             (T,x'1,x'0) =>
                               Zfull_inst
                                 (p,
                                  Zbit_test
                                    (num2Zbit_test_name (w2n (v2w [x'1; x'0])),
                                     OpSize (have_rex,REX.W,1w,op_size_override),Zrm_i (rm,imm)),strm4)
                           | (F,v1) => Zdec_fail "Unsupported opcode: Group 8")
                      else if ¬b'6 ∧ ¬b'4 ∧ b'3 ∧ b'2 ∧ b'1 ∧ b'0 then
                        (let
                           (reg,rm,strm3) = readModRM (REX,opc::strm2')
                         in
                           Zfull_inst (p,Zimul2 (OpSize (have_rex,REX.W,1w,op_size_override),reg,rm),strm3))
                      else if ¬b'6 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 then
                        (let
                           (reg,rm,strm3) = readModRM (REX,opc::strm2')
                         in
                           Zfull_inst (p,Zcmpxchg (OpSize (have_rex,REX.W,v2w [b'0],op_size_override),rm,reg),strm3))
                      else if ¬b'6 ∧ b'4 ∧ b'2 ∧ b'1 then
                        (let
                           (reg,rm,strm3) = readModRM (REX,opc::strm2');
                           (arg0,arg1,arg2) =
                             (if v2w [b'0] = 1w then Z16 else Z8 have_rex,Zr_rm (reg,rm),
                              OpSize (have_rex,REX.W,1w,op_size_override))
                         in
                           Zfull_inst
                             (p,if v2w [b'3] = 1w then Zmovsx (arg0,arg1,arg2) else Zmovzx (arg0,arg1,arg2),strm3))
                      else if b'6 ∧ ¬b'4 ∧ ¬b'3 ∧ b'2 ∧ b'1 ∧ ¬b'0 then
                        (let
                           (reg,rm,strm3) = readOpcodeModRM (REX,opc::strm2');
                           a1 = rm_to_xmm_mem rm
                         in
                           case p of
                             [] => Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string v212))
                           | [102w] => Zfull_inst (p,SSE (CVTPD2DQ (T,reg,a1)),strm3)
                           | [243w] => Zfull_inst (p,SSE (CVTDQ2PD (reg,a1)),strm3)
                           | [242w] => Zfull_inst (p,SSE (CVTPD2DQ (F,reg,a1)),strm3)
                           | [v8] => Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string v212))
                           | v2::v6::v7 => Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string v212)))
                      else Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v212))
                    else if b'1 then
                      if ¬b'6 ∧ ¬b'4 ∧ b'3 ∧ ¬b'2 ∧ ¬b'0 then
                        (let
                           (reg,rm,strm3) = readOpcodeModRM (REX,opc::strm2');
                           a0 = REX.W
                         in
                           case p of
                             [] => Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v212))
                           | [243w] => Zfull_inst (p,SSE (CVTSI2SS (a0,reg,rm)),strm3)
                           | [242w] => Zfull_inst (p,SSE (CVTSI2SD (a0,reg,rm)),strm3)
                           | [v8] => Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v212))
                           | v2::v6::v7 => Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v212)))
                      else if ¬b'6 ∧ ¬b'4 ∧ b'3 ∧ b'2 ∧ b'0 then
                        (let
                           (reg,rm,strm3) = readOpcodeModRM (REX,opc::strm2');
                           a1 = rm_to_xmm_mem rm
                         in
                           case p of
                             [] => Zfull_inst (p,SSE (COMISS (reg,a1)),strm3)
                           | [102w] => Zfull_inst (p,SSE (COMISD (reg,a1)),strm3)
                           | 102w::v9::v10 => Zfull_inst (p,SSE (COMISS (reg,a1)),strm3)
                           | v4::v3 => Zfull_inst (p,SSE (COMISS (reg,a1)),strm3))
                      else if b'6 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'0 then
                        if p = [102w] then
                          (let
                             (opcode,rm,strm3) = readOpcodeModRM (REX,opc::strm2');
                             (imm,strm4) = oimmediate8 strm3
                           in
                             case (opcode,rm) of
                               (v2,Zm v6) => Zdec_fail "Unsupported group 13 opcode: 0F 72"
                             | (2w,Zr r) => Zfull_inst (p,SSE (PSRLD_imm (n2w (Zreg2num r),w2w imm)),strm4)
                             | (4w,Zr r) => Zfull_inst (p,SSE (PSRAD_imm (n2w (Zreg2num r),w2w imm)),strm4)
                             | (6w,Zr r) => Zfull_inst (p,SSE (PSLLD_imm (n2w (Zreg2num r),w2w imm)),strm4)
                             | (v8,Zr r) => Zdec_fail "Unsupported group 13 opcode: 0F 72")
                        else Zdec_fail "Unsupported group 13 opcode: 0F 71"
                      else if b'6 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ b'0 then
                        if p = [102w] then
                          (let
                             (opcode,rm,strm3) = readOpcodeModRM (REX,opc::strm2');
                             (imm,strm4) = oimmediate8 strm3
                           in
                             case (opcode,rm) of
                               (v2,Zm v6) => Zdec_fail "Unsupported group 14 opcode: 0F 73"
                             | (2w,Zr r) => Zfull_inst (p,SSE (PSRLQ_imm (n2w (Zreg2num r),w2w imm)),strm4)
                             | (3w,Zr r) => Zfull_inst (p,SSE (PSRLDQ (n2w (Zreg2num r),w2w imm)),strm4)
                             | (6w,Zr r) => Zfull_inst (p,SSE (PSLLQ_imm (n2w (Zreg2num r),w2w imm)),strm4)
                             | (7w,Zr r) => Zfull_inst (p,SSE (PSLLDQ (n2w (Zreg2num r),w2w imm)),strm4)
                             | (v8,Zr r) => Zdec_fail "Unsupported group 14 opcode: 0F 73")
                        else Zdec_fail "Unsupported group 14 opcode: 0F 71"
                      else if b'6 ∧ b'3 ∧ b'2 ∧ ¬b'0 then
                        (let
                           b = v2w [b'4];
                           (reg,rm,strm3) = readOpcodeModRM (REX,opc::strm2')
                         in
                           case p of
                             [] => Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v212))
                           | [102w] => Zfull_inst (p,SSE (MOV_D_Q (¬(b ≠ 0w),REX.W,reg,rm)),strm3)
                           | [243w] =>
                             if b = 1w then Zfull_inst (p,SSE (MOVQ (xmm_reg reg,rm_to_xmm_mem rm)),strm3)
                             else Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v212))
                           | [v8] => Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v212))
                           | v2::v6::v7 => Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v212)))
                      else Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v212))
                    else if ¬b'6 ∧ ¬b'4 ∧ b'3 ∧ ¬b'2 ∧ ¬b'0 then
                      (let
                         (reg,rm,strm3) = readOpcodeModRM (REX,opc::strm2')
                       in
                         Zfull_inst (p,SSE (MOVAP_D_S (p = [102w],xmm_reg reg,rm_to_xmm_mem rm)),strm3))
                    else if ¬b'6 ∧ ¬b'4 ∧ b'3 ∧ ¬b'2 ∧ b'0 then
                      (let
                         (reg,rm,strm3) = readOpcodeModRM (REX,opc::strm2')
                       in
                         Zfull_inst (p,SSE (MOVAP_D_S (p = [102w],rm_to_xmm_mem rm,xmm_reg reg)),strm3))
                    else if ¬b'6 ∧ ¬b'4 ∧ b'3 ∧ b'2 then
                      (let
                         (reg,rm,strm3) = readModRM (REX,opc::strm2');
                         (a0,a1,a3) = (¬(v2w [b'0] ≠ 0w),REX.W,rm_to_xmm_mem rm)
                       in
                         case p of
                           [] => Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v212))
                         | [243w] => Zfull_inst (p,SSE (CVTSS2SI (a0,a1,reg,a3)),strm3)
                         | [242w] => Zfull_inst (p,SSE (CVTSD2SI (a0,a1,reg,a3)),strm3)
                         | [v8] => Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v212))
                         | v2::v6::v7 => Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v212)))
                    else if b'6 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ b'0 then
                      if p = [102w] then
                        (let
                           (opcode,rm,strm3) = readOpcodeModRM (REX,opc::strm2');
                           (imm,strm4) = oimmediate8 strm3
                         in
                           case (opcode,rm) of
                             (v2,Zm v6) => Zdec_fail "Unsupported group 12 opcode: 0F 71"
                           | (2w,Zr r) => Zfull_inst (p,SSE (PSRLW_imm (n2w (Zreg2num r),w2w imm)),strm4)
                           | (4w,Zr r) => Zfull_inst (p,SSE (PSRAW_imm (n2w (Zreg2num r),w2w imm)),strm4)
                           | (6w,Zr r) => Zfull_inst (p,SSE (PSLLW_imm (n2w (Zreg2num r),w2w imm)),strm4)
                           | (v8,Zr r) => Zdec_fail "Unsupported group 12 opcode: 0F 71")
                      else Zdec_fail "Unsupported group 12 opcode: 0F 71"
                    else Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v212))
                  else if b'7 then
                    if b'6 ∧ b'4 ∧ ¬b'3 ∧ b'2 ∧ b'1 ∧ ¬b'0 then
                      (let
                         (reg,rm,strm3) = readOpcodeModRM (REX,opc::strm2')
                       in
                         case p of
                           [] => Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v212))
                         | [102w] => Zfull_inst (p,SSE (MOVQ (rm_to_xmm_mem rm,xmm_reg reg)),strm3)
                         | 102w::v9::v10 => Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v212))
                         | v4::v3 => Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v212)))
                    else if ¬b'6 ∧ ¬b'4 then
                      (let
                         (imm,strm3) = immediate32 (opc::strm2')
                       in
                         Zfull_inst (p,Zjcc (num2Zcond (w2n (v2w [b'3; b'2; b'1; b'0])),imm),strm3))
                    else if ¬b'6 ∧ b'4 then
                      (let
                         (_,rm,strm3) = readModRM (REX,opc::strm2')
                       in
                         Zfull_inst (p,Zset (num2Zcond (w2n (v2w [b'3; b'2; b'1; b'0])),have_rex,rm),strm3))
                    else if b'6 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 then
                      (let
                         (reg,rm,strm3) = readModRM (REX,opc::strm2')
                       in
                         Zfull_inst (p,Zxadd (OpSize (have_rex,REX.W,v2w [b'0],op_size_override),rm,reg),strm3))
                    else if b'6 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ b'1 ∧ ¬b'0 then
                      (let
                         (reg,rm,strm3) = readOpcodeModRM (REX,opc::strm2');
                         (imm,strm4) = oimmediate8 strm3;
                         (a0,a2) = (num2sse_compare (w2n imm),rm_to_xmm_mem rm)
                       in
                         case p of
                           [] => Zfull_inst (p,SSE (CMPPS (a0,reg,a2)),strm4)
                         | [102w] => Zfull_inst (p,SSE (CMPPD (a0,reg,a2)),strm4)
                         | [243w] => Zfull_inst (p,SSE (CMPSS (a0,reg,a2)),strm4)
                         | [242w] => Zfull_inst (p,SSE (CMPSD (a0,reg,a2)),strm4)
                         | [v8] => Zfull_inst (p,SSE (CMPPS (a0,reg,a2)),strm4)
                         | v2::v6::v7 => Zfull_inst (p,SSE (CMPPS (a0,reg,a2)),strm4))
                    else Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v212))
                  else if ¬b'6 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0 then
                    (let
                       (reg,rm,strm3) = readOpcodeModRM (REX,opc::strm2');
                       (a0,a1) = (xmm_reg reg,rm_to_xmm_mem rm)
                     in
                       case p of
                         [] => Zfull_inst (p,SSE (MOVUP_D_S (F,a0,a1)),strm3)
                       | [102w] => Zfull_inst (p,SSE (MOVUP_D_S (T,a0,a1)),strm3)
                       | [242w] => Zfull_inst (p,SSE (MOVSD (a0,a1)),strm3)
                       | [243w] => Zfull_inst (p,SSE (MOVSS (a0,a1)),strm3)
                       | [v8] => Zfull_inst (p,SSE (MOVUP_D_S (F,a0,a1)),strm3)
                       | v2::v6::v7 => Zfull_inst (p,SSE (MOVUP_D_S (F,a0,a1)),strm3))
                  else if ¬b'6 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ b'0 then
                    (let
                       (reg,rm,strm3) = readOpcodeModRM (REX,opc::strm2');
                       (a0,a1) = (rm_to_xmm_mem rm,xmm_reg reg)
                     in
                       case p of
                         [] => Zfull_inst (p,SSE (MOVUP_D_S (F,a0,a1)),strm3)
                       | [102w] => Zfull_inst (p,SSE (MOVUP_D_S (T,a0,a1)),strm3)
                       | [242w] => Zfull_inst (p,SSE (MOVSD (a0,a1)),strm3)
                       | [243w] => Zfull_inst (p,SSE (MOVSS (a0,a1)),strm3)
                       | [v8] => Zfull_inst (p,SSE (MOVUP_D_S (F,a0,a1)),strm3)
                       | v2::v6::v7 => Zfull_inst (p,SSE (MOVUP_D_S (F,a0,a1)),strm3))
                  else if ¬b'6 ∧ b'4 ∧ b'3 ∧ b'2 ∧ b'1 ∧ b'0 then
                    (let (_,_1,strm3) = readOpcodeModRM (REX,opc::strm2') in Zfull_inst (p,Znop (LENGTH strm),strm3))
                  else if b'6 ∧ ¬b'4 then
                    (let
                       (reg,rm,strm3) = readModRM (REX,opc::strm2')
                     in
                       Zfull_inst
                         (p,
                          Zmov
                            (num2Zcond (w2n (v2w [b'3; b'2; b'1; b'0])),OpSize (T,REX.W,1w,op_size_override),
                             Zr_rm (reg,rm)),strm3))
                  else if b'6 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ b'0 then
                    (let
                       (reg,rm,strm3) = readOpcodeModRM (REX,opc::strm2');
                       a1 = rm_to_xmm_mem rm
                     in
                       case p of
                         [] => Zfull_inst (p,SSE (SQRTPS (reg,a1)),strm3)
                       | [102w] => Zfull_inst (p,SSE (SQRTPD (reg,a1)),strm3)
                       | [243w] => Zfull_inst (p,SSE (SQRTSS (reg,a1)),strm3)
                       | [242w] => Zfull_inst (p,SSE (SQRTSD (reg,a1)),strm3)
                       | [v8] => Zfull_inst (p,SSE (SQRTPS (reg,a1)),strm3)
                       | v2::v6::v7 => Zfull_inst (p,SSE (SQRTPS (reg,a1)),strm3))
                  else if b'6 ∧ b'4 ∧ ¬b'3 ∧ b'2 then
                    (let
                       (reg,rm,strm3) = readOpcodeModRM (REX,opc::strm2');
                       (a0,a2) = (num2sse_logic (w2n (v2w [b'1; b'0])),rm_to_xmm_mem rm)
                     in
                       case p of
                         [] => Zfull_inst (p,SSE (logic_PS (a0,reg,a2)),strm3)
                       | [102w] => Zfull_inst (p,SSE (logic_PD (a0,reg,a2)),strm3)
                       | 102w::v9::v10 => Zfull_inst (p,SSE (logic_PS (a0,reg,a2)),strm3)
                       | v4::v3 => Zfull_inst (p,SSE (logic_PS (a0,reg,a2)),strm3))
                  else if b'6 ∧ b'4 ∧ b'3 then
                    (let
                       (reg,rm,strm3) = readOpcodeModRM (REX,opc::strm2');
                       a1 = rm_to_xmm_mem rm
                     in
                       case (v2w [b'2; b'1; b'0],p) of
                         (0w,[]) => Zfull_inst (p,SSE (bin_PS (sse_add,reg,a1)),strm3)
                       | (1w,[]) => Zfull_inst (p,SSE (bin_PS (sse_mul,reg,a1)),strm3)
                       | (2w,[]) => Zfull_inst (p,SSE (CVTPS2PD (reg,a1)),strm3)
                       | (3w,[]) => Zfull_inst (p,SSE (CVTDQ2PS (reg,a1)),strm3)
                       | (4w,[]) => Zfull_inst (p,SSE (bin_PS (sse_sub,reg,a1)),strm3)
                       | (5w,[]) => Zfull_inst (p,SSE (bin_PS (sse_min,reg,a1)),strm3)
                       | (6w,[]) => Zfull_inst (p,SSE (bin_PS (sse_div,reg,a1)),strm3)
                       | (7w,[]) => Zfull_inst (p,SSE (bin_PS (sse_max,reg,a1)),strm3)
                       | (v20,[]) => ARB
                       | (0w,[102w]) => Zfull_inst (p,SSE (bin_PD (sse_add,reg,a1)),strm3)
                       | (0w,[243w]) => Zfull_inst (p,SSE (bin_SS (sse_add,reg,a1)),strm3)
                       | (0w,[242w]) => Zfull_inst (p,SSE (bin_SD (sse_add,reg,a1)),strm3)
                       | (0w,[v45]) => Zfull_inst (p,SSE (bin_PS (sse_add,reg,a1)),strm3)
                       | (0w,v18::v43::v44) => Zfull_inst (p,SSE (bin_PS (sse_add,reg,a1)),strm3)
                       | (1w,[102w]) => Zfull_inst (p,SSE (bin_PD (sse_mul,reg,a1)),strm3)
                       | (1w,[243w]) => Zfull_inst (p,SSE (bin_SS (sse_mul,reg,a1)),strm3)
                       | (1w,[242w]) => Zfull_inst (p,SSE (bin_SD (sse_mul,reg,a1)),strm3)
                       | (1w,[v54]) => Zfull_inst (p,SSE (bin_PS (sse_mul,reg,a1)),strm3)
                       | (1w,v18::v52::v53) => Zfull_inst (p,SSE (bin_PS (sse_mul,reg,a1)),strm3)
                       | (2w,[102w]) => Zfull_inst (p,SSE (CVTPD2PS (reg,a1)),strm3)
                       | (2w,[243w]) => Zfull_inst (p,SSE (CVTSS2SD (reg,a1)),strm3)
                       | (2w,[242w]) => Zfull_inst (p,SSE (CVTSD2SS (reg,a1)),strm3)
                       | (2w,[v63]) => Zfull_inst (p,SSE (CVTPS2PD (reg,a1)),strm3)
                       | (2w,v18::v61::v62) => Zfull_inst (p,SSE (CVTPS2PD (reg,a1)),strm3)
                       | (3w,[102w]) => Zfull_inst (p,SSE (CVTPS2DQ (F,reg,a1)),strm3)
                       | (3w,[243w]) => Zfull_inst (p,SSE (CVTPS2DQ (T,reg,a1)),strm3)
                       | (3w,[242w]) => Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v212))
                       | (3w,[v72]) => Zfull_inst (p,SSE (CVTDQ2PS (reg,a1)),strm3)
                       | (3w,v18::v70::v71) => Zfull_inst (p,SSE (CVTDQ2PS (reg,a1)),strm3)
                       | (4w,[102w]) => Zfull_inst (p,SSE (bin_PD (sse_sub,reg,a1)),strm3)
                       | (4w,[243w]) => Zfull_inst (p,SSE (bin_SS (sse_sub,reg,a1)),strm3)
                       | (4w,[242w]) => Zfull_inst (p,SSE (bin_SD (sse_sub,reg,a1)),strm3)
                       | (4w,[v81]) => Zfull_inst (p,SSE (bin_PS (sse_sub,reg,a1)),strm3)
                       | (4w,v18::v79::v80) => Zfull_inst (p,SSE (bin_PS (sse_sub,reg,a1)),strm3)
                       | (5w,[102w]) => Zfull_inst (p,SSE (bin_PD (sse_min,reg,a1)),strm3)
                       | (5w,[243w]) => Zfull_inst (p,SSE (bin_SS (sse_min,reg,a1)),strm3)
                       | (5w,[242w]) => Zfull_inst (p,SSE (bin_SD (sse_min,reg,a1)),strm3)
                       | (5w,[v90]) => Zfull_inst (p,SSE (bin_PS (sse_min,reg,a1)),strm3)
                       | (5w,v18::v88::v89) => Zfull_inst (p,SSE (bin_PS (sse_min,reg,a1)),strm3)
                       | (6w,[102w]) => Zfull_inst (p,SSE (bin_PD (sse_div,reg,a1)),strm3)
                       | (6w,[243w]) => Zfull_inst (p,SSE (bin_SS (sse_div,reg,a1)),strm3)
                       | (6w,[242w]) => Zfull_inst (p,SSE (bin_SD (sse_div,reg,a1)),strm3)
                       | (6w,[v99]) => Zfull_inst (p,SSE (bin_PS (sse_div,reg,a1)),strm3)
                       | (6w,v18::v97::v98) => Zfull_inst (p,SSE (bin_PS (sse_div,reg,a1)),strm3)
                       | (7w,[102w]) => Zfull_inst (p,SSE (bin_PD (sse_max,reg,a1)),strm3)
                       | (7w,[243w]) => Zfull_inst (p,SSE (bin_SS (sse_max,reg,a1)),strm3)
                       | (7w,[242w]) => Zfull_inst (p,SSE (bin_SD (sse_max,reg,a1)),strm3)
                       | (7w,[v108]) => Zfull_inst (p,SSE (bin_PS (sse_max,reg,a1)),strm3)
                       | (7w,v18::v106::v107) => Zfull_inst (p,SSE (bin_PS (sse_max,reg,a1)),strm3)
                       | (v31,v18::v19) => ARB)
                  else Zdec_fail (STRCAT "Unsupported opcode: 0F " (word_to_hex_string v212)))
             | ((F,F,opc'2,opc'1,F,T,T,T),v204::v205) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [F; F; opc'2; opc'1; F; T; T; T])))
             | ((F,F,opc'2,opc'1,opc'0,T,T,F),v204::v205) =>
               Zdec_fail (STRCAT "Unsupported opcode: " (word_to_hex_string (v2w [F; F; opc'2; opc'1; opc'0; T; T; F])))
             | ((F,F,opc'2,opc'1,opc'0,T,F,$var$(v'0')),strm2) =>
               (let
                  size = OpSize (have_rex,REX.W,v2w [$var$(v'0')],op_size_override);
                  (imm,strm3) = immediate (size,strm2)
                in
                  Zfull_inst
                    (p,Zbinop (num2Zbinop_name (w2n (v2w [opc'2; opc'1; opc'0])),size,Zrm_i (Zr RAX,imm)),strm3))
             | ((F,F,opc'2,opc'1,opc'0,F,x'0,v'0),strm2) =>
               (let
                  (reg,rm,strm3) = readModRM (REX,strm2)
                in
                  Zfull_inst
                    (p,
                     Zbinop
                       (num2Zbinop_name (w2n (v2w [opc'2; opc'1; opc'0])),
                        OpSize (have_rex,REX.W,v2w [v'0],op_size_override),
                        if v2w [x'0] = 0w then Zrm_r (rm,reg) else Zr_rm (reg,rm)),strm3))) -/
def x64_decode (strm : List (word (Fin 8))) : Zinst :=
  match readPrefixes strm with
  | none => Zinst.Zdec_fail (lit "Bad prefix")
  | some v11 =>
    match v11 with
    | (p, v47) =>
      match v47 with
      | (have_rex, v76) =>
        match v76 with
        | (REX, strm1) =>
          let prefixes := LIST_TO_SET p;
          let op_size_override := IN (n2w 102) prefixes;
          if IN (n2w 103) prefixes then Zinst.Zdec_fail (lit "address override prefix not supported")
          else
            match strm1 with
            | [] => Zinst.Zdec_fail (lit "No opcode")
            | «v#0» :: «v#1» =>
              match (boolify8 «v#0», «v#1») with
              | (v5, strm2) =>
                match v5 with
                | (v12, v13) =>
                  if v12 then
                    match v13 with
                    | (v14, v15) =>
                      if v14 then
                        match v15 with
                        | (v16, v17) =>
                          if v16 then
                            match v17 with
                            | (v21, v22) =>
                              if v21 then
                                match v22 with
                                | (v23, v24) =>
                                  if v23 then
                                    match v24 with
                                    | (v25, v26) =>
                                      if v25 then
                                        match v26 with
                                        | (v27, v28) =>
                                          if v27 then
                                            if v28 then
                                              let size := OpSize (have_rex, x64.REX.W REX, n2w 1, op_size_override);
                                              let (opcode, (rm, strm3)) := readOpcodeModRM (REX, strm2);
                                              if opcode = n2w 0 then
                                                Zinst.Zfull_inst
                                                  (p, instruction.Zmonop (Zmonop_name.Zinc, size, rm), strm3)
                                              else
                                                if opcode = n2w 1 then
                                                  Zinst.Zfull_inst
                                                    (p, instruction.Zmonop (Zmonop_name.Zdec, size, rm), strm3)
                                                else
                                                  if opcode = n2w 2 then
                                                    Zinst.Zfull_inst (p, instruction.Zcall (Zimm_rm.Zrm rm), strm3)
                                                  else
                                                    if opcode = n2w 4 then
                                                      Zinst.Zfull_inst (p, instruction.Zjmp rm, strm3)
                                                    else
                                                      if opcode = n2w 6 then
                                                        Zinst.Zfull_inst (p, instruction.Zpush (Zimm_rm.Zrm rm), strm3)
                                                      else Zinst.Zdec_fail (lit "Unsupported opcode: INC/DEC Group 5")
                                            else
                                              let (opcode, (rm, strm3)) := readOpcodeModRM (REX, strm2);
                                              if opcode = n2w 0 then
                                                Zinst.Zfull_inst
                                                  (p, instruction.Zmonop (Zmonop_name.Zinc, Zsize.Z8 have_rex, rm),
                                                    strm3)
                                              else
                                                if opcode = n2w 1 then
                                                  Zinst.Zfull_inst
                                                    (p, instruction.Zmonop (Zmonop_name.Zdec, Zsize.Z8 have_rex, rm),
                                                      strm3)
                                                else Zinst.Zdec_fail (lit "Unsupported opcode: INC/DEC Group 4")
                                          else
                                            Zinst.Zdec_fail
                                              (APPEND (lit "Unsupported opcode: ")
                                                (word_to_hex_string
                                                  (v2w [True, True, True, True, True, True, False, v28] :
                                                    word (Fin 8))))
                                      else
                                        match v26 with
                                        | (v29, v30) =>
                                          if v29 then
                                            Zinst.Zdec_fail
                                              (APPEND (lit "Unsupported opcode: ")
                                                (word_to_hex_string
                                                  (v2w [True, True, True, True, True, False, True, v30] :
                                                    word (Fin 8))))
                                          else
                                            if v30 then Zinst.Zfull_inst (p, instruction.Zstc, some strm2)
                                            else Zinst.Zfull_inst (p, instruction.Zclc, some strm2)
                                  else
                                    match v24 with
                                    | (v32, v33) =>
                                      if v32 then
                                        match v33 with
                                        | (v34, v'0'''''''''') =>
                                          if v34 then
                                            let size :=
                                              OpSize (have_rex, x64.REX.W REX, v2w [v'0''''''''''], op_size_override);
                                            let (opcode, (rm, strm3)) := readOpcodeModRM (REX, strm2);
                                            if opcode = n2w 0 then
                                              let (imm, strm4) := oimmediate (size, strm3);
                                              Zinst.Zfull_inst
                                                (p,
                                                  instruction.Zbinop
                                                    (Zbinop_name.Ztest, size, Zdest_src.Zrm_i (rm, imm)),
                                                  strm4)
                                            else
                                              if opcode = n2w 2 then
                                                Zinst.Zfull_inst
                                                  (p, instruction.Zmonop (Zmonop_name.Znot, size, rm), strm3)
                                              else
                                                if opcode = n2w 3 then
                                                  Zinst.Zfull_inst
                                                    (p, instruction.Zmonop (Zmonop_name.Zneg, size, rm), strm3)
                                                else
                                                  if opcode = n2w 4 then
                                                    Zinst.Zfull_inst (p, instruction.Zmul (size, rm), strm3)
                                                  else
                                                    if opcode = n2w 5 then
                                                      Zinst.Zfull_inst (p, instruction.Zimul (size, rm), strm3)
                                                    else
                                                      if opcode = n2w 6 then
                                                        Zinst.Zfull_inst (p, instruction.Zdiv (size, rm), strm3)
                                                      else
                                                        if opcode = n2w 7 then
                                                          Zinst.Zfull_inst (p, instruction.Zidiv (size, rm), strm3)
                                                        else Zinst.Zdec_fail (lit "Unsupported opcode: Unary Group 3")
                                          else
                                            if v'0'''''''''' then Zinst.Zfull_inst (p, instruction.Zcmc, some strm2)
                                            else
                                              Zinst.Zdec_fail
                                                (APPEND (lit "Unsupported opcode: ")
                                                  (word_to_hex_string
                                                    (v2w [True, True, True, True, False, True, False, False] :
                                                      word (Fin 8))))
                                      else
                                        match v33 with
                                        | (v36, v37) =>
                                          Zinst.Zdec_fail
                                            (APPEND (lit "Unsupported opcode: ")
                                              (word_to_hex_string
                                                (v2w [True, True, True, True, False, False, v36, v37] : word (Fin 8))))
                              else
                                match v22 with
                                | (v38, v39) =>
                                  if v38 then
                                    match v39 with
                                    | (v40, v41) =>
                                      if v40 then
                                        match v41 with
                                        | (v42, v46) =>
                                          Zinst.Zdec_fail
                                            (APPEND (lit "Unsupported opcode: ")
                                              (word_to_hex_string
                                                (v2w [True, True, True, False, True, True, v42, v46] : word (Fin 8))))
                                      else
                                        match v41 with
                                        | (b'0'''', v48) =>
                                          if v48 then
                                            let (imm, strm3) :=
                                              if (v2w [b'0''''] : word (Fin 1)) = n2w 0 then immediate32 strm2
                                              else immediate8 strm2;
                                            Zinst.Zfull_inst (p, instruction.Zjcc (Zcond.Z_ALWAYS, imm), strm3)
                                          else
                                            if b'0'''' then
                                              Zinst.Zdec_fail
                                                (APPEND (lit "Unsupported opcode: ")
                                                  (word_to_hex_string
                                                    (v2w [True, True, True, False, True, False, True, False] :
                                                      word (Fin 8))))
                                            else
                                              let (imm, strm3) := immediate32 strm2;
                                              Zinst.Zfull_inst (p, instruction.Zcall (Zimm_rm.Zimm imm), strm3)
                                  else
                                    match v39 with
                                    | (v49, v50) =>
                                      if v49 then
                                        match v50 with
                                        | (v51, v55) =>
                                          Zinst.Zdec_fail
                                            (APPEND (lit "Unsupported opcode: ")
                                              (word_to_hex_string
                                                (v2w [True, True, True, False, False, True, v51, v55] : word (Fin 8))))
                                      else
                                        match v50 with
                                        | (v56, b'0''') =>
                                          if v56 then
                                            if b'0''' then
                                              Zinst.Zdec_fail
                                                (APPEND (lit "Unsupported opcode: ")
                                                  (word_to_hex_string
                                                    (v2w [True, True, True, False, False, False, True, True] :
                                                      word (Fin 8))))
                                            else
                                              let (imm, strm3) := immediate8 strm2;
                                              Zinst.Zfull_inst (p, instruction.Zloop (Zcond.Z_ALWAYS, imm), strm3)
                                          else
                                            let (imm, strm3) := immediate8 strm2;
                                            Zinst.Zfull_inst
                                              (p,
                                                instruction.Zloop
                                                  (if (v2w [b'0'''] : word (Fin 1)) = n2w 0 then Zcond.Z_NE
                                                    else Zcond.Z_E,
                                                    imm),
                                                strm3)
                          else
                            match v17 with
                            | (v58, v59) =>
                              if v58 then
                                match v59 with
                                | (v60, v64) =>
                                  if v60 then
                                    match v64 with
                                    | (v65, v66) =>
                                      match v66 with
                                      | (v67, v68) =>
                                        Zinst.Zdec_fail
                                          (APPEND (lit "Unsupported opcode: ")
                                            (word_to_hex_string
                                              (v2w [True, True, False, True, True, v65, v67, v68] : word (Fin 8))))
                                  else
                                    match v64 with
                                    | (v69, v73) =>
                                      if v69 then
                                        match v73 with
                                        | (v74, v75) =>
                                          Zinst.Zdec_fail
                                            (APPEND (lit "Unsupported opcode: ")
                                              (word_to_hex_string
                                                (v2w [True, True, False, True, False, True, v74, v75] : word (Fin 8))))
                                      else
                                        match v73 with
                                        | (b'0'', v'0''''''''') =>
                                          let (opcode, (rm, strm3)) := readOpcodeModRM (REX, strm2);
                                          if opcode = n2w 6 then
                                            Zinst.Zdec_fail (lit "Unsupported opcode: Shift Group 2")
                                          else
                                            Zinst.Zfull_inst
                                              (p,
                                                instruction.Zbinop
                                                  (num2Zbinop_name (w2n opcode + (8 : Nat)),
                                                    OpSize
                                                      (have_rex, x64.REX.W REX, v2w [v'0'''''''''], op_size_override),
                                                    if (v2w [b'0''] : word (Fin 1)) = n2w 0 then
                                                      Zdest_src.Zrm_i (rm, n2w 1)
                                                    else Zdest_src.Zrm_r (rm, Zreg.RCX)),
                                                strm3)
                              else
                                match v59 with
                                | (v78, v82) =>
                                  if v78 then
                                    match v82 with
                                    | (v83, v84) =>
                                      if v83 then
                                        match v84 with
                                        | (v85, v86) =>
                                          Zinst.Zdec_fail
                                            (APPEND (lit "Unsupported opcode: ")
                                              (word_to_hex_string
                                                (v2w [True, True, False, False, True, True, v85, v86] : word (Fin 8))))
                                      else
                                        match v84 with
                                        | (v87, v91) =>
                                          if v87 then
                                            Zinst.Zdec_fail
                                              (APPEND (lit "Unsupported opcode: ")
                                                (word_to_hex_string
                                                  (v2w [True, True, False, False, True, False, True, v91] :
                                                    word (Fin 8))))
                                          else
                                            if v91 then Zinst.Zfull_inst (p, instruction.Zleave, some strm2)
                                            else
                                              Zinst.Zdec_fail
                                                (APPEND (lit "Unsupported opcode: ")
                                                  (word_to_hex_string
                                                    (v2w [True, True, False, False, True, False, False, False] :
                                                      word (Fin 8))))
                                  else
                                    match v82 with
                                    | (v92, v93) =>
                                      if v92 then
                                        match v93 with
                                        | (v94, v'0'''''''') =>
                                          if v94 then
                                            let size :=
                                              OpSize (have_rex, x64.REX.W REX, v2w [v'0''''''''], op_size_override);
                                            let (opcode, (rm, strm3)) := readOpcodeModRM (REX, strm2);
                                            let (imm, strm4) := oimmediate (size, strm3);
                                            if opcode = n2w 0 then
                                              Zinst.Zfull_inst
                                                (p, instruction.Zmov (Zcond.Z_ALWAYS, size, Zdest_src.Zrm_i (rm, imm)),
                                                  strm4)
                                            else Zinst.Zdec_fail (lit "Unsupported opcode: Group 11")
                                          else
                                            Zinst.Zdec_fail
                                              (APPEND (lit "Unsupported opcode: ")
                                                (word_to_hex_string
                                                  (v2w [True, True, False, False, False, True, False, v'0''''''''] :
                                                    word (Fin 8))))
                                      else
                                        match v93 with
                                        | (v96, v'0''''''') =>
                                          if v96 then
                                            if (v2w [v'0'''''''] : word (Fin 1)) = n2w 0 then
                                              let (imm, strm3) := immediate16 strm2;
                                              Zinst.Zfull_inst (p, instruction.Zret imm, strm3)
                                            else Zinst.Zfull_inst (p, instruction.Zret (n2w 0), some strm2)
                                          else
                                            let (opcode, (rm, strm3)) := readOpcodeModRM (REX, strm2);
                                            let (imm, strm4) := oimmediate8 strm3;
                                            if opcode = n2w 6 then
                                              Zinst.Zdec_fail (lit "Unsupported opcode: Shift Group 2")
                                            else
                                              Zinst.Zfull_inst
                                                (p,
                                                  instruction.Zbinop
                                                    (num2Zbinop_name (w2n opcode + (8 : Nat)),
                                                      OpSize
                                                        (have_rex, x64.REX.W REX, v2w [v'0'''''''], op_size_override),
                                                      Zdest_src.Zrm_i (rm, imm)),
                                                  strm4)
                      else
                        match v15 with
                        | (v101, v102) =>
                          if v101 then
                            match v102 with
                            | (v103, v104) =>
                              if v103 then
                                match v104 with
                                | (v'0'''''', v109) =>
                                  match v109 with
                                  | (r'2'', v111) =>
                                    match v111 with
                                    | (r'1'', r'0'') =>
                                      let size := OpSize (have_rex, x64.REX.W REX, v2w [v'0''''''], op_size_override);
                                      let (imm, strm3) := full_immediate (size, strm2);
                                      Zinst.Zfull_inst
                                        (p,
                                          instruction.Zmov
                                            (Zcond.Z_ALWAYS, size,
                                              Zdest_src.Zrm_i
                                                (Zrm.Zr (RexReg (x64.REX.B REX, v2w [r'2'', r'1'', r'0''])), imm)),
                                          strm3)
                              else
                                match v104 with
                                | (v114, v115) =>
                                  if v114 then
                                    match v115 with
                                    | (v116, v117) =>
                                      if v116 then
                                        match v117 with
                                        | (v118, v119) =>
                                          Zinst.Zdec_fail
                                            (APPEND (lit "Unsupported opcode: ")
                                              (word_to_hex_string
                                                (v2w [True, False, True, False, True, True, v118, v119] :
                                                  word (Fin 8))))
                                      else
                                        match v117 with
                                        | (v120, v'0''''') =>
                                          if v120 then
                                            Zinst.Zdec_fail
                                              (APPEND (lit "Unsupported opcode: ")
                                                (word_to_hex_string
                                                  (v2w [True, False, True, False, True, False, True, v'0'''''] :
                                                    word (Fin 8))))
                                          else
                                            let size := OpSize (True, x64.REX.W REX, v2w [v'0'''''], op_size_override);
                                            let (imm, strm3) := immediate (size, strm2);
                                            Zinst.Zfull_inst
                                              (p,
                                                instruction.Zbinop
                                                  (Zbinop_name.Ztest, size, Zdest_src.Zrm_i (Zrm.Zr Zreg.RAX, imm)),
                                                strm3)
                                  else
                                    match v115 with
                                    | (v122, v123) =>
                                      match v123 with
                                      | (v124, v125) =>
                                        Zinst.Zdec_fail
                                          (APPEND (lit "Unsupported opcode: ")
                                            (word_to_hex_string
                                              (v2w [True, False, True, False, False, v122, v124, v125] : word (Fin 8))))
                          else
                            match v102 with
                            | (v126, v127) =>
                              if v126 then
                                match v127 with
                                | (v128, v129) =>
                                  if v128 then
                                    match v129 with
                                    | (v130, v131) =>
                                      match v131 with
                                      | (v132, v133) =>
                                        Zinst.Zdec_fail
                                          (APPEND (lit "Unsupported opcode: ")
                                            (word_to_hex_string
                                              (v2w [True, False, False, True, True, v130, v132, v133] : word (Fin 8))))
                                  else
                                    match v129 with
                                    | (r'2', v135) =>
                                      match v135 with
                                      | (r'1', r'0') =>
                                        let reg := RexReg (x64.REX.B REX, v2w [r'2', r'1', r'0']);
                                        if reg = Zreg.RAX then
                                          Zinst.Zfull_inst (p, instruction.Znop (LENGTH strm), some strm2)
                                        else
                                          Zinst.Zfull_inst
                                            (p,
                                              instruction.Zxchg
                                                (OpSize (True, x64.REX.W REX, n2w 1, op_size_override), Zrm.Zr Zreg.RAX,
                                                  reg),
                                              some strm2)
                              else
                                match v127 with
                                | (v138, v139) =>
                                  if v138 then
                                    match v139 with
                                    | (v140, v141) =>
                                      if v140 then
                                        match v141 with
                                        | (v142, v143) =>
                                          if v142 then
                                            if v143 then
                                              let (opcode, (rm, strm3)) := readOpcodeModRM (REX, strm2);
                                              if opcode = n2w 0 then Zinst.Zfull_inst (p, instruction.Zpop rm, strm3)
                                              else Zinst.Zdec_fail (lit "Unsupported opcode: Group 1a")
                                            else
                                              Zinst.Zdec_fail
                                                (APPEND (lit "Unsupported opcode: ")
                                                  (word_to_hex_string
                                                    (v2w [True, False, False, False, True, True, True, False] :
                                                      word (Fin 8))))
                                          else
                                            if v143 then
                                              let (reg, (rm, strm3)) := readModRM (REX, strm2);
                                              if isZm rm then
                                                Zinst.Zfull_inst
                                                  (p,
                                                    instruction.Zlea
                                                      (OpSize (True, x64.REX.W REX, n2w 1, op_size_override),
                                                        Zdest_src.Zr_rm (reg, rm)),
                                                    strm3)
                                              else Zinst.Zdec_fail (lit "LEA with register argument")
                                            else
                                              Zinst.Zdec_fail
                                                (APPEND (lit "Unsupported opcode: ")
                                                  (word_to_hex_string
                                                    (v2w [True, False, False, False, True, True, False, False] :
                                                      word (Fin 8))))
                                      else
                                        match v141 with
                                        | (x'0', v'0'''') =>
                                          let (reg, (rm, strm3)) := readModRM (REX, strm2);
                                          Zinst.Zfull_inst
                                            (p,
                                              instruction.Zmov
                                                (Zcond.Z_ALWAYS,
                                                  OpSize (have_rex, x64.REX.W REX, v2w [v'0''''], op_size_override),
                                                  if (v2w [x'0'] : word (Fin 1)) = n2w 0 then Zdest_src.Zrm_r (rm, reg)
                                                  else Zdest_src.Zr_rm (reg, rm)),
                                              strm3)
                                  else
                                    match v139 with
                                    | (v146, v147) =>
                                      if v146 then
                                        match v147 with
                                        | (v148, v'0''') =>
                                          if v148 then
                                            let (reg, (rm, strm3)) := readModRM (REX, strm2);
                                            Zinst.Zfull_inst
                                              (p,
                                                instruction.Zxchg
                                                  (OpSize (have_rex, x64.REX.W REX, v2w [v'0'''], op_size_override), rm,
                                                    reg),
                                                strm3)
                                          else
                                            let (reg, (rm, strm3)) := readModRM (REX, strm2);
                                            Zinst.Zfull_inst
                                              (p,
                                                instruction.Zbinop
                                                  (Zbinop_name.Ztest,
                                                    OpSize (have_rex, x64.REX.W REX, v2w [v'0'''], op_size_override),
                                                    Zdest_src.Zrm_r (rm, reg)),
                                                strm3)
                                      else
                                        match v147 with
                                        | (v150, v'0'') =>
                                          if v150 then
                                            if v'0'' then
                                              let (opcode, (rm, strm3)) := readOpcodeModRM (REX, strm2);
                                              let (imm, strm4) := oimmediate8 strm3;
                                              Zinst.Zfull_inst
                                                (p,
                                                  instruction.Zbinop
                                                    (num2Zbinop_name (w2n opcode),
                                                      OpSize (False, x64.REX.W REX, n2w 1, op_size_override),
                                                      Zdest_src.Zrm_i (rm, imm)),
                                                  strm4)
                                            else
                                              Zinst.Zdec_fail
                                                (APPEND (lit "Unsupported opcode: ")
                                                  (word_to_hex_string
                                                    (v2w [True, False, False, False, False, False, True, False] :
                                                      word (Fin 8))))
                                          else
                                            let size := OpSize (have_rex, x64.REX.W REX, v2w [v'0''], op_size_override);
                                            let (opcode, (rm, strm3)) := readOpcodeModRM (REX, strm2);
                                            let (imm, strm4) := oimmediate (size, strm3);
                                            Zinst.Zfull_inst
                                              (p,
                                                instruction.Zbinop
                                                  (num2Zbinop_name (w2n opcode), size, Zdest_src.Zrm_i (rm, imm)),
                                                strm4)
                  else
                    match v13 with
                    | (v152, v153) =>
                      if v152 then
                        match v153 with
                        | (v154, v155) =>
                          if v154 then
                            match v155 with
                            | (v156, v157) =>
                              if v156 then
                                match v157 with
                                | (c'3, v159) =>
                                  match v159 with
                                  | (c'2, v161) =>
                                    match v161 with
                                    | (c'1, c'0) =>
                                      let (imm, strm3) := immediate8 strm2;
                                      Zinst.Zfull_inst
                                        (p,
                                          instruction.Zjcc
                                            (num2Zcond (w2n (v2w [c'3, c'2, c'1, c'0] : word (Fin 4))), imm),
                                          strm3)
                              else
                                match v157 with
                                | (v164, v165) =>
                                  if v164 then
                                    match v165 with
                                    | (v166, v167) =>
                                      if v166 then
                                        match v167 with
                                        | (v168, v169) =>
                                          Zinst.Zdec_fail
                                            (APPEND (lit "Unsupported opcode: ")
                                              (word_to_hex_string
                                                (v2w [False, True, True, False, True, True, v168, v169] :
                                                  word (Fin 8))))
                                      else
                                        match v167 with
                                        | (b'0', v171) =>
                                          if v171 then
                                            let (reg, (rm, strm3)) := readModRM (REX, strm2);
                                            match strm3 with
                                            | none => Zinst.Zdec_fail (lit "not enough bytes")
                                            | some s =>
                                              let (imm, strm4) :=
                                                if (v2w [b'0'] : word (Fin 1)) = n2w 1 then immediate8 s
                                                else immediate32 s;
                                              Zinst.Zfull_inst
                                                (p,
                                                  instruction.Zimul3
                                                    (OpSize (have_rex, x64.REX.W REX, n2w 1, op_size_override), reg, rm,
                                                      imm),
                                                  strm4)
                                          else
                                            let (imm, strm3) :=
                                              if (v2w [b'0'] : word (Fin 1)) = n2w 1 then immediate8 strm2
                                              else immediate32 strm2;
                                            Zinst.Zfull_inst (p, instruction.Zpush (Zimm_rm.Zimm imm), strm3)
                                  else
                                    match v165 with
                                    | (v172, v173) =>
                                      if v172 then
                                        match v173 with
                                        | (v174, v175) =>
                                          Zinst.Zdec_fail
                                            (APPEND (lit "Unsupported opcode: ")
                                              (word_to_hex_string
                                                (v2w [False, True, True, False, False, True, v174, v175] :
                                                  word (Fin 8))))
                                      else
                                        match v173 with
                                        | (v176, v177) =>
                                          if v176 then
                                            if v177 then
                                              let (reg, (rm, strm3)) := readModRM (REX, strm2);
                                              Zinst.Zfull_inst
                                                (p,
                                                  instruction.Zmovsx (Zsize.Z32, Zdest_src.Zr_rm (reg, rm), Zsize.Z64),
                                                  strm3)
                                            else
                                              Zinst.Zdec_fail
                                                (APPEND (lit "Unsupported opcode: ")
                                                  (word_to_hex_string
                                                    (v2w [False, True, True, False, False, False, True, False] :
                                                      word (Fin 8))))
                                          else
                                            Zinst.Zdec_fail
                                              (APPEND (lit "Unsupported opcode: ")
                                                (word_to_hex_string
                                                  (v2w [False, True, True, False, False, False, False, v177] :
                                                    word (Fin 8))))
                          else
                            match v155 with
                            | (v178, v179) =>
                              if v178 then
                                match v179 with
                                | (b'0, v181) =>
                                  match v181 with
                                  | (r'2, v183) =>
                                    match v183 with
                                    | (r'1, r'0) =>
                                      let reg :=
                                        Zrm.Zr
                                          (num2Zreg
                                            (w2n
                                              (word_concat (v2w [x64.REX.B REX] : word (Fin 1))
                                                  (v2w [r'2, r'1, r'0] : word (Fin 3)) :
                                                word (Fin 4))));
                                      Zinst.Zfull_inst
                                        (p,
                                          if (v2w [b'0] : word (Fin 1)) = n2w 0 then instruction.Zpush (Zimm_rm.Zrm reg)
                                          else instruction.Zpop reg,
                                          some strm2)
                              else
                                match v179 with
                                | (v186, v187) =>
                                  match v187 with
                                  | (v188, v189) =>
                                    match v189 with
                                    | (v190, v191) =>
                                      Zinst.Zdec_fail
                                        (APPEND (lit "Unsupported opcode: ")
                                          (word_to_hex_string
                                            (v2w [False, True, False, False, v186, v188, v190, v191] : word (Fin 8))))
                      else
                        match v153 with
                        | (opc'2, v193) =>
                          match v193 with
                          | (opc'1, v195) =>
                            match v195 with
                            | (opc'0, v197) =>
                              match v197 with
                              | (v198, v199) =>
                                if v198 then
                                  match v199 with
                                  | (v200, v'0') =>
                                    if v200 then
                                      match strm2 with
                                      | [] =>
                                        Zinst.Zdec_fail
                                          (APPEND (lit "Unsupported opcode: ")
                                            (word_to_hex_string
                                              (v2w [False, False, opc'2, opc'1, opc'0, True, True, v'0'] :
                                                word (Fin 8))))
                                      | v204 :: v205 =>
                                        if v'0' then
                                          if opc'0 then
                                            if opc'1 then
                                              Zinst.Zdec_fail
                                                (APPEND (lit "Unsupported opcode: ")
                                                  (word_to_hex_string
                                                    (v2w [False, False, opc'2, True, True, True, True, True] :
                                                      word (Fin 8))))
                                            else
                                              if opc'2 then
                                                Zinst.Zdec_fail
                                                  (APPEND (lit "Unsupported opcode: ")
                                                    (word_to_hex_string
                                                      (v2w [False, False, True, False, True, True, True, True] :
                                                        word (Fin 8))))
                                              else
                                                match v205 with
                                                | [] =>
                                                  (let (b'7, (b'6, (b'5, (b'4, (b'3, (b'2, (b'1, b'0))))))) :=
                                                    boolify8 v204;
                                                  if b'5 then
                                                    if b'7 then
                                                      if ¬b'6 ∧ ¬b'2 ∧ b'1 ∧ b'0 then
                                                        let (reg, (rm, strm3)) := readModRM (REX, []);
                                                        Zinst.Zfull_inst
                                                          (p,
                                                            instruction.Zbit_test
                                                              (num2Zbit_test_name (w2n (v2w [b'4, b'3] : word (Fin 2))),
                                                                OpSize
                                                                  (have_rex, x64.REX.W REX, n2w 1, op_size_override),
                                                                Zdest_src.Zrm_r (rm, reg)),
                                                            strm3)
                                                      else
                                                        if ¬b'6 ∧ b'4 ∧ b'3 ∧ ¬b'2 ∧ b'1 ∧ ¬b'0 then
                                                          let (opcode, (rm, strm3)) := readOpcodeModRM (REX, []);
                                                          let (imm, strm4) := oimmediate8 strm3;
                                                          match boolify3 opcode with
                                                          | (v, v1) =>
                                                            if v then
                                                              match v1 with
                                                              | (x'1, x'0) =>
                                                                Zinst.Zfull_inst
                                                                  (p,
                                                                    instruction.Zbit_test
                                                                      (num2Zbit_test_name
                                                                          (w2n (v2w [x'1, x'0] : word (Fin 2))),
                                                                        OpSize
                                                                          (have_rex, x64.REX.W REX, n2w 1,
                                                                            op_size_override),
                                                                        Zdest_src.Zrm_i (rm, imm)),
                                                                    strm4)
                                                            else Zinst.Zdec_fail (lit "Unsupported opcode: Group 8")
                                                        else
                                                          if ¬b'6 ∧ ¬b'4 ∧ b'3 ∧ b'2 ∧ b'1 ∧ b'0 then
                                                            let (reg, (rm, strm3)) := readModRM (REX, []);
                                                            Zinst.Zfull_inst
                                                              (p,
                                                                instruction.Zimul2
                                                                  (OpSize
                                                                      (have_rex, x64.REX.W REX, n2w 1,
                                                                        op_size_override),
                                                                    reg, rm),
                                                                strm3)
                                                          else
                                                            if ¬b'6 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 then
                                                              let (reg, (rm, strm3)) := readModRM (REX, []);
                                                              Zinst.Zfull_inst
                                                                (p,
                                                                  instruction.Zcmpxchg
                                                                    (OpSize
                                                                        (have_rex, x64.REX.W REX, v2w [b'0],
                                                                          op_size_override),
                                                                      rm, reg),
                                                                  strm3)
                                                            else
                                                              if ¬b'6 ∧ b'4 ∧ b'2 ∧ b'1 then
                                                                let (reg, (rm, strm3)) := readModRM (REX, []);
                                                                let (arg0, (arg1, arg2)) :=
                                                                  (if (v2w [b'0] : word (Fin 1)) = n2w 1 then Zsize.Z16
                                                                    else Zsize.Z8 have_rex,
                                                                    Zdest_src.Zr_rm (reg, rm),
                                                                    OpSize
                                                                      (have_rex, x64.REX.W REX, n2w 1,
                                                                        op_size_override));
                                                                Zinst.Zfull_inst
                                                                  (p,
                                                                    if (v2w [b'3] : word (Fin 1)) = n2w 1 then
                                                                      instruction.Zmovsx (arg0, arg1, arg2)
                                                                    else instruction.Zmovzx (arg0, arg1, arg2),
                                                                    strm3)
                                                              else
                                                                if b'6 ∧ ¬b'4 ∧ ¬b'3 ∧ b'2 ∧ b'1 ∧ ¬b'0 then
                                                                  let (reg, (rm, strm3)) := readOpcodeModRM (REX, []);
                                                                  let a1 := rm_to_xmm_mem rm;
                                                                  match p with
                                                                  | [] =>
                                                                    Zinst.Zdec_fail
                                                                      (APPEND (lit "Unsupported opcode: ")
                                                                        (word_to_hex_string v204))
                                                                  | v2 :: v3 =>
                                                                    match v3 with
                                                                    | [] =>
                                                                      if v2 = n2w 102 then
                                                                        Zinst.Zfull_inst
                                                                          (p,
                                                                            instruction.SSE
                                                                              (SSE.CVTPD2DQ (True, reg, a1)),
                                                                            strm3)
                                                                      else
                                                                        if v2 = n2w 243 then
                                                                          Zinst.Zfull_inst
                                                                            (p,
                                                                              instruction.SSE (SSE.CVTDQ2PD (reg, a1)),
                                                                              strm3)
                                                                        else
                                                                          if v2 = n2w 242 then
                                                                            Zinst.Zfull_inst
                                                                              (p,
                                                                                instruction.SSE
                                                                                  (SSE.CVTPD2DQ (False, reg, a1)),
                                                                                strm3)
                                                                          else
                                                                            Zinst.Zdec_fail
                                                                              (APPEND (lit "Unsupported opcode: ")
                                                                                (word_to_hex_string v204))
                                                                    | _ :: _ =>
                                                                      Zinst.Zdec_fail
                                                                        (APPEND (lit "Unsupported opcode: ")
                                                                          (word_to_hex_string v204))
                                                                else
                                                                  Zinst.Zdec_fail
                                                                    (APPEND (lit "Unsupported opcode: 0F ")
                                                                      (word_to_hex_string v204))
                                                    else
                                                      if b'1 then
                                                        if ¬b'6 ∧ ¬b'4 ∧ b'3 ∧ ¬b'2 ∧ ¬b'0 then
                                                          let (reg, (rm, strm3)) := readOpcodeModRM (REX, []);
                                                          let a0 := x64.REX.W REX;
                                                          match p with
                                                          | [] =>
                                                            Zinst.Zdec_fail
                                                              (APPEND (lit "Unsupported opcode: 0F ")
                                                                (word_to_hex_string v204))
                                                          | v2 :: v3 =>
                                                            match v3 with
                                                            | [] =>
                                                              if v2 = n2w 243 then
                                                                Zinst.Zfull_inst
                                                                  (p, instruction.SSE (SSE.CVTSI2SS (a0, reg, rm)),
                                                                    strm3)
                                                              else
                                                                if v2 = n2w 242 then
                                                                  Zinst.Zfull_inst
                                                                    (p, instruction.SSE (SSE.CVTSI2SD (a0, reg, rm)),
                                                                      strm3)
                                                                else
                                                                  Zinst.Zdec_fail
                                                                    (APPEND (lit "Unsupported opcode: 0F ")
                                                                      (word_to_hex_string v204))
                                                            | _ :: _ =>
                                                              Zinst.Zdec_fail
                                                                (APPEND (lit "Unsupported opcode: 0F ")
                                                                  (word_to_hex_string v204))
                                                        else
                                                          if ¬b'6 ∧ ¬b'4 ∧ b'3 ∧ b'2 ∧ b'0 then
                                                            let (reg, (rm, strm3)) := readOpcodeModRM (REX, []);
                                                            let a1 := rm_to_xmm_mem rm;
                                                            match p with
                                                            | [] =>
                                                              Zinst.Zfull_inst
                                                                (p, instruction.SSE (SSE.COMISS (reg, a1)), strm3)
                                                            | v2 :: v3 =>
                                                              if v2 = n2w 102 then
                                                                match v3 with
                                                                | [] =>
                                                                  Zinst.Zfull_inst
                                                                    (p, instruction.SSE (SSE.COMISD (reg, a1)), strm3)
                                                                | _ :: _ =>
                                                                  Zinst.Zfull_inst
                                                                    (p, instruction.SSE (SSE.COMISS (reg, a1)), strm3)
                                                              else
                                                                Zinst.Zfull_inst
                                                                  (p, instruction.SSE (SSE.COMISS (reg, a1)), strm3)
                                                          else
                                                            if b'6 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'0 then
                                                              if p = [n2w 102] then
                                                                let (opcode, (rm, strm3)) := readOpcodeModRM (REX, []);
                                                                let (imm, strm4) := oimmediate8 strm3;
                                                                match (opcode, rm) with
                                                                | (v2, v3) =>
                                                                  match v3 with
                                                                  | .Zm _ =>
                                                                    Zinst.Zdec_fail
                                                                      (lit "Unsupported group 13 opcode: 0F 72")
                                                                  | .Zr r =>
                                                                    if v2 = n2w 2 then
                                                                      Zinst.Zfull_inst
                                                                        (p,
                                                                          instruction.SSE
                                                                            (SSE.PSRLD_imm (n2w (Zreg2num r), w2w imm)),
                                                                          strm4)
                                                                    else
                                                                      if v2 = n2w 4 then
                                                                        Zinst.Zfull_inst
                                                                          (p,
                                                                            instruction.SSE
                                                                              (SSE.PSRAD_imm
                                                                                (n2w (Zreg2num r), w2w imm)),
                                                                            strm4)
                                                                      else
                                                                        if v2 = n2w 6 then
                                                                          Zinst.Zfull_inst
                                                                            (p,
                                                                              instruction.SSE
                                                                                (SSE.PSLLD_imm
                                                                                  (n2w (Zreg2num r), w2w imm)),
                                                                              strm4)
                                                                        else
                                                                          Zinst.Zdec_fail
                                                                            (lit "Unsupported group 13 opcode: 0F 72")
                                                              else
                                                                Zinst.Zdec_fail
                                                                  (lit "Unsupported group 13 opcode: 0F 71")
                                                            else
                                                              if b'6 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ b'0 then
                                                                if p = [n2w 102] then
                                                                  let (opcode, (rm, strm3)) :=
                                                                    readOpcodeModRM (REX, []);
                                                                  let (imm, strm4) := oimmediate8 strm3;
                                                                  match (opcode, rm) with
                                                                  | (v2, v3) =>
                                                                    match v3 with
                                                                    | .Zm _ =>
                                                                      Zinst.Zdec_fail
                                                                        (lit "Unsupported group 14 opcode: 0F 73")
                                                                    | .Zr r =>
                                                                      if v2 = n2w 2 then
                                                                        Zinst.Zfull_inst
                                                                          (p,
                                                                            instruction.SSE
                                                                              (SSE.PSRLQ_imm
                                                                                (n2w (Zreg2num r), w2w imm)),
                                                                            strm4)
                                                                      else
                                                                        if v2 = n2w 3 then
                                                                          Zinst.Zfull_inst
                                                                            (p,
                                                                              instruction.SSE
                                                                                (SSE.PSRLDQ
                                                                                  (n2w (Zreg2num r), w2w imm)),
                                                                              strm4)
                                                                        else
                                                                          if v2 = n2w 6 then
                                                                            Zinst.Zfull_inst
                                                                              (p,
                                                                                instruction.SSE
                                                                                  (SSE.PSLLQ_imm
                                                                                    (n2w (Zreg2num r), w2w imm)),
                                                                                strm4)
                                                                          else
                                                                            if v2 = n2w 7 then
                                                                              Zinst.Zfull_inst
                                                                                (p,
                                                                                  instruction.SSE
                                                                                    (SSE.PSLLDQ
                                                                                      (n2w (Zreg2num r), w2w imm)),
                                                                                  strm4)
                                                                            else
                                                                              Zinst.Zdec_fail
                                                                                (lit
                                                                                  "Unsupported group 14 opcode: 0F 73")
                                                                else
                                                                  Zinst.Zdec_fail
                                                                    (lit "Unsupported group 14 opcode: 0F 71")
                                                              else
                                                                if b'6 ∧ b'3 ∧ b'2 ∧ ¬b'0 then
                                                                  let b := (v2w [b'4] : word (Fin 1));
                                                                  let (reg, (rm, strm3)) := readOpcodeModRM (REX, []);
                                                                  match p with
                                                                  | [] =>
                                                                    Zinst.Zdec_fail
                                                                      (APPEND (lit "Unsupported opcode: 0F ")
                                                                        (word_to_hex_string v204))
                                                                  | v2 :: v3 =>
                                                                    match v3 with
                                                                    | [] =>
                                                                      if v2 = n2w 102 then
                                                                        Zinst.Zfull_inst
                                                                          (p,
                                                                            instruction.SSE
                                                                              (SSE.MOV_D_Q
                                                                                (¬¬b = n2w 0, x64.REX.W REX, reg, rm)),
                                                                            strm3)
                                                                      else
                                                                        if v2 = n2w 243 then
                                                                          if b = n2w 1 then
                                                                            Zinst.Zfull_inst
                                                                              (p,
                                                                                instruction.SSE
                                                                                  (SSE.MOVQ
                                                                                    (xmm_mem.xmm_reg reg,
                                                                                      rm_to_xmm_mem rm)),
                                                                                strm3)
                                                                          else
                                                                            Zinst.Zdec_fail
                                                                              (APPEND (lit "Unsupported opcode: 0F ")
                                                                                (word_to_hex_string v204))
                                                                        else
                                                                          Zinst.Zdec_fail
                                                                            (APPEND (lit "Unsupported opcode: 0F ")
                                                                              (word_to_hex_string v204))
                                                                    | _ :: _ =>
                                                                      Zinst.Zdec_fail
                                                                        (APPEND (lit "Unsupported opcode: 0F ")
                                                                          (word_to_hex_string v204))
                                                                else
                                                                  Zinst.Zdec_fail
                                                                    (APPEND (lit "Unsupported opcode: 0F ")
                                                                      (word_to_hex_string v204))
                                                      else
                                                        if ¬b'6 ∧ ¬b'4 ∧ b'3 ∧ ¬b'2 ∧ ¬b'0 then
                                                          let (reg, (rm, strm3)) := readOpcodeModRM (REX, []);
                                                          Zinst.Zfull_inst
                                                            (p,
                                                              instruction.SSE
                                                                (SSE.MOVAP_D_S
                                                                  (p = [n2w 102], xmm_mem.xmm_reg reg,
                                                                    rm_to_xmm_mem rm)),
                                                              strm3)
                                                        else
                                                          if ¬b'6 ∧ ¬b'4 ∧ b'3 ∧ ¬b'2 ∧ b'0 then
                                                            let (reg, (rm, strm3)) := readOpcodeModRM (REX, []);
                                                            Zinst.Zfull_inst
                                                              (p,
                                                                instruction.SSE
                                                                  (SSE.MOVAP_D_S
                                                                    (p = [n2w 102], rm_to_xmm_mem rm,
                                                                      xmm_mem.xmm_reg reg)),
                                                                strm3)
                                                          else
                                                            if ¬b'6 ∧ ¬b'4 ∧ b'3 ∧ b'2 then
                                                              let (reg, (rm, strm3)) := readModRM (REX, []);
                                                              let (a0, (a1, a3)) :=
                                                                (¬¬(v2w [b'0] : word (Fin 1)) = n2w 0, x64.REX.W REX,
                                                                  rm_to_xmm_mem rm);
                                                              match p with
                                                              | [] =>
                                                                Zinst.Zdec_fail
                                                                  (APPEND (lit "Unsupported opcode: 0F ")
                                                                    (word_to_hex_string v204))
                                                              | v2 :: v3 =>
                                                                match v3 with
                                                                | [] =>
                                                                  if v2 = n2w 243 then
                                                                    Zinst.Zfull_inst
                                                                      (p,
                                                                        instruction.SSE
                                                                          (SSE.CVTSS2SI (a0, a1, reg, a3)),
                                                                        strm3)
                                                                  else
                                                                    if v2 = n2w 242 then
                                                                      Zinst.Zfull_inst
                                                                        (p,
                                                                          instruction.SSE
                                                                            (SSE.CVTSD2SI (a0, a1, reg, a3)),
                                                                          strm3)
                                                                    else
                                                                      Zinst.Zdec_fail
                                                                        (APPEND (lit "Unsupported opcode: 0F ")
                                                                          (word_to_hex_string v204))
                                                                | _ :: _ =>
                                                                  Zinst.Zdec_fail
                                                                    (APPEND (lit "Unsupported opcode: 0F ")
                                                                      (word_to_hex_string v204))
                                                            else
                                                              if b'6 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ b'0 then
                                                                if p = [n2w 102] then
                                                                  let (opcode, (rm, strm3)) :=
                                                                    readOpcodeModRM (REX, []);
                                                                  let (imm, strm4) := oimmediate8 strm3;
                                                                  match (opcode, rm) with
                                                                  | (v2, v3) =>
                                                                    match v3 with
                                                                    | .Zm _ =>
                                                                      Zinst.Zdec_fail
                                                                        (lit "Unsupported group 12 opcode: 0F 71")
                                                                    | .Zr r =>
                                                                      if v2 = n2w 2 then
                                                                        Zinst.Zfull_inst
                                                                          (p,
                                                                            instruction.SSE
                                                                              (SSE.PSRLW_imm
                                                                                (n2w (Zreg2num r), w2w imm)),
                                                                            strm4)
                                                                      else
                                                                        if v2 = n2w 4 then
                                                                          Zinst.Zfull_inst
                                                                            (p,
                                                                              instruction.SSE
                                                                                (SSE.PSRAW_imm
                                                                                  (n2w (Zreg2num r), w2w imm)),
                                                                              strm4)
                                                                        else
                                                                          if v2 = n2w 6 then
                                                                            Zinst.Zfull_inst
                                                                              (p,
                                                                                instruction.SSE
                                                                                  (SSE.PSLLW_imm
                                                                                    (n2w (Zreg2num r), w2w imm)),
                                                                                strm4)
                                                                          else
                                                                            Zinst.Zdec_fail
                                                                              (lit "Unsupported group 12 opcode: 0F 71")
                                                                else
                                                                  Zinst.Zdec_fail
                                                                    (lit "Unsupported group 12 opcode: 0F 71")
                                                              else
                                                                Zinst.Zdec_fail
                                                                  (APPEND (lit "Unsupported opcode: 0F ")
                                                                    (word_to_hex_string v204))
                                                  else
                                                    if b'7 then
                                                      if b'6 ∧ b'4 ∧ ¬b'3 ∧ b'2 ∧ b'1 ∧ ¬b'0 then
                                                        let (reg, (rm, strm3)) := readOpcodeModRM (REX, []);
                                                        match p with
                                                        | [] =>
                                                          Zinst.Zdec_fail
                                                            (APPEND (lit "Unsupported opcode: 0F ")
                                                              (word_to_hex_string v204))
                                                        | v2 :: v3 =>
                                                          if v2 = n2w 102 then
                                                            match v3 with
                                                            | [] =>
                                                              Zinst.Zfull_inst
                                                                (p,
                                                                  instruction.SSE
                                                                    (SSE.MOVQ (rm_to_xmm_mem rm, xmm_mem.xmm_reg reg)),
                                                                  strm3)
                                                            | _ :: _ =>
                                                              Zinst.Zdec_fail
                                                                (APPEND (lit "Unsupported opcode: 0F ")
                                                                  (word_to_hex_string v204))
                                                          else
                                                            Zinst.Zdec_fail
                                                              (APPEND (lit "Unsupported opcode: 0F ")
                                                                (word_to_hex_string v204))
                                                      else
                                                        if ¬b'6 ∧ ¬b'4 then
                                                          let (imm, strm3) := immediate32 [];
                                                          Zinst.Zfull_inst
                                                            (p,
                                                              instruction.Zjcc
                                                                (num2Zcond
                                                                    (w2n (v2w [b'3, b'2, b'1, b'0] : word (Fin 4))),
                                                                  imm),
                                                              strm3)
                                                        else
                                                          if ¬b'6 ∧ b'4 then
                                                            let (_, (rm, strm3)) := readModRM (REX, []);
                                                            Zinst.Zfull_inst
                                                              (p,
                                                                instruction.Zset
                                                                  (num2Zcond
                                                                      (w2n (v2w [b'3, b'2, b'1, b'0] : word (Fin 4))),
                                                                    have_rex, rm),
                                                                strm3)
                                                          else
                                                            if b'6 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 then
                                                              let (reg, (rm, strm3)) := readModRM (REX, []);
                                                              Zinst.Zfull_inst
                                                                (p,
                                                                  instruction.Zxadd
                                                                    (OpSize
                                                                        (have_rex, x64.REX.W REX, v2w [b'0],
                                                                          op_size_override),
                                                                      rm, reg),
                                                                  strm3)
                                                            else
                                                              if b'6 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ b'1 ∧ ¬b'0 then
                                                                let (reg, (rm, strm3)) := readOpcodeModRM (REX, []);
                                                                let (imm, strm4) := oimmediate8 strm3;
                                                                let (a0, a2) :=
                                                                  (num2sse_compare (w2n imm), rm_to_xmm_mem rm);
                                                                match p with
                                                                | [] =>
                                                                  Zinst.Zfull_inst
                                                                    (p, instruction.SSE (SSE.CMPPS (a0, reg, a2)),
                                                                      strm4)
                                                                | v2 :: v3 =>
                                                                  match v3 with
                                                                  | [] =>
                                                                    if v2 = n2w 102 then
                                                                      Zinst.Zfull_inst
                                                                        (p, instruction.SSE (SSE.CMPPD (a0, reg, a2)),
                                                                          strm4)
                                                                    else
                                                                      if v2 = n2w 243 then
                                                                        Zinst.Zfull_inst
                                                                          (p, instruction.SSE (SSE.CMPSS (a0, reg, a2)),
                                                                            strm4)
                                                                      else
                                                                        if v2 = n2w 242 then
                                                                          Zinst.Zfull_inst
                                                                            (p,
                                                                              instruction.SSE (SSE.CMPSD (a0, reg, a2)),
                                                                              strm4)
                                                                        else
                                                                          Zinst.Zfull_inst
                                                                            (p,
                                                                              instruction.SSE (SSE.CMPPS (a0, reg, a2)),
                                                                              strm4)
                                                                  | _ :: _ =>
                                                                    Zinst.Zfull_inst
                                                                      (p, instruction.SSE (SSE.CMPPS (a0, reg, a2)),
                                                                        strm4)
                                                              else
                                                                Zinst.Zdec_fail
                                                                  (APPEND (lit "Unsupported opcode: 0F ")
                                                                    (word_to_hex_string v204))
                                                    else
                                                      if ¬b'6 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0 then
                                                        let (reg, (rm, strm3)) := readOpcodeModRM (REX, []);
                                                        let (a0, a1) := (xmm_mem.xmm_reg reg, rm_to_xmm_mem rm);
                                                        match p with
                                                        | [] =>
                                                          Zinst.Zfull_inst
                                                            (p, instruction.SSE (SSE.MOVUP_D_S (False, a0, a1)), strm3)
                                                        | v2 :: v3 =>
                                                          match v3 with
                                                          | [] =>
                                                            if v2 = n2w 102 then
                                                              Zinst.Zfull_inst
                                                                (p, instruction.SSE (SSE.MOVUP_D_S (True, a0, a1)),
                                                                  strm3)
                                                            else
                                                              if v2 = n2w 242 then
                                                                Zinst.Zfull_inst
                                                                  (p, instruction.SSE (SSE.MOVSD (a0, a1)), strm3)
                                                              else
                                                                if v2 = n2w 243 then
                                                                  Zinst.Zfull_inst
                                                                    (p, instruction.SSE (SSE.MOVSS (a0, a1)), strm3)
                                                                else
                                                                  Zinst.Zfull_inst
                                                                    (p, instruction.SSE (SSE.MOVUP_D_S (False, a0, a1)),
                                                                      strm3)
                                                          | _ :: _ =>
                                                            Zinst.Zfull_inst
                                                              (p, instruction.SSE (SSE.MOVUP_D_S (False, a0, a1)),
                                                                strm3)
                                                      else
                                                        if ¬b'6 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ b'0 then
                                                          let (reg, (rm, strm3)) := readOpcodeModRM (REX, []);
                                                          let (a0, a1) := (rm_to_xmm_mem rm, xmm_mem.xmm_reg reg);
                                                          match p with
                                                          | [] =>
                                                            Zinst.Zfull_inst
                                                              (p, instruction.SSE (SSE.MOVUP_D_S (False, a0, a1)),
                                                                strm3)
                                                          | v2 :: v3 =>
                                                            match v3 with
                                                            | [] =>
                                                              if v2 = n2w 102 then
                                                                Zinst.Zfull_inst
                                                                  (p, instruction.SSE (SSE.MOVUP_D_S (True, a0, a1)),
                                                                    strm3)
                                                              else
                                                                if v2 = n2w 242 then
                                                                  Zinst.Zfull_inst
                                                                    (p, instruction.SSE (SSE.MOVSD (a0, a1)), strm3)
                                                                else
                                                                  if v2 = n2w 243 then
                                                                    Zinst.Zfull_inst
                                                                      (p, instruction.SSE (SSE.MOVSS (a0, a1)), strm3)
                                                                  else
                                                                    Zinst.Zfull_inst
                                                                      (p,
                                                                        instruction.SSE (SSE.MOVUP_D_S (False, a0, a1)),
                                                                        strm3)
                                                            | _ :: _ =>
                                                              Zinst.Zfull_inst
                                                                (p, instruction.SSE (SSE.MOVUP_D_S (False, a0, a1)),
                                                                  strm3)
                                                        else
                                                          if ¬b'6 ∧ b'4 ∧ b'3 ∧ b'2 ∧ b'1 ∧ b'0 then
                                                            let (_, (_, strm3)) := readOpcodeModRM (REX, []);
                                                            Zinst.Zfull_inst (p, instruction.Znop (LENGTH strm), strm3)
                                                          else
                                                            if b'6 ∧ ¬b'4 then
                                                              let (reg, (rm, strm3)) := readModRM (REX, []);
                                                              Zinst.Zfull_inst
                                                                (p,
                                                                  instruction.Zmov
                                                                    (num2Zcond
                                                                        (w2n (v2w [b'3, b'2, b'1, b'0] : word (Fin 4))),
                                                                      OpSize
                                                                        (True, x64.REX.W REX, n2w 1, op_size_override),
                                                                      Zdest_src.Zr_rm (reg, rm)),
                                                                  strm3)
                                                            else
                                                              if b'6 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ b'0 then
                                                                let (reg, (rm, strm3)) := readOpcodeModRM (REX, []);
                                                                let a1 := rm_to_xmm_mem rm;
                                                                match p with
                                                                | [] =>
                                                                  Zinst.Zfull_inst
                                                                    (p, instruction.SSE (SSE.SQRTPS (reg, a1)), strm3)
                                                                | v2 :: v3 =>
                                                                  match v3 with
                                                                  | [] =>
                                                                    if v2 = n2w 102 then
                                                                      Zinst.Zfull_inst
                                                                        (p, instruction.SSE (SSE.SQRTPD (reg, a1)),
                                                                          strm3)
                                                                    else
                                                                      if v2 = n2w 243 then
                                                                        Zinst.Zfull_inst
                                                                          (p, instruction.SSE (SSE.SQRTSS (reg, a1)),
                                                                            strm3)
                                                                      else
                                                                        if v2 = n2w 242 then
                                                                          Zinst.Zfull_inst
                                                                            (p, instruction.SSE (SSE.SQRTSD (reg, a1)),
                                                                              strm3)
                                                                        else
                                                                          Zinst.Zfull_inst
                                                                            (p, instruction.SSE (SSE.SQRTPS (reg, a1)),
                                                                              strm3)
                                                                  | _ :: _ =>
                                                                    Zinst.Zfull_inst
                                                                      (p, instruction.SSE (SSE.SQRTPS (reg, a1)), strm3)
                                                              else
                                                                if b'6 ∧ b'4 ∧ ¬b'3 ∧ b'2 then
                                                                  let (reg, (rm, strm3)) := readOpcodeModRM (REX, []);
                                                                  let (a0, a2) :=
                                                                    (num2sse_logic
                                                                        (w2n (v2w [b'1, b'0] : word (Fin 2))),
                                                                      rm_to_xmm_mem rm);
                                                                  match p with
                                                                  | [] =>
                                                                    Zinst.Zfull_inst
                                                                      (p, instruction.SSE (SSE.logic_PS (a0, reg, a2)),
                                                                        strm3)
                                                                  | v2 :: v3 =>
                                                                    if v2 = n2w 102 then
                                                                      match v3 with
                                                                      | [] =>
                                                                        Zinst.Zfull_inst
                                                                          (p,
                                                                            instruction.SSE
                                                                              (SSE.logic_PD (a0, reg, a2)),
                                                                            strm3)
                                                                      | _ :: _ =>
                                                                        Zinst.Zfull_inst
                                                                          (p,
                                                                            instruction.SSE
                                                                              (SSE.logic_PS (a0, reg, a2)),
                                                                            strm3)
                                                                    else
                                                                      Zinst.Zfull_inst
                                                                        (p,
                                                                          instruction.SSE (SSE.logic_PS (a0, reg, a2)),
                                                                          strm3)
                                                                else
                                                                  if b'6 ∧ b'4 ∧ b'3 then
                                                                    let (reg, (rm, strm3)) := readOpcodeModRM (REX, []);
                                                                    let a1 := rm_to_xmm_mem rm;
                                                                    match
                                                                      ((v2w [b'2, b'1, b'0], p) :
                                                                        word (Fin 3) × List (word (Fin 8))) with
                                                                    | (v, v1) =>
                                                                      match v1 with
                                                                      | [] =>
                                                                        if v = n2w 0 then
                                                                          Zinst.Zfull_inst
                                                                            (p,
                                                                              instruction.SSE
                                                                                (SSE.bin_PS
                                                                                  (sse_binop.sse_add, reg, a1)),
                                                                              strm3)
                                                                        else
                                                                          if v = n2w 1 then
                                                                            Zinst.Zfull_inst
                                                                              (p,
                                                                                instruction.SSE
                                                                                  (SSE.bin_PS
                                                                                    (sse_binop.sse_mul, reg, a1)),
                                                                                strm3)
                                                                          else
                                                                            if v = n2w 2 then
                                                                              Zinst.Zfull_inst
                                                                                (p,
                                                                                  instruction.SSE
                                                                                    (SSE.CVTPS2PD (reg, a1)),
                                                                                  strm3)
                                                                            else
                                                                              if v = n2w 3 then
                                                                                Zinst.Zfull_inst
                                                                                  (p,
                                                                                    instruction.SSE
                                                                                      (SSE.CVTDQ2PS (reg, a1)),
                                                                                    strm3)
                                                                              else
                                                                                if v = n2w 4 then
                                                                                  Zinst.Zfull_inst
                                                                                    (p,
                                                                                      instruction.SSE
                                                                                        (SSE.bin_PS
                                                                                          (sse_binop.sse_sub, reg, a1)),
                                                                                      strm3)
                                                                                else
                                                                                  if v = n2w 5 then
                                                                                    Zinst.Zfull_inst
                                                                                      (p,
                                                                                        instruction.SSE
                                                                                          (SSE.bin_PS
                                                                                            (sse_binop.sse_min, reg,
                                                                                              a1)),
                                                                                        strm3)
                                                                                  else
                                                                                    if v = n2w 6 then
                                                                                      Zinst.Zfull_inst
                                                                                        (p,
                                                                                          instruction.SSE
                                                                                            (SSE.bin_PS
                                                                                              (sse_binop.sse_div, reg,
                                                                                                a1)),
                                                                                          strm3)
                                                                                    else
                                                                                      if v = n2w 7 then
                                                                                        Zinst.Zfull_inst
                                                                                          (p,
                                                                                            instruction.SSE
                                                                                              (SSE.bin_PS
                                                                                                (sse_binop.sse_max, reg,
                                                                                                  a1)),
                                                                                            strm3)
                                                                                      else ARB
                                                                      | v18 :: v19 =>
                                                                        if v = n2w 0 then
                                                                          match v19 with
                                                                          | [] =>
                                                                            if v18 = n2w 102 then
                                                                              Zinst.Zfull_inst
                                                                                (p,
                                                                                  instruction.SSE
                                                                                    (SSE.bin_PD
                                                                                      (sse_binop.sse_add, reg, a1)),
                                                                                  strm3)
                                                                            else
                                                                              if v18 = n2w 243 then
                                                                                Zinst.Zfull_inst
                                                                                  (p,
                                                                                    instruction.SSE
                                                                                      (SSE.bin_SS
                                                                                        (sse_binop.sse_add, reg, a1)),
                                                                                    strm3)
                                                                              else
                                                                                if v18 = n2w 242 then
                                                                                  Zinst.Zfull_inst
                                                                                    (p,
                                                                                      instruction.SSE
                                                                                        (SSE.bin_SD
                                                                                          (sse_binop.sse_add, reg, a1)),
                                                                                      strm3)
                                                                                else
                                                                                  Zinst.Zfull_inst
                                                                                    (p,
                                                                                      instruction.SSE
                                                                                        (SSE.bin_PS
                                                                                          (sse_binop.sse_add, reg, a1)),
                                                                                      strm3)
                                                                          | _ :: _ =>
                                                                            Zinst.Zfull_inst
                                                                              (p,
                                                                                instruction.SSE
                                                                                  (SSE.bin_PS
                                                                                    (sse_binop.sse_add, reg, a1)),
                                                                                strm3)
                                                                        else
                                                                          if v = n2w 1 then
                                                                            match v19 with
                                                                            | [] =>
                                                                              if v18 = n2w 102 then
                                                                                Zinst.Zfull_inst
                                                                                  (p,
                                                                                    instruction.SSE
                                                                                      (SSE.bin_PD
                                                                                        (sse_binop.sse_mul, reg, a1)),
                                                                                    strm3)
                                                                              else
                                                                                if v18 = n2w 243 then
                                                                                  Zinst.Zfull_inst
                                                                                    (p,
                                                                                      instruction.SSE
                                                                                        (SSE.bin_SS
                                                                                          (sse_binop.sse_mul, reg, a1)),
                                                                                      strm3)
                                                                                else
                                                                                  if v18 = n2w 242 then
                                                                                    Zinst.Zfull_inst
                                                                                      (p,
                                                                                        instruction.SSE
                                                                                          (SSE.bin_SD
                                                                                            (sse_binop.sse_mul, reg,
                                                                                              a1)),
                                                                                        strm3)
                                                                                  else
                                                                                    Zinst.Zfull_inst
                                                                                      (p,
                                                                                        instruction.SSE
                                                                                          (SSE.bin_PS
                                                                                            (sse_binop.sse_mul, reg,
                                                                                              a1)),
                                                                                        strm3)
                                                                            | _ :: _ =>
                                                                              Zinst.Zfull_inst
                                                                                (p,
                                                                                  instruction.SSE
                                                                                    (SSE.bin_PS
                                                                                      (sse_binop.sse_mul, reg, a1)),
                                                                                  strm3)
                                                                          else
                                                                            if v = n2w 2 then
                                                                              match v19 with
                                                                              | [] =>
                                                                                if v18 = n2w 102 then
                                                                                  Zinst.Zfull_inst
                                                                                    (p,
                                                                                      instruction.SSE
                                                                                        (SSE.CVTPD2PS (reg, a1)),
                                                                                      strm3)
                                                                                else
                                                                                  if v18 = n2w 243 then
                                                                                    Zinst.Zfull_inst
                                                                                      (p,
                                                                                        instruction.SSE
                                                                                          (SSE.CVTSS2SD (reg, a1)),
                                                                                        strm3)
                                                                                  else
                                                                                    if v18 = n2w 242 then
                                                                                      Zinst.Zfull_inst
                                                                                        (p,
                                                                                          instruction.SSE
                                                                                            (SSE.CVTSD2SS (reg, a1)),
                                                                                          strm3)
                                                                                    else
                                                                                      Zinst.Zfull_inst
                                                                                        (p,
                                                                                          instruction.SSE
                                                                                            (SSE.CVTPS2PD (reg, a1)),
                                                                                          strm3)
                                                                              | _ :: _ =>
                                                                                Zinst.Zfull_inst
                                                                                  (p,
                                                                                    instruction.SSE
                                                                                      (SSE.CVTPS2PD (reg, a1)),
                                                                                    strm3)
                                                                            else
                                                                              if v = n2w 3 then
                                                                                match v19 with
                                                                                | [] =>
                                                                                  if v18 = n2w 102 then
                                                                                    Zinst.Zfull_inst
                                                                                      (p,
                                                                                        instruction.SSE
                                                                                          (SSE.CVTPS2DQ
                                                                                            (False, reg, a1)),
                                                                                        strm3)
                                                                                  else
                                                                                    if v18 = n2w 243 then
                                                                                      Zinst.Zfull_inst
                                                                                        (p,
                                                                                          instruction.SSE
                                                                                            (SSE.CVTPS2DQ
                                                                                              (True, reg, a1)),
                                                                                          strm3)
                                                                                    else
                                                                                      if v18 = n2w 242 then
                                                                                        Zinst.Zdec_fail
                                                                                          (APPEND
                                                                                            (lit
                                                                                              "Unsupported opcode: 0F ")
                                                                                            (word_to_hex_string v204))
                                                                                      else
                                                                                        Zinst.Zfull_inst
                                                                                          (p,
                                                                                            instruction.SSE
                                                                                              (SSE.CVTDQ2PS (reg, a1)),
                                                                                            strm3)
                                                                                | _ :: _ =>
                                                                                  Zinst.Zfull_inst
                                                                                    (p,
                                                                                      instruction.SSE
                                                                                        (SSE.CVTDQ2PS (reg, a1)),
                                                                                      strm3)
                                                                              else
                                                                                if v = n2w 4 then
                                                                                  match v19 with
                                                                                  | [] =>
                                                                                    if v18 = n2w 102 then
                                                                                      Zinst.Zfull_inst
                                                                                        (p,
                                                                                          instruction.SSE
                                                                                            (SSE.bin_PD
                                                                                              (sse_binop.sse_sub, reg,
                                                                                                a1)),
                                                                                          strm3)
                                                                                    else
                                                                                      if v18 = n2w 243 then
                                                                                        Zinst.Zfull_inst
                                                                                          (p,
                                                                                            instruction.SSE
                                                                                              (SSE.bin_SS
                                                                                                (sse_binop.sse_sub, reg,
                                                                                                  a1)),
                                                                                            strm3)
                                                                                      else
                                                                                        if v18 = n2w 242 then
                                                                                          Zinst.Zfull_inst
                                                                                            (p,
                                                                                              instruction.SSE
                                                                                                (SSE.bin_SD
                                                                                                  (sse_binop.sse_sub,
                                                                                                    reg, a1)),
                                                                                              strm3)
                                                                                        else
                                                                                          Zinst.Zfull_inst
                                                                                            (p,
                                                                                              instruction.SSE
                                                                                                (SSE.bin_PS
                                                                                                  (sse_binop.sse_sub,
                                                                                                    reg, a1)),
                                                                                              strm3)
                                                                                  | _ :: _ =>
                                                                                    Zinst.Zfull_inst
                                                                                      (p,
                                                                                        instruction.SSE
                                                                                          (SSE.bin_PS
                                                                                            (sse_binop.sse_sub, reg,
                                                                                              a1)),
                                                                                        strm3)
                                                                                else
                                                                                  if v = n2w 5 then
                                                                                    match v19 with
                                                                                    | [] =>
                                                                                      if v18 = n2w 102 then
                                                                                        Zinst.Zfull_inst
                                                                                          (p,
                                                                                            instruction.SSE
                                                                                              (SSE.bin_PD
                                                                                                (sse_binop.sse_min, reg,
                                                                                                  a1)),
                                                                                            strm3)
                                                                                      else
                                                                                        if v18 = n2w 243 then
                                                                                          Zinst.Zfull_inst
                                                                                            (p,
                                                                                              instruction.SSE
                                                                                                (SSE.bin_SS
                                                                                                  (sse_binop.sse_min,
                                                                                                    reg, a1)),
                                                                                              strm3)
                                                                                        else
                                                                                          if v18 = n2w 242 then
                                                                                            Zinst.Zfull_inst
                                                                                              (p,
                                                                                                instruction.SSE
                                                                                                  (SSE.bin_SD
                                                                                                    (sse_binop.sse_min,
                                                                                                      reg, a1)),
                                                                                                strm3)
                                                                                          else
                                                                                            Zinst.Zfull_inst
                                                                                              (p,
                                                                                                instruction.SSE
                                                                                                  (SSE.bin_PS
                                                                                                    (sse_binop.sse_min,
                                                                                                      reg, a1)),
                                                                                                strm3)
                                                                                    | _ :: _ =>
                                                                                      Zinst.Zfull_inst
                                                                                        (p,
                                                                                          instruction.SSE
                                                                                            (SSE.bin_PS
                                                                                              (sse_binop.sse_min, reg,
                                                                                                a1)),
                                                                                          strm3)
                                                                                  else
                                                                                    if v = n2w 6 then
                                                                                      match v19 with
                                                                                      | [] =>
                                                                                        if v18 = n2w 102 then
                                                                                          Zinst.Zfull_inst
                                                                                            (p,
                                                                                              instruction.SSE
                                                                                                (SSE.bin_PD
                                                                                                  (sse_binop.sse_div,
                                                                                                    reg, a1)),
                                                                                              strm3)
                                                                                        else
                                                                                          if v18 = n2w 243 then
                                                                                            Zinst.Zfull_inst
                                                                                              (p,
                                                                                                instruction.SSE
                                                                                                  (SSE.bin_SS
                                                                                                    (sse_binop.sse_div,
                                                                                                      reg, a1)),
                                                                                                strm3)
                                                                                          else
                                                                                            if v18 = n2w 242 then
                                                                                              Zinst.Zfull_inst
                                                                                                (p,
                                                                                                  instruction.SSE
                                                                                                    (SSE.bin_SD
                                                                                                      (sse_binop.sse_div,
                                                                                                        reg, a1)),
                                                                                                  strm3)
                                                                                            else
                                                                                              Zinst.Zfull_inst
                                                                                                (p,
                                                                                                  instruction.SSE
                                                                                                    (SSE.bin_PS
                                                                                                      (sse_binop.sse_div,
                                                                                                        reg, a1)),
                                                                                                  strm3)
                                                                                      | _ :: _ =>
                                                                                        Zinst.Zfull_inst
                                                                                          (p,
                                                                                            instruction.SSE
                                                                                              (SSE.bin_PS
                                                                                                (sse_binop.sse_div, reg,
                                                                                                  a1)),
                                                                                            strm3)
                                                                                    else
                                                                                      if v = n2w 7 then
                                                                                        match v19 with
                                                                                        | [] =>
                                                                                          if v18 = n2w 102 then
                                                                                            Zinst.Zfull_inst
                                                                                              (p,
                                                                                                instruction.SSE
                                                                                                  (SSE.bin_PD
                                                                                                    (sse_binop.sse_max,
                                                                                                      reg, a1)),
                                                                                                strm3)
                                                                                          else
                                                                                            if v18 = n2w 243 then
                                                                                              Zinst.Zfull_inst
                                                                                                (p,
                                                                                                  instruction.SSE
                                                                                                    (SSE.bin_SS
                                                                                                      (sse_binop.sse_max,
                                                                                                        reg, a1)),
                                                                                                  strm3)
                                                                                            else
                                                                                              if v18 = n2w 242 then
                                                                                                Zinst.Zfull_inst
                                                                                                  (p,
                                                                                                    instruction.SSE
                                                                                                      (SSE.bin_SD
                                                                                                        (sse_binop.sse_max,
                                                                                                          reg, a1)),
                                                                                                    strm3)
                                                                                              else
                                                                                                Zinst.Zfull_inst
                                                                                                  (p,
                                                                                                    instruction.SSE
                                                                                                      (SSE.bin_PS
                                                                                                        (sse_binop.sse_max,
                                                                                                          reg, a1)),
                                                                                                    strm3)
                                                                                        | _ :: _ =>
                                                                                          Zinst.Zfull_inst
                                                                                            (p,
                                                                                              instruction.SSE
                                                                                                (SSE.bin_PS
                                                                                                  (sse_binop.sse_max,
                                                                                                    reg, a1)),
                                                                                              strm3)
                                                                                      else ARB
                                                                  else
                                                                    Zinst.Zdec_fail
                                                                      (APPEND (lit "Unsupported opcode: 0F ")
                                                                        (word_to_hex_string v204)))
                                                | opc :: strm2' =>
                                                  if v204 = n2w 56 then
                                                    if opc = n2w 41 then
                                                      if p = [n2w 102] then
                                                        let (reg, (rm, strm3)) := readOpcodeModRM (REX, strm2');
                                                        Zinst.Zfull_inst
                                                          (p, instruction.SSE (SSE.PCMPEQQ (reg, rm_to_xmm_mem rm)),
                                                            strm3)
                                                      else
                                                        Zinst.Zdec_fail
                                                          (APPEND (lit "Unsupported opcode: 0F 38 ")
                                                            (word_to_hex_string opc))
                                                    else
                                                      Zinst.Zdec_fail
                                                        (APPEND (lit "Unsupported opcode: 0F 38 ")
                                                          (word_to_hex_string opc))
                                                  else
                                                    if v204 = n2w 58 then
                                                      Zinst.Zdec_fail
                                                        (APPEND (lit "Unsupported opcode: 0F 3A ")
                                                          (word_to_hex_string opc))
                                                    else
                                                      let (b'7, (b'6, (b'5, (b'4, (b'3, (b'2, (b'1, b'0))))))) :=
                                                        boolify8 v204;
                                                      if b'5 then
                                                        if b'7 then
                                                          if ¬b'6 ∧ ¬b'2 ∧ b'1 ∧ b'0 then
                                                            let (reg, (rm, strm3)) := readModRM (REX, opc :: strm2');
                                                            Zinst.Zfull_inst
                                                              (p,
                                                                instruction.Zbit_test
                                                                  (num2Zbit_test_name
                                                                      (w2n (v2w [b'4, b'3] : word (Fin 2))),
                                                                    OpSize
                                                                      (have_rex, x64.REX.W REX, n2w 1,
                                                                        op_size_override),
                                                                    Zdest_src.Zrm_r (rm, reg)),
                                                                strm3)
                                                          else
                                                            if ¬b'6 ∧ b'4 ∧ b'3 ∧ ¬b'2 ∧ b'1 ∧ ¬b'0 then
                                                              let (opcode, (rm, strm3)) :=
                                                                readOpcodeModRM (REX, opc :: strm2');
                                                              let (imm, strm4) := oimmediate8 strm3;
                                                              match boolify3 opcode with
                                                              | (v, v1) =>
                                                                if v then
                                                                  match v1 with
                                                                  | (x'1, x'0) =>
                                                                    Zinst.Zfull_inst
                                                                      (p,
                                                                        instruction.Zbit_test
                                                                          (num2Zbit_test_name
                                                                              (w2n (v2w [x'1, x'0] : word (Fin 2))),
                                                                            OpSize
                                                                              (have_rex, x64.REX.W REX, n2w 1,
                                                                                op_size_override),
                                                                            Zdest_src.Zrm_i (rm, imm)),
                                                                        strm4)
                                                                else Zinst.Zdec_fail (lit "Unsupported opcode: Group 8")
                                                            else
                                                              if ¬b'6 ∧ ¬b'4 ∧ b'3 ∧ b'2 ∧ b'1 ∧ b'0 then
                                                                let (reg, (rm, strm3)) :=
                                                                  readModRM (REX, opc :: strm2');
                                                                Zinst.Zfull_inst
                                                                  (p,
                                                                    instruction.Zimul2
                                                                      (OpSize
                                                                          (have_rex, x64.REX.W REX, n2w 1,
                                                                            op_size_override),
                                                                        reg, rm),
                                                                    strm3)
                                                              else
                                                                if ¬b'6 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 then
                                                                  let (reg, (rm, strm3)) :=
                                                                    readModRM (REX, opc :: strm2');
                                                                  Zinst.Zfull_inst
                                                                    (p,
                                                                      instruction.Zcmpxchg
                                                                        (OpSize
                                                                            (have_rex, x64.REX.W REX, v2w [b'0],
                                                                              op_size_override),
                                                                          rm, reg),
                                                                      strm3)
                                                                else
                                                                  if ¬b'6 ∧ b'4 ∧ b'2 ∧ b'1 then
                                                                    let (reg, (rm, strm3)) :=
                                                                      readModRM (REX, opc :: strm2');
                                                                    let (arg0, (arg1, arg2)) :=
                                                                      (if (v2w [b'0] : word (Fin 1)) = n2w 1 then
                                                                          Zsize.Z16
                                                                        else Zsize.Z8 have_rex,
                                                                        Zdest_src.Zr_rm (reg, rm),
                                                                        OpSize
                                                                          (have_rex, x64.REX.W REX, n2w 1,
                                                                            op_size_override));
                                                                    Zinst.Zfull_inst
                                                                      (p,
                                                                        if (v2w [b'3] : word (Fin 1)) = n2w 1 then
                                                                          instruction.Zmovsx (arg0, arg1, arg2)
                                                                        else instruction.Zmovzx (arg0, arg1, arg2),
                                                                        strm3)
                                                                  else
                                                                    if b'6 ∧ ¬b'4 ∧ ¬b'3 ∧ b'2 ∧ b'1 ∧ ¬b'0 then
                                                                      let (reg, (rm, strm3)) :=
                                                                        readOpcodeModRM (REX, opc :: strm2');
                                                                      let a1 := rm_to_xmm_mem rm;
                                                                      match p with
                                                                      | [] =>
                                                                        Zinst.Zdec_fail
                                                                          (APPEND (lit "Unsupported opcode: ")
                                                                            (word_to_hex_string v204))
                                                                      | v2 :: v3 =>
                                                                        match v3 with
                                                                        | [] =>
                                                                          if v2 = n2w 102 then
                                                                            Zinst.Zfull_inst
                                                                              (p,
                                                                                instruction.SSE
                                                                                  (SSE.CVTPD2DQ (True, reg, a1)),
                                                                                strm3)
                                                                          else
                                                                            if v2 = n2w 243 then
                                                                              Zinst.Zfull_inst
                                                                                (p,
                                                                                  instruction.SSE
                                                                                    (SSE.CVTDQ2PD (reg, a1)),
                                                                                  strm3)
                                                                            else
                                                                              if v2 = n2w 242 then
                                                                                Zinst.Zfull_inst
                                                                                  (p,
                                                                                    instruction.SSE
                                                                                      (SSE.CVTPD2DQ (False, reg, a1)),
                                                                                    strm3)
                                                                              else
                                                                                Zinst.Zdec_fail
                                                                                  (APPEND (lit "Unsupported opcode: ")
                                                                                    (word_to_hex_string v204))
                                                                        | _ :: _ =>
                                                                          Zinst.Zdec_fail
                                                                            (APPEND (lit "Unsupported opcode: ")
                                                                              (word_to_hex_string v204))
                                                                    else
                                                                      Zinst.Zdec_fail
                                                                        (APPEND (lit "Unsupported opcode: 0F ")
                                                                          (word_to_hex_string v204))
                                                        else
                                                          if b'1 then
                                                            if ¬b'6 ∧ ¬b'4 ∧ b'3 ∧ ¬b'2 ∧ ¬b'0 then
                                                              let (reg, (rm, strm3)) :=
                                                                readOpcodeModRM (REX, opc :: strm2');
                                                              let a0 := x64.REX.W REX;
                                                              match p with
                                                              | [] =>
                                                                Zinst.Zdec_fail
                                                                  (APPEND (lit "Unsupported opcode: 0F ")
                                                                    (word_to_hex_string v204))
                                                              | v2 :: v3 =>
                                                                match v3 with
                                                                | [] =>
                                                                  if v2 = n2w 243 then
                                                                    Zinst.Zfull_inst
                                                                      (p, instruction.SSE (SSE.CVTSI2SS (a0, reg, rm)),
                                                                        strm3)
                                                                  else
                                                                    if v2 = n2w 242 then
                                                                      Zinst.Zfull_inst
                                                                        (p,
                                                                          instruction.SSE (SSE.CVTSI2SD (a0, reg, rm)),
                                                                          strm3)
                                                                    else
                                                                      Zinst.Zdec_fail
                                                                        (APPEND (lit "Unsupported opcode: 0F ")
                                                                          (word_to_hex_string v204))
                                                                | _ :: _ =>
                                                                  Zinst.Zdec_fail
                                                                    (APPEND (lit "Unsupported opcode: 0F ")
                                                                      (word_to_hex_string v204))
                                                            else
                                                              if ¬b'6 ∧ ¬b'4 ∧ b'3 ∧ b'2 ∧ b'0 then
                                                                let (reg, (rm, strm3)) :=
                                                                  readOpcodeModRM (REX, opc :: strm2');
                                                                let a1 := rm_to_xmm_mem rm;
                                                                match p with
                                                                | [] =>
                                                                  Zinst.Zfull_inst
                                                                    (p, instruction.SSE (SSE.COMISS (reg, a1)), strm3)
                                                                | v2 :: v3 =>
                                                                  if v2 = n2w 102 then
                                                                    match v3 with
                                                                    | [] =>
                                                                      Zinst.Zfull_inst
                                                                        (p, instruction.SSE (SSE.COMISD (reg, a1)),
                                                                          strm3)
                                                                    | _ :: _ =>
                                                                      Zinst.Zfull_inst
                                                                        (p, instruction.SSE (SSE.COMISS (reg, a1)),
                                                                          strm3)
                                                                  else
                                                                    Zinst.Zfull_inst
                                                                      (p, instruction.SSE (SSE.COMISS (reg, a1)), strm3)
                                                              else
                                                                if b'6 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'0 then
                                                                  if p = [n2w 102] then
                                                                    let (opcode, (rm, strm3)) :=
                                                                      readOpcodeModRM (REX, opc :: strm2');
                                                                    let (imm, strm4) := oimmediate8 strm3;
                                                                    match (opcode, rm) with
                                                                    | (v2, v3) =>
                                                                      match v3 with
                                                                      | .Zm _ =>
                                                                        Zinst.Zdec_fail
                                                                          (lit "Unsupported group 13 opcode: 0F 72")
                                                                      | .Zr r =>
                                                                        if v2 = n2w 2 then
                                                                          Zinst.Zfull_inst
                                                                            (p,
                                                                              instruction.SSE
                                                                                (SSE.PSRLD_imm
                                                                                  (n2w (Zreg2num r), w2w imm)),
                                                                              strm4)
                                                                        else
                                                                          if v2 = n2w 4 then
                                                                            Zinst.Zfull_inst
                                                                              (p,
                                                                                instruction.SSE
                                                                                  (SSE.PSRAD_imm
                                                                                    (n2w (Zreg2num r), w2w imm)),
                                                                                strm4)
                                                                          else
                                                                            if v2 = n2w 6 then
                                                                              Zinst.Zfull_inst
                                                                                (p,
                                                                                  instruction.SSE
                                                                                    (SSE.PSLLD_imm
                                                                                      (n2w (Zreg2num r), w2w imm)),
                                                                                  strm4)
                                                                            else
                                                                              Zinst.Zdec_fail
                                                                                (lit
                                                                                  "Unsupported group 13 opcode: 0F 72")
                                                                  else
                                                                    Zinst.Zdec_fail
                                                                      (lit "Unsupported group 13 opcode: 0F 71")
                                                                else
                                                                  if b'6 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ b'0 then
                                                                    if p = [n2w 102] then
                                                                      let (opcode, (rm, strm3)) :=
                                                                        readOpcodeModRM (REX, opc :: strm2');
                                                                      let (imm, strm4) := oimmediate8 strm3;
                                                                      match (opcode, rm) with
                                                                      | (v2, v3) =>
                                                                        match v3 with
                                                                        | .Zm _ =>
                                                                          Zinst.Zdec_fail
                                                                            (lit "Unsupported group 14 opcode: 0F 73")
                                                                        | .Zr r =>
                                                                          if v2 = n2w 2 then
                                                                            Zinst.Zfull_inst
                                                                              (p,
                                                                                instruction.SSE
                                                                                  (SSE.PSRLQ_imm
                                                                                    (n2w (Zreg2num r), w2w imm)),
                                                                                strm4)
                                                                          else
                                                                            if v2 = n2w 3 then
                                                                              Zinst.Zfull_inst
                                                                                (p,
                                                                                  instruction.SSE
                                                                                    (SSE.PSRLDQ
                                                                                      (n2w (Zreg2num r), w2w imm)),
                                                                                  strm4)
                                                                            else
                                                                              if v2 = n2w 6 then
                                                                                Zinst.Zfull_inst
                                                                                  (p,
                                                                                    instruction.SSE
                                                                                      (SSE.PSLLQ_imm
                                                                                        (n2w (Zreg2num r), w2w imm)),
                                                                                    strm4)
                                                                              else
                                                                                if v2 = n2w 7 then
                                                                                  Zinst.Zfull_inst
                                                                                    (p,
                                                                                      instruction.SSE
                                                                                        (SSE.PSLLDQ
                                                                                          (n2w (Zreg2num r), w2w imm)),
                                                                                      strm4)
                                                                                else
                                                                                  Zinst.Zdec_fail
                                                                                    (lit
                                                                                      "Unsupported group 14 opcode: 0F 73")
                                                                    else
                                                                      Zinst.Zdec_fail
                                                                        (lit "Unsupported group 14 opcode: 0F 71")
                                                                  else
                                                                    if b'6 ∧ b'3 ∧ b'2 ∧ ¬b'0 then
                                                                      let b := (v2w [b'4] : word (Fin 1));
                                                                      let (reg, (rm, strm3)) :=
                                                                        readOpcodeModRM (REX, opc :: strm2');
                                                                      match p with
                                                                      | [] =>
                                                                        Zinst.Zdec_fail
                                                                          (APPEND (lit "Unsupported opcode: 0F ")
                                                                            (word_to_hex_string v204))
                                                                      | v2 :: v3 =>
                                                                        match v3 with
                                                                        | [] =>
                                                                          if v2 = n2w 102 then
                                                                            Zinst.Zfull_inst
                                                                              (p,
                                                                                instruction.SSE
                                                                                  (SSE.MOV_D_Q
                                                                                    (¬¬b = n2w 0, x64.REX.W REX, reg,
                                                                                      rm)),
                                                                                strm3)
                                                                          else
                                                                            if v2 = n2w 243 then
                                                                              if b = n2w 1 then
                                                                                Zinst.Zfull_inst
                                                                                  (p,
                                                                                    instruction.SSE
                                                                                      (SSE.MOVQ
                                                                                        (xmm_mem.xmm_reg reg,
                                                                                          rm_to_xmm_mem rm)),
                                                                                    strm3)
                                                                              else
                                                                                Zinst.Zdec_fail
                                                                                  (APPEND
                                                                                    (lit "Unsupported opcode: 0F ")
                                                                                    (word_to_hex_string v204))
                                                                            else
                                                                              Zinst.Zdec_fail
                                                                                (APPEND (lit "Unsupported opcode: 0F ")
                                                                                  (word_to_hex_string v204))
                                                                        | _ :: _ =>
                                                                          Zinst.Zdec_fail
                                                                            (APPEND (lit "Unsupported opcode: 0F ")
                                                                              (word_to_hex_string v204))
                                                                    else
                                                                      Zinst.Zdec_fail
                                                                        (APPEND (lit "Unsupported opcode: 0F ")
                                                                          (word_to_hex_string v204))
                                                          else
                                                            if ¬b'6 ∧ ¬b'4 ∧ b'3 ∧ ¬b'2 ∧ ¬b'0 then
                                                              let (reg, (rm, strm3)) :=
                                                                readOpcodeModRM (REX, opc :: strm2');
                                                              Zinst.Zfull_inst
                                                                (p,
                                                                  instruction.SSE
                                                                    (SSE.MOVAP_D_S
                                                                      (p = [n2w 102], xmm_mem.xmm_reg reg,
                                                                        rm_to_xmm_mem rm)),
                                                                  strm3)
                                                            else
                                                              if ¬b'6 ∧ ¬b'4 ∧ b'3 ∧ ¬b'2 ∧ b'0 then
                                                                let (reg, (rm, strm3)) :=
                                                                  readOpcodeModRM (REX, opc :: strm2');
                                                                Zinst.Zfull_inst
                                                                  (p,
                                                                    instruction.SSE
                                                                      (SSE.MOVAP_D_S
                                                                        (p = [n2w 102], rm_to_xmm_mem rm,
                                                                          xmm_mem.xmm_reg reg)),
                                                                    strm3)
                                                              else
                                                                if ¬b'6 ∧ ¬b'4 ∧ b'3 ∧ b'2 then
                                                                  let (reg, (rm, strm3)) :=
                                                                    readModRM (REX, opc :: strm2');
                                                                  let (a0, (a1, a3)) :=
                                                                    (¬¬(v2w [b'0] : word (Fin 1)) = n2w 0,
                                                                      x64.REX.W REX, rm_to_xmm_mem rm);
                                                                  match p with
                                                                  | [] =>
                                                                    Zinst.Zdec_fail
                                                                      (APPEND (lit "Unsupported opcode: 0F ")
                                                                        (word_to_hex_string v204))
                                                                  | v2 :: v3 =>
                                                                    match v3 with
                                                                    | [] =>
                                                                      if v2 = n2w 243 then
                                                                        Zinst.Zfull_inst
                                                                          (p,
                                                                            instruction.SSE
                                                                              (SSE.CVTSS2SI (a0, a1, reg, a3)),
                                                                            strm3)
                                                                      else
                                                                        if v2 = n2w 242 then
                                                                          Zinst.Zfull_inst
                                                                            (p,
                                                                              instruction.SSE
                                                                                (SSE.CVTSD2SI (a0, a1, reg, a3)),
                                                                              strm3)
                                                                        else
                                                                          Zinst.Zdec_fail
                                                                            (APPEND (lit "Unsupported opcode: 0F ")
                                                                              (word_to_hex_string v204))
                                                                    | _ :: _ =>
                                                                      Zinst.Zdec_fail
                                                                        (APPEND (lit "Unsupported opcode: 0F ")
                                                                          (word_to_hex_string v204))
                                                                else
                                                                  if b'6 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ b'0 then
                                                                    if p = [n2w 102] then
                                                                      let (opcode, (rm, strm3)) :=
                                                                        readOpcodeModRM (REX, opc :: strm2');
                                                                      let (imm, strm4) := oimmediate8 strm3;
                                                                      match (opcode, rm) with
                                                                      | (v2, v3) =>
                                                                        match v3 with
                                                                        | .Zm _ =>
                                                                          Zinst.Zdec_fail
                                                                            (lit "Unsupported group 12 opcode: 0F 71")
                                                                        | .Zr r =>
                                                                          if v2 = n2w 2 then
                                                                            Zinst.Zfull_inst
                                                                              (p,
                                                                                instruction.SSE
                                                                                  (SSE.PSRLW_imm
                                                                                    (n2w (Zreg2num r), w2w imm)),
                                                                                strm4)
                                                                          else
                                                                            if v2 = n2w 4 then
                                                                              Zinst.Zfull_inst
                                                                                (p,
                                                                                  instruction.SSE
                                                                                    (SSE.PSRAW_imm
                                                                                      (n2w (Zreg2num r), w2w imm)),
                                                                                  strm4)
                                                                            else
                                                                              if v2 = n2w 6 then
                                                                                Zinst.Zfull_inst
                                                                                  (p,
                                                                                    instruction.SSE
                                                                                      (SSE.PSLLW_imm
                                                                                        (n2w (Zreg2num r), w2w imm)),
                                                                                    strm4)
                                                                              else
                                                                                Zinst.Zdec_fail
                                                                                  (lit
                                                                                    "Unsupported group 12 opcode: 0F 71")
                                                                    else
                                                                      Zinst.Zdec_fail
                                                                        (lit "Unsupported group 12 opcode: 0F 71")
                                                                  else
                                                                    Zinst.Zdec_fail
                                                                      (APPEND (lit "Unsupported opcode: 0F ")
                                                                        (word_to_hex_string v204))
                                                      else
                                                        if b'7 then
                                                          if b'6 ∧ b'4 ∧ ¬b'3 ∧ b'2 ∧ b'1 ∧ ¬b'0 then
                                                            let (reg, (rm, strm3)) :=
                                                              readOpcodeModRM (REX, opc :: strm2');
                                                            match p with
                                                            | [] =>
                                                              Zinst.Zdec_fail
                                                                (APPEND (lit "Unsupported opcode: 0F ")
                                                                  (word_to_hex_string v204))
                                                            | v2 :: v3 =>
                                                              if v2 = n2w 102 then
                                                                match v3 with
                                                                | [] =>
                                                                  Zinst.Zfull_inst
                                                                    (p,
                                                                      instruction.SSE
                                                                        (SSE.MOVQ
                                                                          (rm_to_xmm_mem rm, xmm_mem.xmm_reg reg)),
                                                                      strm3)
                                                                | _ :: _ =>
                                                                  Zinst.Zdec_fail
                                                                    (APPEND (lit "Unsupported opcode: 0F ")
                                                                      (word_to_hex_string v204))
                                                              else
                                                                Zinst.Zdec_fail
                                                                  (APPEND (lit "Unsupported opcode: 0F ")
                                                                    (word_to_hex_string v204))
                                                          else
                                                            if ¬b'6 ∧ ¬b'4 then
                                                              let (imm, strm3) := immediate32 (opc :: strm2');
                                                              Zinst.Zfull_inst
                                                                (p,
                                                                  instruction.Zjcc
                                                                    (num2Zcond
                                                                        (w2n (v2w [b'3, b'2, b'1, b'0] : word (Fin 4))),
                                                                      imm),
                                                                  strm3)
                                                            else
                                                              if ¬b'6 ∧ b'4 then
                                                                let (_, (rm, strm3)) := readModRM (REX, opc :: strm2');
                                                                Zinst.Zfull_inst
                                                                  (p,
                                                                    instruction.Zset
                                                                      (num2Zcond
                                                                          (w2n
                                                                            (v2w [b'3, b'2, b'1, b'0] : word (Fin 4))),
                                                                        have_rex, rm),
                                                                    strm3)
                                                              else
                                                                if b'6 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 then
                                                                  let (reg, (rm, strm3)) :=
                                                                    readModRM (REX, opc :: strm2');
                                                                  Zinst.Zfull_inst
                                                                    (p,
                                                                      instruction.Zxadd
                                                                        (OpSize
                                                                            (have_rex, x64.REX.W REX, v2w [b'0],
                                                                              op_size_override),
                                                                          rm, reg),
                                                                      strm3)
                                                                else
                                                                  if b'6 ∧ ¬b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ b'1 ∧ ¬b'0 then
                                                                    let (reg, (rm, strm3)) :=
                                                                      readOpcodeModRM (REX, opc :: strm2');
                                                                    let (imm, strm4) := oimmediate8 strm3;
                                                                    let (a0, a2) :=
                                                                      (num2sse_compare (w2n imm), rm_to_xmm_mem rm);
                                                                    match p with
                                                                    | [] =>
                                                                      Zinst.Zfull_inst
                                                                        (p, instruction.SSE (SSE.CMPPS (a0, reg, a2)),
                                                                          strm4)
                                                                    | v2 :: v3 =>
                                                                      match v3 with
                                                                      | [] =>
                                                                        if v2 = n2w 102 then
                                                                          Zinst.Zfull_inst
                                                                            (p,
                                                                              instruction.SSE (SSE.CMPPD (a0, reg, a2)),
                                                                              strm4)
                                                                        else
                                                                          if v2 = n2w 243 then
                                                                            Zinst.Zfull_inst
                                                                              (p,
                                                                                instruction.SSE
                                                                                  (SSE.CMPSS (a0, reg, a2)),
                                                                                strm4)
                                                                          else
                                                                            if v2 = n2w 242 then
                                                                              Zinst.Zfull_inst
                                                                                (p,
                                                                                  instruction.SSE
                                                                                    (SSE.CMPSD (a0, reg, a2)),
                                                                                  strm4)
                                                                            else
                                                                              Zinst.Zfull_inst
                                                                                (p,
                                                                                  instruction.SSE
                                                                                    (SSE.CMPPS (a0, reg, a2)),
                                                                                  strm4)
                                                                      | _ :: _ =>
                                                                        Zinst.Zfull_inst
                                                                          (p, instruction.SSE (SSE.CMPPS (a0, reg, a2)),
                                                                            strm4)
                                                                  else
                                                                    Zinst.Zdec_fail
                                                                      (APPEND (lit "Unsupported opcode: 0F ")
                                                                        (word_to_hex_string v204))
                                                        else
                                                          if ¬b'6 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ ¬b'0 then
                                                            let (reg, (rm, strm3)) :=
                                                              readOpcodeModRM (REX, opc :: strm2');
                                                            let (a0, a1) := (xmm_mem.xmm_reg reg, rm_to_xmm_mem rm);
                                                            match p with
                                                            | [] =>
                                                              Zinst.Zfull_inst
                                                                (p, instruction.SSE (SSE.MOVUP_D_S (False, a0, a1)),
                                                                  strm3)
                                                            | v2 :: v3 =>
                                                              match v3 with
                                                              | [] =>
                                                                if v2 = n2w 102 then
                                                                  Zinst.Zfull_inst
                                                                    (p, instruction.SSE (SSE.MOVUP_D_S (True, a0, a1)),
                                                                      strm3)
                                                                else
                                                                  if v2 = n2w 242 then
                                                                    Zinst.Zfull_inst
                                                                      (p, instruction.SSE (SSE.MOVSD (a0, a1)), strm3)
                                                                  else
                                                                    if v2 = n2w 243 then
                                                                      Zinst.Zfull_inst
                                                                        (p, instruction.SSE (SSE.MOVSS (a0, a1)), strm3)
                                                                    else
                                                                      Zinst.Zfull_inst
                                                                        (p,
                                                                          instruction.SSE
                                                                            (SSE.MOVUP_D_S (False, a0, a1)),
                                                                          strm3)
                                                              | _ :: _ =>
                                                                Zinst.Zfull_inst
                                                                  (p, instruction.SSE (SSE.MOVUP_D_S (False, a0, a1)),
                                                                    strm3)
                                                          else
                                                            if ¬b'6 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ b'0 then
                                                              let (reg, (rm, strm3)) :=
                                                                readOpcodeModRM (REX, opc :: strm2');
                                                              let (a0, a1) := (rm_to_xmm_mem rm, xmm_mem.xmm_reg reg);
                                                              match p with
                                                              | [] =>
                                                                Zinst.Zfull_inst
                                                                  (p, instruction.SSE (SSE.MOVUP_D_S (False, a0, a1)),
                                                                    strm3)
                                                              | v2 :: v3 =>
                                                                match v3 with
                                                                | [] =>
                                                                  if v2 = n2w 102 then
                                                                    Zinst.Zfull_inst
                                                                      (p,
                                                                        instruction.SSE (SSE.MOVUP_D_S (True, a0, a1)),
                                                                        strm3)
                                                                  else
                                                                    if v2 = n2w 242 then
                                                                      Zinst.Zfull_inst
                                                                        (p, instruction.SSE (SSE.MOVSD (a0, a1)), strm3)
                                                                    else
                                                                      if v2 = n2w 243 then
                                                                        Zinst.Zfull_inst
                                                                          (p, instruction.SSE (SSE.MOVSS (a0, a1)),
                                                                            strm3)
                                                                      else
                                                                        Zinst.Zfull_inst
                                                                          (p,
                                                                            instruction.SSE
                                                                              (SSE.MOVUP_D_S (False, a0, a1)),
                                                                            strm3)
                                                                | _ :: _ =>
                                                                  Zinst.Zfull_inst
                                                                    (p, instruction.SSE (SSE.MOVUP_D_S (False, a0, a1)),
                                                                      strm3)
                                                            else
                                                              if ¬b'6 ∧ b'4 ∧ b'3 ∧ b'2 ∧ b'1 ∧ b'0 then
                                                                let (_, (_, strm3)) :=
                                                                  readOpcodeModRM (REX, opc :: strm2');
                                                                Zinst.Zfull_inst
                                                                  (p, instruction.Znop (LENGTH strm), strm3)
                                                              else
                                                                if b'6 ∧ ¬b'4 then
                                                                  let (reg, (rm, strm3)) :=
                                                                    readModRM (REX, opc :: strm2');
                                                                  Zinst.Zfull_inst
                                                                    (p,
                                                                      instruction.Zmov
                                                                        (num2Zcond
                                                                            (w2n
                                                                              (v2w [b'3, b'2, b'1, b'0] :
                                                                                word (Fin 4))),
                                                                          OpSize
                                                                            (True, x64.REX.W REX, n2w 1,
                                                                              op_size_override),
                                                                          Zdest_src.Zr_rm (reg, rm)),
                                                                      strm3)
                                                                else
                                                                  if b'6 ∧ b'4 ∧ ¬b'3 ∧ ¬b'2 ∧ ¬b'1 ∧ b'0 then
                                                                    let (reg, (rm, strm3)) :=
                                                                      readOpcodeModRM (REX, opc :: strm2');
                                                                    let a1 := rm_to_xmm_mem rm;
                                                                    match p with
                                                                    | [] =>
                                                                      Zinst.Zfull_inst
                                                                        (p, instruction.SSE (SSE.SQRTPS (reg, a1)),
                                                                          strm3)
                                                                    | v2 :: v3 =>
                                                                      match v3 with
                                                                      | [] =>
                                                                        if v2 = n2w 102 then
                                                                          Zinst.Zfull_inst
                                                                            (p, instruction.SSE (SSE.SQRTPD (reg, a1)),
                                                                              strm3)
                                                                        else
                                                                          if v2 = n2w 243 then
                                                                            Zinst.Zfull_inst
                                                                              (p,
                                                                                instruction.SSE (SSE.SQRTSS (reg, a1)),
                                                                                strm3)
                                                                          else
                                                                            if v2 = n2w 242 then
                                                                              Zinst.Zfull_inst
                                                                                (p,
                                                                                  instruction.SSE
                                                                                    (SSE.SQRTSD (reg, a1)),
                                                                                  strm3)
                                                                            else
                                                                              Zinst.Zfull_inst
                                                                                (p,
                                                                                  instruction.SSE
                                                                                    (SSE.SQRTPS (reg, a1)),
                                                                                  strm3)
                                                                      | _ :: _ =>
                                                                        Zinst.Zfull_inst
                                                                          (p, instruction.SSE (SSE.SQRTPS (reg, a1)),
                                                                            strm3)
                                                                  else
                                                                    if b'6 ∧ b'4 ∧ ¬b'3 ∧ b'2 then
                                                                      let (reg, (rm, strm3)) :=
                                                                        readOpcodeModRM (REX, opc :: strm2');
                                                                      let (a0, a2) :=
                                                                        (num2sse_logic
                                                                            (w2n (v2w [b'1, b'0] : word (Fin 2))),
                                                                          rm_to_xmm_mem rm);
                                                                      match p with
                                                                      | [] =>
                                                                        Zinst.Zfull_inst
                                                                          (p,
                                                                            instruction.SSE
                                                                              (SSE.logic_PS (a0, reg, a2)),
                                                                            strm3)
                                                                      | v2 :: v3 =>
                                                                        if v2 = n2w 102 then
                                                                          match v3 with
                                                                          | [] =>
                                                                            Zinst.Zfull_inst
                                                                              (p,
                                                                                instruction.SSE
                                                                                  (SSE.logic_PD (a0, reg, a2)),
                                                                                strm3)
                                                                          | _ :: _ =>
                                                                            Zinst.Zfull_inst
                                                                              (p,
                                                                                instruction.SSE
                                                                                  (SSE.logic_PS (a0, reg, a2)),
                                                                                strm3)
                                                                        else
                                                                          Zinst.Zfull_inst
                                                                            (p,
                                                                              instruction.SSE
                                                                                (SSE.logic_PS (a0, reg, a2)),
                                                                              strm3)
                                                                    else
                                                                      if b'6 ∧ b'4 ∧ b'3 then
                                                                        let (reg, (rm, strm3)) :=
                                                                          readOpcodeModRM (REX, opc :: strm2');
                                                                        let a1 := rm_to_xmm_mem rm;
                                                                        match
                                                                          ((v2w [b'2, b'1, b'0], p) :
                                                                            word (Fin 3) × List (word (Fin 8))) with
                                                                        | (v, v1) =>
                                                                          match v1 with
                                                                          | [] =>
                                                                            if v = n2w 0 then
                                                                              Zinst.Zfull_inst
                                                                                (p,
                                                                                  instruction.SSE
                                                                                    (SSE.bin_PS
                                                                                      (sse_binop.sse_add, reg, a1)),
                                                                                  strm3)
                                                                            else
                                                                              if v = n2w 1 then
                                                                                Zinst.Zfull_inst
                                                                                  (p,
                                                                                    instruction.SSE
                                                                                      (SSE.bin_PS
                                                                                        (sse_binop.sse_mul, reg, a1)),
                                                                                    strm3)
                                                                              else
                                                                                if v = n2w 2 then
                                                                                  Zinst.Zfull_inst
                                                                                    (p,
                                                                                      instruction.SSE
                                                                                        (SSE.CVTPS2PD (reg, a1)),
                                                                                      strm3)
                                                                                else
                                                                                  if v = n2w 3 then
                                                                                    Zinst.Zfull_inst
                                                                                      (p,
                                                                                        instruction.SSE
                                                                                          (SSE.CVTDQ2PS (reg, a1)),
                                                                                        strm3)
                                                                                  else
                                                                                    if v = n2w 4 then
                                                                                      Zinst.Zfull_inst
                                                                                        (p,
                                                                                          instruction.SSE
                                                                                            (SSE.bin_PS
                                                                                              (sse_binop.sse_sub, reg,
                                                                                                a1)),
                                                                                          strm3)
                                                                                    else
                                                                                      if v = n2w 5 then
                                                                                        Zinst.Zfull_inst
                                                                                          (p,
                                                                                            instruction.SSE
                                                                                              (SSE.bin_PS
                                                                                                (sse_binop.sse_min, reg,
                                                                                                  a1)),
                                                                                            strm3)
                                                                                      else
                                                                                        if v = n2w 6 then
                                                                                          Zinst.Zfull_inst
                                                                                            (p,
                                                                                              instruction.SSE
                                                                                                (SSE.bin_PS
                                                                                                  (sse_binop.sse_div,
                                                                                                    reg, a1)),
                                                                                              strm3)
                                                                                        else
                                                                                          if v = n2w 7 then
                                                                                            Zinst.Zfull_inst
                                                                                              (p,
                                                                                                instruction.SSE
                                                                                                  (SSE.bin_PS
                                                                                                    (sse_binop.sse_max,
                                                                                                      reg, a1)),
                                                                                                strm3)
                                                                                          else ARB
                                                                          | v18 :: v19 =>
                                                                            if v = n2w 0 then
                                                                              match v19 with
                                                                              | [] =>
                                                                                if v18 = n2w 102 then
                                                                                  Zinst.Zfull_inst
                                                                                    (p,
                                                                                      instruction.SSE
                                                                                        (SSE.bin_PD
                                                                                          (sse_binop.sse_add, reg, a1)),
                                                                                      strm3)
                                                                                else
                                                                                  if v18 = n2w 243 then
                                                                                    Zinst.Zfull_inst
                                                                                      (p,
                                                                                        instruction.SSE
                                                                                          (SSE.bin_SS
                                                                                            (sse_binop.sse_add, reg,
                                                                                              a1)),
                                                                                        strm3)
                                                                                  else
                                                                                    if v18 = n2w 242 then
                                                                                      Zinst.Zfull_inst
                                                                                        (p,
                                                                                          instruction.SSE
                                                                                            (SSE.bin_SD
                                                                                              (sse_binop.sse_add, reg,
                                                                                                a1)),
                                                                                          strm3)
                                                                                    else
                                                                                      Zinst.Zfull_inst
                                                                                        (p,
                                                                                          instruction.SSE
                                                                                            (SSE.bin_PS
                                                                                              (sse_binop.sse_add, reg,
                                                                                                a1)),
                                                                                          strm3)
                                                                              | _ :: _ =>
                                                                                Zinst.Zfull_inst
                                                                                  (p,
                                                                                    instruction.SSE
                                                                                      (SSE.bin_PS
                                                                                        (sse_binop.sse_add, reg, a1)),
                                                                                    strm3)
                                                                            else
                                                                              if v = n2w 1 then
                                                                                match v19 with
                                                                                | [] =>
                                                                                  if v18 = n2w 102 then
                                                                                    Zinst.Zfull_inst
                                                                                      (p,
                                                                                        instruction.SSE
                                                                                          (SSE.bin_PD
                                                                                            (sse_binop.sse_mul, reg,
                                                                                              a1)),
                                                                                        strm3)
                                                                                  else
                                                                                    if v18 = n2w 243 then
                                                                                      Zinst.Zfull_inst
                                                                                        (p,
                                                                                          instruction.SSE
                                                                                            (SSE.bin_SS
                                                                                              (sse_binop.sse_mul, reg,
                                                                                                a1)),
                                                                                          strm3)
                                                                                    else
                                                                                      if v18 = n2w 242 then
                                                                                        Zinst.Zfull_inst
                                                                                          (p,
                                                                                            instruction.SSE
                                                                                              (SSE.bin_SD
                                                                                                (sse_binop.sse_mul, reg,
                                                                                                  a1)),
                                                                                            strm3)
                                                                                      else
                                                                                        Zinst.Zfull_inst
                                                                                          (p,
                                                                                            instruction.SSE
                                                                                              (SSE.bin_PS
                                                                                                (sse_binop.sse_mul, reg,
                                                                                                  a1)),
                                                                                            strm3)
                                                                                | _ :: _ =>
                                                                                  Zinst.Zfull_inst
                                                                                    (p,
                                                                                      instruction.SSE
                                                                                        (SSE.bin_PS
                                                                                          (sse_binop.sse_mul, reg, a1)),
                                                                                      strm3)
                                                                              else
                                                                                if v = n2w 2 then
                                                                                  match v19 with
                                                                                  | [] =>
                                                                                    if v18 = n2w 102 then
                                                                                      Zinst.Zfull_inst
                                                                                        (p,
                                                                                          instruction.SSE
                                                                                            (SSE.CVTPD2PS (reg, a1)),
                                                                                          strm3)
                                                                                    else
                                                                                      if v18 = n2w 243 then
                                                                                        Zinst.Zfull_inst
                                                                                          (p,
                                                                                            instruction.SSE
                                                                                              (SSE.CVTSS2SD (reg, a1)),
                                                                                            strm3)
                                                                                      else
                                                                                        if v18 = n2w 242 then
                                                                                          Zinst.Zfull_inst
                                                                                            (p,
                                                                                              instruction.SSE
                                                                                                (SSE.CVTSD2SS
                                                                                                  (reg, a1)),
                                                                                              strm3)
                                                                                        else
                                                                                          Zinst.Zfull_inst
                                                                                            (p,
                                                                                              instruction.SSE
                                                                                                (SSE.CVTPS2PD
                                                                                                  (reg, a1)),
                                                                                              strm3)
                                                                                  | _ :: _ =>
                                                                                    Zinst.Zfull_inst
                                                                                      (p,
                                                                                        instruction.SSE
                                                                                          (SSE.CVTPS2PD (reg, a1)),
                                                                                        strm3)
                                                                                else
                                                                                  if v = n2w 3 then
                                                                                    match v19 with
                                                                                    | [] =>
                                                                                      if v18 = n2w 102 then
                                                                                        Zinst.Zfull_inst
                                                                                          (p,
                                                                                            instruction.SSE
                                                                                              (SSE.CVTPS2DQ
                                                                                                (False, reg, a1)),
                                                                                            strm3)
                                                                                      else
                                                                                        if v18 = n2w 243 then
                                                                                          Zinst.Zfull_inst
                                                                                            (p,
                                                                                              instruction.SSE
                                                                                                (SSE.CVTPS2DQ
                                                                                                  (True, reg, a1)),
                                                                                              strm3)
                                                                                        else
                                                                                          if v18 = n2w 242 then
                                                                                            Zinst.Zdec_fail
                                                                                              (APPEND
                                                                                                (lit
                                                                                                  "Unsupported opcode: 0F ")
                                                                                                (word_to_hex_string
                                                                                                  v204))
                                                                                          else
                                                                                            Zinst.Zfull_inst
                                                                                              (p,
                                                                                                instruction.SSE
                                                                                                  (SSE.CVTDQ2PS
                                                                                                    (reg, a1)),
                                                                                                strm3)
                                                                                    | _ :: _ =>
                                                                                      Zinst.Zfull_inst
                                                                                        (p,
                                                                                          instruction.SSE
                                                                                            (SSE.CVTDQ2PS (reg, a1)),
                                                                                          strm3)
                                                                                  else
                                                                                    if v = n2w 4 then
                                                                                      match v19 with
                                                                                      | [] =>
                                                                                        if v18 = n2w 102 then
                                                                                          Zinst.Zfull_inst
                                                                                            (p,
                                                                                              instruction.SSE
                                                                                                (SSE.bin_PD
                                                                                                  (sse_binop.sse_sub,
                                                                                                    reg, a1)),
                                                                                              strm3)
                                                                                        else
                                                                                          if v18 = n2w 243 then
                                                                                            Zinst.Zfull_inst
                                                                                              (p,
                                                                                                instruction.SSE
                                                                                                  (SSE.bin_SS
                                                                                                    (sse_binop.sse_sub,
                                                                                                      reg, a1)),
                                                                                                strm3)
                                                                                          else
                                                                                            if v18 = n2w 242 then
                                                                                              Zinst.Zfull_inst
                                                                                                (p,
                                                                                                  instruction.SSE
                                                                                                    (SSE.bin_SD
                                                                                                      (sse_binop.sse_sub,
                                                                                                        reg, a1)),
                                                                                                  strm3)
                                                                                            else
                                                                                              Zinst.Zfull_inst
                                                                                                (p,
                                                                                                  instruction.SSE
                                                                                                    (SSE.bin_PS
                                                                                                      (sse_binop.sse_sub,
                                                                                                        reg, a1)),
                                                                                                  strm3)
                                                                                      | _ :: _ =>
                                                                                        Zinst.Zfull_inst
                                                                                          (p,
                                                                                            instruction.SSE
                                                                                              (SSE.bin_PS
                                                                                                (sse_binop.sse_sub, reg,
                                                                                                  a1)),
                                                                                            strm3)
                                                                                    else
                                                                                      if v = n2w 5 then
                                                                                        match v19 with
                                                                                        | [] =>
                                                                                          if v18 = n2w 102 then
                                                                                            Zinst.Zfull_inst
                                                                                              (p,
                                                                                                instruction.SSE
                                                                                                  (SSE.bin_PD
                                                                                                    (sse_binop.sse_min,
                                                                                                      reg, a1)),
                                                                                                strm3)
                                                                                          else
                                                                                            if v18 = n2w 243 then
                                                                                              Zinst.Zfull_inst
                                                                                                (p,
                                                                                                  instruction.SSE
                                                                                                    (SSE.bin_SS
                                                                                                      (sse_binop.sse_min,
                                                                                                        reg, a1)),
                                                                                                  strm3)
                                                                                            else
                                                                                              if v18 = n2w 242 then
                                                                                                Zinst.Zfull_inst
                                                                                                  (p,
                                                                                                    instruction.SSE
                                                                                                      (SSE.bin_SD
                                                                                                        (sse_binop.sse_min,
                                                                                                          reg, a1)),
                                                                                                    strm3)
                                                                                              else
                                                                                                Zinst.Zfull_inst
                                                                                                  (p,
                                                                                                    instruction.SSE
                                                                                                      (SSE.bin_PS
                                                                                                        (sse_binop.sse_min,
                                                                                                          reg, a1)),
                                                                                                    strm3)
                                                                                        | _ :: _ =>
                                                                                          Zinst.Zfull_inst
                                                                                            (p,
                                                                                              instruction.SSE
                                                                                                (SSE.bin_PS
                                                                                                  (sse_binop.sse_min,
                                                                                                    reg, a1)),
                                                                                              strm3)
                                                                                      else
                                                                                        if v = n2w 6 then
                                                                                          match v19 with
                                                                                          | [] =>
                                                                                            if v18 = n2w 102 then
                                                                                              Zinst.Zfull_inst
                                                                                                (p,
                                                                                                  instruction.SSE
                                                                                                    (SSE.bin_PD
                                                                                                      (sse_binop.sse_div,
                                                                                                        reg, a1)),
                                                                                                  strm3)
                                                                                            else
                                                                                              if v18 = n2w 243 then
                                                                                                Zinst.Zfull_inst
                                                                                                  (p,
                                                                                                    instruction.SSE
                                                                                                      (SSE.bin_SS
                                                                                                        (sse_binop.sse_div,
                                                                                                          reg, a1)),
                                                                                                    strm3)
                                                                                              else
                                                                                                if v18 = n2w 242 then
                                                                                                  Zinst.Zfull_inst
                                                                                                    (p,
                                                                                                      instruction.SSE
                                                                                                        (SSE.bin_SD
                                                                                                          (sse_binop.sse_div,
                                                                                                            reg, a1)),
                                                                                                      strm3)
                                                                                                else
                                                                                                  Zinst.Zfull_inst
                                                                                                    (p,
                                                                                                      instruction.SSE
                                                                                                        (SSE.bin_PS
                                                                                                          (sse_binop.sse_div,
                                                                                                            reg, a1)),
                                                                                                      strm3)
                                                                                          | _ :: _ =>
                                                                                            Zinst.Zfull_inst
                                                                                              (p,
                                                                                                instruction.SSE
                                                                                                  (SSE.bin_PS
                                                                                                    (sse_binop.sse_div,
                                                                                                      reg, a1)),
                                                                                                strm3)
                                                                                        else
                                                                                          if v = n2w 7 then
                                                                                            match v19 with
                                                                                            | [] =>
                                                                                              if v18 = n2w 102 then
                                                                                                Zinst.Zfull_inst
                                                                                                  (p,
                                                                                                    instruction.SSE
                                                                                                      (SSE.bin_PD
                                                                                                        (sse_binop.sse_max,
                                                                                                          reg, a1)),
                                                                                                    strm3)
                                                                                              else
                                                                                                if v18 = n2w 243 then
                                                                                                  Zinst.Zfull_inst
                                                                                                    (p,
                                                                                                      instruction.SSE
                                                                                                        (SSE.bin_SS
                                                                                                          (sse_binop.sse_max,
                                                                                                            reg, a1)),
                                                                                                      strm3)
                                                                                                else
                                                                                                  if v18 = n2w 242 then
                                                                                                    Zinst.Zfull_inst
                                                                                                      (p,
                                                                                                        instruction.SSE
                                                                                                          (SSE.bin_SD
                                                                                                            (sse_binop.sse_max,
                                                                                                              reg, a1)),
                                                                                                        strm3)
                                                                                                  else
                                                                                                    Zinst.Zfull_inst
                                                                                                      (p,
                                                                                                        instruction.SSE
                                                                                                          (SSE.bin_PS
                                                                                                            (sse_binop.sse_max,
                                                                                                              reg, a1)),
                                                                                                        strm3)
                                                                                            | _ :: _ =>
                                                                                              Zinst.Zfull_inst
                                                                                                (p,
                                                                                                  instruction.SSE
                                                                                                    (SSE.bin_PS
                                                                                                      (sse_binop.sse_max,
                                                                                                        reg, a1)),
                                                                                                  strm3)
                                                                                          else ARB
                                                                      else
                                                                        Zinst.Zdec_fail
                                                                          (APPEND (lit "Unsupported opcode: 0F ")
                                                                            (word_to_hex_string v204))
                                          else
                                            Zinst.Zdec_fail
                                              (APPEND (lit "Unsupported opcode: ")
                                                (word_to_hex_string
                                                  (v2w [False, False, opc'2, opc'1, False, True, True, True] :
                                                    word (Fin 8))))
                                        else
                                          Zinst.Zdec_fail
                                            (APPEND (lit "Unsupported opcode: ")
                                              (word_to_hex_string
                                                (v2w [False, False, opc'2, opc'1, opc'0, True, True, False] :
                                                  word (Fin 8))))
                                    else
                                      let size := OpSize (have_rex, x64.REX.W REX, v2w [v'0'], op_size_override);
                                      let (imm, strm3) := immediate (size, strm2);
                                      Zinst.Zfull_inst
                                        (p,
                                          instruction.Zbinop
                                            (num2Zbinop_name (w2n (v2w [opc'2, opc'1, opc'0] : word (Fin 3))), size,
                                              Zdest_src.Zrm_i (Zrm.Zr Zreg.RAX, imm)),
                                          strm3)
                                else
                                  match v199 with
                                  | (x'0, v'0) =>
                                    let (reg, (rm, strm3)) := readModRM (REX, strm2);
                                    Zinst.Zfull_inst
                                      (p,
                                        instruction.Zbinop
                                          (num2Zbinop_name (w2n (v2w [opc'2, opc'1, opc'0] : word (Fin 3))),
                                            OpSize (have_rex, x64.REX.W REX, v2w [v'0], op_size_override),
                                            if (v2w [x'0] : word (Fin 1)) = n2w 0 then Zdest_src.Zrm_r (rm, reg)
                                            else Zdest_src.Zr_rm (reg, rm)),
                                        strm3)

/- HOL4: ∀state.
    x64_fetch state =
    FST (SND (FOR (19,0,(λi state. ((),(SND state).MEM ((SND state).RIP + n2w i)::FST state,SND state))) ([],state))) -/
def x64_fetch (state : x64_state) : List (word (Fin 8)) :=
  Prod.fst
    (Prod.snd
      (FOR
        (19, 0, fun i state =>
          (PUnit.unit,
            x64_state.MEM (Prod.snd state) (word_add (x64_state.RIP (Prod.snd state)) (n2w i)) :: Prod.fst state,
            Prod.snd state))
        ([], state)))

/- HOL4: ∀state.
    x64_next state =
    case x64_decode (x64_fetch state) of
      Zdec_fail s0 => SND (raise'exception (FAILURE s0) state)
    | Zfull_inst (v2,i,NONE) => SND (raise'exception (FAILURE "not enough bytes") state)
    | Zfull_inst (v2,i,SOME strm1) => Run i (state with RIP := state.RIP + n2w (20 − LENGTH strm1)) -/
def x64_next (state : x64_state) : x64_state :=
  match x64_decode (x64_fetch state) with
  | .Zdec_fail s0 => Prod.snd (raise'exception (exception.FAILURE s0) state : Unit × x64_state)
  | .Zfull_inst v1 =>
    match v1 with
    | (_, v3) =>
      match v3 with
      | (i, v5) =>
        match v5 with
        | none => Prod.snd (raise'exception (exception.FAILURE (lit "not enough bytes")) state : Unit × x64_state)
        | some strm1 => Run i { state with RIP := word_add (x64_state.RIP state) (n2w ((20 : Nat) - LENGTH strm1)) }

/- HOL4: Zcond2num Z_O = 0 ∧ Zcond2num Z_NO = 1 ∧ Zcond2num Z_B = 2 ∧ Zcond2num Z_NB = 3 ∧ Zcond2num Z_E = 4 ∧
  Zcond2num Z_NE = 5 ∧ Zcond2num Z_NA = 6 ∧ Zcond2num Z_A = 7 ∧ Zcond2num Z_S = 8 ∧ Zcond2num Z_NS = 9 ∧
  Zcond2num Z_P = 10 ∧ Zcond2num Z_NP = 11 ∧ Zcond2num Z_L = 12 ∧ Zcond2num Z_NL = 13 ∧ Zcond2num Z_NG = 14 ∧
  Zcond2num Z_G = 15 ∧ Zcond2num Z_ALWAYS = 16 -/
def Zcond2num : Zcond → Nat
  | Zcond.Z_O => 0
  | Zcond.Z_NO => 1
  | Zcond.Z_B => 2
  | Zcond.Z_NB => 3
  | Zcond.Z_E => 4
  | Zcond.Z_NE => 5
  | Zcond.Z_NA => 6
  | Zcond.Z_A => 7
  | Zcond.Z_S => 8
  | Zcond.Z_NS => 9
  | Zcond.Z_P => 10
  | Zcond.Z_NP => 11
  | Zcond.Z_L => 12
  | Zcond.Z_NL => 13
  | Zcond.Z_NG => 14
  | Zcond.Z_G => 15
  | Zcond.Z_ALWAYS => 16

/- HOL4: ∀imm.
    e_imm32 imm =
    if 0xFFFFFFFF80000000w ≤ imm ∧ imm ≤ 0x7FFFFFFFw then [(7 >< 0) imm; (15 >< 8) imm; (23 >< 16) imm; (31 >< 24) imm]
    else [] -/
def e_imm32 (imm : word (Fin 64)) : List (word (Fin 8)) :=
  if word_le (n2w 18446744071562067968) imm ∧ word_le imm (n2w 2147483647) then
    [word_extract 7 0 imm, word_extract 15 8 imm, word_extract 23 16 imm, word_extract 31 24 imm]
  else []

/- HOL4: Zbinop_name2num Zadd = 0 ∧ Zbinop_name2num Zor = 1 ∧ Zbinop_name2num Zadc = 2 ∧ Zbinop_name2num Zsbb = 3 ∧
  Zbinop_name2num Zand = 4 ∧ Zbinop_name2num Zsub = 5 ∧ Zbinop_name2num Zxor = 6 ∧ Zbinop_name2num Zcmp = 7 ∧
  Zbinop_name2num Zrol = 8 ∧ Zbinop_name2num Zror = 9 ∧ Zbinop_name2num Zrcl = 10 ∧ Zbinop_name2num Zrcr = 11 ∧
  Zbinop_name2num Zshl = 12 ∧ Zbinop_name2num Zshr = 13 ∧ Zbinop_name2num Ztest = 14 ∧ Zbinop_name2num Zsar = 15 -/
def Zbinop_name2num : Zbinop_name → Nat
  | Zbinop_name.Zadd => 0
  | Zbinop_name.Zor => 1
  | Zbinop_name.Zadc => 2
  | Zbinop_name.Zsbb => 3
  | Zbinop_name.Zand => 4
  | Zbinop_name.Zsub => 5
  | Zbinop_name.Zxor => 6
  | Zbinop_name.Zcmp => 7
  | Zbinop_name.Zrol => 8
  | Zbinop_name.Zror => 9
  | Zbinop_name.Zrcl => 10
  | Zbinop_name.Zrcr => 11
  | Zbinop_name.Zshl => 12
  | Zbinop_name.Zshr => 13
  | Zbinop_name.Ztest => 14
  | Zbinop_name.Zsar => 15

/- HOL4: Zbit_test_name2num Zbt = 0 ∧ Zbit_test_name2num Zbts = 1 ∧ Zbit_test_name2num Zbtr = 2 ∧ Zbit_test_name2num Zbtc = 3 -/
def Zbit_test_name2num : Zbit_test_name → Nat
  | Zbit_test_name.Zbt => 0
  | Zbit_test_name.Zbts => 1
  | Zbit_test_name.Zbtr => 2
  | Zbit_test_name.Zbtc => 3

/- HOL4: ∀imm. e_imm8 imm = if 0xFFFFFFFFFFFFFF80w ≤ imm ∧ imm ≤ 127w then [(7 >< 0) imm] else [] -/
def e_imm8 (imm : word (Fin 64)) : List (word (Fin 8)) :=
  if word_le (n2w 18446744073709551488) imm ∧ word_le imm (n2w 127) then [word_extract 7 0 imm] else []

/- HOL4: ∀imm.
    e_imm_8_32 imm =
    case e_imm8 imm of [] => (case e_imm32 imm of [] => (8,[]) | v2::v3 => (4,v2::v3)) | v4::v5 => (1,v4::v5) -/
def e_imm_8_32 (imm : word (Fin 64)) : Nat × List (word (Fin 8)) :=
  match e_imm8 imm with
  | [] =>
    (match e_imm32 imm with
    | [] => (8, [])
    | v2 :: v3 => (4, v2 :: v3))
  | v4 :: v5 => (1, v4 :: v5)

/- HOL4: ∀r rm.
    e_ModRM (r,rm) =
    case rm of
      Zm (NONE,ZnoBase,displacement) =>
        (case e_imm32 displacement of
           [] => NONE
         | v2::v3 => SOME (0w @@ (3 >< 3) r @@ 0w,[0w @@ (2 >< 0) r @@ 4w; 37w] ⧺ v2::v3))
    | Zm (NONE,ZregBase base',displacement) =>
      (let
         base = n2w (Zreg2num base');
         base20 = (2 >< 0) base;
         (s,l) = if displacement = 0w ∧ base20 ≠ 5w then (0,[]) else e_imm_8_32 displacement
       in
         if s ∈ {0; 1; 4} then
           SOME
             (0w @@ (3 >< 3) r @@ 0w @@ (3 >< 3) base,
              (case s of 0 => 0w | 1 => 1w | v => 2w) @@ (2 >< 0) r @@ base20::
                (if base20 = 4w then [4w @@ base20] else []) ⧺ l)
         else NONE)
    | Zm (NONE,ZripBase,displacement) => SOME (0w @@ (3 >< 3) r @@ 0w,0w @@ (2 >< 0) r @@ 5w::e_imm32 displacement)
    | Zm (SOME (ss,index),ZnoBase,displacement) =>
      (let
         i = n2w (Zreg2num index)
       in
         case e_imm32 displacement of
           [] => NONE
         | v2::v3 =>
           SOME (0w @@ (3 >< 3) r @@ (3 >< 3) i @@ 0w,[0w @@ (2 >< 0) r @@ 4w; ss @@ (2 >< 0) i @@ 5w] ⧺ v2::v3))
    | Zm (SOME (ss,index),ZregBase base,displacement) =>
      (let
         b = n2w (Zreg2num base);
         i = n2w (Zreg2num index);
         b20 = (2 >< 0) b;
         (s,l) = if displacement = 0w ∧ b20 ≠ 5w then (0,[]) else e_imm_8_32 displacement
       in
         if s ∈ {0; 1; 4} then
           SOME
             (0w @@ (3 >< 3) r @@ (3 >< 3) i @@ (3 >< 3) b,
              [(case s of 0 => 0w | 1 => 1w | v => 2w) @@ (2 >< 0) r @@ 4w; ss @@ (2 >< 0) i @@ b20] ⧺ l)
         else NONE)
    | Zm (SOME (ss,index),ZripBase,displacement) => NONE
    | Zr rm =>
      (let rm = n2w (Zreg2num rm) in SOME (0w @@ (3 >< 3) r @@ 0w @@ (3 >< 3) rm,[3w @@ (2 >< 0) r @@ (2 >< 0) rm])) -/
def e_ModRM : word (Fin 4) × Zrm → Option (word (Fin 4) × List (word (Fin 8)))
  | (r, rm) =>
    match rm with
    | .Zm v5 =>
      (match v5 with
      | (v9, v10) =>
        match v10 with
        | (v13, displacement) =>
          match v9 with
          | none =>
            (match v13 with
            | .ZnoBase =>
              (match e_imm32 displacement with
              | [] => none
              | v2 :: v3 =>
                some
                  (word_concat (n2w 0 : word (Fin 1))
                      (word_concat (word_extract 3 3 r : word (Fin 1)) (n2w 0 : word (Fin 2)) : word (Fin 3)),
                    APPEND
                      [word_concat (n2w 0 : word (Fin 2))
                          (word_concat (word_extract 2 0 r : word (Fin 3)) (n2w 4 : word (Fin 3)) : word (Fin 6)),
                        n2w 37]
                      (v2 :: v3)))
            | .ZregBase base' =>
              let base := (n2w (Zreg2num base') : word (Fin 4));
              let base20 := (word_extract 2 0 base : word (Fin 3));
              let (s, l) := if displacement = n2w 0 ∧ ¬base20 = n2w 5 then (0, []) else e_imm_8_32 displacement;
              if IN s (INSERT 0 (INSERT 1 (INSERT 4 EMPTY))) then
                some
                  (word_concat (n2w 0 : word (Fin 1))
                      (word_concat (word_extract 3 3 r : word (Fin 1))
                          (word_concat (n2w 0 : word (Fin 1)) (word_extract 3 3 base : word (Fin 1)) : word (Fin 2)) :
                        word (Fin 3)),
                    APPEND
                      (word_concat (if s = 0 then n2w 0 else if s = 1 then n2w 1 else n2w 2 : word (Fin 2))
                          (word_concat (word_extract 2 0 r : word (Fin 3)) base20 : word (Fin 6)) ::
                        if base20 = n2w 4 then [word_concat (n2w 4 : word (Fin 5)) base20] else [])
                      l)
              else none
            | .ZripBase =>
              some
                (word_concat (n2w 0 : word (Fin 1))
                    (word_concat (word_extract 3 3 r : word (Fin 1)) (n2w 0 : word (Fin 2)) : word (Fin 3)),
                  word_concat (n2w 0 : word (Fin 2))
                      (word_concat (word_extract 2 0 r : word (Fin 3)) (n2w 5 : word (Fin 3)) : word (Fin 6)) ::
                    e_imm32 displacement))
          | some v16 =>
            match v16 with
            | (ss, index) =>
              match v13 with
              | .ZnoBase =>
                (let i := (n2w (Zreg2num index) : word (Fin 4));
                match e_imm32 displacement with
                | [] => none
                | v2 :: v3 =>
                  some
                    (word_concat (n2w 0 : word (Fin 1))
                        (word_concat (word_extract 3 3 r : word (Fin 1))
                            (word_concat (word_extract 3 3 i : word (Fin 1)) (n2w 0 : word (Fin 1)) : word (Fin 2)) :
                          word (Fin 3)),
                      APPEND
                        [word_concat (n2w 0 : word (Fin 2))
                            (word_concat (word_extract 2 0 r : word (Fin 3)) (n2w 4 : word (Fin 3)) : word (Fin 6)),
                          word_concat ss
                            (word_concat (word_extract 2 0 i : word (Fin 3)) (n2w 5 : word (Fin 3)) : word (Fin 6))]
                        (v2 :: v3)))
              | .ZregBase base =>
                let b := (n2w (Zreg2num base) : word (Fin 4));
                let i := (n2w (Zreg2num index) : word (Fin 4));
                let b20 := (word_extract 2 0 b : word (Fin 3));
                let (s, l) := if displacement = n2w 0 ∧ ¬b20 = n2w 5 then (0, []) else e_imm_8_32 displacement;
                if IN s (INSERT 0 (INSERT 1 (INSERT 4 EMPTY))) then
                  some
                    (word_concat (n2w 0 : word (Fin 1))
                        (word_concat (word_extract 3 3 r : word (Fin 1))
                            (word_concat (word_extract 3 3 i : word (Fin 1)) (word_extract 3 3 b : word (Fin 1)) :
                              word (Fin 2)) :
                          word (Fin 3)),
                      APPEND
                        [word_concat (if s = 0 then n2w 0 else if s = 1 then n2w 1 else n2w 2 : word (Fin 2))
                            (word_concat (word_extract 2 0 r : word (Fin 3)) (n2w 4 : word (Fin 3)) : word (Fin 6)),
                          word_concat ss (word_concat (word_extract 2 0 i : word (Fin 3)) b20 : word (Fin 6))]
                        l)
                else none
              | .ZripBase => none)
    | .Zr rm =>
      let rm := (n2w (Zreg2num rm) : word (Fin 4));
      some
        (word_concat (n2w 0 : word (Fin 1))
            (word_concat (word_extract 3 3 r : word (Fin 1))
                (word_concat (n2w 0 : word (Fin 1)) (word_extract 3 3 rm : word (Fin 1)) : word (Fin 2)) :
              word (Fin 3)),
          [word_concat (n2w 3 : word (Fin 2))
              (word_concat (word_extract 2 0 r : word (Fin 3)) (word_extract 2 0 rm : word (Fin 3)) : word (Fin 6))])

/- HOL4: ∀rex. rex_prefix rex = if rex = 0w then [] else [4w @@ rex] -/
def rex_prefix (rex : word (Fin 4)) : List (word (Fin 8)) :=
  if rex = n2w 0 then [] else [word_concat (n2w 4 : word (Fin 4)) rex]

/- HOL4: ∀sz rex.
    e_opsize (sz,rex) =
    case sz of
      Z16 => ([102w] ⧺ rex_prefix (rex && 7w),1w)
    | Z32 => (rex_prefix (rex && 7w),1w)
    | Z64 => (rex_prefix (rex ‖ 8w),1w)
    | Z8 have_rex => (let p = rex_prefix rex in (if have_rex ∧ p = [] then [64w] else p,0w)) -/
def e_opsize : Zsize × word (Fin 4) → List (word (Fin 8)) × word (Fin 8)
  | (sz, rex) =>
    match sz with
    | .Z16 => (APPEND [n2w 102] (rex_prefix (word_and rex (n2w 7))), n2w 1)
    | .Z32 => (rex_prefix (word_and rex (n2w 7)), n2w 1)
    | .Z64 => (rex_prefix (word_or rex (n2w 8)), n2w 1)
    | .Z8 have_rex =>
      let p := rex_prefix rex;
      (if have_rex ∧ p = [] then [n2w 64] else p, n2w 0)

/- HOL4: ∀sz rm r p opc mo.
    e_gen_rm_reg (sz,rm,r,p,opc,mo) =
    case e_ModRM (r,rm) of
      NONE => []
    | SOME (rex,strm) =>
      (let (prefixes,v) = e_opsize (sz,rex) in prefixes ⧺ (p ⧺ ([opc ‖ case mo of NONE => v | SOME x => x] ⧺ strm))) -/
def e_gen_rm_reg : Zsize × Zrm × word (Fin 4) × List (word (Fin 8)) × word (Fin 8) × Option (word (Fin 8)) → List (word (Fin 8))
  | (sz, rm, r, p, opc, mo) =>
    match e_ModRM (r, rm) with
    | none => []
    | some v1 =>
      match v1 with
      | (rex, strm) =>
        let (prefixes, v) := e_opsize (sz, rex);
        APPEND prefixes
          (APPEND p
            (APPEND
              [word_or opc
                  (match mo with
                  | none => v
                  | some x => x)]
              strm))

/- HOL4: ∀imm. e_imm16 imm = if 0xFFFFFFFFFFFF8000w ≤ imm ∧ imm ≤ 32767w then [(7 >< 0) imm; (15 >< 8) imm] else [] -/
def e_imm16 (imm : word (Fin 64)) : List (word (Fin 8)) :=
  if word_le (n2w 18446744073709518848) imm ∧ word_le imm (n2w 32767) then [word_extract 7 0 imm, word_extract 15 8 imm]
  else []

/- HOL4: ∀opc1 opc2 rm.
    e_opc (opc1,opc2,rm) = case e_ModRM (w2w opc2,rm) of NONE => [] | SOME (rex,strm) => rex_prefix rex ⧺ opc1::strm -/
def e_opc : word (Fin 8) × word (Fin 3) × Zrm → List (word (Fin 8))
  | (opc1, opc2, rm) =>
    match e_ModRM (w2w opc2, rm) with
    | none => []
    | some v =>
      match v with
      | (rex, strm) => APPEND (rex_prefix rex) (opc1 :: strm)

/- HOL4: ∀imm.
    e_imm64 imm =
    [(7 >< 0) imm; (15 >< 8) imm; (23 >< 16) imm; (31 >< 24) imm; (39 >< 32) imm; (47 >< 40) imm; (55 >< 48) imm;
     (63 >< 56) imm] -/
def e_imm64 (imm : word (Fin 64)) : List (word (Fin 8)) :=
  [word_extract 7 0 imm, word_extract 15 8 imm, word_extract 23 16 imm, word_extract 31 24 imm, word_extract 39 32 imm,
    word_extract 47 40 imm, word_extract 55 48 imm, word_extract 63 56 imm]

/- HOL4: ∀sz rex imm normal.
    e_opsize_imm (sz,rex,imm,normal) =
    (let
       (prefixes,v) = e_opsize (sz,rex)
     in
       case if sz = Z64 ∧ normal then Z32 else sz of
         Z16 => (case e_imm16 imm of [] => NONE | v3::v4 => if v = 1w then SOME (prefixes,v,v3::v4) else NONE)
       | Z32 => (case e_imm32 imm of [] => NONE | v3::v4 => if v = 1w then SOME (prefixes,v,v3::v4) else NONE)
       | Z64 => if v = 1w then SOME (prefixes,v,e_imm64 imm) else NONE
       | Z8 v1 => case e_imm8 imm of [] => NONE | v3::v4 => if v = 0w then SOME (prefixes,v,v3::v4) else NONE) -/
def e_opsize_imm : Zsize × word (Fin 4) × word (Fin 64) × Prop → Option (List (word (Fin 8)) × word (Fin 8) × List (word (Fin 8)))
  | (sz, rex, imm, normal) =>
    let (prefixes, v) := e_opsize (sz, rex);
    match if sz = Zsize.Z64 ∧ normal then Zsize.Z32 else sz with
    | .Z16 =>
      (match e_imm16 imm with
      | [] => none
      | v3 :: v4 => if v = n2w 1 then some (prefixes, v, v3 :: v4) else none)
    | .Z32 =>
      (match e_imm32 imm with
      | [] => none
      | v3 :: v4 => if v = n2w 1 then some (prefixes, v, v3 :: v4) else none)
    | .Z64 => if v = n2w 1 then some (prefixes, v, e_imm64 imm) else none
    | .Z8 _ =>
      match e_imm8 imm with
      | [] => none
      | v3 :: v4 => if v = n2w 0 then some (prefixes, v, v3 :: v4) else none

/- HOL4: ∀sz imm opc.
    e_rax_imm (sz,imm,opc) =
    case e_opsize_imm (sz,0w,imm,T) of NONE => [] | SOME (prefixes,v,l) => prefixes ⧺ ([opc ‖ v] ⧺ l) -/
def e_rax_imm : Zsize × word (Fin 64) × word (Fin 8) → List (word (Fin 8))
  | (sz, imm, opc) =>
    match e_opsize_imm (sz, n2w 0, imm, True) with
    | none => []
    | some v1 =>
      match v1 with
      | (prefixes, v3) =>
        match v3 with
        | (v, l) => APPEND prefixes (APPEND [word_or opc v] l)

/- HOL4: ∀sz rm imm opc1 opc2.
    e_rm_imm (sz,rm,imm,opc1,opc2) =
    case e_ModRM (opc1,rm) of
      NONE => []
    | SOME (rex,strm) =>
      case e_opsize_imm (sz,rex,imm,T) of NONE => [] | SOME (prefixes,v,l) => prefixes ⧺ ([opc2 ‖ v] ⧺ (strm ⧺ l)) -/
def e_rm_imm : Zsize × Zrm × word (Fin 64) × word (Fin 4) × word (Fin 8) → List (word (Fin 8))
  | (sz, rm, imm, opc1, opc2) =>
    match e_ModRM (opc1, rm) with
    | none => []
    | some v2 =>
      match v2 with
      | (rex, strm) =>
        match e_opsize_imm (sz, rex, imm, True) with
        | none => []
        | some v1 =>
          match v1 with
          | (prefixes, v3) =>
            match v3 with
            | (v, l) => APPEND prefixes (APPEND [word_or opc2 v] (APPEND strm l))

/- HOL4: ∀sz rm imm opc1 opc2.
    e_rm_imm8 (sz,rm,imm,opc1,opc2) =
    case e_ModRM (opc1,rm) of
      NONE => []
    | SOME (rex,strm) =>
      (let
         (prefixes,v) = e_opsize (sz,rex)
       in
         case e_imm8 imm of [] => [] | v3::v4 => prefixes ⧺ ([opc2 ‖ v] ⧺ (strm ⧺ v3::v4))) -/
def e_rm_imm8 : Zsize × Zrm × word (Fin 64) × word (Fin 4) × word (Fin 8) → List (word (Fin 8))
  | (sz, rm, imm, opc1, opc2) =>
    match e_ModRM (opc1, rm) with
    | none => []
    | some v1 =>
      match v1 with
      | (rex, strm) =>
        let (prefixes, v) := e_opsize (sz, rex);
        match e_imm8 imm with
        | [] => []
        | v3 :: v4 => APPEND prefixes (APPEND [word_or opc2 v] (APPEND strm (v3 :: v4)))

/- HOL4: ∀sz rm imm opc1 opc2.
    e_rm_imm8b (sz,rm,imm,opc1,opc2) =
    case e_ModRM (opc1,rm) of
      NONE => []
    | SOME (rex,[]) => []
    | SOME (rex,s::t) =>
      case e_imm8 imm of [] => [] | v2::v3 => FST (e_opsize (sz,rex)) ⧺ (opc2 ⧺ ([s ‖ 32w] ⧺ (t ⧺ v2::v3))) -/
def e_rm_imm8b : Zsize × Zrm × word (Fin 64) × word (Fin 4) × List (word (Fin 8)) → List (word (Fin 8))
  | (sz, rm, imm, opc1, opc2) =>
    match e_ModRM (opc1, rm) with
    | none => []
    | some v1 =>
      match v1 with
      | (rex, v7) =>
        match v7 with
        | [] => []
        | s :: t =>
          match e_imm8 imm with
          | [] => []
          | v2 :: v3 =>
            APPEND (Prod.fst (e_opsize (sz, rex))) (APPEND opc2 (APPEND [word_or s (n2w 32)] (APPEND t (v2 :: v3))))

/- HOL4: ∀bop.
    encode_sse_binop bop =
    case bop of sse_add => 0w | sse_sub => 4w | sse_mul => 1w | sse_div => 6w | sse_max => 7w | sse_min => 5w -/
def encode_sse_binop (bop : sse_binop) : word (Fin 3) :=
  match bop with
  | .sse_add => n2w 0
  | .sse_sub => n2w 4
  | .sse_mul => n2w 1
  | .sse_div => n2w 6
  | .sse_max => n2w 7
  | .sse_min => n2w 5

/- HOL4: sse_compare2num sse_eq_oq = 0 ∧ sse_compare2num sse_lt_os = 1 ∧ sse_compare2num sse_le_os = 2 ∧
  sse_compare2num sse_unord_q = 3 ∧ sse_compare2num sse_neq_uq = 4 ∧ sse_compare2num sse_nlt_us = 5 ∧
  sse_compare2num sse_nle_us = 6 ∧ sse_compare2num sse_ord_q = 7 -/
def sse_compare2num : sse_compare → Nat
  | sse_compare.sse_eq_oq => 0
  | sse_compare.sse_lt_os => 1
  | sse_compare.sse_le_os => 2
  | sse_compare.sse_unord_q => 3
  | sse_compare.sse_neq_uq => 4
  | sse_compare.sse_nlt_us => 5
  | sse_compare.sse_nle_us => 6
  | sse_compare.sse_ord_q => 7

/- HOL4: sse_logic2num sse_and = 0 ∧ sse_logic2num sse_andn = 1 ∧ sse_logic2num sse_or = 2 ∧ sse_logic2num sse_xor = 3 -/
def sse_logic2num : sse_logic → Nat
  | sse_logic.sse_and => 0
  | sse_logic.sse_andn => 1
  | sse_logic.sse_or => 2
  | sse_logic.sse_xor => 3

/- HOL4: ∀x. xmm_mem_to_rm x = case x of xmm_mem m => Zm m | xmm_reg r => Zr (num2Zreg (w2n r)) -/
def xmm_mem_to_rm (x : xmm_mem) : Zrm :=
  match x with
  | .xmm_mem m => Zrm.Zm m
  | .xmm_reg r => Zrm.Zr (num2Zreg (w2n r))

/- HOL4: ∀i. encode_sse i =
      case i of
        CMPPD (bop'⁶',dst'⁶',src'⁶') =>
          102w::e_gen_rm_reg (Z32,xmm_mem_to_rm src'⁶',w2w dst'⁶',[15w],194w,SOME 0w) ⧺ [n2w (sse_compare2num bop'⁶')]
      | CMPPS (bop'⁷',dst'⁷',src'⁷') =>
        e_gen_rm_reg (Z32,xmm_mem_to_rm src'⁷',w2w dst'⁷',[15w],194w,SOME 0w) ⧺ [n2w (sse_compare2num bop'⁷')]
      | CMPSD (bop'⁸',dst'⁸',src'⁸') =>
        242w::e_gen_rm_reg (Z32,xmm_mem_to_rm src'⁸',w2w dst'⁸',[15w],194w,SOME 0w) ⧺ [n2w (sse_compare2num bop'⁸')]
      | CMPSS (bop'⁹',dst'⁹',src'⁹') =>
        243w::e_gen_rm_reg (Z32,xmm_mem_to_rm src'⁹',w2w dst'⁹',[15w],194w,SOME 0w) ⧺ [n2w (sse_compare2num bop'⁹')]
      | COMISD (src1,src2) => 102w::e_gen_rm_reg (Z32,xmm_mem_to_rm src2,w2w src1,[15w],47w,SOME 0w)
      | COMISS (src1',src2') => e_gen_rm_reg (Z32,xmm_mem_to_rm src2',w2w src1',[15w],47w,NONE)
      | CVTDQ2PD (dst'¹⁰',src'¹⁰') => 243w::e_gen_rm_reg (Z32,xmm_mem_to_rm src'¹⁰',w2w dst'¹⁰',[15w],230w,SOME 0w)
      | CVTDQ2PS (dst'¹¹',src'¹¹') => e_gen_rm_reg (Z32,xmm_mem_to_rm src'¹¹',w2w dst'¹¹',[15w],91w,SOME 0w)
      | CVTPD2DQ (truncate,dst'¹²',src'¹²') =>
        (if truncate then 102w else 242w)::e_gen_rm_reg (Z32,xmm_mem_to_rm src'¹²',w2w dst'¹²',[15w],230w,SOME 0w)
      | CVTPD2PS (dst'¹³',src'¹³') => 102w::e_gen_rm_reg (Z32,xmm_mem_to_rm src'¹³',w2w dst'¹³',[15w],90w,SOME 0w)
      | CVTPS2DQ (truncate',dst'¹⁴',src'¹⁴') =>
        (if truncate' then 243w else 102w)::e_gen_rm_reg (Z32,xmm_mem_to_rm src'¹⁴',w2w dst'¹⁴',[15w],91w,SOME 0w)
      | CVTPS2PD (dst'¹⁵',src'¹⁵') => e_gen_rm_reg (Z32,xmm_mem_to_rm src'¹⁵',w2w dst'¹⁵',[15w],90w,SOME 0w)
      | CVTSD2SI (truncate'',quad,dst'¹⁶',src'¹⁶') =>
        242w::
          e_gen_rm_reg
            (if quad then Z64 else Z32,xmm_mem_to_rm src'¹⁶',n2w (Zreg2num dst'¹⁶'),[15w],44w,SOME (v2w [¬truncate'']))
      | CVTSD2SS (dst'¹⁷',src'¹⁷') => 242w::e_gen_rm_reg (Z32,xmm_mem_to_rm src'¹⁷',w2w dst'¹⁷',[15w],90w,SOME 0w)
      | CVTSI2SD (quad',reg,src'¹⁸') =>
        242w::e_gen_rm_reg (if quad' then Z64 else Z32,src'¹⁸',w2w reg,[15w],42w,SOME 0w)
      | CVTSI2SS (quad'',reg',src'¹⁹') =>
        243w::e_gen_rm_reg (if quad'' then Z64 else Z32,src'¹⁹',w2w reg',[15w],42w,SOME 0w)
      | CVTSS2SD (dst'¹⁸',src'²⁰') => 243w::e_gen_rm_reg (Z32,xmm_mem_to_rm src'²⁰',w2w dst'¹⁸',[15w],90w,SOME 0w)
      | CVTSS2SI (truncate'³',quad'³',dst'¹⁹',src'²¹') =>
        243w::
          e_gen_rm_reg
            (if quad'³' then Z64 else Z32,xmm_mem_to_rm src'²¹',n2w (Zreg2num dst'¹⁹'),[15w],44w,
             SOME (v2w [¬truncate'³']))
      | MOVAP_D_S (double,xmm_mem v117,xmm_mem v121) => []
      | MOVAP_D_S (double,xmm_mem v117,xmm_reg v122) =>
        (if double then [102w] else []) ⧺ e_gen_rm_reg (Z32,xmm_mem_to_rm (xmm_mem v117),w2w v122,[15w],41w,SOME 0w)
      | MOVAP_D_S (double,xmm_reg dst'²⁰',src'²²') =>
        (if double then [102w] else []) ⧺ e_gen_rm_reg (Z32,xmm_mem_to_rm src'²²',w2w dst'²⁰',[15w],40w,SOME 0w)
      | MOVQ (xmm_mem m,xmm_mem v133) => []
      | MOVQ (xmm_mem m,xmm_reg src'²⁶') => 102w::e_gen_rm_reg (Z8 F,Zm m,w2w src'²⁶',[15w],214w,NONE)
      | MOVQ (xmm_reg r,src'²⁷') => 243w::e_gen_rm_reg (Z8 F,xmm_mem_to_rm src'²⁷',w2w r,[15w],126w,NONE)
      | MOVSD (xmm_mem v143,xmm_mem v147) => []
      | MOVSD (xmm_mem v143,xmm_reg v148) =>
        242w::e_gen_rm_reg (Z32,xmm_mem_to_rm (xmm_mem v143),w2w v148,[15w],17w,SOME 0w)
      | MOVSD (xmm_reg dst'²²',src'²⁴') => 242w::e_gen_rm_reg (Z32,xmm_mem_to_rm src'²⁴',w2w dst'²²',[15w],16w,SOME 0w)
      | MOVSS (xmm_mem v157,xmm_mem v161) => []
      | MOVSS (xmm_mem v157,xmm_reg v162) =>
        243w::e_gen_rm_reg (Z32,xmm_mem_to_rm (xmm_mem v157),w2w v162,[15w],17w,SOME 0w)
      | MOVSS (xmm_reg dst'²³',src'²⁵') => 243w::e_gen_rm_reg (Z32,xmm_mem_to_rm src'²⁵',w2w dst'²³',[15w],16w,SOME 0w)
      | MOVUP_D_S (double',xmm_mem v175,xmm_mem v179) => []
      | MOVUP_D_S (double',xmm_mem v175,xmm_reg v180) =>
        (if double' then [102w] else []) ⧺ e_gen_rm_reg (Z32,xmm_mem_to_rm (xmm_mem v175),w2w v180,[15w],17w,SOME 0w)
      | MOVUP_D_S (double',xmm_reg dst'²¹',src'²³') =>
        (if double' then [102w] else []) ⧺ e_gen_rm_reg (Z32,xmm_mem_to_rm src'²³',w2w dst'²¹',[15w],16w,SOME 0w)
      | MOV_D_Q (to_xmm,quad'⁴',xmm,rm) =>
        102w::e_gen_rm_reg (if quad'⁴' then Z64 else Z32,rm,w2w xmm,[15w],3w @@ v2w [¬to_xmm] @@ 14w,SOME 0w)
      | PCMPEQQ (dst'²⁴',src'²⁸') => 102w::e_gen_rm_reg (Z32,xmm_mem_to_rm src'²⁸',w2w dst'²⁴',[15w; 56w],41w,SOME 0w)
      | PSLLDQ (dst'³⁴',imm'⁹') => 102w::e_gen_rm_reg (Z32,Zr (num2Zreg (w2n dst'³⁴')),7w,[15w],115w,SOME 0w) ⧺ [imm'⁹']
      | PSLLD_imm (dst'³⁰',imm'⁵') =>
        102w::e_gen_rm_reg (Z32,Zr (num2Zreg (w2n dst'³⁰')),6w,[15w],114w,SOME 0w) ⧺ [imm'⁵']
      | PSLLQ_imm (dst'³³',imm'⁸') =>
        102w::e_gen_rm_reg (Z32,Zr (num2Zreg (w2n dst'³³')),6w,[15w],115w,SOME 0w) ⧺ [imm'⁸']
      | PSLLW_imm (dst'²⁷',imm'') =>
        102w::e_gen_rm_reg (Z32,Zr (num2Zreg (w2n dst'²⁷')),6w,[15w],113w,SOME 0w) ⧺ [imm'']
      | PSRAD_imm (dst'²⁹',imm'⁴') =>
        102w::e_gen_rm_reg (Z32,Zr (num2Zreg (w2n dst'²⁹')),4w,[15w],114w,SOME 0w) ⧺ [imm'⁴']
      | PSRAW_imm (dst'²⁶',imm') => 102w::e_gen_rm_reg (Z32,Zr (num2Zreg (w2n dst'²⁶')),4w,[15w],113w,SOME 0w) ⧺ [imm']
      | PSRLDQ (dst'³²',imm'⁷') => 102w::e_gen_rm_reg (Z32,Zr (num2Zreg (w2n dst'³²')),3w,[15w],115w,SOME 0w) ⧺ [imm'⁷']
      | PSRLD_imm (dst'²⁸',imm'³') =>
        102w::e_gen_rm_reg (Z32,Zr (num2Zreg (w2n dst'²⁸')),2w,[15w],114w,SOME 0w) ⧺ [imm'³']
      | PSRLQ_imm (dst'³¹',imm'⁶') =>
        102w::e_gen_rm_reg (Z32,Zr (num2Zreg (w2n dst'³¹')),2w,[15w],115w,SOME 0w) ⧺ [imm'⁶']
      | PSRLW_imm (dst'²⁵',imm) => 102w::e_gen_rm_reg (Z32,Zr (num2Zreg (w2n dst'²⁵')),2w,[15w],113w,SOME 0w) ⧺ [imm]
      | SQRTPD (dst'³⁵',src'²⁹') => 102w::e_gen_rm_reg (Z32,xmm_mem_to_rm src'²⁹',w2w dst'³⁵',[15w],81w,SOME 0w)
      | SQRTPS (dst'³⁷',src'³¹') => e_gen_rm_reg (Z32,xmm_mem_to_rm src'³¹',w2w dst'³⁷',[15w],81w,SOME 0w)
      | SQRTSD (dst'³⁶',src'³⁰') => 242w::e_gen_rm_reg (Z32,xmm_mem_to_rm src'³⁰',w2w dst'³⁶',[15w],81w,SOME 0w)
      | SQRTSS (dst'³⁸',src'³²') => 243w::e_gen_rm_reg (Z32,xmm_mem_to_rm src'³²',w2w dst'³⁸',[15w],81w,SOME 0w)
      | bin_PD (bop,dst,src) =>
        102w::e_gen_rm_reg (Z32,xmm_mem_to_rm src,w2w dst,[15w],5w @@ 1w @@ encode_sse_binop bop,SOME 0w)
      | bin_PS (bop',dst',src') =>
        e_gen_rm_reg (Z32,xmm_mem_to_rm src',w2w dst',[15w],5w @@ 1w @@ encode_sse_binop bop',SOME 0w)
      | bin_SD (bop'',dst'',src'') =>
        242w::e_gen_rm_reg (Z32,xmm_mem_to_rm src'',w2w dst'',[15w],5w @@ 1w @@ encode_sse_binop bop'',SOME 0w)
      | bin_SS (bop'³',dst'³',src'³') =>
        243w::e_gen_rm_reg (Z32,xmm_mem_to_rm src'³',w2w dst'³',[15w],5w @@ 1w @@ encode_sse_binop bop'³',SOME 0w)
      | logic_PD (bop'⁴',dst'⁴',src'⁴') =>
        102w::e_gen_rm_reg (Z32,xmm_mem_to_rm src'⁴',w2w dst'⁴',[15w],5w @@ 1w @@ n2w (sse_logic2num bop'⁴'),SOME 0w)
      | logic_PS (bop'⁵',dst'⁵',src'⁵') =>
        e_gen_rm_reg (Z32,xmm_mem_to_rm src'⁵',w2w dst'⁵',[15w],5w @@ 1w @@ n2w (sse_logic2num bop'⁵'),SOME 0w) -/
def encode_sse (i : SSE) : List (word (Fin 8)) :=
  match i with
  | .CMPPD v =>
    (match v with
    | (bop'''''', v46) =>
      match v46 with
      | (dst'''''', src'''''') =>
        APPEND
          (n2w 102 :: e_gen_rm_reg (Zsize.Z32, xmm_mem_to_rm src'''''', w2w dst'''''', [n2w 15], n2w 194, some (n2w 0)))
          [n2w (sse_compare2num bop'''''')])
  | .CMPPS v1 =>
    (match v1 with
    | (bop''''''', v50) =>
      match v50 with
      | (dst''''''', src''''''') =>
        APPEND (e_gen_rm_reg (Zsize.Z32, xmm_mem_to_rm src''''''', w2w dst''''''', [n2w 15], n2w 194, some (n2w 0)))
          [n2w (sse_compare2num bop''''''')])
  | .CMPSD v2 =>
    (match v2 with
    | (bop'''''''', v54) =>
      match v54 with
      | (dst'''''''', src'''''''') =>
        APPEND
          (n2w 242 ::
            e_gen_rm_reg (Zsize.Z32, xmm_mem_to_rm src'''''''', w2w dst'''''''', [n2w 15], n2w 194, some (n2w 0)))
          [n2w (sse_compare2num bop'''''''')])
  | .CMPSS v3 =>
    (match v3 with
    | (bop''''''''', v58) =>
      match v58 with
      | (dst''''''''', src''''''''') =>
        APPEND
          (n2w 243 ::
            e_gen_rm_reg (Zsize.Z32, xmm_mem_to_rm src''''''''', w2w dst''''''''', [n2w 15], n2w 194, some (n2w 0)))
          [n2w (sse_compare2num bop''''''''')])
  | .COMISD v4 =>
    (match v4 with
    | (src1, src2) => n2w 102 :: e_gen_rm_reg (Zsize.Z32, xmm_mem_to_rm src2, w2w src1, [n2w 15], n2w 47, some (n2w 0)))
  | .COMISS v5 =>
    (match v5 with
    | (src1', src2') => e_gen_rm_reg (Zsize.Z32, xmm_mem_to_rm src2', w2w src1', [n2w 15], n2w 47, none))
  | .CVTDQ2PD v6 =>
    (match v6 with
    | (dst'''''''''', src'''''''''') =>
      n2w 243 ::
        e_gen_rm_reg (Zsize.Z32, xmm_mem_to_rm src'''''''''', w2w dst'''''''''', [n2w 15], n2w 230, some (n2w 0)))
  | .CVTDQ2PS v7 =>
    (match v7 with
    | (dst''''''''''', src''''''''''') =>
      e_gen_rm_reg (Zsize.Z32, xmm_mem_to_rm src''''''''''', w2w dst''''''''''', [n2w 15], n2w 91, some (n2w 0)))
  | .CVTPD2DQ v8 =>
    (match v8 with
    | (truncate, v70) =>
      match v70 with
      | (dst'''''''''''', src'''''''''''') =>
        (if truncate then n2w 102 else n2w 242) ::
          e_gen_rm_reg (Zsize.Z32, xmm_mem_to_rm src'''''''''''', w2w dst'''''''''''', [n2w 15], n2w 230, some (n2w 0)))
  | .CVTPD2PS v9 =>
    (match v9 with
    | (dst''''''''''''', src''''''''''''') =>
      n2w 102 ::
        e_gen_rm_reg (Zsize.Z32, xmm_mem_to_rm src''''''''''''', w2w dst''''''''''''', [n2w 15], n2w 90, some (n2w 0)))
  | .CVTPS2DQ v10 =>
    (match v10 with
    | (truncate', v76) =>
      match v76 with
      | (dst'''''''''''''', src'''''''''''''') =>
        (if truncate' then n2w 243 else n2w 102) ::
          e_gen_rm_reg
            (Zsize.Z32, xmm_mem_to_rm src'''''''''''''', w2w dst'''''''''''''', [n2w 15], n2w 91, some (n2w 0)))
  | .CVTPS2PD v11 =>
    (match v11 with
    | (dst''''''''''''''', src''''''''''''''') =>
      e_gen_rm_reg
        (Zsize.Z32, xmm_mem_to_rm src''''''''''''''', w2w dst''''''''''''''', [n2w 15], n2w 90, some (n2w 0)))
  | .CVTSD2SI v12 =>
    (match v12 with
    | (truncate'', v82) =>
      match v82 with
      | (quad, v84) =>
        match v84 with
        | (dst'''''''''''''''', src'''''''''''''''') =>
          n2w 242 ::
            e_gen_rm_reg
              (if quad then Zsize.Z64 else Zsize.Z32, xmm_mem_to_rm src'''''''''''''''',
                n2w (Zreg2num dst''''''''''''''''), [n2w 15], n2w 44, some (v2w [¬truncate''])))
  | .CVTSD2SS v13 =>
    (match v13 with
    | (dst''''''''''''''''', src''''''''''''''''') =>
      n2w 242 ::
        e_gen_rm_reg
          (Zsize.Z32, xmm_mem_to_rm src''''''''''''''''', w2w dst''''''''''''''''', [n2w 15], n2w 90, some (n2w 0)))
  | .CVTSI2SD v14 =>
    (match v14 with
    | (quad', v90) =>
      match v90 with
      | (reg, src'''''''''''''''''') =>
        n2w 242 ::
          e_gen_rm_reg
            (if quad' then Zsize.Z64 else Zsize.Z32, src'''''''''''''''''', w2w reg, [n2w 15], n2w 42, some (n2w 0)))
  | .CVTSI2SS v15 =>
    (match v15 with
    | (quad'', v94) =>
      match v94 with
      | (reg', src''''''''''''''''''') =>
        n2w 243 ::
          e_gen_rm_reg
            (if quad'' then Zsize.Z64 else Zsize.Z32, src''''''''''''''''''', w2w reg', [n2w 15], n2w 42, some (n2w 0)))
  | .CVTSS2SD v16 =>
    (match v16 with
    | (dst'''''''''''''''''', src'''''''''''''''''''') =>
      n2w 243 ::
        e_gen_rm_reg
          (Zsize.Z32, xmm_mem_to_rm src'''''''''''''''''''', w2w dst'''''''''''''''''', [n2w 15], n2w 90, some (n2w 0)))
  | .CVTSS2SI v17 =>
    (match v17 with
    | (truncate''', v100) =>
      match v100 with
      | (quad''', v102) =>
        match v102 with
        | (dst''''''''''''''''''', src''''''''''''''''''''') =>
          n2w 243 ::
            e_gen_rm_reg
              (if quad''' then Zsize.Z64 else Zsize.Z32, xmm_mem_to_rm src''''''''''''''''''''',
                n2w (Zreg2num dst'''''''''''''''''''), [n2w 15], n2w 44, some (v2w [¬truncate'''])))
  | .MOVAP_D_S v18 =>
    (match v18 with
    | (double, v108) =>
      match v108 with
      | (v111, src'''''''''''''''''''''') =>
        match v111 with
        | .xmm_mem v117 =>
          (match src'''''''''''''''''''''' with
          | .xmm_mem _ => []
          | .xmm_reg v122 =>
            APPEND (if double then [n2w 102] else [])
              (e_gen_rm_reg
                (Zsize.Z32, xmm_mem_to_rm (xmm_mem.xmm_mem v117), w2w v122, [n2w 15], n2w 41, some (n2w 0))))
        | .xmm_reg dst'''''''''''''''''''' =>
          APPEND (if double then [n2w 102] else [])
            (e_gen_rm_reg
              (Zsize.Z32, xmm_mem_to_rm src'''''''''''''''''''''', w2w dst'''''''''''''''''''', [n2w 15], n2w 40,
                some (n2w 0))))
  | .MOVQ v19 =>
    (match v19 with
    | (v125, src''''''''''''''''''''''''''') =>
      match v125 with
      | .xmm_mem m =>
        (match src''''''''''''''''''''''''''' with
        | .xmm_mem _ => []
        | .xmm_reg src'''''''''''''''''''''''''' =>
          n2w 102 ::
            e_gen_rm_reg (Zsize.Z8 False, Zrm.Zm m, w2w src'''''''''''''''''''''''''', [n2w 15], n2w 214, none))
      | .xmm_reg r =>
        n2w 243 ::
          e_gen_rm_reg (Zsize.Z8 False, xmm_mem_to_rm src''''''''''''''''''''''''''', w2w r, [n2w 15], n2w 126, none))
  | .MOVSD v20 =>
    (match v20 with
    | (v137, src'''''''''''''''''''''''') =>
      match v137 with
      | .xmm_mem v143 =>
        (match src'''''''''''''''''''''''' with
        | .xmm_mem _ => []
        | .xmm_reg v148 =>
          n2w 242 ::
            e_gen_rm_reg (Zsize.Z32, xmm_mem_to_rm (xmm_mem.xmm_mem v143), w2w v148, [n2w 15], n2w 17, some (n2w 0)))
      | .xmm_reg dst'''''''''''''''''''''' =>
        n2w 242 ::
          e_gen_rm_reg
            (Zsize.Z32, xmm_mem_to_rm src'''''''''''''''''''''''', w2w dst'''''''''''''''''''''', [n2w 15], n2w 16,
              some (n2w 0)))
  | .MOVSS v21 =>
    (match v21 with
    | (v151, src''''''''''''''''''''''''') =>
      match v151 with
      | .xmm_mem v157 =>
        (match src''''''''''''''''''''''''' with
        | .xmm_mem _ => []
        | .xmm_reg v162 =>
          n2w 243 ::
            e_gen_rm_reg (Zsize.Z32, xmm_mem_to_rm (xmm_mem.xmm_mem v157), w2w v162, [n2w 15], n2w 17, some (n2w 0)))
      | .xmm_reg dst''''''''''''''''''''''' =>
        n2w 243 ::
          e_gen_rm_reg
            (Zsize.Z32, xmm_mem_to_rm src''''''''''''''''''''''''', w2w dst''''''''''''''''''''''', [n2w 15], n2w 16,
              some (n2w 0)))
  | .MOVUP_D_S v22 =>
    (match v22 with
    | (double', v166) =>
      match v166 with
      | (v169, src''''''''''''''''''''''') =>
        match v169 with
        | .xmm_mem v175 =>
          (match src''''''''''''''''''''''' with
          | .xmm_mem _ => []
          | .xmm_reg v180 =>
            APPEND (if double' then [n2w 102] else [])
              (e_gen_rm_reg
                (Zsize.Z32, xmm_mem_to_rm (xmm_mem.xmm_mem v175), w2w v180, [n2w 15], n2w 17, some (n2w 0))))
        | .xmm_reg dst''''''''''''''''''''' =>
          APPEND (if double' then [n2w 102] else [])
            (e_gen_rm_reg
              (Zsize.Z32, xmm_mem_to_rm src''''''''''''''''''''''', w2w dst''''''''''''''''''''', [n2w 15], n2w 16,
                some (n2w 0))))
  | .MOV_D_Q v23 =>
    (match v23 with
    | (to_xmm, v182) =>
      match v182 with
      | (quad'''', v184) =>
        match v184 with
        | (xmm, rm) =>
          n2w 102 ::
            e_gen_rm_reg
              (if quad'''' then Zsize.Z64 else Zsize.Z32, rm, w2w xmm, [n2w 15],
                word_concat (n2w 3 : word (Fin 3))
                  (word_concat (v2w [¬to_xmm] : word (Fin 1)) (n2w 14 : word (Fin 4)) : word (Fin 5)),
                some (n2w 0)))
  | .PCMPEQQ v24 =>
    (match v24 with
    | (dst'''''''''''''''''''''''', src'''''''''''''''''''''''''''') =>
      n2w 102 ::
        e_gen_rm_reg
          (Zsize.Z32, xmm_mem_to_rm src'''''''''''''''''''''''''''', w2w dst'''''''''''''''''''''''', [n2w 15, n2w 56],
            n2w 41, some (n2w 0)))
  | .PSLLDQ v25 =>
    (match v25 with
    | (dst'''''''''''''''''''''''''''''''''', imm''''''''') =>
      APPEND
        (n2w 102 ::
          e_gen_rm_reg
            (Zsize.Z32, Zrm.Zr (num2Zreg (w2n dst'''''''''''''''''''''''''''''''''')), n2w 7, [n2w 15], n2w 115,
              some (n2w 0)))
        [imm'''''''''])
  | .PSLLD_imm v26 =>
    (match v26 with
    | (dst'''''''''''''''''''''''''''''', imm''''') =>
      APPEND
        (n2w 102 ::
          e_gen_rm_reg
            (Zsize.Z32, Zrm.Zr (num2Zreg (w2n dst'''''''''''''''''''''''''''''')), n2w 6, [n2w 15], n2w 114,
              some (n2w 0)))
        [imm'''''])
  | .PSLLQ_imm v27 =>
    (match v27 with
    | (dst''''''''''''''''''''''''''''''''', imm'''''''') =>
      APPEND
        (n2w 102 ::
          e_gen_rm_reg
            (Zsize.Z32, Zrm.Zr (num2Zreg (w2n dst''''''''''''''''''''''''''''''''')), n2w 6, [n2w 15], n2w 115,
              some (n2w 0)))
        [imm''''''''])
  | .PSLLW_imm v28 =>
    (match v28 with
    | (dst''''''''''''''''''''''''''', imm'') =>
      APPEND
        (n2w 102 ::
          e_gen_rm_reg
            (Zsize.Z32, Zrm.Zr (num2Zreg (w2n dst''''''''''''''''''''''''''')), n2w 6, [n2w 15], n2w 113, some (n2w 0)))
        [imm''])
  | .PSRAD_imm v29 =>
    (match v29 with
    | (dst''''''''''''''''''''''''''''', imm'''') =>
      APPEND
        (n2w 102 ::
          e_gen_rm_reg
            (Zsize.Z32, Zrm.Zr (num2Zreg (w2n dst''''''''''''''''''''''''''''')), n2w 4, [n2w 15], n2w 114,
              some (n2w 0)))
        [imm''''])
  | .PSRAW_imm v30 =>
    (match v30 with
    | (dst'''''''''''''''''''''''''', imm') =>
      APPEND
        (n2w 102 ::
          e_gen_rm_reg
            (Zsize.Z32, Zrm.Zr (num2Zreg (w2n dst'''''''''''''''''''''''''')), n2w 4, [n2w 15], n2w 113, some (n2w 0)))
        [imm'])
  | .PSRLDQ v31 =>
    (match v31 with
    | (dst'''''''''''''''''''''''''''''''', imm''''''') =>
      APPEND
        (n2w 102 ::
          e_gen_rm_reg
            (Zsize.Z32, Zrm.Zr (num2Zreg (w2n dst'''''''''''''''''''''''''''''''')), n2w 3, [n2w 15], n2w 115,
              some (n2w 0)))
        [imm'''''''])
  | .PSRLD_imm v32 =>
    (match v32 with
    | (dst'''''''''''''''''''''''''''', imm''') =>
      APPEND
        (n2w 102 ::
          e_gen_rm_reg
            (Zsize.Z32, Zrm.Zr (num2Zreg (w2n dst'''''''''''''''''''''''''''')), n2w 2, [n2w 15], n2w 114,
              some (n2w 0)))
        [imm'''])
  | .PSRLQ_imm v33 =>
    (match v33 with
    | (dst''''''''''''''''''''''''''''''', imm'''''') =>
      APPEND
        (n2w 102 ::
          e_gen_rm_reg
            (Zsize.Z32, Zrm.Zr (num2Zreg (w2n dst''''''''''''''''''''''''''''''')), n2w 2, [n2w 15], n2w 115,
              some (n2w 0)))
        [imm''''''])
  | .PSRLW_imm v34 =>
    (match v34 with
    | (dst''''''''''''''''''''''''', imm) =>
      APPEND
        (n2w 102 ::
          e_gen_rm_reg
            (Zsize.Z32, Zrm.Zr (num2Zreg (w2n dst''''''''''''''''''''''''')), n2w 2, [n2w 15], n2w 113, some (n2w 0)))
        [imm])
  | .SQRTPD v35 =>
    (match v35 with
    | (dst''''''''''''''''''''''''''''''''''', src''''''''''''''''''''''''''''') =>
      n2w 102 ::
        e_gen_rm_reg
          (Zsize.Z32, xmm_mem_to_rm src''''''''''''''''''''''''''''', w2w dst''''''''''''''''''''''''''''''''''',
            [n2w 15], n2w 81, some (n2w 0)))
  | .SQRTPS v36 =>
    (match v36 with
    | (dst''''''''''''''''''''''''''''''''''''', src''''''''''''''''''''''''''''''') =>
      e_gen_rm_reg
        (Zsize.Z32, xmm_mem_to_rm src''''''''''''''''''''''''''''''', w2w dst''''''''''''''''''''''''''''''''''''',
          [n2w 15], n2w 81, some (n2w 0)))
  | .SQRTSD v37 =>
    (match v37 with
    | (dst'''''''''''''''''''''''''''''''''''', src'''''''''''''''''''''''''''''') =>
      n2w 242 ::
        e_gen_rm_reg
          (Zsize.Z32, xmm_mem_to_rm src'''''''''''''''''''''''''''''', w2w dst'''''''''''''''''''''''''''''''''''',
            [n2w 15], n2w 81, some (n2w 0)))
  | .SQRTSS v38 =>
    (match v38 with
    | (dst'''''''''''''''''''''''''''''''''''''', src'''''''''''''''''''''''''''''''') =>
      n2w 243 ::
        e_gen_rm_reg
          (Zsize.Z32, xmm_mem_to_rm src'''''''''''''''''''''''''''''''', w2w dst'''''''''''''''''''''''''''''''''''''',
            [n2w 15], n2w 81, some (n2w 0)))
  | .bin_PD v39 =>
    (match v39 with
    | (bop, v218) =>
      match v218 with
      | (dst, src) =>
        n2w 102 ::
          e_gen_rm_reg
            (Zsize.Z32, xmm_mem_to_rm src, w2w dst, [n2w 15],
              word_concat (n2w 5 : word (Fin 4))
                (word_concat (n2w 1 : word (Fin 1)) (encode_sse_binop bop) : word (Fin 4)),
              some (n2w 0)))
  | .bin_PS v40 =>
    (match v40 with
    | (bop', v222) =>
      match v222 with
      | (dst', src') =>
        e_gen_rm_reg
          (Zsize.Z32, xmm_mem_to_rm src', w2w dst', [n2w 15],
            word_concat (n2w 5 : word (Fin 4))
              (word_concat (n2w 1 : word (Fin 1)) (encode_sse_binop bop') : word (Fin 4)),
            some (n2w 0)))
  | .bin_SD v41 =>
    (match v41 with
    | (bop'', v226) =>
      match v226 with
      | (dst'', src'') =>
        n2w 242 ::
          e_gen_rm_reg
            (Zsize.Z32, xmm_mem_to_rm src'', w2w dst'', [n2w 15],
              word_concat (n2w 5 : word (Fin 4))
                (word_concat (n2w 1 : word (Fin 1)) (encode_sse_binop bop'') : word (Fin 4)),
              some (n2w 0)))
  | .bin_SS v42 =>
    (match v42 with
    | (bop''', v230) =>
      match v230 with
      | (dst''', src''') =>
        n2w 243 ::
          e_gen_rm_reg
            (Zsize.Z32, xmm_mem_to_rm src''', w2w dst''', [n2w 15],
              word_concat (n2w 5 : word (Fin 4))
                (word_concat (n2w 1 : word (Fin 1)) (encode_sse_binop bop''') : word (Fin 4)),
              some (n2w 0)))
  | .logic_PD v43 =>
    (match v43 with
    | (bop'''', v234) =>
      match v234 with
      | (dst'''', src'''') =>
        n2w 102 ::
          e_gen_rm_reg
            (Zsize.Z32, xmm_mem_to_rm src'''', w2w dst'''', [n2w 15],
              word_concat (n2w 5 : word (Fin 4))
                (word_concat (n2w 1 : word (Fin 2)) (n2w (sse_logic2num bop'''') : word (Fin 2)) : word (Fin 4)),
              some (n2w 0)))
  | .logic_PS v44 =>
    match v44 with
    | (bop''''', v238) =>
      match v238 with
      | (dst''''', src''''') =>
        e_gen_rm_reg
          (Zsize.Z32, xmm_mem_to_rm src''''', w2w dst''''', [n2w 15],
            word_concat (n2w 5 : word (Fin 4))
              (word_concat (n2w 1 : word (Fin 2)) (n2w (sse_logic2num bop''''') : word (Fin 2)) : word (Fin 4)),
            some (n2w 0))

/- HOL4: ∀rm.
    is_rax rm ⇔
    case rm of
      Zm v2 => F
    | Zr RAX => T
    | Zr RCX => F
    | Zr RDX => F
    | Zr RBX => F
    | Zr RSP => F
    | Zr RBP => F
    | Zr RSI => F
    | Zr RDI => F
    | Zr zR8 => F
    | Zr zR9 => F
    | Zr zR10 => F
    | Zr zR11 => F
    | Zr zR12 => F
    | Zr zR13 => F
    | Zr zR14 => F
    | Zr zR15 => F -/
def is_rax (rm : Zrm) : Prop :=
  match rm with
  | .Zm _ => False
  | .Zr v3 =>
    match v3 with
    | .RAX => True
    | _ => False

/- HOL4: ∀sz. not_byte sz ⇔ case sz of Z16 => T | Z32 => T | Z64 => T | Z8 v1 => F -/
def not_byte (sz : Zsize) : Prop :=
  match sz with
  | .Z8 _ => False
  | _ => True

/- HOL4: ∀i. encode i =
      case i of
        SSE j => encode_sse j
      | Zbinop (bop,sz,Zr_rm (r',rm'')) =>
        (let
           opc = n2w (Zbinop_name2num bop)
         in
           if word_bit 3 opc then [] else e_gen_rm_reg (sz,rm'',n2w (Zreg2num r'),[],0w @@ (2 >< 0) opc @@ 2w,NONE))
      | Zbinop (Ztest,sz,Zrm_i (rm,imm)) => if is_rax rm then e_rax_imm (sz,imm,168w) else e_rm_imm (sz,rm,imm,0w,246w)
      | Zbinop (bop,sz,Zrm_i (rm,imm)) =>
        (let
           opc = n2w (Zbinop_name2num bop)
         in
           if word_bit 3 opc then
             if imm = 1w then e_gen_rm_reg (sz,rm,opc && 7w,[],208w,NONE) else e_rm_imm8 (sz,rm,imm,opc && 7w,192w)
           else if not_byte sz ∧ e_imm8 imm ≠ [] then e_rm_imm8 (sz,rm,imm,opc,131w)
           else if is_rax rm then e_rax_imm (sz,imm,0w @@ (2 >< 0) opc @@ 4w)
           else e_rm_imm (sz,rm,imm,opc,128w))
      | Zbinop (Ztest,sz,Zrm_r (rm',r)) => e_gen_rm_reg (sz,rm',n2w (Zreg2num r),[],132w,NONE)
      | Zbinop (bop,sz,Zrm_r (rm',r)) =>
        (let
           opc = n2w (Zbinop_name2num bop)
         in
           if word_bit 3 opc then if r = RCX then e_gen_rm_reg (sz,rm',opc && 7w,[],210w,NONE) else []
           else e_gen_rm_reg (sz,rm',n2w (Zreg2num r),[],0w @@ (2 >< 0) opc @@ 0w,NONE))
      | Zbit_test (bt,sz',Zr_rm v56) => []
      | Zbit_test (bt,sz',Zrm_i (rm'⁴',i)) => e_rm_imm8b (sz',rm'⁴',i,n2w (Zbit_test_name2num bt),[15w; 186w])
      | Zbit_test (bt,sz',Zrm_r (rm'³',r'')) =>
        e_gen_rm_reg (sz',rm'³',n2w (Zreg2num r''),[15w],5w @@ n2w (Zbit_test_name2num bt) @@ 3w,NONE)
      | Zcall (Zimm imm') => (case e_imm32 imm' of [] => [] | v2::v3 => 232w::v2::v3)
      | Zcall (Zrm rm'⁵') => e_opc (255w,2w,rm'⁵')
      | Zclc => [248w]
      | Zcmc => [245w]
      | Zcmpxchg (sz'',rm'⁶',r'³') => e_gen_rm_reg (sz'',rm'⁶',n2w (Zreg2num r'³'),[15w],176w,NONE)
      | Zdiv (sz'³',rm'⁷') => e_gen_rm_reg (sz'³',rm'⁷',6w,[],246w,NONE)
      | Zidiv (sz'⁴',rm'⁸') => e_gen_rm_reg (sz'⁴',rm'⁸',7w,[],246w,NONE)
      | Zimul (sz'⁸',rm'¹⁶') => e_gen_rm_reg (sz'⁸',rm'¹⁶',5w,[],246w,NONE)
      | Zimul2 (Z16,v81,v82) => e_gen_rm_reg (Z16,v82,n2w (Zreg2num v81),[15w],175w,NONE)
      | Zimul2 (Z32,v81,v82) => e_gen_rm_reg (Z32,v82,n2w (Zreg2num v81),[15w],175w,NONE)
      | Zimul2 (Z64,v81,v82) => e_gen_rm_reg (Z64,v82,n2w (Zreg2num v81),[15w],175w,NONE)
      | Zimul2 (Z8 v84,v81,v82) => []
      | Zimul3 (Z16,v87,v91,v92) =>
        (let
           (s,l) = e_imm_8_32 v92
         in
           if s = 1 then e_gen_rm_reg (Z16,v91,n2w (Zreg2num v87),[],107w,NONE) ⧺ l
           else if s = 4 then e_gen_rm_reg (Z16,v91,n2w (Zreg2num v87),[],105w,NONE) ⧺ l
           else [])
      | Zimul3 (Z32,v87,v93,v94) =>
        (let
           (s,l) = e_imm_8_32 v94
         in
           if s = 1 then e_gen_rm_reg (Z32,v93,n2w (Zreg2num v87),[],107w,NONE) ⧺ l
           else if s = 4 then e_gen_rm_reg (Z32,v93,n2w (Zreg2num v87),[],105w,NONE) ⧺ l
           else [])
      | Zimul3 (Z64,v87,v95,v96) =>
        (let
           (s,l) = e_imm_8_32 v96
         in
           if s = 1 then e_gen_rm_reg (Z64,v95,n2w (Zreg2num v87),[],107w,NONE) ⧺ l
           else if s = 4 then e_gen_rm_reg (Z64,v95,n2w (Zreg2num v87),[],105w,NONE) ⧺ l
           else [])
      | Zimul3 (Z8 v90,v87,v88) => []
      | Zjcc (cond,imm'') =>
        (let
           (s,l) = e_imm_8_32 imm''
         in
           if cond = Z_ALWAYS then if s = 1 then 235w::l else if s = 4 then 233w::l else []
           else if s = 1 then 7w @@ n2w (Zcond2num cond)::l
           else if s = 4 then [15w; 8w @@ n2w (Zcond2num cond)] ⧺ l
           else [])
      | Zjmp rm'⁹' => e_opc (255w,4w,rm'⁹')
      | Zlea (Z16,Zr_rm (v114,Zm v118)) => e_gen_rm_reg (Z16,Zm v118,n2w (Zreg2num v114),[],141w,NONE)
      | Zlea (Z16,Zr_rm (v114,Zr v119)) => []
      | Zlea (Z16,Zrm_i v110) => []
      | Zlea (Z16,Zrm_r v111) => []
      | Zlea (Z32,Zr_rm (v128,Zm v132)) => e_gen_rm_reg (Z32,Zm v132,n2w (Zreg2num v128),[],141w,NONE)
      | Zlea (Z32,Zr_rm (v128,Zr v133)) => []
      | Zlea (Z32,Zrm_i v124) => []
      | Zlea (Z32,Zrm_r v125) => []
      | Zlea (Z64,Zr_rm (v142,Zm v146)) => e_gen_rm_reg (Z64,Zm v146,n2w (Zreg2num v142),[],141w,NONE)
      | Zlea (Z64,Zr_rm (v142,Zr v147)) => []
      | Zlea (Z64,Zrm_i v138) => []
      | Zlea (Z64,Zrm_r v139) => []
      | Zlea (Z8 v105,v102) => []
      | Zleave => [201w]
      | Zloop (cond',imm'³') =>
        (case (cond',e_imm8 imm'³') of
           (v2,[]) => []
         | (Z_O,v12::v13) => []
         | (Z_NO,v12::v13) => []
         | (Z_B,v12::v13) => []
         | (Z_NB,v12::v13) => []
         | (Z_E,v12::v13) => 225w::v12::v13
         | (Z_NE,v12::v13) => 224w::v12::v13
         | (Z_NA,v12::v13) => []
         | (Z_A,v12::v13) => []
         | (Z_S,v12::v13) => []
         | (Z_NS,v12::v13) => []
         | (Z_P,v12::v13) => []
         | (Z_NP,v12::v13) => []
         | (Z_L,v12::v13) => []
         | (Z_NL,v12::v13) => []
         | (Z_NG,v12::v13) => []
         | (Z_G,v12::v13) => []
         | (Z_ALWAYS,v12::v13) => 226w::v12::v13)
      | Zmonop (Zdec,Z16,rm'¹⁰') => e_gen_rm_reg (Z16,rm'¹⁰',1w,[],255w,NONE)
      | Zmonop (Zdec,Z32,rm'¹⁰') => e_gen_rm_reg (Z32,rm'¹⁰',1w,[],255w,NONE)
      | Zmonop (Zdec,Z64,rm'¹⁰') => e_gen_rm_reg (Z64,rm'¹⁰',1w,[],255w,NONE)
      | Zmonop (Zdec,Z8 v155,rm'¹⁰') => e_opc (254w,1w,rm'¹⁰')
      | Zmonop (Zinc,Z16,rm'¹⁰') => e_gen_rm_reg (Z16,rm'¹⁰',0w,[],255w,NONE)
      | Zmonop (Zinc,Z32,rm'¹⁰') => e_gen_rm_reg (Z32,rm'¹⁰',0w,[],255w,NONE)
      | Zmonop (Zinc,Z64,rm'¹⁰') => e_gen_rm_reg (Z64,rm'¹⁰',0w,[],255w,NONE)
      | Zmonop (Zinc,Z8 v157,rm'¹⁰') => e_opc (254w,0w,rm'¹⁰')
      | Zmonop (Znot,sz'⁵',rm'¹⁰') => e_gen_rm_reg (sz'⁵',rm'¹⁰',2w,[],246w,NONE)
      | Zmonop (Zneg,sz'⁵',rm'¹⁰') => e_gen_rm_reg (sz'⁵',rm'¹⁰',3w,[],246w,NONE)
      | Zmov (Z_O,Z16,Zr_rm (v177,v178)) =>
        e_gen_rm_reg (Z16,v178,n2w (Zreg2num v177),[15w],64w,SOME (n2w (Zcond2num Z_O)))
      | Zmov (Z_O,Z16,Zrm_i v173) => []
      | Zmov (Z_O,Z16,Zrm_r v174) => []
      | Zmov (Z_O,Z32,Zr_rm (v187,v188)) =>
        e_gen_rm_reg (Z32,v188,n2w (Zreg2num v187),[15w],64w,SOME (n2w (Zcond2num Z_O)))
      | Zmov (Z_O,Z32,Zrm_i v183) => []
      | Zmov (Z_O,Z32,Zrm_r v184) => []
      | Zmov (Z_O,Z64,Zr_rm (v197,v198)) =>
        e_gen_rm_reg (Z64,v198,n2w (Zreg2num v197),[15w],64w,SOME (n2w (Zcond2num Z_O)))
      | Zmov (Z_O,Z64,Zrm_i v193) => []
      | Zmov (Z_O,Z64,Zrm_r v194) => []
      | Zmov (Z_O,Z8 v168,v165) => []
      | Zmov (Z_NO,Z16,Zr_rm (v210,v211)) =>
        e_gen_rm_reg (Z16,v211,n2w (Zreg2num v210),[15w],64w,SOME (n2w (Zcond2num Z_NO)))
      | Zmov (Z_NO,Z16,Zrm_i v206) => []
      | Zmov (Z_NO,Z16,Zrm_r v207) => []
      | Zmov (Z_NO,Z32,Zr_rm (v220,v221)) =>
        e_gen_rm_reg (Z32,v221,n2w (Zreg2num v220),[15w],64w,SOME (n2w (Zcond2num Z_NO)))
      | Zmov (Z_NO,Z32,Zrm_i v216) => []
      | Zmov (Z_NO,Z32,Zrm_r v217) => []
      | Zmov (Z_NO,Z64,Zr_rm (v230,v231)) =>
        e_gen_rm_reg (Z64,v231,n2w (Zreg2num v230),[15w],64w,SOME (n2w (Zcond2num Z_NO)))
      | Zmov (Z_NO,Z64,Zrm_i v226) => []
      | Zmov (Z_NO,Z64,Zrm_r v227) => []
      | Zmov (Z_NO,Z8 v201,v165) => []
      | Zmov (Z_B,Z16,Zr_rm (v243,v244)) =>
        e_gen_rm_reg (Z16,v244,n2w (Zreg2num v243),[15w],64w,SOME (n2w (Zcond2num Z_B)))
      | Zmov (Z_B,Z16,Zrm_i v239) => []
      | Zmov (Z_B,Z16,Zrm_r v240) => []
      | Zmov (Z_B,Z32,Zr_rm (v253,v254)) =>
        e_gen_rm_reg (Z32,v254,n2w (Zreg2num v253),[15w],64w,SOME (n2w (Zcond2num Z_B)))
      | Zmov (Z_B,Z32,Zrm_i v249) => []
      | Zmov (Z_B,Z32,Zrm_r v250) => []
      | Zmov (Z_B,Z64,Zr_rm (v263,v264)) =>
        e_gen_rm_reg (Z64,v264,n2w (Zreg2num v263),[15w],64w,SOME (n2w (Zcond2num Z_B)))
      | Zmov (Z_B,Z64,Zrm_i v259) => []
      | Zmov (Z_B,Z64,Zrm_r v260) => []
      | Zmov (Z_B,Z8 v234,v165) => []
      | Zmov (Z_NB,Z16,Zr_rm (v276,v277)) =>
        e_gen_rm_reg (Z16,v277,n2w (Zreg2num v276),[15w],64w,SOME (n2w (Zcond2num Z_NB)))
      | Zmov (Z_NB,Z16,Zrm_i v272) => []
      | Zmov (Z_NB,Z16,Zrm_r v273) => []
      | Zmov (Z_NB,Z32,Zr_rm (v286,v287)) =>
        e_gen_rm_reg (Z32,v287,n2w (Zreg2num v286),[15w],64w,SOME (n2w (Zcond2num Z_NB)))
      | Zmov (Z_NB,Z32,Zrm_i v282) => []
      | Zmov (Z_NB,Z32,Zrm_r v283) => []
      | Zmov (Z_NB,Z64,Zr_rm (v296,v297)) =>
        e_gen_rm_reg (Z64,v297,n2w (Zreg2num v296),[15w],64w,SOME (n2w (Zcond2num Z_NB)))
      | Zmov (Z_NB,Z64,Zrm_i v292) => []
      | Zmov (Z_NB,Z64,Zrm_r v293) => []
      | Zmov (Z_NB,Z8 v267,v165) => []
      | Zmov (Z_E,Z16,Zr_rm (v309,v310)) =>
        e_gen_rm_reg (Z16,v310,n2w (Zreg2num v309),[15w],64w,SOME (n2w (Zcond2num Z_E)))
      | Zmov (Z_E,Z16,Zrm_i v305) => []
      | Zmov (Z_E,Z16,Zrm_r v306) => []
      | Zmov (Z_E,Z32,Zr_rm (v319,v320)) =>
        e_gen_rm_reg (Z32,v320,n2w (Zreg2num v319),[15w],64w,SOME (n2w (Zcond2num Z_E)))
      | Zmov (Z_E,Z32,Zrm_i v315) => []
      | Zmov (Z_E,Z32,Zrm_r v316) => []
      | Zmov (Z_E,Z64,Zr_rm (v329,v330)) =>
        e_gen_rm_reg (Z64,v330,n2w (Zreg2num v329),[15w],64w,SOME (n2w (Zcond2num Z_E)))
      | Zmov (Z_E,Z64,Zrm_i v325) => []
      | Zmov (Z_E,Z64,Zrm_r v326) => []
      | Zmov (Z_E,Z8 v300,v165) => []
      | Zmov (Z_NE,Z16,Zr_rm (v342,v343)) =>
        e_gen_rm_reg (Z16,v343,n2w (Zreg2num v342),[15w],64w,SOME (n2w (Zcond2num Z_NE)))
      | Zmov (Z_NE,Z16,Zrm_i v338) => []
      | Zmov (Z_NE,Z16,Zrm_r v339) => []
      | Zmov (Z_NE,Z32,Zr_rm (v352,v353)) =>
        e_gen_rm_reg (Z32,v353,n2w (Zreg2num v352),[15w],64w,SOME (n2w (Zcond2num Z_NE)))
      | Zmov (Z_NE,Z32,Zrm_i v348) => []
      | Zmov (Z_NE,Z32,Zrm_r v349) => []
      | Zmov (Z_NE,Z64,Zr_rm (v362,v363)) =>
        e_gen_rm_reg (Z64,v363,n2w (Zreg2num v362),[15w],64w,SOME (n2w (Zcond2num Z_NE)))
      | Zmov (Z_NE,Z64,Zrm_i v358) => []
      | Zmov (Z_NE,Z64,Zrm_r v359) => []
      | Zmov (Z_NE,Z8 v333,v165) => []
      | Zmov (Z_NA,Z16,Zr_rm (v375,v376)) =>
        e_gen_rm_reg (Z16,v376,n2w (Zreg2num v375),[15w],64w,SOME (n2w (Zcond2num Z_NA)))
      | Zmov (Z_NA,Z16,Zrm_i v371) => []
      | Zmov (Z_NA,Z16,Zrm_r v372) => []
      | Zmov (Z_NA,Z32,Zr_rm (v385,v386)) =>
        e_gen_rm_reg (Z32,v386,n2w (Zreg2num v385),[15w],64w,SOME (n2w (Zcond2num Z_NA)))
      | Zmov (Z_NA,Z32,Zrm_i v381) => []
      | Zmov (Z_NA,Z32,Zrm_r v382) => []
      | Zmov (Z_NA,Z64,Zr_rm (v395,v396)) =>
        e_gen_rm_reg (Z64,v396,n2w (Zreg2num v395),[15w],64w,SOME (n2w (Zcond2num Z_NA)))
      | Zmov (Z_NA,Z64,Zrm_i v391) => []
      | Zmov (Z_NA,Z64,Zrm_r v392) => []
      | Zmov (Z_NA,Z8 v366,v165) => []
      | Zmov (Z_A,Z16,Zr_rm (v408,v409)) =>
        e_gen_rm_reg (Z16,v409,n2w (Zreg2num v408),[15w],64w,SOME (n2w (Zcond2num Z_A)))
      | Zmov (Z_A,Z16,Zrm_i v404) => []
      | Zmov (Z_A,Z16,Zrm_r v405) => []
      | Zmov (Z_A,Z32,Zr_rm (v418,v419)) =>
        e_gen_rm_reg (Z32,v419,n2w (Zreg2num v418),[15w],64w,SOME (n2w (Zcond2num Z_A)))
      | Zmov (Z_A,Z32,Zrm_i v414) => []
      | Zmov (Z_A,Z32,Zrm_r v415) => []
      | Zmov (Z_A,Z64,Zr_rm (v428,v429)) =>
        e_gen_rm_reg (Z64,v429,n2w (Zreg2num v428),[15w],64w,SOME (n2w (Zcond2num Z_A)))
      | Zmov (Z_A,Z64,Zrm_i v424) => []
      | Zmov (Z_A,Z64,Zrm_r v425) => []
      | Zmov (Z_A,Z8 v399,v165) => []
      | Zmov (Z_S,Z16,Zr_rm (v441,v442)) =>
        e_gen_rm_reg (Z16,v442,n2w (Zreg2num v441),[15w],64w,SOME (n2w (Zcond2num Z_S)))
      | Zmov (Z_S,Z16,Zrm_i v437) => []
      | Zmov (Z_S,Z16,Zrm_r v438) => []
      | Zmov (Z_S,Z32,Zr_rm (v451,v452)) =>
        e_gen_rm_reg (Z32,v452,n2w (Zreg2num v451),[15w],64w,SOME (n2w (Zcond2num Z_S)))
      | Zmov (Z_S,Z32,Zrm_i v447) => []
      | Zmov (Z_S,Z32,Zrm_r v448) => []
      | Zmov (Z_S,Z64,Zr_rm (v461,v462)) =>
        e_gen_rm_reg (Z64,v462,n2w (Zreg2num v461),[15w],64w,SOME (n2w (Zcond2num Z_S)))
      | Zmov (Z_S,Z64,Zrm_i v457) => []
      | Zmov (Z_S,Z64,Zrm_r v458) => []
      | Zmov (Z_S,Z8 v432,v165) => []
      | Zmov (Z_NS,Z16,Zr_rm (v474,v475)) =>
        e_gen_rm_reg (Z16,v475,n2w (Zreg2num v474),[15w],64w,SOME (n2w (Zcond2num Z_NS)))
      | Zmov (Z_NS,Z16,Zrm_i v470) => []
      | Zmov (Z_NS,Z16,Zrm_r v471) => []
      | Zmov (Z_NS,Z32,Zr_rm (v484,v485)) =>
        e_gen_rm_reg (Z32,v485,n2w (Zreg2num v484),[15w],64w,SOME (n2w (Zcond2num Z_NS)))
      | Zmov (Z_NS,Z32,Zrm_i v480) => []
      | Zmov (Z_NS,Z32,Zrm_r v481) => []
      | Zmov (Z_NS,Z64,Zr_rm (v494,v495)) =>
        e_gen_rm_reg (Z64,v495,n2w (Zreg2num v494),[15w],64w,SOME (n2w (Zcond2num Z_NS)))
      | Zmov (Z_NS,Z64,Zrm_i v490) => []
      | Zmov (Z_NS,Z64,Zrm_r v491) => []
      | Zmov (Z_NS,Z8 v465,v165) => []
      | Zmov (Z_P,Z16,Zr_rm (v507,v508)) =>
        e_gen_rm_reg (Z16,v508,n2w (Zreg2num v507),[15w],64w,SOME (n2w (Zcond2num Z_P)))
      | Zmov (Z_P,Z16,Zrm_i v503) => []
      | Zmov (Z_P,Z16,Zrm_r v504) => []
      | Zmov (Z_P,Z32,Zr_rm (v517,v518)) =>
        e_gen_rm_reg (Z32,v518,n2w (Zreg2num v517),[15w],64w,SOME (n2w (Zcond2num Z_P)))
      | Zmov (Z_P,Z32,Zrm_i v513) => []
      | Zmov (Z_P,Z32,Zrm_r v514) => []
      | Zmov (Z_P,Z64,Zr_rm (v527,v528)) =>
        e_gen_rm_reg (Z64,v528,n2w (Zreg2num v527),[15w],64w,SOME (n2w (Zcond2num Z_P)))
      | Zmov (Z_P,Z64,Zrm_i v523) => []
      | Zmov (Z_P,Z64,Zrm_r v524) => []
      | Zmov (Z_P,Z8 v498,v165) => []
      | Zmov (Z_NP,Z16,Zr_rm (v540,v541)) =>
        e_gen_rm_reg (Z16,v541,n2w (Zreg2num v540),[15w],64w,SOME (n2w (Zcond2num Z_NP)))
      | Zmov (Z_NP,Z16,Zrm_i v536) => []
      | Zmov (Z_NP,Z16,Zrm_r v537) => []
      | Zmov (Z_NP,Z32,Zr_rm (v550,v551)) =>
        e_gen_rm_reg (Z32,v551,n2w (Zreg2num v550),[15w],64w,SOME (n2w (Zcond2num Z_NP)))
      | Zmov (Z_NP,Z32,Zrm_i v546) => []
      | Zmov (Z_NP,Z32,Zrm_r v547) => []
      | Zmov (Z_NP,Z64,Zr_rm (v560,v561)) =>
        e_gen_rm_reg (Z64,v561,n2w (Zreg2num v560),[15w],64w,SOME (n2w (Zcond2num Z_NP)))
      | Zmov (Z_NP,Z64,Zrm_i v556) => []
      | Zmov (Z_NP,Z64,Zrm_r v557) => []
      | Zmov (Z_NP,Z8 v531,v165) => []
      | Zmov (Z_L,Z16,Zr_rm (v573,v574)) =>
        e_gen_rm_reg (Z16,v574,n2w (Zreg2num v573),[15w],64w,SOME (n2w (Zcond2num Z_L)))
      | Zmov (Z_L,Z16,Zrm_i v569) => []
      | Zmov (Z_L,Z16,Zrm_r v570) => []
      | Zmov (Z_L,Z32,Zr_rm (v583,v584)) =>
        e_gen_rm_reg (Z32,v584,n2w (Zreg2num v583),[15w],64w,SOME (n2w (Zcond2num Z_L)))
      | Zmov (Z_L,Z32,Zrm_i v579) => []
      | Zmov (Z_L,Z32,Zrm_r v580) => []
      | Zmov (Z_L,Z64,Zr_rm (v593,v594)) =>
        e_gen_rm_reg (Z64,v594,n2w (Zreg2num v593),[15w],64w,SOME (n2w (Zcond2num Z_L)))
      | Zmov (Z_L,Z64,Zrm_i v589) => []
      | Zmov (Z_L,Z64,Zrm_r v590) => []
      | Zmov (Z_L,Z8 v564,v165) => []
      | Zmov (Z_NL,Z16,Zr_rm (v606,v607)) =>
        e_gen_rm_reg (Z16,v607,n2w (Zreg2num v606),[15w],64w,SOME (n2w (Zcond2num Z_NL)))
      | Zmov (Z_NL,Z16,Zrm_i v602) => []
      | Zmov (Z_NL,Z16,Zrm_r v603) => []
      | Zmov (Z_NL,Z32,Zr_rm (v616,v617)) =>
        e_gen_rm_reg (Z32,v617,n2w (Zreg2num v616),[15w],64w,SOME (n2w (Zcond2num Z_NL)))
      | Zmov (Z_NL,Z32,Zrm_i v612) => []
      | Zmov (Z_NL,Z32,Zrm_r v613) => []
      | Zmov (Z_NL,Z64,Zr_rm (v626,v627)) =>
        e_gen_rm_reg (Z64,v627,n2w (Zreg2num v626),[15w],64w,SOME (n2w (Zcond2num Z_NL)))
      | Zmov (Z_NL,Z64,Zrm_i v622) => []
      | Zmov (Z_NL,Z64,Zrm_r v623) => []
      | Zmov (Z_NL,Z8 v597,v165) => []
      | Zmov (Z_NG,Z16,Zr_rm (v639,v640)) =>
        e_gen_rm_reg (Z16,v640,n2w (Zreg2num v639),[15w],64w,SOME (n2w (Zcond2num Z_NG)))
      | Zmov (Z_NG,Z16,Zrm_i v635) => []
      | Zmov (Z_NG,Z16,Zrm_r v636) => []
      | Zmov (Z_NG,Z32,Zr_rm (v649,v650)) =>
        e_gen_rm_reg (Z32,v650,n2w (Zreg2num v649),[15w],64w,SOME (n2w (Zcond2num Z_NG)))
      | Zmov (Z_NG,Z32,Zrm_i v645) => []
      | Zmov (Z_NG,Z32,Zrm_r v646) => []
      | Zmov (Z_NG,Z64,Zr_rm (v659,v660)) =>
        e_gen_rm_reg (Z64,v660,n2w (Zreg2num v659),[15w],64w,SOME (n2w (Zcond2num Z_NG)))
      | Zmov (Z_NG,Z64,Zrm_i v655) => []
      | Zmov (Z_NG,Z64,Zrm_r v656) => []
      | Zmov (Z_NG,Z8 v630,v165) => []
      | Zmov (Z_G,Z16,Zr_rm (v672,v673)) =>
        e_gen_rm_reg (Z16,v673,n2w (Zreg2num v672),[15w],64w,SOME (n2w (Zcond2num Z_G)))
      | Zmov (Z_G,Z16,Zrm_i v668) => []
      | Zmov (Z_G,Z16,Zrm_r v669) => []
      | Zmov (Z_G,Z32,Zr_rm (v682,v683)) =>
        e_gen_rm_reg (Z32,v683,n2w (Zreg2num v682),[15w],64w,SOME (n2w (Zcond2num Z_G)))
      | Zmov (Z_G,Z32,Zrm_i v678) => []
      | Zmov (Z_G,Z32,Zrm_r v679) => []
      | Zmov (Z_G,Z64,Zr_rm (v692,v693)) =>
        e_gen_rm_reg (Z64,v693,n2w (Zreg2num v692),[15w],64w,SOME (n2w (Zcond2num Z_G)))
      | Zmov (Z_G,Z64,Zrm_i v688) => []
      | Zmov (Z_G,Z64,Zrm_r v689) => []
      | Zmov (Z_G,Z8 v663,v165) => []
      | Zmov (Z_ALWAYS,sz'⁶',Zr_rm (r'⁵',rm'¹²')) => e_gen_rm_reg (sz'⁶',rm'¹²',n2w (Zreg2num r'⁵'),[],138w,NONE)
      | Zmov (Z_ALWAYS,sz'⁶',Zrm_i (Zm v721,imm'⁴')) => e_rm_imm (sz'⁶',Zm v721,imm'⁴',0w,198w)
      | Zmov (Z_ALWAYS,sz'⁶',Zrm_i (Zr reg,imm'⁴')) =>
        (let
           r = n2w (Zreg2num reg)
         in
           case e_opsize_imm (sz'⁶',if word_bit 3 r then 1w else 0w,imm'⁴',F) of
             NONE => []
           | SOME (prefixes,v,l) => prefixes ⧺ ([11w @@ w2w v @@ (2 >< 0) r] ⧺ l))
      | Zmov (Z_ALWAYS,sz'⁶',Zrm_r (rm'¹¹',r'⁴')) => e_gen_rm_reg (sz'⁶',rm'¹¹',n2w (Zreg2num r'⁴'),[],136w,NONE)
      | Zmovsx (v731,Zr_rm (r'⁶',rm'¹³'),Z16) =>
        if Zsize_width v731 < Zsize_width Z16 then
          e_gen_rm_reg (Z16,rm'¹³',n2w (Zreg2num r'⁶'),[15w],190w,SOME (if v731 = Z16 then 1w else 0w))
        else []
      | Zmovsx (v731,Zr_rm (r'⁶',rm'¹³'),Z32) =>
        if Zsize_width v731 < Zsize_width Z32 then
          e_gen_rm_reg (Z32,rm'¹³',n2w (Zreg2num r'⁶'),[15w],190w,SOME (if v731 = Z16 then 1w else 0w))
        else []
      | Zmovsx (Z16,Zr_rm (r'⁶',rm'¹³'),Z64) =>
        if Zsize_width Z16 < Zsize_width Z64 then
          e_gen_rm_reg (Z64,rm'¹³',n2w (Zreg2num r'⁶'),[15w],190w,SOME (if Z16 = Z16 then 1w else 0w))
        else []
      | Zmovsx (Z32,Zr_rm (r'⁶',rm'¹³'),Z64) => e_gen_rm_reg (Z64,rm'¹³',n2w (Zreg2num r'⁶'),[],99w,NONE)
      | Zmovsx (Z64,Zr_rm (r'⁶',rm'¹³'),Z64) =>
        if Zsize_width Z64 < Zsize_width Z64 then
          e_gen_rm_reg (Z64,rm'¹³',n2w (Zreg2num r'⁶'),[15w],190w,SOME (if Z64 = Z16 then 1w else 0w))
        else []
      | Zmovsx (Z8 v752,Zr_rm (r'⁶',rm'¹³'),Z64) =>
        if Zsize_width (Z8 v752) < Zsize_width Z64 then
          e_gen_rm_reg (Z64,rm'¹³',n2w (Zreg2num r'⁶'),[15w],190w,SOME (if Z8 v752 = Z16 then 1w else 0w))
        else []
      | Zmovsx (v731,Zr_rm (r'⁶',rm'¹³'),Z8 v749) =>
        if Zsize_width v731 < Zsize_width (Z8 v749) then
          e_gen_rm_reg (Z8 v749,rm'¹³',n2w (Zreg2num r'⁶'),[15w],190w,SOME (if v731 = Z16 then 1w else 0w))
        else []
      | Zmovsx (v731,Zrm_i v741,v736) => []
      | Zmovsx (v731,Zrm_r v742,v736) => []
      | Zmovzx (sz1,Zr_rm (r'⁷',rm'¹⁴'),sz2) =>
        if Zsize_width sz1 < Zsize_width sz2 ∧ sz1 ≠ Z32 then
          e_gen_rm_reg (sz2,rm'¹⁴',n2w (Zreg2num r'⁷'),[15w],182w,SOME (if sz1 = Z16 then 1w else 0w))
        else []
      | Zmovzx (sz1,Zrm_i v765,sz2) => []
      | Zmovzx (sz1,Zrm_r v766,sz2) => []
      | Zmul (sz'⁷',rm'¹⁵') => e_gen_rm_reg (sz'⁷',rm'¹⁵',4w,[],246w,NONE)
      | Znop 1 => [144w]
      | Znop 2 => [102w; 144w]
      | Znop 3 => [15w; 31w; 0w]
      | Znop 4 => [15w; 31w; 64w; 0w]
      | Znop 5 => [15w; 31w; 68w; 0w; 0w]
      | Znop 6 => [102w; 15w; 31w; 68w; 0w; 0w]
      | Znop 7 => [15w; 31w; 128w; 0w; 0w; 0w; 0w]
      | Znop 8 => [15w; 31w; 132w; 0w; 0w; 0w; 0w; 0w]
      | Znop 9 => [102w; 15w; 31w; 132w; 0w; 0w; 0w; 0w; 0w]
      | Znop v773 => []
      | Zpop (Zm v786) => e_opc (143w,0w,Zm v786)
      | Zpop (Zr reg') => (let r = n2w (Zreg2num reg') in (if word_bit 3 r then [73w] else []) ⧺ [11w @@ (2 >< 0) r])
      | Zpush (Zimm imm'⁵') =>
        (let (s,l) = e_imm_8_32 imm'⁵' in if s = 1 then 106w::l else if s = 4 then 104w::l else [])
      | Zpush (Zrm (Zm v792)) => e_opc (255w,6w,Zm v792)
      | Zpush (Zrm (Zr reg'')) =>
        (let r = n2w (Zreg2num reg'') in (if word_bit 3 r then [73w] else []) ⧺ [10w @@ (2 >< 0) r])
      | Zret 0w => [195w]
      | Zret imm'⁶' => (case e_imm16 imm'⁶' of [] => [] | v2::v3 => 194w::v2::v3)
      | Zset (Z_O,have_rex,rm'¹⁷') => e_gen_rm_reg (Z8 have_rex,rm'¹⁷',0w,[15w],9w @@ n2w (Zcond2num Z_O),NONE)
      | Zset (Z_NO,have_rex,rm'¹⁷') => e_gen_rm_reg (Z8 have_rex,rm'¹⁷',0w,[15w],9w @@ n2w (Zcond2num Z_NO),NONE)
      | Zset (Z_B,have_rex,rm'¹⁷') => e_gen_rm_reg (Z8 have_rex,rm'¹⁷',0w,[15w],9w @@ n2w (Zcond2num Z_B),NONE)
      | Zset (Z_NB,have_rex,rm'¹⁷') => e_gen_rm_reg (Z8 have_rex,rm'¹⁷',0w,[15w],9w @@ n2w (Zcond2num Z_NB),NONE)
      | Zset (Z_E,have_rex,rm'¹⁷') => e_gen_rm_reg (Z8 have_rex,rm'¹⁷',0w,[15w],9w @@ n2w (Zcond2num Z_E),NONE)
      | Zset (Z_NE,have_rex,rm'¹⁷') => e_gen_rm_reg (Z8 have_rex,rm'¹⁷',0w,[15w],9w @@ n2w (Zcond2num Z_NE),NONE)
      | Zset (Z_NA,have_rex,rm'¹⁷') => e_gen_rm_reg (Z8 have_rex,rm'¹⁷',0w,[15w],9w @@ n2w (Zcond2num Z_NA),NONE)
      | Zset (Z_A,have_rex,rm'¹⁷') => e_gen_rm_reg (Z8 have_rex,rm'¹⁷',0w,[15w],9w @@ n2w (Zcond2num Z_A),NONE)
      | Zset (Z_S,have_rex,rm'¹⁷') => e_gen_rm_reg (Z8 have_rex,rm'¹⁷',0w,[15w],9w @@ n2w (Zcond2num Z_S),NONE)
      | Zset (Z_NS,have_rex,rm'¹⁷') => e_gen_rm_reg (Z8 have_rex,rm'¹⁷',0w,[15w],9w @@ n2w (Zcond2num Z_NS),NONE)
      | Zset (Z_P,have_rex,rm'¹⁷') => e_gen_rm_reg (Z8 have_rex,rm'¹⁷',0w,[15w],9w @@ n2w (Zcond2num Z_P),NONE)
      | Zset (Z_NP,have_rex,rm'¹⁷') => e_gen_rm_reg (Z8 have_rex,rm'¹⁷',0w,[15w],9w @@ n2w (Zcond2num Z_NP),NONE)
      | Zset (Z_L,have_rex,rm'¹⁷') => e_gen_rm_reg (Z8 have_rex,rm'¹⁷',0w,[15w],9w @@ n2w (Zcond2num Z_L),NONE)
      | Zset (Z_NL,have_rex,rm'¹⁷') => e_gen_rm_reg (Z8 have_rex,rm'¹⁷',0w,[15w],9w @@ n2w (Zcond2num Z_NL),NONE)
      | Zset (Z_NG,have_rex,rm'¹⁷') => e_gen_rm_reg (Z8 have_rex,rm'¹⁷',0w,[15w],9w @@ n2w (Zcond2num Z_NG),NONE)
      | Zset (Z_G,have_rex,rm'¹⁷') => e_gen_rm_reg (Z8 have_rex,rm'¹⁷',0w,[15w],9w @@ n2w (Zcond2num Z_G),NONE)
      | Zset (Z_ALWAYS,have_rex,rm'¹⁷') => []
      | Zstc => [249w]
      | Zxadd (sz'⁹',rm'¹⁸',r'⁸') => e_gen_rm_reg (sz'⁹',rm'¹⁸',n2w (Zreg2num r'⁸'),[15w],192w,NONE)
      | Zxchg (sz'¹⁰',rm'¹⁹',reg'³') =>
        if not_byte sz'¹⁰' ∧ (reg'³' = RAX ∨ is_rax rm'¹⁹') then
          (let
             r = n2w (Zreg2num reg'³');
             (prefixes,v) = e_opsize (sz'¹⁰',if word_bit 3 r then 1w else 0w)
           in
             if v = 1w then prefixes ⧺ [18w @@ (2 >< 0) r] else [])
        else e_gen_rm_reg (sz'¹⁰',rm'¹⁹',n2w (Zreg2num reg'³'),[],134w,NONE) -/
def encode (i : instruction) : List (word (Fin 8)) :=
  match i with
  | .SSE j => encode_sse j
  | .Zbinop v5 =>
    (match v5 with
    | (bop, v33) =>
      match v33 with
      | (sz, v35) =>
        match v35 with
        | .Zr_rm v36 =>
          (match v36 with
          | (r', rm'') =>
            let opc := (n2w (Zbinop_name2num bop) : word (Fin 4));
            if word_bit 3 opc then []
            else
              e_gen_rm_reg
                (sz, rm'', n2w (Zreg2num r'), [],
                  word_concat (n2w 0 : word (Fin 2))
                    (word_concat (word_extract 2 0 opc : word (Fin 3)) (n2w 2 : word (Fin 3)) : word (Fin 6)),
                  none))
        | .Zrm_i v37 =>
          (match v37 with
          | (rm, imm) =>
            if bop = Zbinop_name.Ztest then
              if is_rax rm then e_rax_imm (sz, imm, n2w 168) else e_rm_imm (sz, rm, imm, n2w 0, n2w 246)
            else
              let opc := (n2w (Zbinop_name2num bop) : word (Fin 4));
              if word_bit 3 opc then
                if imm = n2w 1 then e_gen_rm_reg (sz, rm, word_and opc (n2w 7), [], n2w 208, none)
                else e_rm_imm8 (sz, rm, imm, word_and opc (n2w 7), n2w 192)
              else
                if not_byte sz ∧ ¬e_imm8 imm = [] then e_rm_imm8 (sz, rm, imm, opc, n2w 131)
                else
                  if is_rax rm then
                    e_rax_imm
                      (sz, imm,
                        word_concat (n2w 0 : word (Fin 2))
                          (word_concat (word_extract 2 0 opc : word (Fin 3)) (n2w 4 : word (Fin 3)) : word (Fin 6)))
                  else e_rm_imm (sz, rm, imm, opc, n2w 128))
        | .Zrm_r v38 =>
          match v38 with
          | (rm', r) =>
            if bop = Zbinop_name.Ztest then e_gen_rm_reg (sz, rm', n2w (Zreg2num r), [], n2w 132, none)
            else
              let opc := (n2w (Zbinop_name2num bop) : word (Fin 4));
              if word_bit 3 opc then
                if r = Zreg.RCX then e_gen_rm_reg (sz, rm', word_and opc (n2w 7), [], n2w 210, none) else []
              else
                e_gen_rm_reg
                  (sz, rm', n2w (Zreg2num r), [],
                    word_concat (n2w 0 : word (Fin 2))
                      (word_concat (word_extract 2 0 opc : word (Fin 3)) (n2w 0 : word (Fin 3)) : word (Fin 6)),
                    none))
  | .Zbit_test v6 =>
    (match v6 with
    | (bt, v48) =>
      match v48 with
      | (sz', v52) =>
        match v52 with
        | .Zr_rm _ => []
        | .Zrm_i v57 =>
          (match v57 with
          | (rm'''', i) => e_rm_imm8b (sz', rm'''', i, n2w (Zbit_test_name2num bt), [n2w 15, n2w 186]))
        | .Zrm_r v58 =>
          match v58 with
          | (rm''', r'') =>
            e_gen_rm_reg
              (sz', rm''', n2w (Zreg2num r''), [n2w 15],
                word_concat (n2w 5 : word (Fin 3))
                  (word_concat (n2w (Zbit_test_name2num bt) : word (Fin 2)) (n2w 3 : word (Fin 3)) : word (Fin 5)),
                none))
  | .Zcall v7 =>
    (match v7 with
    | .Zimm imm' =>
      (match e_imm32 imm' with
      | [] => []
      | v2 :: v3 => n2w 232 :: v2 :: v3)
    | .Zrm rm''''' => e_opc (n2w 255, n2w 2, rm'''''))
  | .Zclc => [n2w 248]
  | .Zcmc => [n2w 245]
  | .Zcmpxchg v8 =>
    (match v8 with
    | (sz'', v70) =>
      match v70 with
      | (rm'''''', r''') => e_gen_rm_reg (sz'', rm'''''', n2w (Zreg2num r'''), [n2w 15], n2w 176, none))
  | .Zdiv v9 =>
    (match v9 with
    | (sz''', rm''''''') => e_gen_rm_reg (sz''', rm''''''', n2w 6, [], n2w 246, none))
  | .Zidiv v10 =>
    (match v10 with
    | (sz'''', rm'''''''') => e_gen_rm_reg (sz'''', rm'''''''', n2w 7, [], n2w 246, none))
  | .Zimul v11 =>
    (match v11 with
    | (sz'''''''', rm'''''''''''''''') => e_gen_rm_reg (sz'''''''', rm'''''''''''''''', n2w 5, [], n2w 246, none))
  | .Zimul2 v14 =>
    (match v14 with
    | (v79, v80) =>
      match v80 with
      | (v81, v82) =>
        match v79 with
        | .Z16 => e_gen_rm_reg (Zsize.Z16, v82, n2w (Zreg2num v81), [n2w 15], n2w 175, none)
        | .Z32 => e_gen_rm_reg (Zsize.Z32, v82, n2w (Zreg2num v81), [n2w 15], n2w 175, none)
        | .Z64 => e_gen_rm_reg (Zsize.Z64, v82, n2w (Zreg2num v81), [n2w 15], n2w 175, none)
        | .Z8 _ => [])
  | .Zimul3 v15 =>
    (match v15 with
    | (v85, v86) =>
      match v86 with
      | (v87, v88) =>
        match v85 with
        | .Z16 =>
          (match v88 with
          | (v91, v92) =>
            let (s, l) := e_imm_8_32 v92;
            if s = 1 then APPEND (e_gen_rm_reg (Zsize.Z16, v91, n2w (Zreg2num v87), [], n2w 107, none)) l
            else if s = 4 then APPEND (e_gen_rm_reg (Zsize.Z16, v91, n2w (Zreg2num v87), [], n2w 105, none)) l else [])
        | .Z32 =>
          (match v88 with
          | (v93, v94) =>
            let (s, l) := e_imm_8_32 v94;
            if s = 1 then APPEND (e_gen_rm_reg (Zsize.Z32, v93, n2w (Zreg2num v87), [], n2w 107, none)) l
            else if s = 4 then APPEND (e_gen_rm_reg (Zsize.Z32, v93, n2w (Zreg2num v87), [], n2w 105, none)) l else [])
        | .Z64 =>
          (match v88 with
          | (v95, v96) =>
            let (s, l) := e_imm_8_32 v96;
            if s = 1 then APPEND (e_gen_rm_reg (Zsize.Z64, v95, n2w (Zreg2num v87), [], n2w 107, none)) l
            else if s = 4 then APPEND (e_gen_rm_reg (Zsize.Z64, v95, n2w (Zreg2num v87), [], n2w 105, none)) l else [])
        | .Z8 _ => [])
  | .Zjcc v16 =>
    (match v16 with
    | (cond, imm'') =>
      let (s, l) := e_imm_8_32 imm'';
      if cond = Zcond.Z_ALWAYS then if s = 1 then n2w 235 :: l else if s = 4 then n2w 233 :: l else []
      else
        if s = 1 then word_concat (n2w 7 : word (Fin 4)) (n2w (Zcond2num cond) : word (Fin 4)) :: l
        else
          if s = 4 then APPEND [n2w 15, word_concat (n2w 8 : word (Fin 4)) (n2w (Zcond2num cond) : word (Fin 4))] l
          else [])
  | .Zjmp rm''''''''' => e_opc (n2w 255, n2w 4, rm''''''''')
  | .Zlea v18 =>
    (match v18 with
    | (v101, v102) =>
      match v101 with
      | .Z16 =>
        (match v102 with
        | .Zr_rm v109 =>
          (match v109 with
          | (v114, v115) =>
            match v115 with
            | .Zm v118 => e_gen_rm_reg (Zsize.Z16, Zrm.Zm v118, n2w (Zreg2num v114), [], n2w 141, none)
            | .Zr _ => [])
        | _ => [])
      | .Z32 =>
        (match v102 with
        | .Zr_rm v123 =>
          (match v123 with
          | (v128, v129) =>
            match v129 with
            | .Zm v132 => e_gen_rm_reg (Zsize.Z32, Zrm.Zm v132, n2w (Zreg2num v128), [], n2w 141, none)
            | .Zr _ => [])
        | _ => [])
      | .Z64 =>
        (match v102 with
        | .Zr_rm v137 =>
          (match v137 with
          | (v142, v143) =>
            match v143 with
            | .Zm v146 => e_gen_rm_reg (Zsize.Z64, Zrm.Zm v146, n2w (Zreg2num v142), [], n2w 141, none)
            | .Zr _ => [])
        | _ => [])
      | .Z8 _ => [])
  | .Zleave => [n2w 201]
  | .Zloop v19 =>
    (match v19 with
    | (cond', imm''') =>
      match (cond', e_imm8 imm''') with
      | (v2, v3) =>
        match v3 with
        | [] => []
        | v12 :: v13 =>
          match v2 with
          | .Z_E => n2w 225 :: v12 :: v13
          | .Z_NE => n2w 224 :: v12 :: v13
          | .Z_ALWAYS => n2w 226 :: v12 :: v13
          | _ => [])
  | .Zmonop v20 =>
    (match v20 with
    | (v150, v151) =>
      match v151 with
      | (sz''''', rm'''''''''') =>
        match v150 with
        | .Zdec =>
          (match sz''''' with
          | .Z16 => e_gen_rm_reg (Zsize.Z16, rm'''''''''', n2w 1, [], n2w 255, none)
          | .Z32 => e_gen_rm_reg (Zsize.Z32, rm'''''''''', n2w 1, [], n2w 255, none)
          | .Z64 => e_gen_rm_reg (Zsize.Z64, rm'''''''''', n2w 1, [], n2w 255, none)
          | .Z8 _ => e_opc (n2w 254, n2w 1, rm''''''''''))
        | .Zinc =>
          (match sz''''' with
          | .Z16 => e_gen_rm_reg (Zsize.Z16, rm'''''''''', n2w 0, [], n2w 255, none)
          | .Z32 => e_gen_rm_reg (Zsize.Z32, rm'''''''''', n2w 0, [], n2w 255, none)
          | .Z64 => e_gen_rm_reg (Zsize.Z64, rm'''''''''', n2w 0, [], n2w 255, none)
          | .Z8 _ => e_opc (n2w 254, n2w 0, rm''''''''''))
        | .Znot => e_gen_rm_reg (sz''''', rm'''''''''', n2w 2, [], n2w 246, none)
        | .Zneg => e_gen_rm_reg (sz''''', rm'''''''''', n2w 3, [], n2w 246, none))
  | .Zmov v21 =>
    (match v21 with
    | (v160, v161) =>
      match v161 with
      | (sz'''''', v165) =>
        match v160 with
        | .Z_O =>
          (match sz'''''' with
          | .Z16 =>
            (match v165 with
            | .Zr_rm v172 =>
              (match v172 with
              | (v177, v178) =>
                e_gen_rm_reg (Zsize.Z16, v178, n2w (Zreg2num v177), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_O))))
            | _ => [])
          | .Z32 =>
            (match v165 with
            | .Zr_rm v182 =>
              (match v182 with
              | (v187, v188) =>
                e_gen_rm_reg (Zsize.Z32, v188, n2w (Zreg2num v187), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_O))))
            | _ => [])
          | .Z64 =>
            (match v165 with
            | .Zr_rm v192 =>
              (match v192 with
              | (v197, v198) =>
                e_gen_rm_reg (Zsize.Z64, v198, n2w (Zreg2num v197), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_O))))
            | _ => [])
          | .Z8 _ => [])
        | .Z_NO =>
          (match sz'''''' with
          | .Z16 =>
            (match v165 with
            | .Zr_rm v205 =>
              (match v205 with
              | (v210, v211) =>
                e_gen_rm_reg
                  (Zsize.Z16, v211, n2w (Zreg2num v210), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_NO))))
            | _ => [])
          | .Z32 =>
            (match v165 with
            | .Zr_rm v215 =>
              (match v215 with
              | (v220, v221) =>
                e_gen_rm_reg
                  (Zsize.Z32, v221, n2w (Zreg2num v220), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_NO))))
            | _ => [])
          | .Z64 =>
            (match v165 with
            | .Zr_rm v225 =>
              (match v225 with
              | (v230, v231) =>
                e_gen_rm_reg
                  (Zsize.Z64, v231, n2w (Zreg2num v230), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_NO))))
            | _ => [])
          | .Z8 _ => [])
        | .Z_B =>
          (match sz'''''' with
          | .Z16 =>
            (match v165 with
            | .Zr_rm v238 =>
              (match v238 with
              | (v243, v244) =>
                e_gen_rm_reg (Zsize.Z16, v244, n2w (Zreg2num v243), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_B))))
            | _ => [])
          | .Z32 =>
            (match v165 with
            | .Zr_rm v248 =>
              (match v248 with
              | (v253, v254) =>
                e_gen_rm_reg (Zsize.Z32, v254, n2w (Zreg2num v253), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_B))))
            | _ => [])
          | .Z64 =>
            (match v165 with
            | .Zr_rm v258 =>
              (match v258 with
              | (v263, v264) =>
                e_gen_rm_reg (Zsize.Z64, v264, n2w (Zreg2num v263), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_B))))
            | _ => [])
          | .Z8 _ => [])
        | .Z_NB =>
          (match sz'''''' with
          | .Z16 =>
            (match v165 with
            | .Zr_rm v271 =>
              (match v271 with
              | (v276, v277) =>
                e_gen_rm_reg
                  (Zsize.Z16, v277, n2w (Zreg2num v276), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_NB))))
            | _ => [])
          | .Z32 =>
            (match v165 with
            | .Zr_rm v281 =>
              (match v281 with
              | (v286, v287) =>
                e_gen_rm_reg
                  (Zsize.Z32, v287, n2w (Zreg2num v286), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_NB))))
            | _ => [])
          | .Z64 =>
            (match v165 with
            | .Zr_rm v291 =>
              (match v291 with
              | (v296, v297) =>
                e_gen_rm_reg
                  (Zsize.Z64, v297, n2w (Zreg2num v296), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_NB))))
            | _ => [])
          | .Z8 _ => [])
        | .Z_E =>
          (match sz'''''' with
          | .Z16 =>
            (match v165 with
            | .Zr_rm v304 =>
              (match v304 with
              | (v309, v310) =>
                e_gen_rm_reg (Zsize.Z16, v310, n2w (Zreg2num v309), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_E))))
            | _ => [])
          | .Z32 =>
            (match v165 with
            | .Zr_rm v314 =>
              (match v314 with
              | (v319, v320) =>
                e_gen_rm_reg (Zsize.Z32, v320, n2w (Zreg2num v319), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_E))))
            | _ => [])
          | .Z64 =>
            (match v165 with
            | .Zr_rm v324 =>
              (match v324 with
              | (v329, v330) =>
                e_gen_rm_reg (Zsize.Z64, v330, n2w (Zreg2num v329), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_E))))
            | _ => [])
          | .Z8 _ => [])
        | .Z_NE =>
          (match sz'''''' with
          | .Z16 =>
            (match v165 with
            | .Zr_rm v337 =>
              (match v337 with
              | (v342, v343) =>
                e_gen_rm_reg
                  (Zsize.Z16, v343, n2w (Zreg2num v342), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_NE))))
            | _ => [])
          | .Z32 =>
            (match v165 with
            | .Zr_rm v347 =>
              (match v347 with
              | (v352, v353) =>
                e_gen_rm_reg
                  (Zsize.Z32, v353, n2w (Zreg2num v352), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_NE))))
            | _ => [])
          | .Z64 =>
            (match v165 with
            | .Zr_rm v357 =>
              (match v357 with
              | (v362, v363) =>
                e_gen_rm_reg
                  (Zsize.Z64, v363, n2w (Zreg2num v362), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_NE))))
            | _ => [])
          | .Z8 _ => [])
        | .Z_NA =>
          (match sz'''''' with
          | .Z16 =>
            (match v165 with
            | .Zr_rm v370 =>
              (match v370 with
              | (v375, v376) =>
                e_gen_rm_reg
                  (Zsize.Z16, v376, n2w (Zreg2num v375), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_NA))))
            | _ => [])
          | .Z32 =>
            (match v165 with
            | .Zr_rm v380 =>
              (match v380 with
              | (v385, v386) =>
                e_gen_rm_reg
                  (Zsize.Z32, v386, n2w (Zreg2num v385), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_NA))))
            | _ => [])
          | .Z64 =>
            (match v165 with
            | .Zr_rm v390 =>
              (match v390 with
              | (v395, v396) =>
                e_gen_rm_reg
                  (Zsize.Z64, v396, n2w (Zreg2num v395), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_NA))))
            | _ => [])
          | .Z8 _ => [])
        | .Z_A =>
          (match sz'''''' with
          | .Z16 =>
            (match v165 with
            | .Zr_rm v403 =>
              (match v403 with
              | (v408, v409) =>
                e_gen_rm_reg (Zsize.Z16, v409, n2w (Zreg2num v408), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_A))))
            | _ => [])
          | .Z32 =>
            (match v165 with
            | .Zr_rm v413 =>
              (match v413 with
              | (v418, v419) =>
                e_gen_rm_reg (Zsize.Z32, v419, n2w (Zreg2num v418), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_A))))
            | _ => [])
          | .Z64 =>
            (match v165 with
            | .Zr_rm v423 =>
              (match v423 with
              | (v428, v429) =>
                e_gen_rm_reg (Zsize.Z64, v429, n2w (Zreg2num v428), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_A))))
            | _ => [])
          | .Z8 _ => [])
        | .Z_S =>
          (match sz'''''' with
          | .Z16 =>
            (match v165 with
            | .Zr_rm v436 =>
              (match v436 with
              | (v441, v442) =>
                e_gen_rm_reg (Zsize.Z16, v442, n2w (Zreg2num v441), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_S))))
            | _ => [])
          | .Z32 =>
            (match v165 with
            | .Zr_rm v446 =>
              (match v446 with
              | (v451, v452) =>
                e_gen_rm_reg (Zsize.Z32, v452, n2w (Zreg2num v451), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_S))))
            | _ => [])
          | .Z64 =>
            (match v165 with
            | .Zr_rm v456 =>
              (match v456 with
              | (v461, v462) =>
                e_gen_rm_reg (Zsize.Z64, v462, n2w (Zreg2num v461), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_S))))
            | _ => [])
          | .Z8 _ => [])
        | .Z_NS =>
          (match sz'''''' with
          | .Z16 =>
            (match v165 with
            | .Zr_rm v469 =>
              (match v469 with
              | (v474, v475) =>
                e_gen_rm_reg
                  (Zsize.Z16, v475, n2w (Zreg2num v474), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_NS))))
            | _ => [])
          | .Z32 =>
            (match v165 with
            | .Zr_rm v479 =>
              (match v479 with
              | (v484, v485) =>
                e_gen_rm_reg
                  (Zsize.Z32, v485, n2w (Zreg2num v484), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_NS))))
            | _ => [])
          | .Z64 =>
            (match v165 with
            | .Zr_rm v489 =>
              (match v489 with
              | (v494, v495) =>
                e_gen_rm_reg
                  (Zsize.Z64, v495, n2w (Zreg2num v494), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_NS))))
            | _ => [])
          | .Z8 _ => [])
        | .Z_P =>
          (match sz'''''' with
          | .Z16 =>
            (match v165 with
            | .Zr_rm v502 =>
              (match v502 with
              | (v507, v508) =>
                e_gen_rm_reg (Zsize.Z16, v508, n2w (Zreg2num v507), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_P))))
            | _ => [])
          | .Z32 =>
            (match v165 with
            | .Zr_rm v512 =>
              (match v512 with
              | (v517, v518) =>
                e_gen_rm_reg (Zsize.Z32, v518, n2w (Zreg2num v517), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_P))))
            | _ => [])
          | .Z64 =>
            (match v165 with
            | .Zr_rm v522 =>
              (match v522 with
              | (v527, v528) =>
                e_gen_rm_reg (Zsize.Z64, v528, n2w (Zreg2num v527), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_P))))
            | _ => [])
          | .Z8 _ => [])
        | .Z_NP =>
          (match sz'''''' with
          | .Z16 =>
            (match v165 with
            | .Zr_rm v535 =>
              (match v535 with
              | (v540, v541) =>
                e_gen_rm_reg
                  (Zsize.Z16, v541, n2w (Zreg2num v540), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_NP))))
            | _ => [])
          | .Z32 =>
            (match v165 with
            | .Zr_rm v545 =>
              (match v545 with
              | (v550, v551) =>
                e_gen_rm_reg
                  (Zsize.Z32, v551, n2w (Zreg2num v550), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_NP))))
            | _ => [])
          | .Z64 =>
            (match v165 with
            | .Zr_rm v555 =>
              (match v555 with
              | (v560, v561) =>
                e_gen_rm_reg
                  (Zsize.Z64, v561, n2w (Zreg2num v560), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_NP))))
            | _ => [])
          | .Z8 _ => [])
        | .Z_L =>
          (match sz'''''' with
          | .Z16 =>
            (match v165 with
            | .Zr_rm v568 =>
              (match v568 with
              | (v573, v574) =>
                e_gen_rm_reg (Zsize.Z16, v574, n2w (Zreg2num v573), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_L))))
            | _ => [])
          | .Z32 =>
            (match v165 with
            | .Zr_rm v578 =>
              (match v578 with
              | (v583, v584) =>
                e_gen_rm_reg (Zsize.Z32, v584, n2w (Zreg2num v583), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_L))))
            | _ => [])
          | .Z64 =>
            (match v165 with
            | .Zr_rm v588 =>
              (match v588 with
              | (v593, v594) =>
                e_gen_rm_reg (Zsize.Z64, v594, n2w (Zreg2num v593), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_L))))
            | _ => [])
          | .Z8 _ => [])
        | .Z_NL =>
          (match sz'''''' with
          | .Z16 =>
            (match v165 with
            | .Zr_rm v601 =>
              (match v601 with
              | (v606, v607) =>
                e_gen_rm_reg
                  (Zsize.Z16, v607, n2w (Zreg2num v606), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_NL))))
            | _ => [])
          | .Z32 =>
            (match v165 with
            | .Zr_rm v611 =>
              (match v611 with
              | (v616, v617) =>
                e_gen_rm_reg
                  (Zsize.Z32, v617, n2w (Zreg2num v616), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_NL))))
            | _ => [])
          | .Z64 =>
            (match v165 with
            | .Zr_rm v621 =>
              (match v621 with
              | (v626, v627) =>
                e_gen_rm_reg
                  (Zsize.Z64, v627, n2w (Zreg2num v626), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_NL))))
            | _ => [])
          | .Z8 _ => [])
        | .Z_NG =>
          (match sz'''''' with
          | .Z16 =>
            (match v165 with
            | .Zr_rm v634 =>
              (match v634 with
              | (v639, v640) =>
                e_gen_rm_reg
                  (Zsize.Z16, v640, n2w (Zreg2num v639), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_NG))))
            | _ => [])
          | .Z32 =>
            (match v165 with
            | .Zr_rm v644 =>
              (match v644 with
              | (v649, v650) =>
                e_gen_rm_reg
                  (Zsize.Z32, v650, n2w (Zreg2num v649), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_NG))))
            | _ => [])
          | .Z64 =>
            (match v165 with
            | .Zr_rm v654 =>
              (match v654 with
              | (v659, v660) =>
                e_gen_rm_reg
                  (Zsize.Z64, v660, n2w (Zreg2num v659), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_NG))))
            | _ => [])
          | .Z8 _ => [])
        | .Z_G =>
          (match sz'''''' with
          | .Z16 =>
            (match v165 with
            | .Zr_rm v667 =>
              (match v667 with
              | (v672, v673) =>
                e_gen_rm_reg (Zsize.Z16, v673, n2w (Zreg2num v672), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_G))))
            | _ => [])
          | .Z32 =>
            (match v165 with
            | .Zr_rm v677 =>
              (match v677 with
              | (v682, v683) =>
                e_gen_rm_reg (Zsize.Z32, v683, n2w (Zreg2num v682), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_G))))
            | _ => [])
          | .Z64 =>
            (match v165 with
            | .Zr_rm v687 =>
              (match v687 with
              | (v692, v693) =>
                e_gen_rm_reg (Zsize.Z64, v693, n2w (Zreg2num v692), [n2w 15], n2w 64, some (n2w (Zcond2num Zcond.Z_G))))
            | _ => [])
          | .Z8 _ => [])
        | .Z_ALWAYS =>
          match v165 with
          | .Zr_rm v700 =>
            (match v700 with
            | (r''''', rm'''''''''''') =>
              e_gen_rm_reg (sz'''''', rm'''''''''''', n2w (Zreg2num r'''''), [], n2w 138, none))
          | .Zrm_i v701 =>
            (match v701 with
            | (v713, imm'''') =>
              match v713 with
              | .Zm v721 => e_rm_imm (sz'''''', Zrm.Zm v721, imm'''', n2w 0, n2w 198)
              | .Zr reg =>
                let r := (n2w (Zreg2num reg) : word (Fin 4));
                match e_opsize_imm (sz'''''', if word_bit 3 r then n2w 1 else n2w 0, imm'''', False) with
                | none => []
                | some v1 =>
                  match v1 with
                  | (prefixes, v3) =>
                    match v3 with
                    | (v, l) =>
                      APPEND prefixes
                        (APPEND
                          [word_concat (n2w 11 : word (Fin 4))
                              (word_concat (w2w v : word (Fin 1)) (word_extract 2 0 r : word (Fin 3)) : word (Fin 4))]
                          l))
          | .Zrm_r v702 =>
            match v702 with
            | (rm''''''''''', r'''') => e_gen_rm_reg (sz'''''', rm''''''''''', n2w (Zreg2num r''''), [], n2w 136, none))
  | .Zmovsx v22 =>
    (match v22 with
    | (v731, v732) =>
      match v732 with
      | (v735, v736) =>
        match v735 with
        | .Zr_rm v740 =>
          (match v740 with
          | (r'''''', rm''''''''''''') =>
            match v736 with
            | .Z16 =>
              if Zsize_width v731 < Zsize_width Zsize.Z16 then
                e_gen_rm_reg
                  (Zsize.Z16, rm''''''''''''', n2w (Zreg2num r''''''), [n2w 15], n2w 190,
                    some (if v731 = Zsize.Z16 then n2w 1 else n2w 0))
              else []
            | .Z32 =>
              if Zsize_width v731 < Zsize_width Zsize.Z32 then
                e_gen_rm_reg
                  (Zsize.Z32, rm''''''''''''', n2w (Zreg2num r''''''), [n2w 15], n2w 190,
                    some (if v731 = Zsize.Z16 then n2w 1 else n2w 0))
              else []
            | .Z64 =>
              (match v731 with
              | .Z16 =>
                if Zsize_width Zsize.Z16 < Zsize_width Zsize.Z64 then
                  e_gen_rm_reg
                    (Zsize.Z64, rm''''''''''''', n2w (Zreg2num r''''''), [n2w 15], n2w 190,
                      some (if Zsize.Z16 = Zsize.Z16 then n2w 1 else n2w 0))
                else []
              | .Z32 => e_gen_rm_reg (Zsize.Z64, rm''''''''''''', n2w (Zreg2num r''''''), [], n2w 99, none)
              | .Z64 =>
                if Zsize_width Zsize.Z64 < Zsize_width Zsize.Z64 then
                  e_gen_rm_reg
                    (Zsize.Z64, rm''''''''''''', n2w (Zreg2num r''''''), [n2w 15], n2w 190,
                      some (if Zsize.Z64 = Zsize.Z16 then n2w 1 else n2w 0))
                else []
              | .Z8 v752 =>
                if Zsize_width (Zsize.Z8 v752) < Zsize_width Zsize.Z64 then
                  e_gen_rm_reg
                    (Zsize.Z64, rm''''''''''''', n2w (Zreg2num r''''''), [n2w 15], n2w 190,
                      some (if Zsize.Z8 v752 = Zsize.Z16 then n2w 1 else n2w 0))
                else [])
            | .Z8 v749 =>
              if Zsize_width v731 < Zsize_width (Zsize.Z8 v749) then
                e_gen_rm_reg
                  (Zsize.Z8 v749, rm''''''''''''', n2w (Zreg2num r''''''), [n2w 15], n2w 190,
                    some (if v731 = Zsize.Z16 then n2w 1 else n2w 0))
              else [])
        | _ => [])
  | .Zmovzx v23 =>
    (match v23 with
    | (sz1, v756) =>
      match v756 with
      | (v759, sz2) =>
        match v759 with
        | .Zr_rm v764 =>
          (match v764 with
          | (r''''''', rm'''''''''''''') =>
            if Zsize_width sz1 < Zsize_width sz2 ∧ ¬sz1 = Zsize.Z32 then
              e_gen_rm_reg
                (sz2, rm'''''''''''''', n2w (Zreg2num r'''''''), [n2w 15], n2w 182,
                  some (if sz1 = Zsize.Z16 then n2w 1 else n2w 0))
            else [])
        | _ => [])
  | .Zmul v24 =>
    (match v24 with
    | (sz''''''', rm''''''''''''''') => e_gen_rm_reg (sz''''''', rm''''''''''''''', n2w 4, [], n2w 246, none))
  | .Znop v25 =>
    if v25 = 1 then [n2w 144]
    else
      if v25 = 2 then [n2w 102, n2w 144]
      else
        if v25 = 3 then [n2w 15, n2w 31, n2w 0]
        else
          if v25 = 4 then [n2w 15, n2w 31, n2w 64, n2w 0]
          else
            if v25 = 5 then [n2w 15, n2w 31, n2w 68, n2w 0, n2w 0]
            else
              if v25 = 6 then [n2w 102, n2w 15, n2w 31, n2w 68, n2w 0, n2w 0]
              else
                if v25 = 7 then [n2w 15, n2w 31, n2w 128, n2w 0, n2w 0, n2w 0, n2w 0]
                else
                  if v25 = 8 then [n2w 15, n2w 31, n2w 132, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0]
                  else if v25 = 9 then [n2w 102, n2w 15, n2w 31, n2w 132, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0] else []
  | .Zpop v26 =>
    (match v26 with
    | .Zm v786 => e_opc (n2w 143, n2w 0, Zrm.Zm v786)
    | .Zr reg' =>
      let r := (n2w (Zreg2num reg') : word (Fin 4));
      APPEND (if word_bit 3 r then [n2w 73] else [])
        [word_concat (n2w 11 : word (Fin 5)) (word_extract 2 0 r : word (Fin 3))])
  | .Zpush v27 =>
    (match v27 with
    | .Zimm imm''''' =>
      let (s, l) := e_imm_8_32 imm''''';
      if s = 1 then n2w 106 :: l else if s = 4 then n2w 104 :: l else []
    | .Zrm v789 =>
      match v789 with
      | .Zm v792 => e_opc (n2w 255, n2w 6, Zrm.Zm v792)
      | .Zr reg'' =>
        let r := (n2w (Zreg2num reg'') : word (Fin 4));
        APPEND (if word_bit 3 r then [n2w 73] else [])
          [word_concat (n2w 10 : word (Fin 5)) (word_extract 2 0 r : word (Fin 3))])
  | .Zret v28 =>
    (if v28 = n2w 0 then [n2w 195]
    else
      match e_imm16 v28 with
      | [] => []
      | v2 :: v3 => n2w 194 :: v2 :: v3)
  | .Zset v29 =>
    (match v29 with
    | (v797, v798) =>
      match v798 with
      | (have_rex, rm''''''''''''''''') =>
        match v797 with
        | .Z_O =>
          e_gen_rm_reg
            (Zsize.Z8 have_rex, rm''''''''''''''''', n2w 0, [n2w 15],
              word_concat (n2w 9 : word (Fin 4)) (n2w (Zcond2num Zcond.Z_O) : word (Fin 4)), none)
        | .Z_NO =>
          e_gen_rm_reg
            (Zsize.Z8 have_rex, rm''''''''''''''''', n2w 0, [n2w 15],
              word_concat (n2w 9 : word (Fin 4)) (n2w (Zcond2num Zcond.Z_NO) : word (Fin 4)), none)
        | .Z_B =>
          e_gen_rm_reg
            (Zsize.Z8 have_rex, rm''''''''''''''''', n2w 0, [n2w 15],
              word_concat (n2w 9 : word (Fin 4)) (n2w (Zcond2num Zcond.Z_B) : word (Fin 4)), none)
        | .Z_NB =>
          e_gen_rm_reg
            (Zsize.Z8 have_rex, rm''''''''''''''''', n2w 0, [n2w 15],
              word_concat (n2w 9 : word (Fin 4)) (n2w (Zcond2num Zcond.Z_NB) : word (Fin 4)), none)
        | .Z_E =>
          e_gen_rm_reg
            (Zsize.Z8 have_rex, rm''''''''''''''''', n2w 0, [n2w 15],
              word_concat (n2w 9 : word (Fin 4)) (n2w (Zcond2num Zcond.Z_E) : word (Fin 4)), none)
        | .Z_NE =>
          e_gen_rm_reg
            (Zsize.Z8 have_rex, rm''''''''''''''''', n2w 0, [n2w 15],
              word_concat (n2w 9 : word (Fin 4)) (n2w (Zcond2num Zcond.Z_NE) : word (Fin 4)), none)
        | .Z_NA =>
          e_gen_rm_reg
            (Zsize.Z8 have_rex, rm''''''''''''''''', n2w 0, [n2w 15],
              word_concat (n2w 9 : word (Fin 4)) (n2w (Zcond2num Zcond.Z_NA) : word (Fin 4)), none)
        | .Z_A =>
          e_gen_rm_reg
            (Zsize.Z8 have_rex, rm''''''''''''''''', n2w 0, [n2w 15],
              word_concat (n2w 9 : word (Fin 4)) (n2w (Zcond2num Zcond.Z_A) : word (Fin 4)), none)
        | .Z_S =>
          e_gen_rm_reg
            (Zsize.Z8 have_rex, rm''''''''''''''''', n2w 0, [n2w 15],
              word_concat (n2w 9 : word (Fin 4)) (n2w (Zcond2num Zcond.Z_S) : word (Fin 4)), none)
        | .Z_NS =>
          e_gen_rm_reg
            (Zsize.Z8 have_rex, rm''''''''''''''''', n2w 0, [n2w 15],
              word_concat (n2w 9 : word (Fin 4)) (n2w (Zcond2num Zcond.Z_NS) : word (Fin 4)), none)
        | .Z_P =>
          e_gen_rm_reg
            (Zsize.Z8 have_rex, rm''''''''''''''''', n2w 0, [n2w 15],
              word_concat (n2w 9 : word (Fin 4)) (n2w (Zcond2num Zcond.Z_P) : word (Fin 4)), none)
        | .Z_NP =>
          e_gen_rm_reg
            (Zsize.Z8 have_rex, rm''''''''''''''''', n2w 0, [n2w 15],
              word_concat (n2w 9 : word (Fin 4)) (n2w (Zcond2num Zcond.Z_NP) : word (Fin 4)), none)
        | .Z_L =>
          e_gen_rm_reg
            (Zsize.Z8 have_rex, rm''''''''''''''''', n2w 0, [n2w 15],
              word_concat (n2w 9 : word (Fin 4)) (n2w (Zcond2num Zcond.Z_L) : word (Fin 4)), none)
        | .Z_NL =>
          e_gen_rm_reg
            (Zsize.Z8 have_rex, rm''''''''''''''''', n2w 0, [n2w 15],
              word_concat (n2w 9 : word (Fin 4)) (n2w (Zcond2num Zcond.Z_NL) : word (Fin 4)), none)
        | .Z_NG =>
          e_gen_rm_reg
            (Zsize.Z8 have_rex, rm''''''''''''''''', n2w 0, [n2w 15],
              word_concat (n2w 9 : word (Fin 4)) (n2w (Zcond2num Zcond.Z_NG) : word (Fin 4)), none)
        | .Z_G =>
          e_gen_rm_reg
            (Zsize.Z8 have_rex, rm''''''''''''''''', n2w 0, [n2w 15],
              word_concat (n2w 9 : word (Fin 4)) (n2w (Zcond2num Zcond.Z_G) : word (Fin 4)), none)
        | .Z_ALWAYS => [])
  | .Zstc => [n2w 249]
  | .Zxadd v30 =>
    (match v30 with
    | (sz''''''''', v802) =>
      match v802 with
      | (rm'''''''''''''''''', r'''''''') =>
        e_gen_rm_reg (sz''''''''', rm'''''''''''''''''', n2w (Zreg2num r''''''''), [n2w 15], n2w 192, none))
  | .Zxchg v31 =>
    match v31 with
    | (sz'''''''''', v806) =>
      match v806 with
      | (rm''''''''''''''''''', reg''') =>
        if not_byte sz'''''''''' ∧ (reg''' = Zreg.RAX ∨ is_rax rm''''''''''''''''''') then
          let r := (n2w (Zreg2num reg''') : word (Fin 4));
          let (prefixes, v) := e_opsize (sz'''''''''', if word_bit 3 r then n2w 1 else n2w 0);
          if v = n2w 1 then APPEND prefixes [word_concat (n2w 18 : word (Fin 5)) (word_extract 2 0 r : word (Fin 3))]
          else []
        else e_gen_rm_reg (sz'''''''''', rm''''''''''''''''''', n2w (Zreg2num reg'''), [], n2w 134, none)

end x64
