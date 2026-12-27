import CakeML.Prelude.IeeeConversions
import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace ag32
open HOL

structure ag32_state where
  CarryFlag : Prop
  MEM : word (Fin 32) → word (Fin 8)
  OverflowFlag : Prop
  PC : word (Fin 32)
  R : word (Fin 6) → word (Fin 32)
  data_in : word (Fin 2)
  data_out : word (Fin 10)
  io_events : List (word (Fin 32) → word (Fin 8))
  deriving Inhabited

inductive reg_immT where
  | Imm (_ : word (Fin 6))
  | Reg (_ : word (Fin 6))
  deriving Inhabited

inductive funcT where | fAdd | fAddWithCarry | fSub | fCarry | fOverflow | fInc | fDec | fMul | fMulHU | fAnd | fOr | fXor | fEqual | fLess | fLower | fSnd
  deriving Inhabited

inductive shiftT where | shiftLL | shiftLR | shiftAR | shiftRor
  deriving Inhabited

inductive instruction where
  | Accelerator (_ : word (Fin 6) × reg_immT)
  | In (_ : word (Fin 6))
  | Interrupt
  | Jump (_ : funcT × word (Fin 6) × reg_immT)
  | JumpIfNotZero (_ : funcT × reg_immT × reg_immT × reg_immT)
  | JumpIfZero (_ : funcT × reg_immT × reg_immT × reg_immT)
  | LoadConstant (_ : word (Fin 6) × Prop × word (Fin 23))
  | LoadMEM (_ : word (Fin 6) × reg_immT)
  | LoadMEMByte (_ : word (Fin 6) × reg_immT)
  | LoadUpperConstant (_ : word (Fin 6) × word (Fin 9))
  | Normal (_ : funcT × word (Fin 6) × reg_immT × reg_immT)
  | Out (_ : funcT × word (Fin 6) × reg_immT × reg_immT)
  | ReservedInstr
  | Shift (_ : shiftT × word (Fin 6) × reg_immT × reg_immT)
  | StoreMEM (_ : reg_immT × reg_immT)
  | StoreMEMByte (_ : reg_immT × reg_immT)
  deriving Inhabited

/- HOL4: funcT2num fAdd = 0 ∧ funcT2num fAddWithCarry = 1 ∧ funcT2num fSub = 2 ∧ funcT2num fCarry = 3 ∧
  funcT2num fOverflow = 4 ∧ funcT2num fInc = 5 ∧ funcT2num fDec = 6 ∧ funcT2num fMul = 7 ∧ funcT2num fMulHU = 8 ∧
  funcT2num fAnd = 9 ∧ funcT2num fOr = 10 ∧ funcT2num fXor = 11 ∧ funcT2num fEqual = 12 ∧ funcT2num fLess = 13 ∧
  funcT2num fLower = 14 ∧ funcT2num fSnd = 15 -/
def funcT2num : funcT → Nat
  | funcT.fAdd => 0
  | funcT.fAddWithCarry => 1
  | funcT.fSub => 2
  | funcT.fCarry => 3
  | funcT.fOverflow => 4
  | funcT.fInc => 5
  | funcT.fDec => 6
  | funcT.fMul => 7
  | funcT.fMulHU => 8
  | funcT.fAnd => 9
  | funcT.fOr => 10
  | funcT.fXor => 11
  | funcT.fEqual => 12
  | funcT.fLess => 13
  | funcT.fLower => 14
  | funcT.fSnd => 15

/- HOL4: ∀ri. ri2bits ri = case ri of Imm v => 1w @@ v | Reg i => 0w @@ i -/
def ri2bits (ri : reg_immT) : word (Fin 7) :=
  match ri with
  | .Imm v => word_concat (n2w 1 : word (Fin 1)) v
  | .Reg i => word_concat (n2w 0 : word (Fin 1)) i

/- HOL4: ∀func w a b opc. enc (func,w,a,b,opc) = ri2bits w @@ 0w @@ ri2bits a @@ ri2bits b @@ n2w (funcT2num func) @@ opc -/
def enc : funcT × reg_immT × reg_immT × reg_immT × word (Fin 6) → word (Fin 32)
  | (func, w, a, b, opc) =>
    word_concat (ri2bits w)
      (word_concat (n2w 0 : word (Fin 1))
          (word_concat (ri2bits a)
              (word_concat (ri2bits b) (word_concat (n2w (funcT2num func) : word (Fin 4)) opc : word (Fin 10)) :
                word (Fin 17)) :
            word (Fin 24)) :
        word (Fin 25))

/- HOL4: shiftT2num shiftLL = 0 ∧ shiftT2num shiftLR = 1 ∧ shiftT2num shiftAR = 2 ∧ shiftT2num shiftRor = 3 -/
def shiftT2num : shiftT → Nat
  | shiftT.shiftLL => 0
  | shiftT.shiftLR => 1
  | shiftT.shiftAR => 2
  | shiftT.shiftRor => 3

/- HOL4: ∀shift w a b opc.
    encShift (shift,w,a,b,opc) = ri2bits w @@ 0w @@ ri2bits a @@ ri2bits b @@ n2w (shiftT2num shift) @@ opc -/
def encShift : shiftT × reg_immT × reg_immT × reg_immT × word (Fin 6) → word (Fin 32)
  | (shift, w, a, b, opc) =>
    word_concat (ri2bits w)
      (word_concat (n2w 0 : word (Fin 1))
          (word_concat (ri2bits a)
              (word_concat (ri2bits b) (word_concat (n2w (shiftT2num shift) : word (Fin 4)) opc : word (Fin 10)) :
                word (Fin 17)) :
            word (Fin 24)) :
        word (Fin 25))

/- HOL4: ∀i. Encode i =
      case i of
        Accelerator (w'⁶',a'⁸') => enc (fAdd,Reg w'⁶',a'⁸',Imm 0w,8w)
      | In w'⁵' => enc (fAdd,Reg w'⁵',Imm 0w,Imm 0w,7w)
      | Interrupt => enc (fAdd,Imm 0w,Imm 0w,Imm 0w,12w)
      | Jump (func'',w'⁷',a'⁹') => enc (func'',Reg w'⁷',a'⁹',Imm 0w,9w)
      | JumpIfNotZero (func'⁴',w'⁹',a'¹¹',b'⁶') => enc (func'⁴',w'⁹',a'¹¹',b'⁶',11w)
      | JumpIfZero (func'³',w'⁸',a'¹⁰',b'⁵') => enc (func'³',w'⁸',a'¹⁰',b'⁵',10w)
      | LoadConstant (Rw',neg,const') => 1w @@ Rw' @@ 1w @@ v2w [neg] @@ const'
      | LoadMEM (w'',a'⁵') => enc (fAdd,Reg w'',a'⁵',Imm 0w,4w)
      | LoadMEMByte (w'³',a'⁶') => enc (fAdd,Reg w'³',a'⁶',Imm 0w,5w)
      | LoadUpperConstant (Rw,const) => 0w @@ Rw @@ 1w @@ 0w @@ const
      | Normal (func,w,a,b) => enc (func,Reg w,a,b,0w)
      | Out (func',w'⁴',a'⁷',b'⁴') => enc (func',Reg w'⁴',a'⁷',b'⁴',6w)
      | ReservedInstr => 63w
      | Shift (shift',w',a'',b') => encShift (shift',Reg w',a'',b',1w)
      | StoreMEM (a'³',b'') => enc (fAdd,Reg 0w,a'³',b'',2w)
      | StoreMEMByte (a'⁴',b'³') => enc (fAdd,Reg 0w,a'⁴',b'³',3w) -/
def Encode (i : instruction) : word (Fin 32) :=
  match i with
  | .Accelerator v14 =>
    (match v14 with
    | (w'''''', a'''''''') => enc (funcT.fAdd, reg_immT.Reg w'''''', a'''''''', reg_immT.Imm (n2w 0), n2w 8))
  | .In w''''' => enc (funcT.fAdd, reg_immT.Reg w''''', reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0), n2w 7)
  | .Interrupt => enc (funcT.fAdd, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0), n2w 12)
  | .Jump v16 =>
    (match v16 with
    | (func'', v35) =>
      match v35 with
      | (w''''''', a''''''''') => enc (func'', reg_immT.Reg w''''''', a''''''''', reg_immT.Imm (n2w 0), n2w 9))
  | .JumpIfNotZero v17 =>
    (match v17 with
    | (func'''', v43) =>
      match v43 with
      | (w''''''''', v47) =>
        match v47 with
        | (a''''''''''', b'''''') => enc (func'''', w''''''''', a''''''''''', b'''''', n2w 11))
  | .JumpIfZero v18 =>
    (match v18 with
    | (func''', v55) =>
      match v55 with
      | (w'''''''', v59) =>
        match v59 with
        | (a'''''''''', b''''') => enc (func''', w'''''''', a'''''''''', b''''', n2w 10))
  | .LoadConstant v19 =>
    (match v19 with
    | (Rw', v67) =>
      match v67 with
      | (neg, const') =>
        word_concat (n2w 1 : word (Fin 1))
          (word_concat Rw'
              (word_concat (n2w 1 : word (Fin 1)) (word_concat (v2w [neg] : word (Fin 1)) const' : word (Fin 24)) :
                word (Fin 25)) :
            word (Fin 31)))
  | .LoadMEM v20 =>
    (match v20 with
    | (w'', a''''') => enc (funcT.fAdd, reg_immT.Reg w'', a''''', reg_immT.Imm (n2w 0), n2w 4))
  | .LoadMEMByte v21 =>
    (match v21 with
    | (w''', a'''''') => enc (funcT.fAdd, reg_immT.Reg w''', a'''''', reg_immT.Imm (n2w 0), n2w 5))
  | .LoadUpperConstant v22 =>
    (match v22 with
    | (Rw, const) =>
      word_concat (n2w 0 : word (Fin 1))
        (word_concat Rw
            (word_concat (n2w 1 : word (Fin 1)) (word_concat (n2w 0 : word (Fin 15)) const : word (Fin 24)) :
              word (Fin 25)) :
          word (Fin 31)))
  | .Normal v23 =>
    (match v23 with
    | (func, v87) =>
      match v87 with
      | (w, v91) =>
        match v91 with
        | (a, b) => enc (func, reg_immT.Reg w, a, b, n2w 0))
  | .Out v24 =>
    (match v24 with
    | (func', v99) =>
      match v99 with
      | (w'''', v103) =>
        match v103 with
        | (a''''''', b'''') => enc (func', reg_immT.Reg w'''', a''''''', b'''', n2w 6))
  | .ReservedInstr => n2w 63
  | .Shift v25 =>
    (match v25 with
    | (shift', v111) =>
      match v111 with
      | (w', v115) =>
        match v115 with
        | (a'', b') => encShift (shift', reg_immT.Reg w', a'', b', n2w 1))
  | .StoreMEM v26 =>
    (match v26 with
    | (a''', b'') => enc (funcT.fAdd, reg_immT.Reg (n2w 0), a''', b'', n2w 2))
  | .StoreMEMByte v27 =>
    match v27 with
    | (a'''', b''') => enc (funcT.fAdd, reg_immT.Reg (n2w 0), a'''', b''', n2w 3)

/- HOL4: ∀flag v. DecodeReg_imm (flag,v) = if flag = 0w then Reg v else Imm v -/
def DecodeReg_imm : word (Fin 1) × word (Fin 6) → reg_immT
  | (flag, v) => if flag = n2w 0 then reg_immT.Reg v else reg_immT.Imm v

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

/- HOL4: num2funcT 0 = fAdd ∧ num2funcT 1 = fAddWithCarry ∧ num2funcT 2 = fSub ∧ num2funcT 3 = fCarry ∧
  num2funcT 4 = fOverflow ∧ num2funcT 5 = fInc ∧ num2funcT 6 = fDec ∧ num2funcT 7 = fMul ∧ num2funcT 8 = fMulHU ∧
  num2funcT 9 = fAnd ∧ num2funcT 10 = fOr ∧ num2funcT 11 = fXor ∧ num2funcT 12 = fEqual ∧ num2funcT 13 = fLess ∧
  num2funcT 14 = fLower ∧ num2funcT 15 = fSnd -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque num2funcT_unspecified : Nat → funcT
def num2funcT : Nat → funcT
  | 0 => funcT.fAdd
  | 1 => funcT.fAddWithCarry
  | 2 => funcT.fSub
  | 3 => funcT.fCarry
  | 4 => funcT.fOverflow
  | 5 => funcT.fInc
  | 6 => funcT.fDec
  | 7 => funcT.fMul
  | 8 => funcT.fMulHU
  | 9 => funcT.fAnd
  | 10 => funcT.fOr
  | 11 => funcT.fXor
  | 12 => funcT.fEqual
  | 13 => funcT.fLess
  | 14 => funcT.fLower
  | 15 => funcT.fSnd
  | x1 => num2funcT_unspecified x1

/- HOL4: num2shiftT 0 = shiftLL ∧ num2shiftT 1 = shiftLR ∧ num2shiftT 2 = shiftAR ∧ num2shiftT 3 = shiftRor -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque num2shiftT_unspecified : Nat → shiftT
def num2shiftT : Nat → shiftT
  | 0 => shiftT.shiftLL
  | 1 => shiftT.shiftLR
  | 2 => shiftT.shiftAR
  | 3 => shiftT.shiftRor
  | x1 => num2shiftT_unspecified x1

/- HOL4: ∀opc.
    Decode opc =
    (let
       (b'31,b'30,b'29,b'28,b'27,b'26,b'25,b'24,b'23,b'22,b'21,b'20,b'19,b'18,b'17,b'16,b'15,b'14,b'13,b'12,b'11,b'10,
          b'9,b'8,b'7,b'6,b'5,b'4,b'3,b'2,b'1,b'0) = boolify32 opc
     in
       if
         ¬b'31 ∧ b'24 ∧ ¬b'23 ∧ ¬b'22 ∧ ¬b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧
         ¬b'11 ∧ ¬b'10 ∧ ¬b'9
       then
         LoadUpperConstant (v2w [b'30; b'29; b'28; b'27; b'26; b'25],v2w [b'8; b'7; b'6; b'5; b'4; b'3; b'2; b'1; b'0])
       else if b'31 ∧ b'24 then
         LoadConstant
           (v2w [b'30; b'29; b'28; b'27; b'26; b'25],v2w [b'23] ≠ 0w,
            v2w
              [b'22; b'21; b'20; b'19; b'18; b'17; b'16; b'15; b'14; b'13; b'12; b'11; b'10; b'9; b'8; b'7; b'6; b'5;
               b'4; b'3; b'2; b'1; b'0])
       else if b'24 then ReservedInstr
       else
         (let
            Op = v2w [b'5; b'4; b'3; b'2; b'1; b'0];
            OpArg = v2w [b'9; b'8; b'7; b'6];
            w = DecodeReg_imm (v2w [b'31],v2w [b'30; b'29; b'28; b'27; b'26; b'25]);
            a = DecodeReg_imm (v2w [b'23],v2w [b'22; b'21; b'20; b'19; b'18; b'17]);
            b = DecodeReg_imm (v2w [b'16],v2w [b'15; b'14; b'13; b'12; b'11; b'10]);
            func = num2funcT (w2n OpArg)
          in
            case Op of
              10w => JumpIfZero (func,w,a,b)
            | 11w => JumpIfNotZero (func,w,a,b)
            | 12w => Interrupt
            | v2 =>
              case w of
                Imm v1 => ReservedInstr
              | Reg wi =>
                case Op of
                  0w => Normal (func,wi,a,b)
                | 1w => Shift (num2shiftT (w2n ((1 >< 0) OpArg)),wi,a,b)
                | 2w => StoreMEM (a,b)
                | 3w => StoreMEMByte (a,b)
                | 4w => LoadMEM (wi,a)
                | 5w => LoadMEMByte (wi,a)
                | 6w => Out (func,wi,a,b)
                | 7w => In wi
                | 8w => Accelerator (wi,a)
                | 9w => Jump (func,wi,a)
                | v => ReservedInstr)) -/
def Decode (opc : word (Fin 32)) : instruction :=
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
    boolify32 opc;
  if
      ¬b'31 ∧
        b'24 ∧
          ¬b'23 ∧
            ¬b'22 ∧
              ¬b'21 ∧ ¬b'20 ∧ ¬b'19 ∧ ¬b'18 ∧ ¬b'17 ∧ ¬b'16 ∧ ¬b'15 ∧ ¬b'14 ∧ ¬b'13 ∧ ¬b'12 ∧ ¬b'11 ∧ ¬b'10 ∧ ¬b'9 then
    instruction.LoadUpperConstant
      (v2w [b'30, b'29, b'28, b'27, b'26, b'25], v2w [b'8, b'7, b'6, b'5, b'4, b'3, b'2, b'1, b'0])
  else
    if b'31 ∧ b'24 then
      instruction.LoadConstant
        (v2w [b'30, b'29, b'28, b'27, b'26, b'25], ¬(v2w [b'23] : word (Fin 1)) = n2w 0,
          v2w
            [b'22, b'21, b'20, b'19, b'18, b'17, b'16, b'15, b'14, b'13, b'12, b'11, b'10, b'9, b'8, b'7, b'6, b'5, b'4,
              b'3, b'2, b'1, b'0])
    else
      if b'24 then instruction.ReservedInstr
      else
        let Op := (v2w [b'5, b'4, b'3, b'2, b'1, b'0] : word (Fin 6));
        let OpArg := (v2w [b'9, b'8, b'7, b'6] : word (Fin 4));
        let w := DecodeReg_imm (v2w [b'31], v2w [b'30, b'29, b'28, b'27, b'26, b'25]);
        let a := DecodeReg_imm (v2w [b'23], v2w [b'22, b'21, b'20, b'19, b'18, b'17]);
        let b := DecodeReg_imm (v2w [b'16], v2w [b'15, b'14, b'13, b'12, b'11, b'10]);
        let func := num2funcT (w2n OpArg);
        if Op = n2w 10 then instruction.JumpIfZero (func, w, a, b)
        else
          if Op = n2w 11 then instruction.JumpIfNotZero (func, w, a, b)
          else
            if Op = n2w 12 then instruction.Interrupt
            else
              match w with
              | .Imm _ => instruction.ReservedInstr
              | .Reg wi =>
                if Op = n2w 0 then instruction.Normal (func, wi, a, b)
                else
                  if Op = n2w 1 then
                    instruction.Shift (num2shiftT (w2n (word_extract 1 0 OpArg : word (Fin 2))), wi, a, b)
                  else
                    if Op = n2w 2 then instruction.StoreMEM (a, b)
                    else
                      if Op = n2w 3 then instruction.StoreMEMByte (a, b)
                      else
                        if Op = n2w 4 then instruction.LoadMEM (wi, a)
                        else
                          if Op = n2w 5 then instruction.LoadMEMByte (wi, a)
                          else
                            if Op = n2w 6 then instruction.Out (func, wi, a, b)
                            else
                              if Op = n2w 7 then instruction.In wi
                              else
                                if Op = n2w 8 then instruction.Accelerator (wi, a)
                                else if Op = n2w 9 then instruction.Jump (func, wi, a) else instruction.ReservedInstr

/- HOL4: ∀arg. accelerator_f arg = w2w ((31 >< 16) arg + (15 >< 0) arg) -/
def accelerator_f (arg : word (Fin 32)) : word (Fin 32) :=
  w2w (word_add (word_extract 31 16 arg) (word_extract 15 0 arg) : word (Fin 16))

/- HOL4: ∀_. incPC _ = (λstate. state with PC := state.PC + 4w) -/
def incPC (_ : Unit) : ag32_state → ag32_state :=
  fun state => { state with PC := word_add (ag32_state.PC state) (n2w 4) }

/- HOL4: ∀ri. ri2word ri = (λstate. case ri of Imm v => sw2sw v | Reg i => state.R i) -/
def ri2word (ri : reg_immT) : ag32_state → word (Fin 32) :=
  fun state =>
    match ri with
    | .Imm v => sw2sw v
    | .Reg i => ag32_state.R state i

/- HOL4: ∀w a. dfn'Accelerator (w,a) = (λstate. incPC () (state with R := state.R⦇w ↦ accelerator_f (ri2word a state)⦈)) -/
def dfn'Accelerator : word (Fin 6) × reg_immT → ag32_state → ag32_state
  | (w, a) =>
    fun state => incPC PUnit.unit { state with R := UPDATE w (accelerator_f (ri2word a state)) (ag32_state.R state) }

/- HOL4: ∀w. dfn'In w = (λstate. incPC () (state with R := state.R⦇w ↦ w2w state.data_in⦈)) -/
def dfn'In (w : word (Fin 6)) : ag32_state → ag32_state :=
  fun state => incPC PUnit.unit { state with R := UPDATE w (w2w (ag32_state.data_in state)) (ag32_state.R state) }

/- HOL4: ∀state. dfn'Interrupt state = incPC () (state with io_events := state.io_events ++ [state.MEM]) -/
def dfn'Interrupt (state : ag32_state) : ag32_state :=
  incPC PUnit.unit { state with io_events := APPEND (ag32_state.io_events state) [ag32_state.MEM state] }

/- HOL4: ∀func a b.
    ALU (func,a,b) =
    (λstate.
       case func of
         fAdd =>
           (let
              ret = a + b
            in
              (ret,state with <|OverflowFlag := (w2i ret ≠ w2i a + w2i b); CarryFlag := (2 ** 32 ≤ w2n a + w2n b)|>))
       | fAddWithCarry =>
         (a + b + v2w [state.CarryFlag],
          state with CarryFlag := (2 ** 32 ≤ w2n a + w2n b + if state.CarryFlag then 1 else 0))
       | fSub => (let ret = a − b in (ret,state with OverflowFlag := (w2i ret ≠ w2i a − w2i b)))
       | fCarry => (v2w [state.CarryFlag],state)
       | fOverflow => (v2w [state.OverflowFlag],state)
       | fInc => (a + 1w,state)
       | fDec => (a − 1w,state)
       | fMul => (a * b,state)
       | fMulHU => ((63 >< 32) (w2w a * w2w b),state)
       | fAnd => (a && b,state)
       | fOr => (a ‖ b,state)
       | fXor => (a ⊕ b,state)
       | fEqual => (v2w [a = b],state)
       | fLess => (v2w [a < b],state)
       | fLower => (v2w [a <₊ b],state)
       | fSnd => (b,state)) -/
def ALU : funcT × word (Fin 32) × word (Fin 32) → ag32_state → word (Fin 32) × ag32_state
  | (func, a, b) =>
    fun state =>
      match func with
      | .fAdd =>
        let ret := word_add a b;
        (ret,
          { { state with CarryFlag := (2 : Nat) ^ (32 : Nat) ≤ w2n a + w2n b } with
            OverflowFlag := ¬w2i ret = w2i a + w2i b })
      | .fAddWithCarry =>
        (word_add (word_add a b) (v2w [ag32_state.CarryFlag state]),
          { state with
            CarryFlag := (2 : Nat) ^ (32 : Nat) ≤ w2n a + w2n b + (if ag32_state.CarryFlag state then 1 else 0 : Nat) })
      | .fSub =>
        let ret := word_sub a b;
        (ret, { state with OverflowFlag := ¬w2i ret = w2i a - w2i b })
      | .fCarry => (v2w [ag32_state.CarryFlag state], state)
      | .fOverflow => (v2w [ag32_state.OverflowFlag state], state)
      | .fInc => (word_add a (n2w 1), state)
      | .fDec => (word_sub a (n2w 1), state)
      | .fMul => (word_mul a b, state)
      | .fMulHU => (word_extract 63 32 (word_mul (w2w a) (w2w b) : word (Fin 64)), state)
      | .fAnd => (word_and a b, state)
      | .fOr => (word_or a b, state)
      | .fXor => (word_xor a b, state)
      | .fEqual => (v2w [a = b], state)
      | .fLess => (v2w [word_lt a b], state)
      | .fLower => (v2w [word_lo a b], state)
      | .fSnd => (b, state)

/- HOL4: ∀func w a.
    dfn'Jump (func,w,a) =
    (λstate.
       (let
          s = (let (v,s) = ALU (func,state.PC,ri2word a state) state in s with PC := v)
        in
          s with R := s.R⦇w ↦ state.PC + 4w⦈)) -/
def dfn'Jump : funcT × word (Fin 6) × reg_immT → ag32_state → ag32_state
  | (func, w, a) =>
    fun state =>
      let s :=
        let (v, s) := ALU (func, ag32_state.PC state, ri2word a state) state;
        { s with PC := v };
      { s with R := UPDATE w (word_add (ag32_state.PC state) (n2w 4)) (ag32_state.R s) }

/- HOL4: ∀func w a b.
    dfn'JumpIfNotZero (func,w,a,b) =
    (λstate.
       (let
          (v,s) = (let (v,s) = (let (v,s) = ALU (func,ri2word a state,ri2word b state) state in (v = 0w,s)) in (¬v,s))
        in
          if v then s with PC := s.PC + ri2word w s else incPC () s)) -/
def dfn'JumpIfNotZero : funcT × reg_immT × reg_immT × reg_immT → ag32_state → ag32_state
  | (func, w, a, b) =>
    fun state =>
      let (v, s) :=
        let (v, s) :=
          let (v, s) := ALU (func, ri2word a state, ri2word b state) state;
          (v = n2w 0, s);
        (¬v, s);
      if v then { s with PC := word_add (ag32_state.PC s) (ri2word w s) } else incPC PUnit.unit s

/- HOL4: ∀func w a b.
    dfn'JumpIfZero (func,w,a,b) =
    (λstate.
       (let
          (v,s) = (let (v,s) = ALU (func,ri2word a state,ri2word b state) state in (v = 0w,s))
        in
          if v then s with PC := s.PC + ri2word w s else incPC () s)) -/
def dfn'JumpIfZero : funcT × reg_immT × reg_immT × reg_immT → ag32_state → ag32_state
  | (func, w, a, b) =>
    fun state =>
      let (v, s) :=
        let (v, s) := ALU (func, ri2word a state, ri2word b state) state;
        (v = n2w 0, s);
      if v then { s with PC := word_add (ag32_state.PC s) (ri2word w s) } else incPC PUnit.unit s

/- HOL4: ∀reg negate imm.
    dfn'LoadConstant (reg,negate,imm) =
    (λstate. (let v = w2w imm in incPC () (state with R := state.R⦇reg ↦ (if negate then -v else v)⦈))) -/
def dfn'LoadConstant : word (Fin 6) × Prop × word (Fin 23) → ag32_state → ag32_state
  | (reg, negate, imm) =>
    fun state =>
      let v := w2w imm;
      incPC PUnit.unit { state with R := UPDATE reg (if negate then word_2comp v else v) (ag32_state.R state) }

/- HOL4: ∀w a.
    dfn'LoadMEM (w,a) =
    (λstate.
       (let
          alignedAddr = (31 >< 2) (ri2word a state) @@ 0w
        in
          incPC ()
            (state with
             R :=
               state.R⦇
                 w ↦
                   state.MEM (alignedAddr + 3w) @@ state.MEM (alignedAddr + 2w) @@ state.MEM (alignedAddr + 1w) @@
                   state.MEM alignedAddr
               ⦈))) -/
def dfn'LoadMEM : word (Fin 6) × reg_immT → ag32_state → ag32_state
  | (w, a) =>
    fun state =>
      let alignedAddr :=
        (word_concat (word_extract 31 2 (ri2word a state) : word (Fin 30)) (n2w 0 : word (Fin 2)) : word (Fin 32));
      incPC PUnit.unit
        { state with
          R :=
            UPDATE w
              (word_concat (ag32_state.MEM state (word_add alignedAddr (n2w 3)))
                (word_concat (ag32_state.MEM state (word_add alignedAddr (n2w 2)))
                    (word_concat (ag32_state.MEM state (word_add alignedAddr (n2w 1)))
                        (ag32_state.MEM state alignedAddr) :
                      word (Fin 16)) :
                  word (Fin 24)))
              (ag32_state.R state) }

/- HOL4: ∀w a. dfn'LoadMEMByte (w,a) = (λstate. incPC () (state with R := state.R⦇w ↦ w2w (state.MEM (ri2word a state))⦈)) -/
def dfn'LoadMEMByte : word (Fin 6) × reg_immT → ag32_state → ag32_state
  | (w, a) =>
    fun state =>
      incPC PUnit.unit { state with R := UPDATE w (w2w (ag32_state.MEM state (ri2word a state))) (ag32_state.R state) }

/- HOL4: ∀reg imm.
    dfn'LoadUpperConstant (reg,imm) =
    (λstate. incPC () (state with R := state.R⦇reg ↦ bit_field_insert 31 23 imm (state.R reg)⦈)) -/
def dfn'LoadUpperConstant : word (Fin 6) × word (Fin 9) → ag32_state → ag32_state
  | (reg, imm) =>
    fun state =>
      incPC PUnit.unit
        { state with R := UPDATE reg (bit_field_insert 31 23 imm (ag32_state.R state reg)) (ag32_state.R state) }

/- HOL4: ∀func wback out w a b.
    norm (func,wback,out,w,a,b) =
    (λstate.
       (let
          (v,s) = ALU (func,a,b) state;
          s = if wback then s with R := s.R⦇w ↦ v⦈ else s
        in
          incPC () (if out then s with data_out := w2w v else s))) -/
def norm : funcT × Prop × Prop × word (Fin 6) × word (Fin 32) × word (Fin 32) → ag32_state → ag32_state
  | (func, wback, out, w, a, b) =>
    fun state =>
      let (v, s) := ALU (func, a, b) state;
      let s := if wback then { s with R := UPDATE w v (ag32_state.R s) } else s;
      incPC PUnit.unit (if out then { s with data_out := w2w v } else s)

/- HOL4: ∀func w a b. dfn'Normal (func,w,a,b) = (λstate. norm (func,T,F,w,ri2word a state,ri2word b state) state) -/
def dfn'Normal : funcT × word (Fin 6) × reg_immT × reg_immT → ag32_state → ag32_state
  | (func, w, a, b) => fun state => norm (func, True, False, w, ri2word a state, ri2word b state) state

/- HOL4: ∀func w a b. dfn'Out (func,w,a,b) = (λstate. norm (func,T,T,w,ri2word a state,ri2word b state) state) -/
def dfn'Out : funcT × word (Fin 6) × reg_immT × reg_immT → ag32_state → ag32_state
  | (func, w, a, b) => fun state => norm (func, True, True, w, ri2word a state, ri2word b state) state

/- HOL4: ∀shiftOp a b.
    shift (shiftOp,a,b) =
    case shiftOp of shiftLL => a <<~ b | shiftLR => a >>>~ b | shiftAR => a >>~ b | shiftRor => a #>>~ b -/
def shift : shiftT × word (Fin 32) × word (Fin 32) → word (Fin 32)
  | (shiftOp, a, b) =>
    match shiftOp with
    | .shiftLL => word_lsl_bv a b
    | .shiftLR => word_lsr_bv a b
    | .shiftAR => word_asr_bv a b
    | .shiftRor => word_ror_bv a b

/- HOL4: ∀shiftOp w a b.
    dfn'Shift (shiftOp,w,a,b) =
    (λstate. incPC () (state with R := state.R⦇w ↦ shift (shiftOp,ri2word a state,ri2word b state)⦈)) -/
def dfn'Shift : shiftT × word (Fin 6) × reg_immT × reg_immT → ag32_state → ag32_state
  | (shiftOp, w, a, b) =>
    fun state =>
      incPC PUnit.unit
        { state with R := UPDATE w (shift (shiftOp, ri2word a state, ri2word b state)) (ag32_state.R state) }

/- HOL4: ∀a b.
    dfn'StoreMEM (a,b) =
    (λstate.
       (let
          v = ri2word a state;
          alignedAddr = (31 >< 2) (ri2word b state) @@ 0w;
          s = state with MEM := state.MEM⦇alignedAddr ↦ (7 >< 0) v⦈;
          s = s with MEM := s.MEM⦇alignedAddr + 1w ↦ (15 >< 8) v⦈;
          s = s with MEM := s.MEM⦇alignedAddr + 2w ↦ (23 >< 16) v⦈
        in
          incPC () (s with MEM := s.MEM⦇alignedAddr + 3w ↦ (31 >< 24) v⦈))) -/
def dfn'StoreMEM : reg_immT × reg_immT → ag32_state → ag32_state
  | (a, b) =>
    fun state =>
      let v := ri2word a state;
      let alignedAddr :=
        (word_concat (word_extract 31 2 (ri2word b state) : word (Fin 30)) (n2w 0 : word (Fin 2)) : word (Fin 32));
      let s := { state with MEM := UPDATE alignedAddr (word_extract 7 0 v) (ag32_state.MEM state) };
      let s := { s with MEM := UPDATE (word_add alignedAddr (n2w 1)) (word_extract 15 8 v) (ag32_state.MEM s) };
      let s := { s with MEM := UPDATE (word_add alignedAddr (n2w 2)) (word_extract 23 16 v) (ag32_state.MEM s) };
      incPC PUnit.unit { s with MEM := UPDATE (word_add alignedAddr (n2w 3)) (word_extract 31 24 v) (ag32_state.MEM s) }

/- HOL4: ∀a b.
    dfn'StoreMEMByte (a,b) =
    (λstate. incPC () (state with MEM := state.MEM⦇ri2word b state ↦ (7 >< 0) (ri2word a state)⦈)) -/
def dfn'StoreMEMByte : reg_immT × reg_immT → ag32_state → ag32_state
  | (a, b) =>
    fun state =>
      incPC PUnit.unit
        { state with MEM := UPDATE (ri2word b state) (word_extract 7 0 (ri2word a state)) (ag32_state.MEM state) }

/- HOL4: ∀v0.
    Run v0 =
    (λstate.
       case v0 of
         Accelerator v1 => dfn'Accelerator v1 state
       | In v2 => dfn'In v2 state
       | Interrupt => dfn'Interrupt state
       | Jump v3 => dfn'Jump v3 state
       | JumpIfNotZero v4 => dfn'JumpIfNotZero v4 state
       | JumpIfZero v5 => dfn'JumpIfZero v5 state
       | LoadConstant v6 => dfn'LoadConstant v6 state
       | LoadMEM v7 => dfn'LoadMEM v7 state
       | LoadMEMByte v8 => dfn'LoadMEMByte v8 state
       | LoadUpperConstant v9 => dfn'LoadUpperConstant v9 state
       | Normal v10 => dfn'Normal v10 state
       | Out v11 => dfn'Out v11 state
       | ReservedInstr => state
       | Shift v12 => dfn'Shift v12 state
       | StoreMEM v13 => dfn'StoreMEM v13 state
       | StoreMEMByte v14 => dfn'StoreMEMByte v14 state) -/
def Run (v0 : instruction) : ag32_state → ag32_state :=
  fun state =>
    match v0 with
    | .Accelerator v1 => dfn'Accelerator v1 state
    | .In v2 => dfn'In v2 state
    | .Interrupt => dfn'Interrupt state
    | .Jump v3 => dfn'Jump v3 state
    | .JumpIfNotZero v4 => dfn'JumpIfNotZero v4 state
    | .JumpIfZero v5 => dfn'JumpIfZero v5 state
    | .LoadConstant v6 => dfn'LoadConstant v6 state
    | .LoadMEM v7 => dfn'LoadMEM v7 state
    | .LoadMEMByte v8 => dfn'LoadMEMByte v8 state
    | .LoadUpperConstant v9 => dfn'LoadUpperConstant v9 state
    | .Normal v10 => dfn'Normal v10 state
    | .Out v11 => dfn'Out v11 state
    | .ReservedInstr => state
    | .Shift v12 => dfn'Shift v12 state
    | .StoreMEM v13 => dfn'StoreMEM v13 state
    | .StoreMEMByte v14 => dfn'StoreMEMByte v14 state

/- HOL4: ∀state.
    Next state =
    (let
       v = (31 >< 2) state.PC @@ 0w
     in
       Run (Decode (state.MEM (v + 3w) @@ state.MEM (v + 2w) @@ state.MEM (v + 1w) @@ state.MEM v)) state) -/
def Next (state : ag32_state) : ag32_state :=
  let v :=
    (word_concat (word_extract 31 2 (ag32_state.PC state) : word (Fin 30)) (n2w 0 : word (Fin 2)) : word (Fin 32));
  Run
    (Decode
      (word_concat (ag32_state.MEM state (word_add v (n2w 3)))
        (word_concat (ag32_state.MEM state (word_add v (n2w 2)))
            (word_concat (ag32_state.MEM state (word_add v (n2w 1))) (ag32_state.MEM state v) : word (Fin 16)) :
          word (Fin 24))))
    state

end ag32
