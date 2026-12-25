import CakeML.Compiler.Backend.WordLang

open Classical
noncomputable section
namespace word_bignum
open HOL
open asm (cmp reg_imm)

/- HOL4: address = In1 | In2 | Out -/
inductive address where
  | In1 | In2 | Out
  deriving Inhabited
export address (In1 In2 Out)

/- HOL4: generated finite-datatype numeral map has no saved value outside the valid range -/
opaque num2address_unspec : Nat → address := fun _ => .In1

/- HOL4: num2address is the finite-datatype numeral map, with num2address 0 = In1, num2address 1 = In2, and num2address 2 = Out -/
def num2address (n : Nat) : address :=
  match n with
  | 0 => .In1
  | 1 => .In2
  | 2 => .Out
  | n => num2address_unspec n

/- HOL4: address2num In1 = 0 /\ address2num In2 = 1 /\ address2num Out = 2 -/
def address2num : address → Nat
  | .In1 => 0
  | .In2 => 1
  | .Out => 2

/- HOL4:
  mini = Skip
       | Assign num wordLang$exp
       | Delete (num list)
       | Seq mini mini
       | Load num num address
       | Store num num
       | If cmp num reg_imm mini mini
       | Swap
       | Add num num num reg_imm reg_imm
       | Sub num num num reg_imm reg_imm
       | Mul num num num num
       | Div num num num num num
       | Loop bool (num list) mini
       | Continue
       | Rec (num list) (num list)
       | LoopBody mini
-/
inductive mini where
  | Skip
  | Assign : Nat → wordLang.exp → mini
  | Delete : List Nat → mini
  | Seq : mini → mini → mini
  | Load : Nat → Nat → address → mini
  | Store : Nat → Nat → mini
  | If : cmp → Nat → reg_imm → mini → mini → mini
  | Swap
  | Add : Nat → Nat → Nat → reg_imm → reg_imm → mini
  | Sub : Nat → Nat → Nat → reg_imm → reg_imm → mini
  | Mul : Nat → Nat → Nat → Nat → mini
  | Div : Nat → Nat → Nat → Nat → Nat → mini
  | Loop : Prop → List Nat → mini → mini
  | Continue
  | Rec : List Nat → List Nat → mini
  | LoopBody : mini → mini
  deriving Inhabited
export mini (Skip Assign Delete Seq Load Store If Swap Add Sub Mul Div Loop Continue Rec LoopBody)

/- HOL4: mini_CONS is the datatype representation constructor for mini -/
def mini_CONS :
    Unit ⊕ (Nat × wordLang.exp) ⊕ (List Nat) ⊕ (mini × mini) ⊕
      (Nat × Nat × address) ⊕ (Nat × Nat) ⊕
      (cmp × Nat × reg_imm × mini × mini) ⊕ Unit ⊕
      (Nat × Nat × Nat × reg_imm × reg_imm) ⊕
      (Nat × Nat × Nat × reg_imm × reg_imm) ⊕
      (Nat × Nat × Nat × Nat) ⊕ (Nat × Nat × Nat × Nat × Nat) ⊕
      (Prop × List Nat × mini) ⊕ Unit ⊕ (List Nat × List Nat) ⊕ mini → mini :=
  fun x => match x with
    | .inl _ => .Skip
    | .inr x => match x with
      | .inl p => .Assign p.1 p.2
      | .inr x => match x with
        | .inl ns => .Delete ns
        | .inr x => match x with
          | .inl p => .Seq p.1 p.2
          | .inr x => match x with
            | .inl p => .Load p.1 p.2.1 p.2.2
            | .inr x => match x with
              | .inl p => .Store p.1 p.2
              | .inr x => match x with
                | .inl p => .If p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
                | .inr x => match x with
                  | .inl _ => .Swap
                  | .inr x => match x with
                    | .inl p => .Add p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
                    | .inr x => match x with
                      | .inl p => .Sub p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
                      | .inr x => match x with
                        | .inl p => .Mul p.1 p.2.1 p.2.2.1 p.2.2.2
                        | .inr x => match x with
                          | .inl p => .Div p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
                          | .inr x => match x with
                            | .inl p => .Loop p.1 p.2.1 p.2.2
                            | .inr x => match x with
                              | .inl _ => .Continue
                              | .inr x => match x with
                                | .inl p => .Rec p.1 p.2
                                | .inr p => .LoopBody p

/- HOL4: ∀x. address_size x = 0 -/
def address_size (_ : address) : Nat := 0

/- HOL4:
  (case In1 of In1 => v0 | In2 => v1 | Out => v2) = v0 ∧
  (case In2 of In1 => v0 | In2 => v1 | Out => v2) = v1 ∧
  (case Out of In1 => v0 | In2 => v1 | Out => v2) = v2
-/
def address_CASE {α : Type} (a : address) (v0 v1 v2 : α) : α :=
  match a with
  | .In1 => v0
  | .In2 => v1
  | .Out => v2

/- HOL4:
  mini_size Skip = 0 ∧ (∀a0 a1. mini_size (Assign a0 a1) = 1 + (a0 + exp_size a1)) ∧
    (∀a0. mini_size (Delete a0) = 1 + list_size (λx. x) a0) ∧
    (∀a0 a1. mini_size (Seq a0 a1) = 1 + (mini_size a0 + mini_size a1)) ∧
    (∀a0 a1 a2. mini_size (Load a0 a1 a2) = 1 + (a0 + (a1 + address_size a2))) ∧
    (∀a0 a1. mini_size (Store a0 a1) = 1 + (a0 + a1)) ∧
    (∀a0 a1 a2 a3 a4.
       mini_size (If a0 a1 a2 a3 a4) = 1 + (cmp_size a0 + (a1 + (reg_imm_size a2 + (mini_size a3 + mini_size a4))))) ∧
    mini_size Swap = 0 ∧
    (∀a0 a1 a2 a3 a4. mini_size (Add a0 a1 a2 a3 a4) = 1 + (a0 + (a1 + (a2 + (reg_imm_size a3 + reg_imm_size a4))))) ∧
    (∀a0 a1 a2 a3 a4. mini_size (Sub a0 a1 a2 a3 a4) = 1 + (a0 + (a1 + (a2 + (reg_imm_size a3 + reg_imm_size a4))))) ∧
    (∀a0 a1 a2 a3. mini_size (Mul a0 a1 a2 a3) = 1 + (a0 + (a1 + (a2 + a3)))) ∧
    (∀a0 a1 a2 a3 a4. mini_size (Div a0 a1 a2 a3 a4) = 1 + (a0 + (a1 + (a2 + (a3 + a4))))) ∧
    (∀a0 a1 a2. mini_size (Loop a0 a1 a2) = 1 + (bool_size a0 + (list_size (λx. x) a1 + mini_size a2))) ∧
    mini_size Continue = 0 ∧ (∀a0 a1. mini_size (Rec a0 a1) = 1 + (list_size (λx. x) a0 + list_size (λx. x) a1)) ∧
    ∀a0. mini_size (LoopBody a0) = 1 + mini_size a0
-/
def mini_size : mini → Nat
  | .Skip | .Swap | .Continue => 0
  | .Assign n e => 1 + (n + wordLang.exp_size e)
  | .Delete ns => 1 + list_size id ns
  | .Seq p q => 1 + (mini_size p + mini_size q)
  | .Load a b c => 1 + (a + (b + address_size c))
  | .Store a b => 1 + (a + b)
  | .If c a b p q => 1 + (asm.cmp_size c + (a + (asm.reg_imm_size b + (mini_size p + mini_size q))))
  | .Add a b c d e | .Sub a b c d e =>
      1 + (a + (b + (c + (asm.reg_imm_size d + asm.reg_imm_size e))))
  | .Mul a b c d => 1 + (a + (b + (c + d)))
  | .Div a b c d e => 1 + (a + (b + (c + (d + e))))
  | .Loop b ns p => 1 + (bool_size b + (list_size id ns + mini_size p))
  | .Rec ns ms => 1 + (list_size id ns + list_size id ms)
  | .LoopBody p => 1 + mini_size p

/- HOL4:
  (∀v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11. mini_CASE Skip v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11 = v) ∧
    (∀a0 a1 v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11.
       mini_CASE (Assign a0 a1) v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11 = f a0 a1) ∧
    (∀a0 v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11.
       mini_CASE (Delete a0) v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11 = f0 a0) ∧
    (∀a0 a1 v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11.
       mini_CASE (Seq a0 a1) v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11 = f1 a0 a1) ∧
    (∀a0 a1 a2 v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11.
       mini_CASE (Load a0 a1 a2) v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11 = f2 a0 a1 a2) ∧
    (∀a0 a1 v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11.
       mini_CASE (Store a0 a1) v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11 = f3 a0 a1) ∧
    (∀a0 a1 a2 a3 a4 v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11.
       mini_CASE (If a0 a1 a2 a3 a4) v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11 = f4 a0 a1 a2 a3 a4) ∧
    (∀v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11. mini_CASE Swap v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11 = v0) ∧
    (∀a0 a1 a2 a3 a4 v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11.
       mini_CASE (Add a0 a1 a2 a3 a4) v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11 = f5 a0 a1 a2 a3 a4) ∧
    (∀a0 a1 a2 a3 a4 v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11.
       mini_CASE (Sub a0 a1 a2 a3 a4) v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11 = f6 a0 a1 a2 a3 a4) ∧
    (∀a0 a1 a2 a3 v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11.
       mini_CASE (Mul a0 a1 a2 a3) v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11 = f7 a0 a1 a2 a3) ∧
    (∀a0 a1 a2 a3 a4 v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11.
       mini_CASE (Div a0 a1 a2 a3 a4) v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11 = f8 a0 a1 a2 a3 a4) ∧
    (∀a0 a1 a2 v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11.
       mini_CASE (Loop a0 a1 a2) v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11 = f9 a0 a1 a2) ∧
    (∀v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11.
       mini_CASE Continue v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11 = v1) ∧
    (∀a0 a1 v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11.
       mini_CASE (Rec a0 a1) v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11 = f10 a0 a1) ∧
    ∀a0 v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11.
      mini_CASE (LoopBody a0) v f f0 f1 f2 f3 f4 v0 f5 f6 f7 f8 f9 v1 f10 f11 = f11 a0
-/
def mini_CASE {α : Type} (p : mini) (v : α) (f : Nat → wordLang.exp → α)
    (f0 : List Nat → α) (f1 : mini → mini → α) (f2 : Nat → Nat → address → α)
    (f3 : Nat → Nat → α) (f4 : cmp → Nat → reg_imm → mini → mini → α) (v0 : α)
    (f5 f6 : Nat → Nat → Nat → reg_imm → reg_imm → α)
    (f7 : Nat → Nat → Nat → Nat → α) (f8 : Nat → Nat → Nat → Nat → Nat → α)
    (f9 : Prop → List Nat → mini → α) (v1 : α) (f10 : List Nat → List Nat → α)
    (f11 : mini → α) : α :=
  match p with
  | .Skip => v
  | .Assign a b => f a b
  | .Delete a => f0 a
  | .Seq a b => f1 a b
  | .Load a b c => f2 a b c
  | .Store a b => f3 a b
  | .If a b c d e => f4 a b c d e
  | .Swap => v0
  | .Add a b c d e => f5 a b c d e
  | .Sub a b c d e => f6 a b c d e
  | .Mul a b c d => f7 a b c d
  | .Div a b c d e => f8 a b c d e
  | .Loop a b c => f9 a b c
  | .Continue => v1
  | .Rec a b => f10 a b
  | .LoopBody a => f11 a

/- HOL4:
  has_compiled code (n,code_list) =
    case ALOOKUP code_list code of NONE => INR (n:num) | SOME (index,word_code) => INL (index:num)
-/
def has_compiled {α β : Type} (code : α) (cs : Nat × List (α × Nat × β)) : Sum Nat Nat :=
  match ALOOKUP cs.2 code with
  | none => .inr cs.1
  | some (index, _) => .inl index

/- HOL4: code_acc_next (n,code_list) = (n+1n,code_list) -/
def code_acc_next {α : Type} (cs : Nat × α) : Nat × α := (cs.1 + 1, cs.2)

/- HOL4: install c (n,code_list) = (n,c::code_list) -/
def install {α β : Type} (c : α) (cs : β × List α) : β × List α := (cs.1, c :: cs.2)

/- HOL4:
  compile_exp (Op b [x1;x2]) = Op b [compile_exp x1; compile_exp x2] /\
  compile_exp (Var n) = Lookup (Temp (n2w n)) /\
  compile_exp (Const w) = Const w /\
  compile_exp (Shift sh x y) = Shift sh (compile_exp x) (compile_exp y) /\
  compile_exp _ = Const 0
-/
def compile_exp : wordLang.exp → wordLang.exp
  | .Op b [x, y] => .Op b [compile_exp x, compile_exp y]
  | .Var n => .Lookup (.Temp (n2w n))
  | .Const w => .Const w
  | .Shift sh x y => .Shift sh (compile_exp x) (compile_exp y)
  | _ => .Const 0

/- HOL4: TempIn1 = Temp 31w -/
def TempIn1 : stackLang.store_name := .Temp 31
/- HOL4: TempIn2 = Temp 30w -/
def TempIn2 : stackLang.store_name := .Temp 30
/- HOL4: TempOut = Temp 29w -/
def TempOut : stackLang.store_name := .Temp 29

/- HOL4: SeqTemp i r p = Seq (wordLang$Assign i (Lookup (Temp (n2w r)))) p -/
def SeqTemp (i r : Nat) (p : wordLang.prog) : wordLang.prog :=
  .Seq (.Assign i (.Lookup (.Temp (n2w r)))) p

/- HOL4:
  SeqTempImm i (Reg r) p = SeqTemp i r p /\
  SeqTempImm i (Imm w) p = Seq (wordLang$Assign i (Const w)) p
-/
def SeqTempImm (i : Nat) : reg_imm → wordLang.prog → wordLang.prog
  | .Reg r, p => SeqTemp i r p
  | .Imm w, p => .Seq (.Assign i (.Const w)) p

/- HOL4:
  SeqTempImmNot i (Reg r) p =
    SeqTemp i r (Seq (Assign i (Op Xor [Var i; Const (-1)])) p) /\
  SeqTempImmNot i (Imm w) p = Seq (wordLang$Assign i (Const (-w - 1))) p
-/
def SeqTempImmNot (i : Nat) : reg_imm → wordLang.prog → wordLang.prog
  | .Reg r, p => SeqTemp i r (.Seq (.Assign i (.Op .Xor [.Var i, .Const (-1)])) p)
  | .Imm w, p => .Seq (.Assign i (.Const (-w - 1))) p

/- HOL4:
  SeqIndex bits i r arr p =
    let t = (case arr of Out => TempOut | In2 => TempIn2 | In1 => TempIn1) in
      Seq (Assign i (Op Add [Lookup t;
           ShiftN Lsl (Lookup (Temp (n2w r))) (shift (bits))])) p :wordLang$prog
-/
def SeqIndex (bits i r : Nat) (arr : address) (p : wordLang.prog) : wordLang.prog :=
  let t := match arr with | .Out => TempOut | .In2 => TempIn2 | .In1 => TempIn1
  .Seq (.Assign i (.Op .Add [.Lookup t,
    wordLang.ShiftN .Lsl (.Lookup (.Temp (n2w r))) (backend_common.word_shift bits)])) p

/- HOL4: div_location = 23n -/
def div_location : Nat := 23

/- HOL4:
  DivCode l1 l2 n1 n2 n3 n4 n5 =
    MustTerminate
      (Seq (Call (SOME ([n1],(LS (),LN),Skip,l1,l2)) (SOME div_location) [n3;n4;n5] NONE)
           (Assign n2 (Lookup (Temp 28w))))
-/
def DivCode (l1 l2 n1 n2 n3 n4 n5 : Nat) : wordLang.prog :=
  .MustTerminate (.Seq (.Call (some ([n1], (.LS (), .LN), .Skip, l1, l2))
    (some div_location) [n3,n4,n5] none) (.Assign n2 (.Lookup (.Temp 28))))

/- HOL4:
  (LoadRegs [] p = p:wordLang$prog) /\
  (LoadRegs (n::ns) p = Seq (Get (n+2) (Temp (n2w n))) (LoadRegs ns p))
-/
def LoadRegs : List Nat → wordLang.prog → wordLang.prog
  | [], p => p
  | n :: ns, p => .Seq (.Get (n + 2) (.Temp (n2w n))) (LoadRegs ns p)

/- HOL4:
  (SaveRegs [] = Skip:wordLang$prog) /\
  (SaveRegs (n::ns) = Seq (Set (Temp (n2w n)) (Var (n+2))) (SaveRegs ns))
-/
def SaveRegs : List Nat → wordLang.prog
  | [] => .Skip
  | n :: ns => .Seq (.Set (.Temp (n2w n)) (.Var (n + 2))) (SaveRegs ns)

/- HOL4:
  (compile bits n l i cs Skip = (wordLang$Skip,l,i,cs)) /\
  (compile bits n l i cs Continue = (Call NONE (SOME n) [0] NONE,l,i,cs)) /\
  (compile bits n l i cs (Rec save_regs names) =
     (LoadRegs save_regs
       (Call (SOME ([1],(LS (),list_insert (MAP (\n.n+2) save_regs) LN),
          SaveRegs save_regs,n,l)) (SOME n) [] NONE),l+1,i,cs)) /\
  (compile bits n l i cs (Loop rec_calls vs body) =
     case has_compiled body cs of
     | INL existing_index =>
         (Call (SOME ([i],(LS (),LN),Skip,n,l)) (SOME existing_index) [] NONE,l+1,i+1,cs)
     | INR new_index =>
         let (new_code,a,b,cs) = compile bits new_index 2 1 (code_acc_next cs) body in
           (Call (SOME ([i],(LS (),LN),Skip,n,l)) (SOME new_index) [] NONE,l+1,i+1,
            install (body,new_index,new_code) cs)) /\
  (compile bits n l i cs (LoopBody b) = compile bits n l i cs b) /\
  (compile bits n l i cs (Seq p1 p2) =
     let (p1,l,i,cs) = compile bits n l i cs p1 in
     let (p2,l,i,cs) = compile bits n l i cs p2 in (Seq p1 p2,l,i,cs)) /\
  (compile bits n l i cs (If t r ri p1 p2) =
     let (p1,l,i,cs) = compile bits n l i cs p1 in
     let (p2,l,i,cs) = compile bits n l i cs p2 in case ri of
       | Reg r2 => (SeqTemp i r (SeqTemp (i+1) r2 (If t i (Reg (i+1)) p1 p2)),l,i+2,cs)
       | Imm im => (SeqTemp i r (If t i ri p1 p2),l,i+1,cs)) /\
  (compile bits n l i cs (Assign j e) =
     (Seq (Assign i (compile_exp e)) (Set (Temp (n2w j)) (Var i)),l,i+1,cs)) /\
  (compile bits n l i cs (Delete _) = (Skip:wordLang$prog,l,i,cs)) /\
  (compile bits n l i cs Swap =
     (Seq (Assign i (Lookup (TempIn1)))
     (Seq (Set (TempIn1) (Lookup (TempIn2))) (Set (TempIn2) (Var i))),l,i+1,cs)) /\
  (compile bits n l i cs (Store r1 r2) =
     (SeqTemp i r1 (SeqIndex bits (i+1) r2 Out (Store (Var (i+1)) i)),l,i+2,cs)) /\
  (compile bits n l i cs (Load r1 r2 arr) =
     (SeqIndex bits i r2 arr
     (Seq (Assign (i+1) (Load (Var i))) (Set (Temp (n2w r1)) (Var (i+1)))),l,i+2,cs)) /\
  (compile bits n l i cs (Add r0 r1 r2 r3 r4) =
     (SeqTempImm (i+4) r4 (SeqTempImm (i+3) r3 (SeqTemp (i+2) r2
     (Seq (Inst (Arith (AddCarry (i+1) (i+2) (i+3) (i+4))))
     (Seq (Set (Temp (n2w r0)) (Var (i+1))) (Set (Temp (n2w r1)) (Var (i+4))))))),l,i+5,cs)) /\
  (compile bits n l i cs (Sub r0 r1 r2 r3 r4) =
     (SeqTempImm (i+4) r4 (SeqTempImmNot (i+3) r3 (SeqTemp (i+2) r2
     (Seq (Inst (Arith (AddCarry (i+1) (i+2) (i+3) (i+4))))
     (Seq (Set (Temp (n2w r0)) (Var (i+1))) (Set (Temp (n2w r1)) (Var (i+4))))))),l,i+5,cs)) /\
  (compile bits n l i cs (Mul r0 r1 r2 r3) =
     (SeqTemp (i+3) r3 (SeqTemp (i+2) r2
     (Seq (Inst (Arith (LongMul (i+0) (i+1) (i+2) (i+3))))
     (Seq (Set (Temp (n2w r1)) (Var (i+0))) (Set (Temp (n2w r0)) (Var (i+1)))))),l,i+4,cs)) /\
  (compile bits n l i cs (Div r0 r1 r2 r3 r4) =
     (SeqTemp (i+4) r4 (SeqTemp (i+3) r3 (SeqTemp (i+2) r2
     (Seq (DivCode n l (i+0) (i+1) (i+2) (i+3) (i+4))
     (Seq (Set (Temp (n2w r0)) (Var (i+0))) (Set (Temp (n2w r1)) (Var (i+1))))))),l+1,i+5,cs)) /\
  (compile bits n l i cs _ = (Skip,l,i,cs))
-/
def compile (bits n : Nat) (l i : Nat) (cs : Nat × List (mini × Nat × wordLang.prog)) :
    mini → wordLang.prog × Nat × Nat × (Nat × List (mini × Nat × wordLang.prog))
  | .Skip => (.Skip, l, i, cs)
  | .Continue => (.Call none (some n) [0] none, l, i, cs)
  | .Rec save_regs _ =>
      (LoadRegs save_regs (.Call (some ([1], (.LS (), sptree.list_insert (MAP (· + 2) save_regs) .LN),
        SaveRegs save_regs, n, l)) (some n) [] none), l + 1, i, cs)
  | .Loop _ _ body =>
      match has_compiled body cs with
      | .inl index => (.Call (some ([i], (.LS (), .LN), .Skip, n, l)) (some index) [] none,
          l + 1, i + 1, cs)
      | .inr index =>
          let (code, _, _, cs') := compile bits index 2 1 (code_acc_next cs) body
          (.Call (some ([i], (.LS (), .LN), .Skip, n, l)) (some index) [] none,
            l + 1, i + 1, install (body, index, code) cs')
  | .LoopBody b => compile bits n l i cs b
  | .Seq p q =>
      let (p, l, i, cs) := compile bits n l i cs p
      let (q, l, i, cs) := compile bits n l i cs q
      (.Seq p q, l, i, cs)
  | .If t r ri p q =>
      let (p, l, i, cs) := compile bits n l i cs p
      let (q, l, i, cs) := compile bits n l i cs q
      match ri with
      | .Reg r2 => (SeqTemp i r (SeqTemp (i + 1) r2 (.If t i (.Reg (i + 1)) p q)), l, i + 2, cs)
      | .Imm _ => (SeqTemp i r (.If t i ri p q), l, i + 1, cs)
  | .Assign j e => (.Seq (.Assign i (compile_exp e)) (.Set (.Temp (n2w j)) (.Var i)), l, i + 1, cs)
  | .Delete _ => (.Skip, l, i, cs)
  | .Swap => (.Seq (.Assign i (.Lookup TempIn1))
      (.Seq (.Set TempIn1 (.Lookup TempIn2)) (.Set TempIn2 (.Var i))), l, i + 1, cs)
  | .Store r1 r2 => (SeqTemp i r1 (SeqIndex bits (i + 1) r2 .Out (.Store (.Var (i + 1)) i)),
      l, i + 2, cs)
  | .Load r1 r2 arr => (SeqIndex bits i r2 arr
      (.Seq (.Assign (i + 1) (.Load (.Var i))) (.Set (.Temp (n2w r1)) (.Var (i + 1)))), l, i + 2, cs)
  | .Add r0 r1 r2 r3 r4 =>
      (SeqTempImm (i + 4) r4 (SeqTempImm (i + 3) r3 (SeqTemp (i + 2) r2
        (.Seq (.Inst (.Arith (.AddCarry (i + 1) (i + 2) (i + 3) (i + 4))))
          (.Seq (.Set (.Temp (n2w r0)) (.Var (i + 1))) (.Set (.Temp (n2w r1)) (.Var (i + 4))))))),
        l, i + 5, cs)
  | .Sub r0 r1 r2 r3 r4 =>
      (SeqTempImm (i + 4) r4 (SeqTempImmNot (i + 3) r3 (SeqTemp (i + 2) r2
        (.Seq (.Inst (.Arith (.AddCarry (i + 1) (i + 2) (i + 3) (i + 4))))
          (.Seq (.Set (.Temp (n2w r0)) (.Var (i + 1))) (.Set (.Temp (n2w r1)) (.Var (i + 4))))))),
        l, i + 5, cs)
  | .Mul r0 r1 r2 r3 =>
      (SeqTemp (i + 3) r3 (SeqTemp (i + 2) r2
        (.Seq (.Inst (.Arith (.LongMul i (i + 1) (i + 2) (i + 3))))
          (.Seq (.Set (.Temp (n2w r1)) (.Var i)) (.Set (.Temp (n2w r0)) (.Var (i + 1)))))),
        l, i + 4, cs)
  | .Div r0 r1 r2 r3 r4 =>
      (SeqTemp (i + 4) r4 (SeqTemp (i + 3) r3 (SeqTemp (i + 2) r2
        (.Seq (DivCode n l i (i + 1) (i + 2) (i + 3) (i + 4))
          (.Seq (.Set (.Temp (n2w r0)) (.Var i)) (.Set (.Temp (n2w r1)) (.Var (i + 1))))))),
        l + 1, i + 5, cs)

/- HOL4:
  mc_fac_init_code =
    If Lower 1 (Imm 2) (Seq (Assign 0 FALSE_CONST) (Seq (Assign 2 FALSE_CONST) (Seq (Assign 3 FALSE_CONST) Skip)))
      (Seq (Assign 0 (Const 1))
         (Seq (Assign 2 (Op Sub [Var 1; Const 1])) (Seq (Assign 3 (Op Sub [Var 1; TRUE_CONST])) Skip)))
-/
def mc_fac_init_code : mini :=
  (mini.If asm.Lower 1 (asm.Imm 2) (mini.Seq (mini.Assign 0 (wordLang.Const 0)) (mini.Seq (mini.Assign 2 (wordLang.Const 0)) (mini.Seq (mini.Assign 3 (wordLang.Const 0)) mini.Skip))) (mini.Seq (mini.Assign 0 (wordLang.Const 1)) (mini.Seq (mini.Assign 2 (wordLang.Op asm.Sub [(wordLang.Var 1), (wordLang.Const 1)])) (mini.Seq (mini.Assign 3 (wordLang.Op asm.Sub [(wordLang.Var 1), (wordLang.Const 2)])) mini.Skip))))

/- HOL4:
  mc_fac_final_code = Seq (Assign 1 (Op Add [Var 1; Var 2])) (Seq (Delete [2]) Skip)
-/
def mc_fac_final_code : mini :=
  (mini.Seq (mini.Assign 1 (wordLang.Op asm.Add [(wordLang.Var 1), (wordLang.Var 2)])) (mini.Seq (mini.Delete [2]) mini.Skip))

/- HOL4:
  mc_fac_code =
    Loop T [3; 0; 2]
      (Seq mc_fac_init_code
         (If Equal 0 (Imm 0) (Seq (Delete [3; 0; 2]) Skip)
            (Seq (Assign 1 (Var 2))
               (Seq (Rec [2; 3] [])
                  (Seq (Assign 2 (Var 1))
                     (Seq (Assign 1 (Var 3)) (Seq (Rec [2] []) (Seq mc_fac_final_code (Seq (Delete [3; 0; 2]) Skip)))))))))
-/
def mc_fac_code : mini :=
  (mini.Loop True [3, 0, 2] (mini.Seq mc_fac_init_code (mini.If asm.Equal 0 (asm.Imm 0) (mini.Seq (mini.Delete [3, 0, 2]) mini.Skip) (mini.Seq (mini.Assign 1 (wordLang.Var 2)) (mini.Seq (mini.Rec [2, 3] []) (mini.Seq (mini.Assign 2 (wordLang.Var 1)) (mini.Seq (mini.Assign 1 (wordLang.Var 3)) (mini.Seq (mini.Rec [2] []) (mini.Seq mc_fac_final_code (mini.Seq (mini.Delete [3, 0, 2]) mini.Skip))))))))))

/- HOL4:
  mc_use_fac_code = Seq mc_fac_code (Seq (Assign 0 (Var 1)) (Seq (Delete [3; 2; 1]) Skip))
-/
def mc_use_fac_code : mini :=
  (mini.Seq mc_fac_code (mini.Seq (mini.Assign 0 (wordLang.Var 1)) (mini.Seq (mini.Delete [3, 2, 1]) mini.Skip)))

/- HOL4:
  mc_single_mul_code =
    Seq (Mul 0 2 0 2) (Seq (Add 0 4 0 (Reg 1) (Imm 0)) (Seq (Add 2 4 2 (Imm 0) (Reg 4)) (Seq (Delete [4]) Skip)))
-/
def mc_single_mul_code : mini :=
  (mini.Seq (mini.Mul 0 2 0 2) (mini.Seq (mini.Add 0 4 0 (asm.Reg 1) (asm.Imm 0)) (mini.Seq (mini.Add 2 4 2 (asm.Imm 0) (asm.Reg 4)) (mini.Seq (mini.Delete [4]) mini.Skip))))

/- HOL4:
  mc_top_two_code =
    Loop F [2; 4]
      (If Equal 9 (Reg 11) (Seq (Assign 1 (Var 3)) (Seq (Delete [2; 4; 3]) Skip))
         (Seq (Assign 3 (Var 0))
            (Seq (Load 2 11 In2)
               (Seq (Assign 0 (Var 8))
                  (Seq mc_single_mul_code
                     (Seq (Assign 1 (Var 2)) (Seq (Assign 11 (Op Add [Var 11; Const 1])) (Seq (Delete [2; 4]) Continue))))))))
-/
def mc_top_two_code : mini :=
  (mini.Loop False [2, 4] (mini.If asm.Equal 9 (asm.Reg 11) (mini.Seq (mini.Assign 1 (wordLang.Var 3)) (mini.Seq (mini.Delete [2, 4, 3]) mini.Skip)) (mini.Seq (mini.Assign 3 (wordLang.Var 0)) (mini.Seq (mini.Load 2 11 address.In2) (mini.Seq (mini.Assign 0 (wordLang.Var 8)) (mini.Seq mc_single_mul_code (mini.Seq (mini.Assign 1 (wordLang.Var 2)) (mini.Seq (mini.Assign 11 (wordLang.Op asm.Add [(wordLang.Var 11), (wordLang.Const 1)])) (mini.Seq (mini.Delete [2, 4]) mini.Continue)))))))))

/- HOL4:
  mc_sub_loop1_code =
    Loop F []
      (If Equal 1 (Imm 1) (Seq (Assign 1 FALSE_CONST) Skip)
         (Seq (Assign 1 (Op Sub [Var 1; Const 1]))
            (Seq (Load 8 10 In1)
               (Seq (Load 9 10 In2)
                  (Seq (Sub 8 3 8 (Reg 9) (Reg 3))
                     (Seq (Store 8 10) (Seq (Assign 10 (Op Add [Var 10; Const 1])) Continue)))))))
-/
def mc_sub_loop1_code : mini :=
  (mini.Loop False [] (mini.If asm.Equal 1 (asm.Imm 1) (mini.Seq (mini.Assign 1 (wordLang.Const 0)) mini.Skip) (mini.Seq (mini.Assign 1 (wordLang.Op asm.Sub [(wordLang.Var 1), (wordLang.Const 1)])) (mini.Seq (mini.Load 8 10 address.In1) (mini.Seq (mini.Load 9 10 address.In2) (mini.Seq (mini.Sub 8 3 8 (asm.Reg 9) (asm.Reg 3)) (mini.Seq (mini.Store 8 10) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [(wordLang.Var 10), (wordLang.Const 1)])) mini.Continue))))))))

/- HOL4:
  mc_sub_loop2_code =
    Loop F []
      (If Equal 1 (Imm 1) (Seq (Assign 1 FALSE_CONST) Skip)
         (Seq (Assign 1 (Op Sub [Var 1; Const 1]))
            (Seq (Load 8 10 In1)
               (Seq (Sub 8 3 8 (Reg 9) (Reg 3)) (Seq (Store 8 10) (Seq (Assign 10 (Op Add [Var 10; Const 1])) Continue))))))
-/
def mc_sub_loop2_code : mini :=
  (mini.Loop False [] (mini.If asm.Equal 1 (asm.Imm 1) (mini.Seq (mini.Assign 1 (wordLang.Const 0)) mini.Skip) (mini.Seq (mini.Assign 1 (wordLang.Op asm.Sub [(wordLang.Var 1), (wordLang.Const 1)])) (mini.Seq (mini.Load 8 10 address.In1) (mini.Seq (mini.Sub 8 3 8 (asm.Reg 9) (asm.Reg 3)) (mini.Seq (mini.Store 8 10) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [(wordLang.Var 10), (wordLang.Const 1)])) mini.Continue)))))))

/- HOL4:
  mc_sub_loop_code =
    Seq (Assign 1 (Op Add [Var 1; Const 1]))
      (Seq (Assign 2 (Op Add [Var 2; Const 1]))
         (Seq (Assign 3 (Const 1))
            (Seq (Assign 8 (Op Sub [Var 8; FALSE_CONST]))
               (Seq mc_sub_loop1_code
                  (Seq (Assign 1 (Var 2)) (Seq (Assign 9 FALSE_CONST) (Seq mc_sub_loop2_code (Seq (Delete [3]) Skip))))))))
-/
def mc_sub_loop_code : mini :=
  (mini.Seq (mini.Assign 1 (wordLang.Op asm.Add [(wordLang.Var 1), (wordLang.Const 1)])) (mini.Seq (mini.Assign 2 (wordLang.Op asm.Add [(wordLang.Var 2), (wordLang.Const 1)])) (mini.Seq (mini.Assign 3 (wordLang.Const 1)) (mini.Seq (mini.Assign 8 (wordLang.Op asm.Sub [(wordLang.Var 8), (wordLang.Const 0)])) (mini.Seq mc_sub_loop1_code (mini.Seq (mini.Assign 1 (wordLang.Var 2)) (mini.Seq (mini.Assign 9 (wordLang.Const 0)) (mini.Seq mc_sub_loop2_code (mini.Seq (mini.Delete [3]) mini.Skip)))))))))

/- HOL4:
  mc_fix_code =
    Loop F []
      (If Equal 10 (Imm 0) Skip
         (Seq (Assign 10 (Op Sub [Var 10; Const 1]))
            (Seq (Load 8 10 Out) (If Equal 8 (Imm 0) Continue (Seq (Assign 10 (Op Add [Var 10; Const 1])) Skip)))))
-/
def mc_fix_code : mini :=
  (mini.Loop False [] (mini.If asm.Equal 10 (asm.Imm 0) mini.Skip (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [(wordLang.Var 10), (wordLang.Const 1)])) (mini.Seq (mini.Load 8 10 address.Out) (mini.If asm.Equal 8 (asm.Imm 0) mini.Continue (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [(wordLang.Var 10), (wordLang.Const 1)])) mini.Skip))))))

/- HOL4:
  mc_sub_code = Seq (Assign 2 (Op Sub [Var 2; Var 1])) (Seq mc_sub_loop_code (Seq mc_fix_code (Seq (Delete [3]) Skip)))
-/
def mc_sub_code : mini :=
  (mini.Seq (mini.Assign 2 (wordLang.Op asm.Sub [(wordLang.Var 2), (wordLang.Var 1)])) (mini.Seq mc_sub_loop_code (mini.Seq mc_fix_code (mini.Seq (mini.Delete [3]) mini.Skip))))

/- HOL4:
  mc_sub1_code = If Equal 6 (Imm 0) Skip (Seq (Assign 6 (Op Sub [Var 6; Const 1])) Skip)
-/
def mc_sub1_code : mini :=
  (mini.If asm.Equal 6 (asm.Imm 0) mini.Skip (mini.Seq (mini.Assign 6 (wordLang.Op asm.Sub [(wordLang.Var 6), (wordLang.Const 1)])) mini.Skip))

/- HOL4:
  mc_single_mul_add_code =
    Seq (Mul 0 2 0 2)
      (Seq (Add 0 4 0 (Reg 1) (Imm 0))
         (Seq (Add 2 4 2 (Imm 0) (Reg 4))
            (Seq (Add 0 4 0 (Reg 3) (Imm 0)) (Seq (Add 2 4 2 (Imm 0) (Reg 4)) (Seq (Delete [4]) Skip)))))
-/
def mc_single_mul_add_code : mini :=
  (mini.Seq (mini.Mul 0 2 0 2) (mini.Seq (mini.Add 0 4 0 (asm.Reg 1) (asm.Imm 0)) (mini.Seq (mini.Add 2 4 2 (asm.Imm 0) (asm.Reg 4)) (mini.Seq (mini.Add 0 4 0 (asm.Reg 3) (asm.Imm 0)) (mini.Seq (mini.Add 2 4 2 (asm.Imm 0) (asm.Reg 4)) (mini.Seq (mini.Delete [4]) mini.Skip))))))

/- HOL4:
  mc_single_div_code = Seq (Div 0 2 2 0 9) Skip
-/
def mc_single_div_code : mini :=
  (mini.Seq (mini.Div 0 2 2 0 9) mini.Skip)

/- HOL4:
  mc_simple_div_code =
    Loop F [0]
      (If Equal 10 (Imm 0) (Seq (Delete [0]) Skip)
         (Seq (Assign 10 (Op Sub [Var 10; Const 1]))
            (Seq (Load 0 10 In1) (Seq mc_single_div_code (Seq (Store 0 10) (Seq (Delete [0]) Continue))))))
-/
def mc_simple_div_code : mini :=
  (mini.Loop False [0] (mini.If asm.Equal 10 (asm.Imm 0) (mini.Seq (mini.Delete [0]) mini.Skip) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [(wordLang.Var 10), (wordLang.Const 1)])) (mini.Seq (mini.Load 0 10 address.In1) (mini.Seq mc_single_div_code (mini.Seq (mini.Store 0 10) (mini.Seq (mini.Delete [0]) mini.Continue)))))))

/- HOL4:
  mc_simple_div1_code =
    Loop F [0]
      (If Equal 10 (Imm 0) (Seq (Delete [0]) Skip)
         (Seq (Assign 10 (Op Sub [Var 10; Const 1]))
            (Seq (Load 0 10 Out) (Seq mc_single_div_code (Seq (Store 0 10) (Seq (Delete [0]) Continue))))))
-/
def mc_simple_div1_code : mini :=
  (mini.Loop False [0] (mini.If asm.Equal 10 (asm.Imm 0) (mini.Seq (mini.Delete [0]) mini.Skip) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [(wordLang.Var 10), (wordLang.Const 1)])) (mini.Seq (mini.Load 0 10 address.Out) (mini.Seq mc_single_div_code (mini.Seq (mini.Store 0 10) (mini.Seq (mini.Delete [0]) mini.Continue)))))))

/- HOL4:
  mc_mul_zero_code =
    Loop F []
      (If Equal 10 (Imm 0) (Seq (Delete [0]) Skip)
         (Seq (Assign 10 (Op Sub [Var 10; Const 1])) (Seq (Store 0 10) Continue)))
-/
def mc_mul_zero_code : mini :=
  (mini.Loop False [] (mini.If asm.Equal 10 (asm.Imm 0) (mini.Seq (mini.Delete [0]) mini.Skip) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [(wordLang.Var 10), (wordLang.Const 1)])) (mini.Seq (mini.Store 0 10) mini.Continue))))

/- HOL4:
  mc_mul_pass_code =
    Loop F [0; 2; 3; 4]
      (If Equal 9 (Reg 11)
         (Seq (Store 1 10) (Seq (Assign 10 (Op Add [Var 10; Const 1])) (Seq (Delete [0; 2; 3; 4; 11; 8]) Skip)))
         (Seq (Load 3 10 Out)
            (Seq (Load 2 11 In2)
               (Seq (Assign 0 (Var 8))
                  (Seq mc_single_mul_add_code
                     (Seq (Store 0 10)
                        (Seq (Assign 1 (Var 2))
                           (Seq (Assign 10 (Op Add [Var 10; Const 1]))
                              (Seq (Assign 11 (Op Add [Var 11; Const 1])) (Seq (Delete [0; 2; 3; 4]) Continue))))))))))
-/
def mc_mul_pass_code : mini :=
  (mini.Loop False [0, 2, 3, 4] (mini.If asm.Equal 9 (asm.Reg 11) (mini.Seq (mini.Store 1 10) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [(wordLang.Var 10), (wordLang.Const 1)])) (mini.Seq (mini.Delete [0, 2, 3, 4, 11, 8]) mini.Skip))) (mini.Seq (mini.Load 3 10 address.Out) (mini.Seq (mini.Load 2 11 address.In2) (mini.Seq (mini.Assign 0 (wordLang.Var 8)) (mini.Seq mc_single_mul_add_code (mini.Seq (mini.Store 0 10) (mini.Seq (mini.Assign 1 (wordLang.Var 2)) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [(wordLang.Var 10), (wordLang.Const 1)])) (mini.Seq (mini.Assign 11 (wordLang.Op asm.Add [(wordLang.Var 11), (wordLang.Const 1)])) (mini.Seq (mini.Delete [0, 2, 3, 4]) mini.Continue)))))))))))

/- HOL4:
  mc_mul_code =
    Loop F [1; 0; 2; 3; 4; 11; 8]
      (If Equal 7 (Imm 0) (Seq (Assign 10 (Op Add [Var 10; Var 9])) (Seq (Delete [1; 0; 2; 3; 4; 11; 8; 12; 9; 7]) Skip))
         (Seq (Assign 7 (Op Sub [Var 7; Const 1]))
            (Seq (Load 8 12 In1)
               (Seq (Assign 12 (Op Add [Var 12; Const 1]))
                  (Seq (Assign 11 FALSE_CONST)
                     (Seq (Assign 1 (Var 11))
                        (Seq mc_mul_pass_code
                           (Seq (Assign 10 (Op Sub [Var 10; Var 9])) (Seq (Delete [1; 0; 2; 3; 4; 11; 8]) Continue)))))))))
-/
def mc_mul_code : mini :=
  (mini.Loop False [1, 0, 2, 3, 4, 11, 8] (mini.If asm.Equal 7 (asm.Imm 0) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [(wordLang.Var 10), (wordLang.Var 9)])) (mini.Seq (mini.Delete [1, 0, 2, 3, 4, 11, 8, 12, 9, 7]) mini.Skip)) (mini.Seq (mini.Assign 7 (wordLang.Op asm.Sub [(wordLang.Var 7), (wordLang.Const 1)])) (mini.Seq (mini.Load 8 12 address.In1) (mini.Seq (mini.Assign 12 (wordLang.Op asm.Add [(wordLang.Var 12), (wordLang.Const 1)])) (mini.Seq (mini.Assign 11 (wordLang.Const 0)) (mini.Seq (mini.Assign 1 (wordLang.Var 11)) (mini.Seq mc_mul_pass_code (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [(wordLang.Var 10), (wordLang.Var 9)])) (mini.Seq (mini.Delete [1, 0, 2, 3, 4, 11, 8]) mini.Continue))))))))))

/- HOL4:
  mc_mul_by_single_code =
    Loop F [3; 0; 2; 4]
      (If Equal 9 (Reg 11)
         (Seq (Store 1 10) (Seq (Assign 10 (Op Add [Var 10; Const 1])) (Seq (Delete [3; 0; 2; 4; 11]) Skip)))
         (Seq (Load 2 11 In1)
            (Seq (Assign 0 (Var 8))
               (Seq (Assign 3 FALSE_CONST)
                  (Seq mc_single_mul_add_code
                     (Seq (Store 0 10)
                        (Seq (Assign 1 (Var 2))
                           (Seq (Assign 10 (Op Add [Var 10; Const 1]))
                              (Seq (Assign 11 (Op Add [Var 11; Const 1])) (Seq (Delete [3; 0; 2; 4]) Continue))))))))))
-/
def mc_mul_by_single_code : mini :=
  (mini.Loop False [3, 0, 2, 4] (mini.If asm.Equal 9 (asm.Reg 11) (mini.Seq (mini.Store 1 10) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [(wordLang.Var 10), (wordLang.Const 1)])) (mini.Seq (mini.Delete [3, 0, 2, 4, 11]) mini.Skip))) (mini.Seq (mini.Load 2 11 address.In1) (mini.Seq (mini.Assign 0 (wordLang.Var 8)) (mini.Seq (mini.Assign 3 (wordLang.Const 0)) (mini.Seq mc_single_mul_add_code (mini.Seq (mini.Store 0 10) (mini.Seq (mini.Assign 1 (wordLang.Var 2)) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [(wordLang.Var 10), (wordLang.Const 1)])) (mini.Seq (mini.Assign 11 (wordLang.Op asm.Add [(wordLang.Var 11), (wordLang.Const 1)])) (mini.Seq (mini.Delete [3, 0, 2, 4]) mini.Continue)))))))))))

/- HOL4:
  mc_mul_by_single2_code =
    Seq (Assign 0 (Var 6))
      (Seq (Assign 1 FALSE_CONST)
         (Seq (Assign 2 (Var 7))
            (Seq mc_single_mul_code
               (Seq (Assign 12 (Var 0))
                  (Seq (Assign 0 (Var 6))
                     (Seq (Assign 1 (Var 2))
                        (Seq (Assign 2 (Var 8))
                           (Seq mc_single_mul_code
                              (Seq (Assign 3 (Var 2))
                                 (Seq (Assign 2 (Var 0)) (Seq (Assign 1 (Var 12)) (Seq (Delete [12; 0; 4]) Skip))))))))))))
-/
def mc_mul_by_single2_code : mini :=
  (mini.Seq (mini.Assign 0 (wordLang.Var 6)) (mini.Seq (mini.Assign 1 (wordLang.Const 0)) (mini.Seq (mini.Assign 2 (wordLang.Var 7)) (mini.Seq mc_single_mul_code (mini.Seq (mini.Assign 12 (wordLang.Var 0)) (mini.Seq (mini.Assign 0 (wordLang.Var 6)) (mini.Seq (mini.Assign 1 (wordLang.Var 2)) (mini.Seq (mini.Assign 2 (wordLang.Var 8)) (mini.Seq mc_single_mul_code (mini.Seq (mini.Assign 3 (wordLang.Var 2)) (mini.Seq (mini.Assign 2 (wordLang.Var 0)) (mini.Seq (mini.Assign 1 (wordLang.Var 12)) (mini.Seq (mini.Delete [12, 0, 4]) mini.Skip)))))))))))))

/- HOL4:
  mc_isub_flip_code = If Equal 3 (Imm 0) Skip (Seq (Assign 1 (Op Xor [Var 1; Const 1])) Skip)
-/
def mc_isub_flip_code : mini :=
  (mini.If asm.Equal 3 (asm.Imm 0) mini.Skip (mini.Seq (mini.Assign 1 (wordLang.Op asm.Xor [(wordLang.Var 1), (wordLang.Const 1)])) mini.Skip))

/- HOL4:
  mc_iadd1_code =
    Seq (Assign 0 FALSE_CONST)
      (If Lower 1 (Reg 2) (Seq Swap (Seq (Assign 0 (Const 1)) (Seq (Delete [8]) Skip)))
         (Seq (Assign 8 (Var 1)) (Seq (Assign 1 (Var 2)) (Seq (Assign 2 (Var 8)) (Seq (Delete [8]) Skip)))))
-/
def mc_iadd1_code : mini :=
  (mini.Seq (mini.Assign 0 (wordLang.Const 0)) (mini.If asm.Lower 1 (asm.Reg 2) (mini.Seq mini.Swap (mini.Seq (mini.Assign 0 (wordLang.Const 1)) (mini.Seq (mini.Delete [8]) mini.Skip))) (mini.Seq (mini.Assign 8 (wordLang.Var 1)) (mini.Seq (mini.Assign 1 (wordLang.Var 2)) (mini.Seq (mini.Assign 2 (wordLang.Var 8)) (mini.Seq (mini.Delete [8]) mini.Skip))))))

/- HOL4:
  mc_add_loop1_code =
    Loop F []
      (If Equal 1 (Imm 1) (Seq (Assign 1 FALSE_CONST) Skip)
         (Seq (Assign 1 (Op Sub [Var 1; Const 1]))
            (Seq (Load 8 10 In1)
               (Seq (Load 9 10 In2)
                  (Seq (Add 8 3 8 (Reg 9) (Reg 3))
                     (Seq (Store 8 10) (Seq (Assign 10 (Op Add [Var 10; Const 1])) Continue)))))))
-/
def mc_add_loop1_code : mini :=
  (mini.Loop False [] (mini.If asm.Equal 1 (asm.Imm 1) (mini.Seq (mini.Assign 1 (wordLang.Const 0)) mini.Skip) (mini.Seq (mini.Assign 1 (wordLang.Op asm.Sub [(wordLang.Var 1), (wordLang.Const 1)])) (mini.Seq (mini.Load 8 10 address.In1) (mini.Seq (mini.Load 9 10 address.In2) (mini.Seq (mini.Add 8 3 8 (asm.Reg 9) (asm.Reg 3)) (mini.Seq (mini.Store 8 10) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [(wordLang.Var 10), (wordLang.Const 1)])) mini.Continue))))))))

/- HOL4:
  mc_add_loop2_code =
    Loop F []
      (If Equal 1 (Imm 1) (Seq (Assign 1 FALSE_CONST) Skip)
         (Seq (Assign 1 (Op Sub [Var 1; Const 1]))
            (Seq (Load 8 10 In1)
               (Seq (Add 8 3 8 (Reg 9) (Reg 3)) (Seq (Store 8 10) (Seq (Assign 10 (Op Add [Var 10; Const 1])) Continue))))))
-/
def mc_add_loop2_code : mini :=
  (mini.Loop False [] (mini.If asm.Equal 1 (asm.Imm 1) (mini.Seq (mini.Assign 1 (wordLang.Const 0)) mini.Skip) (mini.Seq (mini.Assign 1 (wordLang.Op asm.Sub [(wordLang.Var 1), (wordLang.Const 1)])) (mini.Seq (mini.Load 8 10 address.In1) (mini.Seq (mini.Add 8 3 8 (asm.Reg 9) (asm.Reg 3)) (mini.Seq (mini.Store 8 10) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [(wordLang.Var 10), (wordLang.Const 1)])) mini.Continue)))))))

/- HOL4:
  mc_add_loop_code =
    Seq (Assign 1 (Op Add [Var 1; Const 1]))
      (Seq (Assign 2 (Op Add [Var 2; Const 1]))
         (Seq (Assign 3 FALSE_CONST)
            (Seq mc_add_loop1_code
               (Seq (Assign 1 (Var 2))
                  (Seq (Assign 9 FALSE_CONST)
                     (Seq mc_add_loop2_code
                        (If Equal 3 (Imm 0) (Seq (Delete [3]) Skip)
                           (Seq (Assign 8 (Const 1))
                              (Seq (Store 8 10) (Seq (Assign 10 (Op Add [Var 10; Const 1])) (Seq (Delete [3]) Skip)))))))))))
-/
def mc_add_loop_code : mini :=
  (mini.Seq (mini.Assign 1 (wordLang.Op asm.Add [(wordLang.Var 1), (wordLang.Const 1)])) (mini.Seq (mini.Assign 2 (wordLang.Op asm.Add [(wordLang.Var 2), (wordLang.Const 1)])) (mini.Seq (mini.Assign 3 (wordLang.Const 0)) (mini.Seq mc_add_loop1_code (mini.Seq (mini.Assign 1 (wordLang.Var 2)) (mini.Seq (mini.Assign 9 (wordLang.Const 0)) (mini.Seq mc_add_loop2_code (mini.If asm.Equal 3 (asm.Imm 0) (mini.Seq (mini.Delete [3]) mini.Skip) (mini.Seq (mini.Assign 8 (wordLang.Const 1)) (mini.Seq (mini.Store 8 10) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [(wordLang.Var 10), (wordLang.Const 1)])) (mini.Seq (mini.Delete [3]) mini.Skip))))))))))))

/- HOL4:
  mc_add_code = Seq (Assign 2 (Op Sub [Var 2; Var 1])) (Seq mc_add_loop_code (Seq (Delete [3]) Skip))
-/
def mc_add_code : mini :=
  (mini.Seq (mini.Assign 2 (wordLang.Op asm.Sub [(wordLang.Var 2), (wordLang.Var 1)])) (mini.Seq mc_add_loop_code (mini.Seq (mini.Delete [3]) mini.Skip)))

/- HOL4:
  mc_iadd3_code = If Equal 0 (Imm 0) (Seq (Delete [0]) Skip) (Seq Swap (Seq (Delete [0]) Skip))
-/
def mc_iadd3_code : mini :=
  (mini.If asm.Equal 0 (asm.Imm 0) (mini.Seq (mini.Delete [0]) mini.Skip) (mini.Seq mini.Swap (mini.Seq (mini.Delete [0]) mini.Skip)))

/- HOL4:
  mc_cmp_code =
    Loop F [9; 8]
      (If Equal 10 (Imm 0) (Seq (Delete [9; 8]) Skip)
         (Seq (Assign 10 (Op Sub [Var 10; Const 1]))
            (Seq (Load 8 10 In1)
               (Seq (Load 9 10 In2)
                  (If Equal 8 (Reg 9) (Seq (Delete [9; 8]) Continue)
                     (If Lower 8 (Reg 9) (Seq (Assign 10 (Const 1)) (Seq (Delete [9; 8]) Skip))
                        (Seq (Assign 10 TRUE_CONST) (Seq (Delete [9; 8]) Skip))))))))
-/
def mc_cmp_code : mini :=
  (mini.Loop False [9, 8] (mini.If asm.Equal 10 (asm.Imm 0) (mini.Seq (mini.Delete [9, 8]) mini.Skip) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [(wordLang.Var 10), (wordLang.Const 1)])) (mini.Seq (mini.Load 8 10 address.In1) (mini.Seq (mini.Load 9 10 address.In2) (mini.If asm.Equal 8 (asm.Reg 9) (mini.Seq (mini.Delete [9, 8]) mini.Continue) (mini.If asm.Lower 8 (asm.Reg 9) (mini.Seq (mini.Assign 10 (wordLang.Const 1)) (mini.Seq (mini.Delete [9, 8]) mini.Skip)) (mini.Seq (mini.Assign 10 (wordLang.Const 2)) (mini.Seq (mini.Delete [9, 8]) mini.Skip)))))))))

/- HOL4:
  mc_compare_code =
    If Lower 10 (Reg 11) (Seq (Assign 10 (Const 1)) (Seq (Delete [9; 8; 11]) Skip))
      (If Lower 11 (Reg 10) (Seq (Assign 10 TRUE_CONST) (Seq (Delete [9; 8; 11]) Skip))
         (Seq mc_cmp_code (Seq (Delete [9; 8; 11]) Skip)))
-/
def mc_compare_code : mini :=
  (mini.If asm.Lower 10 (asm.Reg 11) (mini.Seq (mini.Assign 10 (wordLang.Const 1)) (mini.Seq (mini.Delete [9, 8, 11]) mini.Skip)) (mini.If asm.Lower 11 (asm.Reg 10) (mini.Seq (mini.Assign 10 (wordLang.Const 2)) (mini.Seq (mini.Delete [9, 8, 11]) mini.Skip)) (mini.Seq mc_cmp_code (mini.Seq (mini.Delete [9, 8, 11]) mini.Skip))))

/- HOL4:
  mc_iadd2_code =
    Seq (Assign 0 FALSE_CONST)
      (If Equal 10 (Imm 1)
         (Seq Swap (Seq (Assign 12 (Op Xor [Var 12; Const 1])) (Seq (Assign 0 (Const 1)) (Seq (Delete [8; 10]) Skip))))
         (Seq (Assign 8 (Var 1)) (Seq (Assign 1 (Var 2)) (Seq (Assign 2 (Var 8)) (Seq (Delete [8; 10]) Skip)))))
-/
def mc_iadd2_code : mini :=
  (mini.Seq (mini.Assign 0 (wordLang.Const 0)) (mini.If asm.Equal 10 (asm.Imm 1) (mini.Seq mini.Swap (mini.Seq (mini.Assign 12 (wordLang.Op asm.Xor [(wordLang.Var 12), (wordLang.Const 1)])) (mini.Seq (mini.Assign 0 (wordLang.Const 1)) (mini.Seq (mini.Delete [8, 10]) mini.Skip)))) (mini.Seq (mini.Assign 8 (wordLang.Var 1)) (mini.Seq (mini.Assign 1 (wordLang.Var 2)) (mini.Seq (mini.Assign 2 (wordLang.Var 8)) (mini.Seq (mini.Delete [8, 10]) mini.Skip))))))

/- HOL4:
  mc_iadd_code =
    Seq (Assign 10 (Var 1))
      (Seq (Assign 10 (Op And [Var 10; Const 1]))
         (Seq (Assign 11 (Var 2))
            (Seq (Assign 11 (Op And [Var 11; Const 1]))
               (If Equal 10 (Reg 11)
                  (Seq (Assign 1 (ShiftN Lsr (Var 1) 1))
                     (Seq (Assign 2 (ShiftN Lsr (Var 2) 1))
                        (Seq mc_iadd1_code
                           (Seq (Assign 8 FALSE_CONST)
                              (Seq (Assign 9 (Var 8))
                                 (Seq (Assign 10 (Var 8))
                                    (Seq mc_add_code
                                       (Seq mc_iadd3_code
                                          (Seq (Assign 10 (ShiftN Lsl (Var 10) 1))
                                             (Seq (Assign 10 (Op Add [Var 10; Var 11]))
                                                (Seq (Delete [12; 9; 11; 0; 8; 3; 2; 1]) Skip)))))))))))
                  (Seq (Assign 12 (Var 10))
                     (Seq (Assign 10 (Var 1))
                        (Seq (Assign 10 (ShiftN Lsr (Var 10) 1))
                           (Seq (Assign 11 (Var 2))
                              (Seq (Assign 11 (ShiftN Lsr (Var 11) 1))
                                 (Seq mc_compare_code
                                    (If Equal 10 (Imm 0) (Seq (Delete [12; 9; 11; 0; 8; 3; 2; 1]) Skip)
                                       (Seq mc_iadd2_code
                                          (Seq (Assign 8 FALSE_CONST)
                                             (Seq (Assign 9 (Var 8))
                                                (Seq (Assign 10 (Var 8))
                                                   (Seq (Assign 1 (ShiftN Lsr (Var 1) 1))
                                                      (Seq (Assign 2 (ShiftN Lsr (Var 2) 1))
                                                         (Seq mc_sub_code
                                                            (Seq mc_iadd3_code
                                                               (Seq (Assign 10 (ShiftN Lsl (Var 10) 1))
                                                                  (Seq (Assign 10 (Op Add [Var 10; Var 12]))
                                                                     (Seq (Delete [12; 9; 11; 0; 8; 3; 2; 1]) Skip))))))))))))))))))))))
-/
def mc_iadd_code : mini :=
  (mini.Seq (mini.Assign 10 (wordLang.Var 1)) (mini.Seq (mini.Assign 10 (wordLang.Op asm.And [(wordLang.Var 10), (wordLang.Const 1)])) (mini.Seq (mini.Assign 11 (wordLang.Var 2)) (mini.Seq (mini.Assign 11 (wordLang.Op asm.And [(wordLang.Var 11), (wordLang.Const 1)])) (mini.If asm.Equal 10 (asm.Reg 11) (mini.Seq (mini.Assign 1 (wordLang.ShiftN ast.Lsr (wordLang.Var 1) 1)) (mini.Seq (mini.Assign 2 (wordLang.ShiftN ast.Lsr (wordLang.Var 2) 1)) (mini.Seq mc_iadd1_code (mini.Seq (mini.Assign 8 (wordLang.Const 0)) (mini.Seq (mini.Assign 9 (wordLang.Var 8)) (mini.Seq (mini.Assign 10 (wordLang.Var 8)) (mini.Seq mc_add_code (mini.Seq mc_iadd3_code (mini.Seq (mini.Assign 10 (wordLang.ShiftN ast.Lsl (wordLang.Var 10) 1)) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [(wordLang.Var 10), (wordLang.Var 11)])) (mini.Seq (mini.Delete [12, 9, 11, 0, 8, 3, 2, 1]) mini.Skip))))))))))) (mini.Seq (mini.Assign 12 (wordLang.Var 10)) (mini.Seq (mini.Assign 10 (wordLang.Var 1)) (mini.Seq (mini.Assign 10 (wordLang.ShiftN ast.Lsr (wordLang.Var 10) 1)) (mini.Seq (mini.Assign 11 (wordLang.Var 2)) (mini.Seq (mini.Assign 11 (wordLang.ShiftN ast.Lsr (wordLang.Var 11) 1)) (mini.Seq mc_compare_code (mini.If asm.Equal 10 (asm.Imm 0) (mini.Seq (mini.Delete [12, 9, 11, 0, 8, 3, 2, 1]) mini.Skip) (mini.Seq mc_iadd2_code (mini.Seq (mini.Assign 8 (wordLang.Const 0)) (mini.Seq (mini.Assign 9 (wordLang.Var 8)) (mini.Seq (mini.Assign 10 (wordLang.Var 8)) (mini.Seq (mini.Assign 1 (wordLang.ShiftN ast.Lsr (wordLang.Var 1) 1)) (mini.Seq (mini.Assign 2 (wordLang.ShiftN ast.Lsr (wordLang.Var 2) 1)) (mini.Seq mc_sub_code (mini.Seq mc_iadd3_code (mini.Seq (mini.Assign 10 (wordLang.ShiftN ast.Lsl (wordLang.Var 10) 1)) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [(wordLang.Var 10), (wordLang.Var 12)])) (mini.Seq (mini.Delete [12, 9, 11, 0, 8, 3, 2, 1]) mini.Skip)))))))))))))))))))))))

/- HOL4:
  mc_imul1_code = If Equal 10 (Reg 11) (Seq (Assign 13 FALSE_CONST) Skip) (Seq (Assign 13 (Const 1)) Skip)
-/
def mc_imul1_code : mini :=
  (mini.If asm.Equal 10 (asm.Reg 11) (mini.Seq (mini.Assign 13 (wordLang.Const 0)) mini.Skip) (mini.Seq (mini.Assign 13 (wordLang.Const 1)) mini.Skip))

/- HOL4:
  mc_imul_code =
    Seq (Assign 10 FALSE_CONST)
      (If Equal 1 (Imm 0) (Seq (Delete [13; 0; 3; 4; 11; 8; 12; 9; 7; 2; 1]) Skip)
         (If Equal 2 (Imm 0) (Seq (Delete [13; 0; 3; 4; 11; 8; 12; 9; 7; 2; 1]) Skip)
            (Seq (Assign 0 FALSE_CONST)
               (Seq (Assign 10 (Var 2))
                  (Seq (Assign 10 (ShiftN Lsr (Var 10) 1))
                     (Seq mc_mul_zero_code
                        (Seq (Assign 10 (Var 1))
                           (Seq (Assign 10 (Op And [Var 10; Const 1]))
                              (Seq (Assign 11 (Var 2))
                                 (Seq (Assign 11 (Op And [Var 11; Const 1]))
                                    (Seq mc_imul1_code
                                       (Seq (Assign 7 (Var 1))
                                          (Seq (Assign 7 (ShiftN Lsr (Var 7) 1))
                                             (Seq (Assign 9 (Var 2))
                                                (Seq (Assign 9 (ShiftN Lsr (Var 9) 1))
                                                   (Seq (Assign 10 FALSE_CONST)
                                                      (Seq (Assign 12 FALSE_CONST)
                                                         (Seq mc_mul_code
                                                            (Seq (Assign 8 FALSE_CONST)
                                                               (Seq mc_fix_code
                                                                  (Seq (Assign 10 (ShiftN Lsl (Var 10) 1))
                                                                     (Seq (Assign 10 (Op Add [Var 10; Var 13]))
                                                                        (Seq (Delete [13; 0; 3; 4; 11; 8; 12; 9; 7; 2; 1])
                                                                           Skip)))))))))))))))))))))))
-/
def mc_imul_code : mini :=
  (mini.Seq (mini.Assign 10 (wordLang.Const 0)) (mini.If asm.Equal 1 (asm.Imm 0) (mini.Seq (mini.Delete [13, 0, 3, 4, 11, 8, 12, 9, 7, 2, 1]) mini.Skip) (mini.If asm.Equal 2 (asm.Imm 0) (mini.Seq (mini.Delete [13, 0, 3, 4, 11, 8, 12, 9, 7, 2, 1]) mini.Skip) (mini.Seq (mini.Assign 0 (wordLang.Const 0)) (mini.Seq (mini.Assign 10 (wordLang.Var 2)) (mini.Seq (mini.Assign 10 (wordLang.ShiftN ast.Lsr (wordLang.Var 10) 1)) (mini.Seq mc_mul_zero_code (mini.Seq (mini.Assign 10 (wordLang.Var 1)) (mini.Seq (mini.Assign 10 (wordLang.Op asm.And [(wordLang.Var 10), (wordLang.Const 1)])) (mini.Seq (mini.Assign 11 (wordLang.Var 2)) (mini.Seq (mini.Assign 11 (wordLang.Op asm.And [(wordLang.Var 11), (wordLang.Const 1)])) (mini.Seq mc_imul1_code (mini.Seq (mini.Assign 7 (wordLang.Var 1)) (mini.Seq (mini.Assign 7 (wordLang.ShiftN ast.Lsr (wordLang.Var 7) 1)) (mini.Seq (mini.Assign 9 (wordLang.Var 2)) (mini.Seq (mini.Assign 9 (wordLang.ShiftN ast.Lsr (wordLang.Var 9) 1)) (mini.Seq (mini.Assign 10 (wordLang.Const 0)) (mini.Seq (mini.Assign 12 (wordLang.Const 0)) (mini.Seq mc_mul_code (mini.Seq (mini.Assign 8 (wordLang.Const 0)) (mini.Seq mc_fix_code (mini.Seq (mini.Assign 10 (wordLang.ShiftN ast.Lsl (wordLang.Var 10) 1)) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [(wordLang.Var 10), (wordLang.Var 13)])) (mini.Seq (mini.Delete [13, 0, 3, 4, 11, 8, 12, 9, 7, 2, 1]) mini.Skip))))))))))))))))))))))))

/- HOL4:
  mc_copy_over_code =
    Loop F [0]
      (If Equal 10 (Imm 0) (Seq (Delete [0; 10]) Skip)
         (Seq (Assign 10 (Op Sub [Var 10; Const 1])) (Seq (Load 0 10 In1) (Seq (Store 0 10) (Seq (Delete [0]) Continue)))))
-/
def mc_copy_over_code : mini :=
  (mini.Loop False [0] (mini.If asm.Equal 10 (asm.Imm 0) (mini.Seq (mini.Delete [0, 10]) mini.Skip) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [(wordLang.Var 10), (wordLang.Const 1)])) (mini.Seq (mini.Load 0 10 address.In1) (mini.Seq (mini.Store 0 10) (mini.Seq (mini.Delete [0]) mini.Continue))))))

/- HOL4:
  mc_div0_code =
    Seq (Assign 6 (Var 0))
      (If Equal 3 (Imm 0) (Seq (Assign 0 FALSE_CONST) (Seq (Delete [11; 10; 1]) Skip))
         (Seq (Assign 11 (Var 0))
            (Seq (Assign 10 (Var 1))
               (Seq (Assign 0 FALSE_CONST)
                  (Seq mc_mul_zero_code
                     (Seq (Assign 10 (Var 11))
                        (Seq mc_copy_over_code (Seq (Assign 0 (Var 1)) (Seq (Delete [11; 10; 1]) Skip)))))))))
-/
def mc_div0_code : mini :=
  (mini.Seq (mini.Assign 6 (wordLang.Var 0)) (mini.If asm.Equal 3 (asm.Imm 0) (mini.Seq (mini.Assign 0 (wordLang.Const 0)) (mini.Seq (mini.Delete [11, 10, 1]) mini.Skip)) (mini.Seq (mini.Assign 11 (wordLang.Var 0)) (mini.Seq (mini.Assign 10 (wordLang.Var 1)) (mini.Seq (mini.Assign 0 (wordLang.Const 0)) (mini.Seq mc_mul_zero_code (mini.Seq (mini.Assign 10 (wordLang.Var 11)) (mini.Seq mc_copy_over_code (mini.Seq (mini.Assign 0 (wordLang.Var 1)) (mini.Seq (mini.Delete [11, 10, 1]) mini.Skip))))))))))

/- HOL4:
  mc_div1_code =
    Seq (Assign 14 (Var 3))
      (Seq (Assign 2 FALSE_CONST)
         (Seq (Assign 10 (Var 2))
            (Seq (Load 9 10 In2)
               (Seq (Assign 10 (Var 0))
                  (Seq (Assign 8 (Var 0))
                     (Seq mc_simple_div_code
                        (Seq (Assign 6 FALSE_CONST)
                           (Seq (Assign 0 (Var 8))
                              (Seq (Assign 3 (Var 14))
                                 (If Equal 3 (Imm 0)
                                    (If Equal 2 (Imm 0) (Seq (Delete [8; 9; 10; 2; 14; 1]) Skip)
                                       (Seq (Assign 6 (Const 1)) (Seq (Delete [8; 9; 10; 2; 14; 1]) Skip)))
                                    (Seq (Assign 0 (Const 1))
                                       (Seq (Assign 10 FALSE_CONST)
                                          (Seq (Store 2 10)
                                             (If Equal 2 (Imm 0) (Seq (Delete [8; 9; 10; 2; 14; 1]) Skip)
                                                (Seq (Assign 6 (Const 1)) (Seq (Delete [8; 9; 10; 2; 14; 1]) Skip))))))))))))))))
-/
def mc_div1_code : mini :=
  (mini.Seq (mini.Assign 14 (wordLang.Var 3)) (mini.Seq (mini.Assign 2 (wordLang.Const 0)) (mini.Seq (mini.Assign 10 (wordLang.Var 2)) (mini.Seq (mini.Load 9 10 address.In2) (mini.Seq (mini.Assign 10 (wordLang.Var 0)) (mini.Seq (mini.Assign 8 (wordLang.Var 0)) (mini.Seq mc_simple_div_code (mini.Seq (mini.Assign 6 (wordLang.Const 0)) (mini.Seq (mini.Assign 0 (wordLang.Var 8)) (mini.Seq (mini.Assign 3 (wordLang.Var 14)) (mini.If asm.Equal 3 (asm.Imm 0) (mini.If asm.Equal 2 (asm.Imm 0) (mini.Seq (mini.Delete [8, 9, 10, 2, 14, 1]) mini.Skip) (mini.Seq (mini.Assign 6 (wordLang.Const 1)) (mini.Seq (mini.Delete [8, 9, 10, 2, 14, 1]) mini.Skip))) (mini.Seq (mini.Assign 0 (wordLang.Const 1)) (mini.Seq (mini.Assign 10 (wordLang.Const 0)) (mini.Seq (mini.Store 2 10) (mini.If asm.Equal 2 (asm.Imm 0) (mini.Seq (mini.Delete [8, 9, 10, 2, 14, 1]) mini.Skip) (mini.Seq (mini.Assign 6 (wordLang.Const 1)) (mini.Seq (mini.Delete [8, 9, 10, 2, 14, 1]) mini.Skip)))))))))))))))))

/- HOL4:
  mc_calc_d_code =
    Loop F []
      (If Less 1 (Imm 0) (Seq (Delete [1]) Skip)
         (Seq (Assign 1 (Op Add [Var 1; Var 1])) (Seq (Assign 2 (Op Add [Var 2; Var 2])) Continue)))
-/
def mc_calc_d_code : mini :=
  (mini.Loop False [] (mini.If asm.Less 1 (asm.Imm 0) (mini.Seq (mini.Delete [1]) mini.Skip) (mini.Seq (mini.Assign 1 (wordLang.Op asm.Add [(wordLang.Var 1), (wordLang.Var 1)])) (mini.Seq (mini.Assign 2 (wordLang.Op asm.Add [(wordLang.Var 2), (wordLang.Var 2)])) mini.Continue))))

/- HOL4:
  mc_div_r1_code =
    If Lower 2 (Reg 1) (Seq (Div 0 2 2 0 1) Skip)
      (Seq (Assign 0 FALSE_CONST) (Seq (Assign 0 (Op Xor [Var 0; Op Sub [FALSE_CONST; Const 1]])) Skip))
-/
def mc_div_r1_code : mini :=
  (mini.If asm.Lower 2 (asm.Reg 1) (mini.Seq (mini.Div 0 2 2 0 1) mini.Skip) (mini.Seq (mini.Assign 0 (wordLang.Const 0)) (mini.Seq (mini.Assign 0 (wordLang.Op asm.Xor [(wordLang.Var 0), (wordLang.Op asm.Sub [(wordLang.Const 0), (wordLang.Const 1)])])) mini.Skip)))

/- HOL4:
  mc_cmp3_code =
    Seq (Assign 0 (Const 1))
      (If Equal 3 (Reg 11)
         (If Equal 2 (Reg 10)
            (If Equal 1 (Reg 9) (Seq (Assign 0 FALSE_CONST) Skip)
               (If Lower 9 (Reg 1) Skip (Seq (Assign 0 FALSE_CONST) Skip)))
            (If Lower 10 (Reg 2) Skip (Seq (Assign 0 FALSE_CONST) Skip)))
         (If Lower 11 (Reg 3) Skip (Seq (Assign 0 FALSE_CONST) Skip)))
-/
def mc_cmp3_code : mini :=
  (mini.Seq (mini.Assign 0 (wordLang.Const 1)) (mini.If asm.Equal 3 (asm.Reg 11) (mini.If asm.Equal 2 (asm.Reg 10) (mini.If asm.Equal 1 (asm.Reg 9) (mini.Seq (mini.Assign 0 (wordLang.Const 0)) mini.Skip) (mini.If asm.Lower 9 (asm.Reg 1) mini.Skip (mini.Seq (mini.Assign 0 (wordLang.Const 0)) mini.Skip))) (mini.If asm.Lower 10 (asm.Reg 2) mini.Skip (mini.Seq (mini.Assign 0 (wordLang.Const 0)) mini.Skip))) (mini.If asm.Lower 11 (asm.Reg 3) mini.Skip (mini.Seq (mini.Assign 0 (wordLang.Const 0)) mini.Skip))))

/- HOL4:
  mc_cmp_mul2_code = Seq mc_mul_by_single2_code (Seq mc_cmp3_code (Seq (Delete [3; 2; 1; 12; 4]) Skip))
-/
def mc_cmp_mul2_code : mini :=
  (mini.Seq mc_mul_by_single2_code (mini.Seq mc_cmp3_code (mini.Seq (mini.Delete [3, 2, 1, 12, 4]) mini.Skip)))

/- HOL4:
  mc_cmp2_code =
    Seq (Assign 1 (Const 1))
      (If Equal 2 (Reg 11)
         (If Equal 0 (Reg 10) (Seq (Assign 1 FALSE_CONST) Skip)
            (If Lower 10 (Reg 0) Skip (Seq (Assign 1 FALSE_CONST) Skip)))
         (If Lower 11 (Reg 2) Skip (Seq (Assign 1 FALSE_CONST) Skip)))
-/
def mc_cmp2_code : mini :=
  (mini.Seq (mini.Assign 1 (wordLang.Const 1)) (mini.If asm.Equal 2 (asm.Reg 11) (mini.If asm.Equal 0 (asm.Reg 10) (mini.Seq (mini.Assign 1 (wordLang.Const 0)) mini.Skip) (mini.If asm.Lower 10 (asm.Reg 0) mini.Skip (mini.Seq (mini.Assign 1 (wordLang.Const 0)) mini.Skip))) (mini.If asm.Lower 11 (asm.Reg 2) mini.Skip (mini.Seq (mini.Assign 1 (wordLang.Const 0)) mini.Skip))))

/- HOL4:
  mc_div_test_code =
    Loop F [0; 3; 2; 1; 12; 4]
      (Seq mc_cmp_mul2_code
         (If Equal 0 (Imm 0) (Seq (Delete [0; 3; 2; 1; 12; 4]) Skip)
            (Seq mc_sub1_code
               (Seq (Assign 0 (Var 6))
                  (Seq (Assign 1 FALSE_CONST)
                     (Seq (Assign 2 (Var 8))
                        (Seq (Assign 3 (Var 1))
                           (Seq mc_single_mul_add_code
                              (Seq (Assign 2 (Op Add [Var 2; Const 1]))
                                 (Seq mc_cmp2_code
                                    (If Equal 1 (Imm 0) (Seq (Delete [0; 3; 2; 1; 12; 4]) Skip)
                                       (Seq (Delete [0; 3; 2; 1; 12; 4]) Continue))))))))))))
-/
def mc_div_test_code : mini :=
  (mini.Loop False [0, 3, 2, 1, 12, 4] (mini.Seq mc_cmp_mul2_code (mini.If asm.Equal 0 (asm.Imm 0) (mini.Seq (mini.Delete [0, 3, 2, 1, 12, 4]) mini.Skip) (mini.Seq mc_sub1_code (mini.Seq (mini.Assign 0 (wordLang.Var 6)) (mini.Seq (mini.Assign 1 (wordLang.Const 0)) (mini.Seq (mini.Assign 2 (wordLang.Var 8)) (mini.Seq (mini.Assign 3 (wordLang.Var 1)) (mini.Seq mc_single_mul_add_code (mini.Seq (mini.Assign 2 (wordLang.Op asm.Add [(wordLang.Var 2), (wordLang.Const 1)])) (mini.Seq mc_cmp2_code (mini.If asm.Equal 1 (asm.Imm 0) (mini.Seq (mini.Delete [0, 3, 2, 1, 12, 4]) mini.Skip) (mini.Seq (mini.Delete [0, 3, 2, 1, 12, 4]) mini.Continue)))))))))))))

/- HOL4:
  mc_div_guess_code =
    Seq (Assign 0 (Var 10))
      (Seq (Assign 1 (Var 8))
         (Seq (Assign 2 (Var 11))
            (Seq mc_div_r1_code (Seq (Assign 6 (Var 0)) (Seq mc_div_test_code (Seq (Delete [0; 3; 2; 1; 12; 4]) Skip))))))
-/
def mc_div_guess_code : mini :=
  (mini.Seq (mini.Assign 0 (wordLang.Var 10)) (mini.Seq (mini.Assign 1 (wordLang.Var 8)) (mini.Seq (mini.Assign 2 (wordLang.Var 11)) (mini.Seq mc_div_r1_code (mini.Seq (mini.Assign 6 (wordLang.Var 0)) (mini.Seq mc_div_test_code (mini.Seq (mini.Delete [0, 3, 2, 1, 12, 4]) mini.Skip)))))))

/- HOL4:
  mc_adj_cmp_code =
    If Equal 0 (Reg 3) Skip (Seq (Assign 8 (Const 1)) (If Lower 3 (Reg 0) Skip (Seq (Assign 8 FALSE_CONST) Skip)))
-/
def mc_adj_cmp_code : mini :=
  (mini.If asm.Equal 0 (asm.Reg 3) mini.Skip (mini.Seq (mini.Assign 8 (wordLang.Const 1)) (mini.If asm.Lower 3 (asm.Reg 0) mini.Skip (mini.Seq (mini.Assign 8 (wordLang.Const 0)) mini.Skip))))

/- HOL4:
  mc_adjust_aux_code =
    Loop F [2; 3; 0; 4]
      (If Equal 9 (Reg 11)
         (Seq (Assign 0 (Var 12))
            (Seq (Load 3 10 Out)
               (Seq (Assign 10 (Op Add [Var 10; Const 1])) (Seq mc_adj_cmp_code (Seq (Delete [2; 3; 0; 4; 12; 1]) Skip)))))
         (Seq (Assign 0 (Var 6))
            (Seq (Load 2 11 In2)
               (Seq mc_single_mul_code
                  (Seq (Assign 1 (Var 12))
                     (Seq (Assign 12 (Var 2))
                        (Seq (Assign 2 (Var 0))
                           (Seq (Assign 0 (Var 7))
                              (Seq mc_single_mul_code
                                 (Seq (Assign 1 (Var 12))
                                    (Seq (Assign 12 (Var 2))
                                       (Seq (Load 3 10 Out)
                                          (Seq mc_adj_cmp_code
                                             (Seq (Assign 11 (Op Add [Var 11; Const 1]))
                                                (Seq (Assign 10 (Op Add [Var 10; Const 1]))
                                                   (Seq (Delete [2; 3; 0; 4]) Continue))))))))))))))))
-/
def mc_adjust_aux_code : mini :=
  (mini.Loop False [2, 3, 0, 4] (mini.If asm.Equal 9 (asm.Reg 11) (mini.Seq (mini.Assign 0 (wordLang.Var 12)) (mini.Seq (mini.Load 3 10 address.Out) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [(wordLang.Var 10), (wordLang.Const 1)])) (mini.Seq mc_adj_cmp_code (mini.Seq (mini.Delete [2, 3, 0, 4, 12, 1]) mini.Skip))))) (mini.Seq (mini.Assign 0 (wordLang.Var 6)) (mini.Seq (mini.Load 2 11 address.In2) (mini.Seq mc_single_mul_code (mini.Seq (mini.Assign 1 (wordLang.Var 12)) (mini.Seq (mini.Assign 12 (wordLang.Var 2)) (mini.Seq (mini.Assign 2 (wordLang.Var 0)) (mini.Seq (mini.Assign 0 (wordLang.Var 7)) (mini.Seq mc_single_mul_code (mini.Seq (mini.Assign 1 (wordLang.Var 12)) (mini.Seq (mini.Assign 12 (wordLang.Var 2)) (mini.Seq (mini.Load 3 10 address.Out) (mini.Seq mc_adj_cmp_code (mini.Seq (mini.Assign 11 (wordLang.Op asm.Add [(wordLang.Var 11), (wordLang.Const 1)])) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [(wordLang.Var 10), (wordLang.Const 1)])) (mini.Seq (mini.Delete [2, 3, 0, 4]) mini.Continue)))))))))))))))))

/- HOL4:
  mc_div_adjust_code =
    Seq (Assign 1 FALSE_CONST)
      (Seq (Assign 8 (Var 1))
         (Seq (Assign 11 (Var 1))
            (Seq (Assign 12 (Var 1))
               (Seq mc_adjust_aux_code
                  (If Equal 7 (Imm 0) (Seq (Delete [8; 2; 3; 0; 4; 12; 1]) Skip)
                     (If Equal 8 (Imm 0) (Seq (Delete [8; 2; 3; 0; 4; 12; 1]) Skip)
                        (Seq (Assign 7 (Op Sub [Var 7; Const 1])) (Seq (Delete [8; 2; 3; 0; 4; 12; 1]) Skip))))))))
-/
def mc_div_adjust_code : mini :=
  (mini.Seq (mini.Assign 1 (wordLang.Const 0)) (mini.Seq (mini.Assign 8 (wordLang.Var 1)) (mini.Seq (mini.Assign 11 (wordLang.Var 1)) (mini.Seq (mini.Assign 12 (wordLang.Var 1)) (mini.Seq mc_adjust_aux_code (mini.If asm.Equal 7 (asm.Imm 0) (mini.Seq (mini.Delete [8, 2, 3, 0, 4, 12, 1]) mini.Skip) (mini.If asm.Equal 8 (asm.Imm 0) (mini.Seq (mini.Delete [8, 2, 3, 0, 4, 12, 1]) mini.Skip) (mini.Seq (mini.Assign 7 (wordLang.Op asm.Sub [(wordLang.Var 7), (wordLang.Const 1)])) (mini.Seq (mini.Delete [8, 2, 3, 0, 4, 12, 1]) mini.Skip)))))))))

/- HOL4:
  mc_div_sub_code = Seq (Sub 3 8 3 (Reg 0) (Reg 8)) Skip
-/
def mc_div_sub_code : mini :=
  (mini.Seq (mini.Sub 3 8 3 (asm.Reg 0) (asm.Reg 8)) mini.Skip)

/- HOL4:
  mc_div_sub_loop_code =
    Loop F [2; 3; 0; 4]
      (If Equal 9 (Reg 11)
         (Seq (Assign 0 (Var 12))
            (Seq (Load 3 10 Out)
               (Seq mc_div_sub_code
                  (Seq (Assign 1 (Var 3))
                     (Seq (Store 1 10)
                        (Seq (Assign 10 (Op Add [Var 10; Const 1])) (Seq (Delete [2; 3; 0; 4; 12; 8; 1]) Skip)))))))
         (Seq (Assign 0 (Var 6))
            (Seq (Load 2 11 In2)
               (Seq mc_single_mul_code
                  (Seq (Assign 1 (Var 12))
                     (Seq (Assign 12 (Var 2))
                        (Seq (Assign 2 (Var 0))
                           (Seq (Assign 0 (Var 7))
                              (Seq mc_single_mul_code
                                 (Seq (Assign 1 (Var 12))
                                    (Seq (Assign 12 (Var 2))
                                       (Seq (Load 3 10 Out)
                                          (Seq mc_div_sub_code
                                             (Seq (Assign 0 (Var 1))
                                                (Seq (Assign 1 (Var 3))
                                                   (Seq (Store 1 10)
                                                      (Seq (Assign 1 (Var 0))
                                                         (Seq (Assign 11 (Op Add [Var 11; Const 1]))
                                                            (Seq (Assign 10 (Op Add [Var 10; Const 1]))
                                                               (Seq (Delete [2; 3; 0; 4]) Continue))))))))))))))))))))
-/
def mc_div_sub_loop_code : mini :=
  (mini.Loop False [2, 3, 0, 4] (mini.If asm.Equal 9 (asm.Reg 11) (mini.Seq (mini.Assign 0 (wordLang.Var 12)) (mini.Seq (mini.Load 3 10 address.Out) (mini.Seq mc_div_sub_code (mini.Seq (mini.Assign 1 (wordLang.Var 3)) (mini.Seq (mini.Store 1 10) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [(wordLang.Var 10), (wordLang.Const 1)])) (mini.Seq (mini.Delete [2, 3, 0, 4, 12, 8, 1]) mini.Skip))))))) (mini.Seq (mini.Assign 0 (wordLang.Var 6)) (mini.Seq (mini.Load 2 11 address.In2) (mini.Seq mc_single_mul_code (mini.Seq (mini.Assign 1 (wordLang.Var 12)) (mini.Seq (mini.Assign 12 (wordLang.Var 2)) (mini.Seq (mini.Assign 2 (wordLang.Var 0)) (mini.Seq (mini.Assign 0 (wordLang.Var 7)) (mini.Seq mc_single_mul_code (mini.Seq (mini.Assign 1 (wordLang.Var 12)) (mini.Seq (mini.Assign 12 (wordLang.Var 2)) (mini.Seq (mini.Load 3 10 address.Out) (mini.Seq mc_div_sub_code (mini.Seq (mini.Assign 0 (wordLang.Var 1)) (mini.Seq (mini.Assign 1 (wordLang.Var 3)) (mini.Seq (mini.Store 1 10) (mini.Seq (mini.Assign 1 (wordLang.Var 0)) (mini.Seq (mini.Assign 11 (wordLang.Op asm.Add [(wordLang.Var 11), (wordLang.Const 1)])) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [(wordLang.Var 10), (wordLang.Const 1)])) (mini.Seq (mini.Delete [2, 3, 0, 4]) mini.Continue)))))))))))))))))))))

/- HOL4:
  mc_div_loop_code =
    Loop F [16; 6; 2; 3; 0; 4; 12; 8; 1]
      (If Equal 10 (Imm 0) (Seq (Delete [16; 6; 2; 3; 0; 4; 12; 8; 1]) Skip)
         (Seq (Assign 6 (Var 14))
            (Seq (Assign 3 (Var 15))
               (Seq (Assign 14 (Var 7))
                  (Seq (Assign 15 (Var 9))
                     (Seq (Assign 16 (Var 10))
                        (Seq (Assign 10 (Op Add [Var 10; Var 9]))
                           (Seq (Assign 10 (Op Sub [Var 10; Const 1]))
                              (Seq (Load 0 10 Out)
                                 (Seq (Assign 10 (Op Sub [Var 10; Const 1]))
                                    (Seq (Load 1 10 Out)
                                       (Seq (Assign 10 (Op Sub [Var 10; Const 1]))
                                          (Seq (Load 2 10 Out)
                                             (Seq (Assign 11 (Var 0))
                                                (Seq (Assign 10 (Var 1))
                                                   (Seq (Assign 9 (Var 2))
                                                      (Seq (Assign 7 (Var 3))
                                                         (Seq (Assign 8 (Var 6))
                                                            (Seq mc_div_guess_code
                                                               (Seq (Assign 0 (Var 6))
                                                                  (Seq (Assign 6 (Var 14))
                                                                     (Seq (Assign 9 (Var 15))
                                                                        (Seq (Assign 10 (Var 16))
                                                                           (Seq (Assign 10 (Op Sub [Var 10; Const 1]))
                                                                              (Seq (Assign 15 (Var 7))
                                                                                 (Seq (Assign 14 (Var 8))
                                                                                    (Seq (Assign 7 (Var 0))
                                                                                       (Seq mc_div_adjust_code
                                                                                          (Seq
                                                                                             (Assign 10
                                                                                                (Op Sub [Var 10; Var 9]))
                                                                                             (Seq
                                                                                                (Assign 10
                                                                                                   (Op Sub
                                                                                                      [Var 10; Const 1]))
                                                                                                (Seq
                                                                                                   (Assign 1 FALSE_CONST)
                                                                                                   (Seq (Assign 8 (Var 1))
                                                                                                      (Seq
                                                                                                         (Assign 8
                                                                                                            (Const 1))
                                                                                                         (Seq
                                                                                                            (Assign 11
                                                                                                               (Var 1))
                                                                                                            (Seq
                                                                                                               (Assign 12
                                                                                                                  (Var 1))
                                                                                                               (Seq
                                                                                                                  mc_div_sub_loop_code
                                                                                                                  (Seq
                                                                                                                     (Assign
                                                                                                                        10
                                                                                                                        (Op
                                                                                                                           Sub
                                                                                                                           [Var
                                                                                                                              10;
                                                                                                                            Const
                                                                                                                              1]))
                                                                                                                     (Seq
                                                                                                                        (Store
                                                                                                                           7
                                                                                                                           10)
                                                                                                                        (Seq
                                                                                                                           (Assign
                                                                                                                              10
                                                                                                                              (Op
                                                                                                                                 Sub
                                                                                                                                 [Var
                                                                                                                                    10;
                                                                                                                                  Var
                                                                                                                                    9]))
                                                                                                                           (Seq
                                                                                                                              (Assign
                                                                                                                                 7
                                                                                                                                 (Var
                                                                                                                                    6))
                                                                                                                              (Seq
                                                                                                                                 (Delete
                                                                                                                                    [16;
                                                                                                                                     6;
                                                                                                                                     2;
                                                                                                                                     3;
                                                                                                                                     0;
                                                                                                                                     4;
                                                                                                                                     12;
                                                                                                                                     8;
                                                                                                                                     1])
                                                                                                                                 Continue)))))))))))))))))))))))))))))))))))))))))
-/
def mc_div_loop_code : mini :=
  (mini.Loop False [16, 6, 2, 3, 0, 4, 12, 8, 1] (mini.If asm.Equal 10 (asm.Imm 0) (mini.Seq (mini.Delete [16, 6, 2, 3, 0, 4, 12, 8, 1]) mini.Skip) (mini.Seq (mini.Assign 6 (wordLang.Var 14)) (mini.Seq (mini.Assign 3 (wordLang.Var 15)) (mini.Seq (mini.Assign 14 (wordLang.Var 7)) (mini.Seq (mini.Assign 15 (wordLang.Var 9)) (mini.Seq (mini.Assign 16 (wordLang.Var 10)) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [(wordLang.Var 10), (wordLang.Var 9)])) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [(wordLang.Var 10), (wordLang.Const 1)])) (mini.Seq (mini.Load 0 10 address.Out) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [(wordLang.Var 10), (wordLang.Const 1)])) (mini.Seq (mini.Load 1 10 address.Out) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [(wordLang.Var 10), (wordLang.Const 1)])) (mini.Seq (mini.Load 2 10 address.Out) (mini.Seq (mini.Assign 11 (wordLang.Var 0)) (mini.Seq (mini.Assign 10 (wordLang.Var 1)) (mini.Seq (mini.Assign 9 (wordLang.Var 2)) (mini.Seq (mini.Assign 7 (wordLang.Var 3)) (mini.Seq (mini.Assign 8 (wordLang.Var 6)) (mini.Seq mc_div_guess_code (mini.Seq (mini.Assign 0 (wordLang.Var 6)) (mini.Seq (mini.Assign 6 (wordLang.Var 14)) (mini.Seq (mini.Assign 9 (wordLang.Var 15)) (mini.Seq (mini.Assign 10 (wordLang.Var 16)) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [(wordLang.Var 10), (wordLang.Const 1)])) (mini.Seq (mini.Assign 15 (wordLang.Var 7)) (mini.Seq (mini.Assign 14 (wordLang.Var 8)) (mini.Seq (mini.Assign 7 (wordLang.Var 0)) (mini.Seq mc_div_adjust_code (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [(wordLang.Var 10), (wordLang.Var 9)])) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [(wordLang.Var 10), (wordLang.Const 1)])) (mini.Seq (mini.Assign 1 (wordLang.Const 0)) (mini.Seq (mini.Assign 8 (wordLang.Var 1)) (mini.Seq (mini.Assign 8 (wordLang.Const 1)) (mini.Seq (mini.Assign 11 (wordLang.Var 1)) (mini.Seq (mini.Assign 12 (wordLang.Var 1)) (mini.Seq mc_div_sub_loop_code (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [(wordLang.Var 10), (wordLang.Const 1)])) (mini.Seq (mini.Store 7 10) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [(wordLang.Var 10), (wordLang.Var 9)])) (mini.Seq (mini.Assign 7 (wordLang.Var 6)) (mini.Seq (mini.Delete [16, 6, 2, 3, 0, 4, 12, 8, 1]) mini.Continue))))))))))))))))))))))))))))))))))))))))))

/- HOL4:
  mc_copy_down_code =
    Loop F [0]
      (If Equal 8 (Imm 0) (Seq (Delete [0; 11; 10; 8]) Skip)
         (Seq (Load 0 10 Out)
            (Seq (Assign 8 (Op Sub [Var 8; Const 1]))
               (Seq (Assign 10 (Op Add [Var 10; Const 1]))
                  (Seq (Store 0 11) (Seq (Assign 11 (Op Add [Var 11; Const 1])) (Seq (Delete [0]) Continue)))))))
-/
def mc_copy_down_code : mini :=
  (mini.Loop False [0] (mini.If asm.Equal 8 (asm.Imm 0) (mini.Seq (mini.Delete [0, 11, 10, 8]) mini.Skip) (mini.Seq (mini.Load 0 10 address.Out) (mini.Seq (mini.Assign 8 (wordLang.Op asm.Sub [(wordLang.Var 8), (wordLang.Const 1)])) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [(wordLang.Var 10), (wordLang.Const 1)])) (mini.Seq (mini.Store 0 11) (mini.Seq (mini.Assign 11 (wordLang.Op asm.Add [(wordLang.Var 11), (wordLang.Const 1)])) (mini.Seq (mini.Delete [0]) mini.Continue))))))))

/- HOL4:
  mc_div2_code =
    Seq (Assign 9 (Var 7))
      (Seq (Assign 2 FALSE_CONST)
         (Seq mc_simple_div1_code
            (Seq (Assign 9 (Var 11))
               (Seq (Assign 10 (Var 9))
                  (Seq (Assign 7 (Var 8))
                     (Seq mc_fix_code
                        (Seq (Assign 6 (Var 10))
                           (Seq (Assign 10 (Var 9))
                              (Seq (Assign 3 (Var 18))
                                 (Seq (Assign 8 (Var 7))
                                    (If Equal 3 (Imm 0)
                                       (Seq (Assign 11 FALSE_CONST)
                                          (Seq mc_copy_down_code
                                             (Seq (Assign 0 (Var 7)) (Seq (Delete [2; 9; 18; 11; 10; 8; 7]) Skip))))
                                       (Seq (Assign 0 (Var 9)) (Seq (Delete [2; 9; 18; 11; 10; 8; 7]) Skip)))))))))))))
-/
def mc_div2_code : mini :=
  (mini.Seq (mini.Assign 9 (wordLang.Var 7)) (mini.Seq (mini.Assign 2 (wordLang.Const 0)) (mini.Seq mc_simple_div1_code (mini.Seq (mini.Assign 9 (wordLang.Var 11)) (mini.Seq (mini.Assign 10 (wordLang.Var 9)) (mini.Seq (mini.Assign 7 (wordLang.Var 8)) (mini.Seq mc_fix_code (mini.Seq (mini.Assign 6 (wordLang.Var 10)) (mini.Seq (mini.Assign 10 (wordLang.Var 9)) (mini.Seq (mini.Assign 3 (wordLang.Var 18)) (mini.Seq (mini.Assign 8 (wordLang.Var 7)) (mini.If asm.Equal 3 (asm.Imm 0) (mini.Seq (mini.Assign 11 (wordLang.Const 0)) (mini.Seq mc_copy_down_code (mini.Seq (mini.Assign 0 (wordLang.Var 7)) (mini.Seq (mini.Delete [2, 9, 18, 11, 10, 8, 7]) mini.Skip)))) (mini.Seq (mini.Assign 0 (wordLang.Var 9)) (mini.Seq (mini.Delete [2, 9, 18, 11, 10, 8, 7]) mini.Skip))))))))))))))

/- HOL4:
  mc_div3_code =
    Seq (Assign 1 FALSE_CONST)
      (Seq (Assign 8 (Var 2))
         (Seq (Assign 10 (Var 1))
            (Seq (Assign 11 (Var 1))
               (Seq mc_mul_by_single_code
                  (Seq (Assign 1 FALSE_CONST)
                     (Seq (Store 1 10)
                        (Seq (Assign 0 FALSE_CONST)
                           (Seq (Assign 1 (Var 0))
                              (Seq (Assign 3 (Var 0))
                                 (Seq (Assign 11 (Var 0))
                                    (Seq (Assign 9 (Var 7))
                                       (Seq mc_top_two_code
                                          (Seq (Assign 7 (Var 8))
                                             (Seq (Assign 11 (Var 9))
                                                (Seq (Assign 10 (Var 19))
                                                   (Seq (Assign 10 (Op Sub [Var 10; Var 9]))
                                                      (Seq (Assign 10 (Op Add [Var 10; TRUE_CONST]))
                                                         (Seq (Assign 14 (Var 0))
                                                            (Seq (Assign 15 (Var 1))
                                                               (Seq (Assign 17 (Var 10))
                                                                  (Seq mc_div_loop_code
                                                                     (Seq (Assign 8 (Var 17))
                                                                        (Seq (Assign 11 (Var 9))
                                                                           (Seq (Assign 10 (Var 9))
                                                                              (Seq mc_div2_code
                                                                                 (Seq
                                                                                    (Delete
                                                                                       [17; 15; 14; 16; 4; 12; 1; 11; 10;
                                                                                        8; 19; 18; 9; 7; 2]) Skip))))))))))))))))))))))))))
-/
def mc_div3_code : mini :=
  (mini.Seq (mini.Assign 1 (wordLang.Const 0)) (mini.Seq (mini.Assign 8 (wordLang.Var 2)) (mini.Seq (mini.Assign 10 (wordLang.Var 1)) (mini.Seq (mini.Assign 11 (wordLang.Var 1)) (mini.Seq mc_mul_by_single_code (mini.Seq (mini.Assign 1 (wordLang.Const 0)) (mini.Seq (mini.Store 1 10) (mini.Seq (mini.Assign 0 (wordLang.Const 0)) (mini.Seq (mini.Assign 1 (wordLang.Var 0)) (mini.Seq (mini.Assign 3 (wordLang.Var 0)) (mini.Seq (mini.Assign 11 (wordLang.Var 0)) (mini.Seq (mini.Assign 9 (wordLang.Var 7)) (mini.Seq mc_top_two_code (mini.Seq (mini.Assign 7 (wordLang.Var 8)) (mini.Seq (mini.Assign 11 (wordLang.Var 9)) (mini.Seq (mini.Assign 10 (wordLang.Var 19)) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [(wordLang.Var 10), (wordLang.Var 9)])) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [(wordLang.Var 10), (wordLang.Const 2)])) (mini.Seq (mini.Assign 14 (wordLang.Var 0)) (mini.Seq (mini.Assign 15 (wordLang.Var 1)) (mini.Seq (mini.Assign 17 (wordLang.Var 10)) (mini.Seq mc_div_loop_code (mini.Seq (mini.Assign 8 (wordLang.Var 17)) (mini.Seq (mini.Assign 11 (wordLang.Var 9)) (mini.Seq (mini.Assign 10 (wordLang.Var 9)) (mini.Seq mc_div2_code (mini.Seq (mini.Delete [17, 15, 14, 16, 4, 12, 1, 11, 10, 8, 19, 18, 9, 7, 2]) mini.Skip)))))))))))))))))))))))))))

/- HOL4:
  mc_div_code =
    If Lower 0 (Reg 1) (Seq mc_div0_code (Seq (Delete [17; 15; 14; 16; 4; 12; 11; 10; 8; 19; 18; 9; 7; 2; 1]) Skip))
      (If Equal 1 (Imm 1) (Seq mc_div1_code (Seq (Delete [17; 15; 14; 16; 4; 12; 11; 10; 8; 19; 18; 9; 7; 2; 1]) Skip))
         (Seq (Assign 18 (Var 3))
            (Seq (Assign 19 (Var 0))
               (Seq (Assign 7 (Var 1))
                  (Seq (Assign 9 (Var 0))
                     (Seq (Assign 10 (Var 1))
                        (Seq (Assign 10 (Op Sub [Var 10; Const 1]))
                           (Seq (Load 1 10 In2)
                              (Seq (Assign 2 (Const 1))
                                 (Seq mc_calc_d_code
                                    (Seq mc_div3_code
                                       (Seq (Delete [17; 15; 14; 16; 4; 12; 11; 10; 8; 19; 18; 9; 7; 2; 1]) Skip))))))))))))
-/
def mc_div_code : mini :=
  (mini.If asm.Lower 0 (asm.Reg 1) (mini.Seq mc_div0_code (mini.Seq (mini.Delete [17, 15, 14, 16, 4, 12, 11, 10, 8, 19, 18, 9, 7, 2, 1]) mini.Skip)) (mini.If asm.Equal 1 (asm.Imm 1) (mini.Seq mc_div1_code (mini.Seq (mini.Delete [17, 15, 14, 16, 4, 12, 11, 10, 8, 19, 18, 9, 7, 2, 1]) mini.Skip)) (mini.Seq (mini.Assign 18 (wordLang.Var 3)) (mini.Seq (mini.Assign 19 (wordLang.Var 0)) (mini.Seq (mini.Assign 7 (wordLang.Var 1)) (mini.Seq (mini.Assign 9 (wordLang.Var 0)) (mini.Seq (mini.Assign 10 (wordLang.Var 1)) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [(wordLang.Var 10), (wordLang.Const 1)])) (mini.Seq (mini.Load 1 10 address.In2) (mini.Seq (mini.Assign 2 (wordLang.Const 1)) (mini.Seq mc_calc_d_code (mini.Seq mc_div3_code (mini.Seq (mini.Delete [17, 15, 14, 16, 4, 12, 11, 10, 8, 19, 18, 9, 7, 2, 1]) mini.Skip)))))))))))))

/- HOL4:
  mc_add1_code =
    Loop F [0]
      (If Equal 10 (Reg 11)
         (Seq (Assign 0 (Const 1))
            (Seq (Store 0 10) (Seq (Assign 11 (Op Add [Var 11; Const 1])) (Seq (Delete [0; 10; 2]) Skip))))
         (Seq (Load 0 10 Out)
            (If Equal 0 (Reg 2)
               (Seq (Assign 0 FALSE_CONST)
                  (Seq (Store 0 10) (Seq (Assign 10 (Op Add [Var 10; Const 1])) (Seq (Delete [0]) Continue))))
               (Seq (Assign 0 (Op Add [Var 0; Const 1])) (Seq (Store 0 10) (Seq (Delete [0; 10; 2]) Skip))))))
-/
def mc_add1_code : mini :=
  (mini.Loop False [0] (mini.If asm.Equal 10 (asm.Reg 11) (mini.Seq (mini.Assign 0 (wordLang.Const 1)) (mini.Seq (mini.Store 0 10) (mini.Seq (mini.Assign 11 (wordLang.Op asm.Add [(wordLang.Var 11), (wordLang.Const 1)])) (mini.Seq (mini.Delete [0, 10, 2]) mini.Skip)))) (mini.Seq (mini.Load 0 10 address.Out) (mini.If asm.Equal 0 (asm.Reg 2) (mini.Seq (mini.Assign 0 (wordLang.Const 0)) (mini.Seq (mini.Store 0 10) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [(wordLang.Var 10), (wordLang.Const 1)])) (mini.Seq (mini.Delete [0]) mini.Continue)))) (mini.Seq (mini.Assign 0 (wordLang.Op asm.Add [(wordLang.Var 0), (wordLang.Const 1)])) (mini.Seq (mini.Store 0 10) (mini.Seq (mini.Delete [0, 10, 2]) mini.Skip)))))))

/- HOL4:
  mc_add1_call_code =
    If Equal 2 (Imm 0) (Seq (Delete [0; 10; 6; 2]) Skip)
      (If Equal 6 (Imm 0) (Seq (Delete [0; 10; 6; 2]) Skip)
         (Seq (Assign 2 FALSE_CONST)
            (Seq (Assign 10 (Var 2))
               (Seq (Assign 2 (Op Xor [Var 2; Op Sub [FALSE_CONST; Const 1]]))
                  (Seq mc_add1_code (Seq (Delete [0; 10; 6; 2]) Skip))))))
-/
def mc_add1_call_code : mini :=
  (mini.If asm.Equal 2 (asm.Imm 0) (mini.Seq (mini.Delete [0, 10, 6, 2]) mini.Skip) (mini.If asm.Equal 6 (asm.Imm 0) (mini.Seq (mini.Delete [0, 10, 6, 2]) mini.Skip) (mini.Seq (mini.Assign 2 (wordLang.Const 0)) (mini.Seq (mini.Assign 10 (wordLang.Var 2)) (mini.Seq (mini.Assign 2 (wordLang.Op asm.Xor [(wordLang.Var 2), (wordLang.Op asm.Sub [(wordLang.Const 0), (wordLang.Const 1)])])) (mini.Seq mc_add1_code (mini.Seq (mini.Delete [0, 10, 6, 2]) mini.Skip)))))))

/- HOL4:
  mc_div_sub_aux1_code =
    Loop F []
      (If Equal 1 (Imm 1) (Seq (Assign 1 FALSE_CONST) Skip)
         (Seq (Assign 1 (Op Sub [Var 1; Const 1]))
            (Seq (Load 8 10 In2)
               (Seq (Load 9 10 Out)
                  (Seq (Sub 8 4 8 (Reg 9) (Reg 4))
                     (Seq (Store 8 10) (Seq (Assign 10 (Op Add [Var 10; Const 1])) Continue)))))))
-/
def mc_div_sub_aux1_code : mini :=
  (mini.Loop False [] (mini.If asm.Equal 1 (asm.Imm 1) (mini.Seq (mini.Assign 1 (wordLang.Const 0)) mini.Skip) (mini.Seq (mini.Assign 1 (wordLang.Op asm.Sub [(wordLang.Var 1), (wordLang.Const 1)])) (mini.Seq (mini.Load 8 10 address.In2) (mini.Seq (mini.Load 9 10 address.Out) (mini.Seq (mini.Sub 8 4 8 (asm.Reg 9) (asm.Reg 4)) (mini.Seq (mini.Store 8 10) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [(wordLang.Var 10), (wordLang.Const 1)])) mini.Continue))))))))

/- HOL4:
  mc_div_sub_aux_code =
    Seq (Assign 10 FALSE_CONST)
      (Seq (Assign 1 (Op Add [Var 1; Const 1])) (Seq (Assign 4 (Const 1)) (Seq mc_div_sub_aux1_code Skip)))
-/
def mc_div_sub_aux_code : mini :=
  (mini.Seq (mini.Assign 10 (wordLang.Const 0)) (mini.Seq (mini.Assign 1 (wordLang.Op asm.Add [(wordLang.Var 1), (wordLang.Const 1)])) (mini.Seq (mini.Assign 4 (wordLang.Const 1)) (mini.Seq mc_div_sub_aux1_code mini.Skip))))

/- HOL4:
  mc_div_sub1_code = Seq mc_div_sub_aux_code (Seq (Delete [4]) Skip)
-/
def mc_div_sub1_code : mini :=
  (mini.Seq mc_div_sub_aux_code (mini.Seq (mini.Delete [4]) mini.Skip))

/- HOL4:
  mc_div_sub_call_code =
    If Equal 2 (Imm 0) (Seq (Delete [10; 3; 9; 8; 4; 2; 1]) Skip)
      (If Equal 6 (Imm 0) (Seq (Delete [10; 3; 9; 8; 4; 2; 1]) Skip)
         (Seq (Assign 8 (Var 6))
            (Seq (Assign 9 (Var 6))
               (Seq (Assign 3 (Var 1))
                  (Seq mc_div_sub1_code
                     (Seq (Assign 10 (Var 3))
                        (Seq mc_fix_code (Seq (Assign 6 (Var 10)) (Seq (Delete [10; 3; 9; 8; 4; 2; 1]) Skip)))))))))
-/
def mc_div_sub_call_code : mini :=
  (mini.If asm.Equal 2 (asm.Imm 0) (mini.Seq (mini.Delete [10, 3, 9, 8, 4, 2, 1]) mini.Skip) (mini.If asm.Equal 6 (asm.Imm 0) (mini.Seq (mini.Delete [10, 3, 9, 8, 4, 2, 1]) mini.Skip) (mini.Seq (mini.Assign 8 (wordLang.Var 6)) (mini.Seq (mini.Assign 9 (wordLang.Var 6)) (mini.Seq (mini.Assign 3 (wordLang.Var 1)) (mini.Seq mc_div_sub1_code (mini.Seq (mini.Assign 10 (wordLang.Var 3)) (mini.Seq mc_fix_code (mini.Seq (mini.Assign 6 (wordLang.Var 10)) (mini.Seq (mini.Delete [10, 3, 9, 8, 4, 2, 1]) mini.Skip))))))))))

/- HOL4:
  mc_idiv_mod_header_code =
    If Equal 6 (Imm 0) (Seq (Delete [11]) Skip)
      (Seq (Assign 6 (ShiftN Lsl (Var 6) 1))
         (If Test 11 (Imm 1) (Seq (Delete [11]) Skip) (Seq (Assign 6 (Op Add [Var 6; Const 1])) (Seq (Delete [11]) Skip))))
-/
def mc_idiv_mod_header_code : mini :=
  (mini.If asm.Equal 6 (asm.Imm 0) (mini.Seq (mini.Delete [11]) mini.Skip) (mini.Seq (mini.Assign 6 (wordLang.ShiftN ast.Lsl (wordLang.Var 6) 1)) (mini.If asm.Test 11 (asm.Imm 1) (mini.Seq (mini.Delete [11]) mini.Skip) (mini.Seq (mini.Assign 6 (wordLang.Op asm.Add [(wordLang.Var 6), (wordLang.Const 1)])) (mini.Seq (mini.Delete [11]) mini.Skip)))))

/- HOL4:
  mc_idiv0_code =
    If Equal 3 (Imm 0)
      (Seq (Assign 10 (Var 0))
         (Seq (Assign 8 (Var 10))
            (Seq mc_fix_code
               (Seq (Assign 11 (Var 10))
                  (Seq (Assign 2 (Var 20))
                     (Seq (Assign 3 (Var 2))
                        (Seq mc_add1_call_code
                           (If Equal 11 (Imm 0) (Seq (Delete [10; 9; 8; 4; 2; 1; 20; 6; 3; 0]) Skip)
                              (Seq (Assign 11 (ShiftN Lsl (Var 11) 1))
                                 (Seq (Assign 11 (Op Add [Var 11; Var 3]))
                                    (Seq (Delete [10; 9; 8; 4; 2; 1; 20; 6; 3; 0]) Skip)))))))))))
      (Seq (Assign 2 (Var 20))
         (Seq (Assign 1 (Var 11))
            (Seq (Assign 1 (ShiftN Lsr (Var 1) 1))
               (Seq mc_div_sub_call_code
                  (Seq mc_idiv_mod_header_code
                     (Seq (Assign 11 (Var 6)) (Seq (Delete [10; 9; 8; 4; 2; 1; 20; 6; 3; 0]) Skip)))))))
-/
def mc_idiv0_code : mini :=
  (mini.If asm.Equal 3 (asm.Imm 0) (mini.Seq (mini.Assign 10 (wordLang.Var 0)) (mini.Seq (mini.Assign 8 (wordLang.Var 10)) (mini.Seq mc_fix_code (mini.Seq (mini.Assign 11 (wordLang.Var 10)) (mini.Seq (mini.Assign 2 (wordLang.Var 20)) (mini.Seq (mini.Assign 3 (wordLang.Var 2)) (mini.Seq mc_add1_call_code (mini.If asm.Equal 11 (asm.Imm 0) (mini.Seq (mini.Delete [10, 9, 8, 4, 2, 1, 20, 6, 3, 0]) mini.Skip) (mini.Seq (mini.Assign 11 (wordLang.ShiftN ast.Lsl (wordLang.Var 11) 1)) (mini.Seq (mini.Assign 11 (wordLang.Op asm.Add [(wordLang.Var 11), (wordLang.Var 3)])) (mini.Seq (mini.Delete [10, 9, 8, 4, 2, 1, 20, 6, 3, 0]) mini.Skip))))))))))) (mini.Seq (mini.Assign 2 (wordLang.Var 20)) (mini.Seq (mini.Assign 1 (wordLang.Var 11)) (mini.Seq (mini.Assign 1 (wordLang.ShiftN ast.Lsr (wordLang.Var 1) 1)) (mini.Seq mc_div_sub_call_code (mini.Seq mc_idiv_mod_header_code (mini.Seq (mini.Assign 11 (wordLang.Var 6)) (mini.Seq (mini.Delete [10, 9, 8, 4, 2, 1, 20, 6, 3, 0]) mini.Skip))))))))

/- HOL4:
  mc_idiv_code =
    Seq (Assign 0 (ShiftN Lsr (Var 10) 1))
      (Seq (Assign 1 (ShiftN Lsr (Var 11) 1))
         (Seq (Assign 10 (Op Xor [Var 10; Var 11]))
            (Seq (Assign 10 (Op And [Var 10; Const 1]))
               (Seq (Assign 20 (Var 10))
                  (Seq (Assign 21 (Var 11))
                     (Seq mc_div_code
                        (Seq (Assign 11 (Var 21))
                           (Seq mc_idiv0_code
                              (Seq (Delete [21; 17; 15; 14; 16; 12; 19; 18; 7; 9; 8; 4; 2; 1; 20; 6; 0; 10; 3]) Skip)))))))))
-/
def mc_idiv_code : mini :=
  (mini.Seq (mini.Assign 0 (wordLang.ShiftN ast.Lsr (wordLang.Var 10) 1)) (mini.Seq (mini.Assign 1 (wordLang.ShiftN ast.Lsr (wordLang.Var 11) 1)) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Xor [(wordLang.Var 10), (wordLang.Var 11)])) (mini.Seq (mini.Assign 10 (wordLang.Op asm.And [(wordLang.Var 10), (wordLang.Const 1)])) (mini.Seq (mini.Assign 20 (wordLang.Var 10)) (mini.Seq (mini.Assign 21 (wordLang.Var 11)) (mini.Seq mc_div_code (mini.Seq (mini.Assign 11 (wordLang.Var 21)) (mini.Seq mc_idiv0_code (mini.Seq (mini.Delete [21, 17, 15, 14, 16, 12, 19, 18, 7, 9, 8, 4, 2, 1, 20, 6, 0, 10, 3]) mini.Skip))))))))))

/- HOL4:
  mc_iop_code =
    If Lower 3 (Imm 2)
      (Seq mc_isub_flip_code
         (Seq (Assign 2 (Var 1))
            (Seq (Assign 1 (Var 0))
               (Seq mc_iadd_code
                  (Seq (Delete [21; 17; 15; 14; 16; 19; 18; 20; 6; 13; 4; 11; 8; 12; 9; 7; 2; 3; 1; 0]) Skip)))))
      (If Equal 3 (Imm 4)
         (Seq (Assign 2 (Var 1))
            (Seq (Assign 1 (Var 0))
               (Seq mc_imul_code
                  (Seq (Delete [21; 17; 15; 14; 16; 19; 18; 20; 6; 13; 4; 11; 8; 12; 9; 7; 2; 3; 1; 0]) Skip))))
         (Seq (Assign 3 (Op Sub [Var 3; Const 5]))
            (Seq (Assign 10 (Var 0))
               (Seq (Assign 11 (Var 1))
                  (Seq mc_idiv_code
                     (Seq (Assign 10 (Var 11))
                        (Seq (Delete [21; 17; 15; 14; 16; 19; 18; 20; 6; 13; 4; 11; 8; 12; 9; 7; 2; 3; 1; 0]) Skip)))))))
-/
def mc_iop_code : mini :=
  (mini.If asm.Lower 3 (asm.Imm 2) (mini.Seq mc_isub_flip_code (mini.Seq (mini.Assign 2 (wordLang.Var 1)) (mini.Seq (mini.Assign 1 (wordLang.Var 0)) (mini.Seq mc_iadd_code (mini.Seq (mini.Delete [21, 17, 15, 14, 16, 19, 18, 20, 6, 13, 4, 11, 8, 12, 9, 7, 2, 3, 1, 0]) mini.Skip))))) (mini.If asm.Equal 3 (asm.Imm 4) (mini.Seq (mini.Assign 2 (wordLang.Var 1)) (mini.Seq (mini.Assign 1 (wordLang.Var 0)) (mini.Seq mc_imul_code (mini.Seq (mini.Delete [21, 17, 15, 14, 16, 19, 18, 20, 6, 13, 4, 11, 8, 12, 9, 7, 2, 3, 1, 0]) mini.Skip)))) (mini.Seq (mini.Assign 3 (wordLang.Op asm.Sub [(wordLang.Var 3), (wordLang.Const 5)])) (mini.Seq (mini.Assign 10 (wordLang.Var 0)) (mini.Seq (mini.Assign 11 (wordLang.Var 1)) (mini.Seq mc_idiv_code (mini.Seq (mini.Assign 10 (wordLang.Var 11)) (mini.Seq (mini.Delete [21, 17, 15, 14, 16, 19, 18, 20, 6, 13, 4, 11, 8, 12, 9, 7, 2, 3, 1, 0]) mini.Skip))))))))

/- HOL4:
  generated_bignum_stubs bits n =
    let (x1,_,_,(_,cs)) = compile bits n 2 1 (n+1,[]) mc_iop_code in
      (n,1n,Seq x1 (Return 0 [0])) :: MAP (\(x,y,z). (y,1,Seq z (Return 0 [0]))) cs
-/
def generated_bignum_stubs (bits n : Nat) : List (Nat × Nat × wordLang.prog) :=
  let (x1, _, _, (_, cs)) := compile bits n 2 1 (n + 1, []) mc_iop_code
  (n, 1, .Seq x1 (.Return 0 [0])) ::
    MAP (fun (_, y, z) => (y, 1, wordLang.Seq z (.Return 0 [0]))) cs

end word_bignum
namespace word_bignum
/- HOL4:
mc_iop_code =
  If Lower 3 (Imm 2)
    (Seq mc_isub_flip_code
       (Seq (Assign 2 (Var 1))
          (Seq (Assign 1 (Var 0))
             (Seq mc_iadd_code
                (Seq (Delete [21; 17; 15; 14; 16; 19; 18; 20; 6; 13; 4; 11; 8; 12; 9; 7; 2; 3; 1; 0]) Skip)))))
    (If Equal 3 (Imm 4)
       (Seq (Assign 2 (Var 1))
          (Seq (Assign 1 (Var 0))
             (Seq mc_imul_code
                (Seq (Delete [21; 17; 15; 14; 16; 19; 18; 20; 6; 13; 4; 11; 8; 12; 9; 7; 2; 3; 1; 0]) Skip))))
       (Seq (Assign 3 (Op Sub [Var 3; Const 5]))
          (Seq (Assign 10 (Var 0))
             (Seq (Assign 11 (Var 1))
                (Seq mc_idiv_code
                   (Seq (Assign 10 (Var 11))
                      (Seq (Delete [21; 17; 15; 14; 16; 19; 18; 20; 6; 13; 4; 11; 8; 12; 9; 7; 2; 3; 1; 0]) Skip))))))) ∧
  mc_isub_flip_code = If Equal 3 (Imm 0) Skip (Seq (Assign 1 (Op Xor [Var 1; Const 1])) Skip) ∧
  mc_imul_code =
  Seq (Assign 10 FALSE_CONST)
    (If Equal 1 (Imm 0) (Seq (Delete [13; 0; 3; 4; 11; 8; 12; 9; 7; 2; 1]) Skip)
       (If Equal 2 (Imm 0) (Seq (Delete [13; 0; 3; 4; 11; 8; 12; 9; 7; 2; 1]) Skip)
          (Seq (Assign 0 FALSE_CONST)
             (Seq (Assign 10 (Var 2))
                (Seq (Assign 10 (ShiftN Lsr (Var 10) 1))
                   (Seq mc_mul_zero_code
                      (Seq (Assign 10 (Var 1))
                         (Seq (Assign 10 (Op And [Var 10; Const 1]))
                            (Seq (Assign 11 (Var 2))
                               (Seq (Assign 11 (Op And [Var 11; Const 1]))
                                  (Seq mc_imul1_code
                                     (Seq (Assign 7 (Var 1))
                                        (Seq (Assign 7 (ShiftN Lsr (Var 7) 1))
                                           (Seq (Assign 9 (Var 2))
                                              (Seq (Assign 9 (ShiftN Lsr (Var 9) 1))
                                                 (Seq (Assign 10 FALSE_CONST)
                                                    (Seq (Assign 12 FALSE_CONST)
                                                       (Seq mc_mul_code
                                                          (Seq (Assign 8 FALSE_CONST)
                                                             (Seq mc_fix_code
                                                                (Seq (Assign 10 (ShiftN Lsl (Var 10) 1))
                                                                   (Seq (Assign 10 (Op Add [Var 10; Var 13]))
                                                                      (Seq (Delete [13; 0; 3; 4; 11; 8; 12; 9; 7; 2; 1])
                                                                         Skip))))))))))))))))))))))) ∧
  mc_mul_code =
  Loop F [1; 0; 2; 3; 4; 11; 8]
    (If Equal 7 (Imm 0) (Seq (Assign 10 (Op Add [Var 10; Var 9])) (Seq (Delete [1; 0; 2; 3; 4; 11; 8; 12; 9; 7]) Skip))
       (Seq (Assign 7 (Op Sub [Var 7; Const 1]))
          (Seq (Load 8 12 In1)
             (Seq (Assign 12 (Op Add [Var 12; Const 1]))
                (Seq (Assign 11 FALSE_CONST)
                   (Seq (Assign 1 (Var 11))
                      (Seq mc_mul_pass_code
                         (Seq (Assign 10 (Op Sub [Var 10; Var 9])) (Seq (Delete [1; 0; 2; 3; 4; 11; 8]) Continue))))))))) ∧
  mc_mul_pass_code =
  Loop F [0; 2; 3; 4]
    (If Equal 9 (Reg 11)
       (Seq (Store 1 10) (Seq (Assign 10 (Op Add [Var 10; Const 1])) (Seq (Delete [0; 2; 3; 4; 11; 8]) Skip)))
       (Seq (Load 3 10 Out)
          (Seq (Load 2 11 In2)
             (Seq (Assign 0 (Var 8))
                (Seq mc_single_mul_add_code
                   (Seq (Store 0 10)
                      (Seq (Assign 1 (Var 2))
                         (Seq (Assign 10 (Op Add [Var 10; Const 1]))
                            (Seq (Assign 11 (Op Add [Var 11; Const 1])) (Seq (Delete [0; 2; 3; 4]) Continue)))))))))) ∧
  mc_imul1_code = If Equal 10 (Reg 11) (Seq (Assign 13 FALSE_CONST) Skip) (Seq (Assign 13 (Const 1)) Skip) ∧
  mc_iadd_code =
  Seq (Assign 10 (Var 1))
    (Seq (Assign 10 (Op And [Var 10; Const 1]))
       (Seq (Assign 11 (Var 2))
          (Seq (Assign 11 (Op And [Var 11; Const 1]))
             (If Equal 10 (Reg 11)
                (Seq (Assign 1 (ShiftN Lsr (Var 1) 1))
                   (Seq (Assign 2 (ShiftN Lsr (Var 2) 1))
                      (Seq mc_iadd1_code
                         (Seq (Assign 8 FALSE_CONST)
                            (Seq (Assign 9 (Var 8))
                               (Seq (Assign 10 (Var 8))
                                  (Seq mc_add_code
                                     (Seq mc_iadd3_code
                                        (Seq (Assign 10 (ShiftN Lsl (Var 10) 1))
                                           (Seq (Assign 10 (Op Add [Var 10; Var 11]))
                                              (Seq (Delete [12; 9; 11; 0; 8; 3; 2; 1]) Skip)))))))))))
                (Seq (Assign 12 (Var 10))
                   (Seq (Assign 10 (Var 1))
                      (Seq (Assign 10 (ShiftN Lsr (Var 10) 1))
                         (Seq (Assign 11 (Var 2))
                            (Seq (Assign 11 (ShiftN Lsr (Var 11) 1))
                               (Seq mc_compare_code
                                  (If Equal 10 (Imm 0) (Seq (Delete [12; 9; 11; 0; 8; 3; 2; 1]) Skip)
                                     (Seq mc_iadd2_code
                                        (Seq (Assign 8 FALSE_CONST)
                                           (Seq (Assign 9 (Var 8))
                                              (Seq (Assign 10 (Var 8))
                                                 (Seq (Assign 1 (ShiftN Lsr (Var 1) 1))
                                                    (Seq (Assign 2 (ShiftN Lsr (Var 2) 1))
                                                       (Seq mc_sub_code
                                                          (Seq mc_iadd3_code
                                                             (Seq (Assign 10 (ShiftN Lsl (Var 10) 1))
                                                                (Seq (Assign 10 (Op Add [Var 10; Var 12]))
                                                                   (Seq (Delete [12; 9; 11; 0; 8; 3; 2; 1]) Skip)))))))))))))))))))))) ∧
  mc_sub_code = Seq (Assign 2 (Op Sub [Var 2; Var 1])) (Seq mc_sub_loop_code (Seq mc_fix_code (Seq (Delete [3]) Skip))) ∧
  mc_sub_loop_code =
  Seq (Assign 1 (Op Add [Var 1; Const 1]))
    (Seq (Assign 2 (Op Add [Var 2; Const 1]))
       (Seq (Assign 3 (Const 1))
          (Seq (Assign 8 (Op Sub [Var 8; FALSE_CONST]))
             (Seq mc_sub_loop1_code
                (Seq (Assign 1 (Var 2)) (Seq (Assign 9 FALSE_CONST) (Seq mc_sub_loop2_code (Seq (Delete [3]) Skip)))))))) ∧
  mc_sub_loop2_code =
  Loop F []
    (If Equal 1 (Imm 1) (Seq (Assign 1 FALSE_CONST) Skip)
       (Seq (Assign 1 (Op Sub [Var 1; Const 1]))
          (Seq (Load 8 10 In1)
             (Seq (Sub 8 3 8 (Reg 9) (Reg 3)) (Seq (Store 8 10) (Seq (Assign 10 (Op Add [Var 10; Const 1])) Continue)))))) ∧
  mc_sub_loop1_code =
  Loop F []
    (If Equal 1 (Imm 1) (Seq (Assign 1 FALSE_CONST) Skip)
       (Seq (Assign 1 (Op Sub [Var 1; Const 1]))
          (Seq (Load 8 10 In1)
             (Seq (Load 9 10 In2)
                (Seq (Sub 8 3 8 (Reg 9) (Reg 3))
                   (Seq (Store 8 10) (Seq (Assign 10 (Op Add [Var 10; Const 1])) Continue))))))) ∧
  mc_iadd2_code =
  Seq (Assign 0 FALSE_CONST)
    (If Equal 10 (Imm 1)
       (Seq Swap (Seq (Assign 12 (Op Xor [Var 12; Const 1])) (Seq (Assign 0 (Const 1)) (Seq (Delete [8; 10]) Skip))))
       (Seq (Assign 8 (Var 1)) (Seq (Assign 1 (Var 2)) (Seq (Assign 2 (Var 8)) (Seq (Delete [8; 10]) Skip))))) ∧
  mc_iadd3_code = If Equal 0 (Imm 0) (Seq (Delete [0]) Skip) (Seq Swap (Seq (Delete [0]) Skip)) ∧
  mc_add_code = Seq (Assign 2 (Op Sub [Var 2; Var 1])) (Seq mc_add_loop_code (Seq (Delete [3]) Skip)) ∧
  mc_add_loop_code =
  Seq (Assign 1 (Op Add [Var 1; Const 1]))
    (Seq (Assign 2 (Op Add [Var 2; Const 1]))
       (Seq (Assign 3 FALSE_CONST)
          (Seq mc_add_loop1_code
             (Seq (Assign 1 (Var 2))
                (Seq (Assign 9 FALSE_CONST)
                   (Seq mc_add_loop2_code
                      (If Equal 3 (Imm 0) (Seq (Delete [3]) Skip)
                         (Seq (Assign 8 (Const 1))
                            (Seq (Store 8 10) (Seq (Assign 10 (Op Add [Var 10; Const 1])) (Seq (Delete [3]) Skip))))))))))) ∧
  mc_add_loop2_code =
  Loop F []
    (If Equal 1 (Imm 1) (Seq (Assign 1 FALSE_CONST) Skip)
       (Seq (Assign 1 (Op Sub [Var 1; Const 1]))
          (Seq (Load 8 10 In1)
             (Seq (Add 8 3 8 (Reg 9) (Reg 3)) (Seq (Store 8 10) (Seq (Assign 10 (Op Add [Var 10; Const 1])) Continue)))))) ∧
  mc_add_loop1_code =
  Loop F []
    (If Equal 1 (Imm 1) (Seq (Assign 1 FALSE_CONST) Skip)
       (Seq (Assign 1 (Op Sub [Var 1; Const 1]))
          (Seq (Load 8 10 In1)
             (Seq (Load 9 10 In2)
                (Seq (Add 8 3 8 (Reg 9) (Reg 3))
                   (Seq (Store 8 10) (Seq (Assign 10 (Op Add [Var 10; Const 1])) Continue))))))) ∧
  mc_iadd1_code =
  Seq (Assign 0 FALSE_CONST)
    (If Lower 1 (Reg 2) (Seq Swap (Seq (Assign 0 (Const 1)) (Seq (Delete [8]) Skip)))
       (Seq (Assign 8 (Var 1)) (Seq (Assign 1 (Var 2)) (Seq (Assign 2 (Var 8)) (Seq (Delete [8]) Skip))))) ∧
  mc_idiv_code =
  Seq (Assign 0 (ShiftN Lsr (Var 10) 1))
    (Seq (Assign 1 (ShiftN Lsr (Var 11) 1))
       (Seq (Assign 10 (Op Xor [Var 10; Var 11]))
          (Seq (Assign 10 (Op And [Var 10; Const 1]))
             (Seq (Assign 20 (Var 10))
                (Seq (Assign 21 (Var 11))
                   (Seq mc_div_code
                      (Seq (Assign 11 (Var 21))
                         (Seq mc_idiv0_code
                            (Seq (Delete [21; 17; 15; 14; 16; 12; 19; 18; 7; 9; 8; 4; 2; 1; 20; 6; 0; 10; 3]) Skip))))))))) ∧
  mc_idiv0_code =
  If Equal 3 (Imm 0)
    (Seq (Assign 10 (Var 0))
       (Seq (Assign 8 (Var 10))
          (Seq mc_fix_code
             (Seq (Assign 11 (Var 10))
                (Seq (Assign 2 (Var 20))
                   (Seq (Assign 3 (Var 2))
                      (Seq mc_add1_call_code
                         (If Equal 11 (Imm 0) (Seq (Delete [10; 9; 8; 4; 2; 1; 20; 6; 3; 0]) Skip)
                            (Seq (Assign 11 (ShiftN Lsl (Var 11) 1))
                               (Seq (Assign 11 (Op Add [Var 11; Var 3]))
                                  (Seq (Delete [10; 9; 8; 4; 2; 1; 20; 6; 3; 0]) Skip)))))))))))
    (Seq (Assign 2 (Var 20))
       (Seq (Assign 1 (Var 11))
          (Seq (Assign 1 (ShiftN Lsr (Var 1) 1))
             (Seq mc_div_sub_call_code
                (Seq mc_idiv_mod_header_code
                   (Seq (Assign 11 (Var 6)) (Seq (Delete [10; 9; 8; 4; 2; 1; 20; 6; 3; 0]) Skip))))))) ∧
  mc_idiv_mod_header_code =
  If Equal 6 (Imm 0) (Seq (Delete [11]) Skip)
    (Seq (Assign 6 (ShiftN Lsl (Var 6) 1))
       (If Test 11 (Imm 1) (Seq (Delete [11]) Skip) (Seq (Assign 6 (Op Add [Var 6; Const 1])) (Seq (Delete [11]) Skip)))) ∧
  mc_div_sub_call_code =
  If Equal 2 (Imm 0) (Seq (Delete [10; 3; 9; 8; 4; 2; 1]) Skip)
    (If Equal 6 (Imm 0) (Seq (Delete [10; 3; 9; 8; 4; 2; 1]) Skip)
       (Seq (Assign 8 (Var 6))
          (Seq (Assign 9 (Var 6))
             (Seq (Assign 3 (Var 1))
                (Seq mc_div_sub1_code
                   (Seq (Assign 10 (Var 3))
                      (Seq mc_fix_code (Seq (Assign 6 (Var 10)) (Seq (Delete [10; 3; 9; 8; 4; 2; 1]) Skip))))))))) ∧
  mc_div_sub1_code = Seq mc_div_sub_aux_code (Seq (Delete [4]) Skip) ∧
  mc_div_sub_aux_code =
  Seq (Assign 10 FALSE_CONST)
    (Seq (Assign 1 (Op Add [Var 1; Const 1])) (Seq (Assign 4 (Const 1)) (Seq mc_div_sub_aux1_code Skip))) ∧
  mc_div_sub_aux1_code =
  Loop F []
    (If Equal 1 (Imm 1) (Seq (Assign 1 FALSE_CONST) Skip)
       (Seq (Assign 1 (Op Sub [Var 1; Const 1]))
          (Seq (Load 8 10 In2)
             (Seq (Load 9 10 Out)
                (Seq (Sub 8 4 8 (Reg 9) (Reg 4))
                   (Seq (Store 8 10) (Seq (Assign 10 (Op Add [Var 10; Const 1])) Continue))))))) ∧
  mc_add1_call_code =
  If Equal 2 (Imm 0) (Seq (Delete [0; 10; 6; 2]) Skip)
    (If Equal 6 (Imm 0) (Seq (Delete [0; 10; 6; 2]) Skip)
       (Seq (Assign 2 FALSE_CONST)
          (Seq (Assign 10 (Var 2))
             (Seq (Assign 2 (Op Xor [Var 2; Op Sub [FALSE_CONST; Const 1]]))
                (Seq mc_add1_code (Seq (Delete [0; 10; 6; 2]) Skip)))))) ∧
  mc_add1_code =
  Loop F [0]
    (If Equal 10 (Reg 11)
       (Seq (Assign 0 (Const 1))
          (Seq (Store 0 10) (Seq (Assign 11 (Op Add [Var 11; Const 1])) (Seq (Delete [0; 10; 2]) Skip))))
       (Seq (Load 0 10 Out)
          (If Equal 0 (Reg 2)
             (Seq (Assign 0 FALSE_CONST)
                (Seq (Store 0 10) (Seq (Assign 10 (Op Add [Var 10; Const 1])) (Seq (Delete [0]) Continue))))
             (Seq (Assign 0 (Op Add [Var 0; Const 1])) (Seq (Store 0 10) (Seq (Delete [0; 10; 2]) Skip)))))) ∧
  mc_div_code =
  If Lower 0 (Reg 1) (Seq mc_div0_code (Seq (Delete [17; 15; 14; 16; 4; 12; 11; 10; 8; 19; 18; 9; 7; 2; 1]) Skip))
    (If Equal 1 (Imm 1) (Seq mc_div1_code (Seq (Delete [17; 15; 14; 16; 4; 12; 11; 10; 8; 19; 18; 9; 7; 2; 1]) Skip))
       (Seq (Assign 18 (Var 3))
          (Seq (Assign 19 (Var 0))
             (Seq (Assign 7 (Var 1))
                (Seq (Assign 9 (Var 0))
                   (Seq (Assign 10 (Var 1))
                      (Seq (Assign 10 (Op Sub [Var 10; Const 1]))
                         (Seq (Load 1 10 In2)
                            (Seq (Assign 2 (Const 1))
                               (Seq mc_calc_d_code
                                  (Seq mc_div3_code
                                     (Seq (Delete [17; 15; 14; 16; 4; 12; 11; 10; 8; 19; 18; 9; 7; 2; 1]) Skip)))))))))))) ∧
  mc_div3_code =
  Seq (Assign 1 FALSE_CONST)
    (Seq (Assign 8 (Var 2))
       (Seq (Assign 10 (Var 1))
          (Seq (Assign 11 (Var 1))
             (Seq mc_mul_by_single_code
                (Seq (Assign 1 FALSE_CONST)
                   (Seq (Store 1 10)
                      (Seq (Assign 0 FALSE_CONST)
                         (Seq (Assign 1 (Var 0))
                            (Seq (Assign 3 (Var 0))
                               (Seq (Assign 11 (Var 0))
                                  (Seq (Assign 9 (Var 7))
                                     (Seq mc_top_two_code
                                        (Seq (Assign 7 (Var 8))
                                           (Seq (Assign 11 (Var 9))
                                              (Seq (Assign 10 (Var 19))
                                                 (Seq (Assign 10 (Op Sub [Var 10; Var 9]))
                                                    (Seq (Assign 10 (Op Add [Var 10; TRUE_CONST]))
                                                       (Seq (Assign 14 (Var 0))
                                                          (Seq (Assign 15 (Var 1))
                                                             (Seq (Assign 17 (Var 10))
                                                                (Seq mc_div_loop_code
                                                                   (Seq (Assign 8 (Var 17))
                                                                      (Seq (Assign 11 (Var 9))
                                                                         (Seq (Assign 10 (Var 9))
                                                                            (Seq mc_div2_code
                                                                               (Seq
                                                                                  (Delete
                                                                                     [17; 15; 14; 16; 4; 12; 1; 11; 10;
                                                                                      8; 19; 18; 9; 7; 2]) Skip)))))))))))))))))))))))))) ∧
  mc_div2_code =
  Seq (Assign 9 (Var 7))
    (Seq (Assign 2 FALSE_CONST)
       (Seq mc_simple_div1_code
          (Seq (Assign 9 (Var 11))
             (Seq (Assign 10 (Var 9))
                (Seq (Assign 7 (Var 8))
                   (Seq mc_fix_code
                      (Seq (Assign 6 (Var 10))
                         (Seq (Assign 10 (Var 9))
                            (Seq (Assign 3 (Var 18))
                               (Seq (Assign 8 (Var 7))
                                  (If Equal 3 (Imm 0)
                                     (Seq (Assign 11 FALSE_CONST)
                                        (Seq mc_copy_down_code
                                           (Seq (Assign 0 (Var 7)) (Seq (Delete [2; 9; 18; 11; 10; 8; 7]) Skip))))
                                     (Seq (Assign 0 (Var 9)) (Seq (Delete [2; 9; 18; 11; 10; 8; 7]) Skip))))))))))))) ∧
  mc_copy_down_code =
  Loop F [0]
    (If Equal 8 (Imm 0) (Seq (Delete [0; 11; 10; 8]) Skip)
       (Seq (Load 0 10 Out)
          (Seq (Assign 8 (Op Sub [Var 8; Const 1]))
             (Seq (Assign 10 (Op Add [Var 10; Const 1]))
                (Seq (Store 0 11) (Seq (Assign 11 (Op Add [Var 11; Const 1])) (Seq (Delete [0]) Continue))))))) ∧
  mc_fix_code =
  Loop F []
    (If Equal 10 (Imm 0) Skip
       (Seq (Assign 10 (Op Sub [Var 10; Const 1]))
          (Seq (Load 8 10 Out) (If Equal 8 (Imm 0) Continue (Seq (Assign 10 (Op Add [Var 10; Const 1])) Skip))))) ∧
  mc_simple_div1_code =
  Loop F [0]
    (If Equal 10 (Imm 0) (Seq (Delete [0]) Skip)
       (Seq (Assign 10 (Op Sub [Var 10; Const 1]))
          (Seq (Load 0 10 Out) (Seq mc_single_div_code (Seq (Store 0 10) (Seq (Delete [0]) Continue)))))) ∧
  mc_div_loop_code =
  Loop F [16; 6; 2; 3; 0; 4; 12; 8; 1]
    (If Equal 10 (Imm 0) (Seq (Delete [16; 6; 2; 3; 0; 4; 12; 8; 1]) Skip)
       (Seq (Assign 6 (Var 14))
          (Seq (Assign 3 (Var 15))
             (Seq (Assign 14 (Var 7))
                (Seq (Assign 15 (Var 9))
                   (Seq (Assign 16 (Var 10))
                      (Seq (Assign 10 (Op Add [Var 10; Var 9]))
                         (Seq (Assign 10 (Op Sub [Var 10; Const 1]))
                            (Seq (Load 0 10 Out)
                               (Seq (Assign 10 (Op Sub [Var 10; Const 1]))
                                  (Seq (Load 1 10 Out)
                                     (Seq (Assign 10 (Op Sub [Var 10; Const 1]))
                                        (Seq (Load 2 10 Out)
                                           (Seq (Assign 11 (Var 0))
                                              (Seq (Assign 10 (Var 1))
                                                 (Seq (Assign 9 (Var 2))
                                                    (Seq (Assign 7 (Var 3))
                                                       (Seq (Assign 8 (Var 6))
                                                          (Seq mc_div_guess_code
                                                             (Seq (Assign 0 (Var 6))
                                                                (Seq (Assign 6 (Var 14))
                                                                   (Seq (Assign 9 (Var 15))
                                                                      (Seq (Assign 10 (Var 16))
                                                                         (Seq (Assign 10 (Op Sub [Var 10; Const 1]))
                                                                            (Seq (Assign 15 (Var 7))
                                                                               (Seq (Assign 14 (Var 8))
                                                                                  (Seq (Assign 7 (Var 0))
                                                                                     (Seq mc_div_adjust_code
                                                                                        (Seq
                                                                                           (Assign 10
                                                                                              (Op Sub [Var 10; Var 9]))
                                                                                           (Seq
                                                                                              (Assign 10
                                                                                                 (Op Sub
                                                                                                    [Var 10; Const 1]))
                                                                                              (Seq
                                                                                                 (Assign 1 FALSE_CONST)
                                                                                                 (Seq (Assign 8 (Var 1))
                                                                                                    (Seq
                                                                                                       (Assign 8
                                                                                                          (Const 1))
                                                                                                       (Seq
                                                                                                          (Assign 11
                                                                                                             (Var 1))
                                                                                                          (Seq
                                                                                                             (Assign 12
                                                                                                                (Var 1))
                                                                                                             (Seq
                                                                                                                mc_div_sub_loop_code
                                                                                                                (Seq
                                                                                                                   (Assign
                                                                                                                      10
                                                                                                                      (Op
                                                                                                                         Sub
                                                                                                                         [Var
                                                                                                                            10;
                                                                                                                          Const
                                                                                                                            1]))
                                                                                                                   (Seq
                                                                                                                      (Store
                                                                                                                         7
                                                                                                                         10)
                                                                                                                      (Seq
                                                                                                                         (Assign
                                                                                                                            10
                                                                                                                            (Op
                                                                                                                               Sub
                                                                                                                               [Var
                                                                                                                                  10;
                                                                                                                                Var
                                                                                                                                  9]))
                                                                                                                         (Seq
                                                                                                                            (Assign
                                                                                                                               7
                                                                                                                               (Var
                                                                                                                                  6))
                                                                                                                            (Seq
                                                                                                                               (Delete
                                                                                                                                  [16;
                                                                                                                                   6;
                                                                                                                                   2;
                                                                                                                                   3;
                                                                                                                                   0;
                                                                                                                                   4;
                                                                                                                                   12;
                                                                                                                                   8;
                                                                                                                                   1])
                                                                                                                               Continue))))))))))))))))))))))))))))))))))))))))) ∧
  mc_div_sub_loop_code =
  Loop F [2; 3; 0; 4]
    (If Equal 9 (Reg 11)
       (Seq (Assign 0 (Var 12))
          (Seq (Load 3 10 Out)
             (Seq mc_div_sub_code
                (Seq (Assign 1 (Var 3))
                   (Seq (Store 1 10)
                      (Seq (Assign 10 (Op Add [Var 10; Const 1])) (Seq (Delete [2; 3; 0; 4; 12; 8; 1]) Skip)))))))
       (Seq (Assign 0 (Var 6))
          (Seq (Load 2 11 In2)
             (Seq mc_single_mul_code
                (Seq (Assign 1 (Var 12))
                   (Seq (Assign 12 (Var 2))
                      (Seq (Assign 2 (Var 0))
                         (Seq (Assign 0 (Var 7))
                            (Seq mc_single_mul_code
                               (Seq (Assign 1 (Var 12))
                                  (Seq (Assign 12 (Var 2))
                                     (Seq (Load 3 10 Out)
                                        (Seq mc_div_sub_code
                                           (Seq (Assign 0 (Var 1))
                                              (Seq (Assign 1 (Var 3))
                                                 (Seq (Store 1 10)
                                                    (Seq (Assign 1 (Var 0))
                                                       (Seq (Assign 11 (Op Add [Var 11; Const 1]))
                                                          (Seq (Assign 10 (Op Add [Var 10; Const 1]))
                                                             (Seq (Delete [2; 3; 0; 4]) Continue)))))))))))))))))))) ∧
  mc_div_sub_code = Seq (Sub 3 8 3 (Reg 0) (Reg 8)) Skip ∧
  mc_div_adjust_code =
  Seq (Assign 1 FALSE_CONST)
    (Seq (Assign 8 (Var 1))
       (Seq (Assign 11 (Var 1))
          (Seq (Assign 12 (Var 1))
             (Seq mc_adjust_aux_code
                (If Equal 7 (Imm 0) (Seq (Delete [8; 2; 3; 0; 4; 12; 1]) Skip)
                   (If Equal 8 (Imm 0) (Seq (Delete [8; 2; 3; 0; 4; 12; 1]) Skip)
                      (Seq (Assign 7 (Op Sub [Var 7; Const 1])) (Seq (Delete [8; 2; 3; 0; 4; 12; 1]) Skip)))))))) ∧
  mc_adjust_aux_code =
  Loop F [2; 3; 0; 4]
    (If Equal 9 (Reg 11)
       (Seq (Assign 0 (Var 12))
          (Seq (Load 3 10 Out)
             (Seq (Assign 10 (Op Add [Var 10; Const 1])) (Seq mc_adj_cmp_code (Seq (Delete [2; 3; 0; 4; 12; 1]) Skip)))))
       (Seq (Assign 0 (Var 6))
          (Seq (Load 2 11 In2)
             (Seq mc_single_mul_code
                (Seq (Assign 1 (Var 12))
                   (Seq (Assign 12 (Var 2))
                      (Seq (Assign 2 (Var 0))
                         (Seq (Assign 0 (Var 7))
                            (Seq mc_single_mul_code
                               (Seq (Assign 1 (Var 12))
                                  (Seq (Assign 12 (Var 2))
                                     (Seq (Load 3 10 Out)
                                        (Seq mc_adj_cmp_code
                                           (Seq (Assign 11 (Op Add [Var 11; Const 1]))
                                              (Seq (Assign 10 (Op Add [Var 10; Const 1]))
                                                 (Seq (Delete [2; 3; 0; 4]) Continue)))))))))))))))) ∧
  mc_adj_cmp_code =
  If Equal 0 (Reg 3) Skip (Seq (Assign 8 (Const 1)) (If Lower 3 (Reg 0) Skip (Seq (Assign 8 FALSE_CONST) Skip))) ∧
  mc_div_guess_code =
  Seq (Assign 0 (Var 10))
    (Seq (Assign 1 (Var 8))
       (Seq (Assign 2 (Var 11))
          (Seq mc_div_r1_code (Seq (Assign 6 (Var 0)) (Seq mc_div_test_code (Seq (Delete [0; 3; 2; 1; 12; 4]) Skip)))))) ∧
  mc_div_test_code =
  Loop F [0; 3; 2; 1; 12; 4]
    (Seq mc_cmp_mul2_code
       (If Equal 0 (Imm 0) (Seq (Delete [0; 3; 2; 1; 12; 4]) Skip)
          (Seq mc_sub1_code
             (Seq (Assign 0 (Var 6))
                (Seq (Assign 1 FALSE_CONST)
                   (Seq (Assign 2 (Var 8))
                      (Seq (Assign 3 (Var 1))
                         (Seq mc_single_mul_add_code
                            (Seq (Assign 2 (Op Add [Var 2; Const 1]))
                               (Seq mc_cmp2_code
                                  (If Equal 1 (Imm 0) (Seq (Delete [0; 3; 2; 1; 12; 4]) Skip)
                                     (Seq (Delete [0; 3; 2; 1; 12; 4]) Continue)))))))))))) ∧
  mc_cmp2_code =
  Seq (Assign 1 (Const 1))
    (If Equal 2 (Reg 11)
       (If Equal 0 (Reg 10) (Seq (Assign 1 FALSE_CONST) Skip)
          (If Lower 10 (Reg 0) Skip (Seq (Assign 1 FALSE_CONST) Skip)))
       (If Lower 11 (Reg 2) Skip (Seq (Assign 1 FALSE_CONST) Skip))) ∧
  mc_sub1_code = If Equal 6 (Imm 0) Skip (Seq (Assign 6 (Op Sub [Var 6; Const 1])) Skip) ∧
  mc_cmp_mul2_code = Seq mc_mul_by_single2_code (Seq mc_cmp3_code (Seq (Delete [3; 2; 1; 12; 4]) Skip)) ∧
  mc_cmp3_code =
  Seq (Assign 0 (Const 1))
    (If Equal 3 (Reg 11)
       (If Equal 2 (Reg 10)
          (If Equal 1 (Reg 9) (Seq (Assign 0 FALSE_CONST) Skip)
             (If Lower 9 (Reg 1) Skip (Seq (Assign 0 FALSE_CONST) Skip)))
          (If Lower 10 (Reg 2) Skip (Seq (Assign 0 FALSE_CONST) Skip)))
       (If Lower 11 (Reg 3) Skip (Seq (Assign 0 FALSE_CONST) Skip))) ∧
  mc_mul_by_single2_code =
  Seq (Assign 0 (Var 6))
    (Seq (Assign 1 FALSE_CONST)
       (Seq (Assign 2 (Var 7))
          (Seq mc_single_mul_code
             (Seq (Assign 12 (Var 0))
                (Seq (Assign 0 (Var 6))
                   (Seq (Assign 1 (Var 2))
                      (Seq (Assign 2 (Var 8))
                         (Seq mc_single_mul_code
                            (Seq (Assign 3 (Var 2))
                               (Seq (Assign 2 (Var 0)) (Seq (Assign 1 (Var 12)) (Seq (Delete [12; 0; 4]) Skip)))))))))))) ∧
  mc_div_r1_code =
  If Lower 2 (Reg 1) (Seq (Div 0 2 2 0 1) Skip)
    (Seq (Assign 0 FALSE_CONST) (Seq (Assign 0 (Op Xor [Var 0; Op Sub [FALSE_CONST; Const 1]])) Skip)) ∧
  mc_top_two_code =
  Loop F [2; 4]
    (If Equal 9 (Reg 11) (Seq (Assign 1 (Var 3)) (Seq (Delete [2; 4; 3]) Skip))
       (Seq (Assign 3 (Var 0))
          (Seq (Load 2 11 In2)
             (Seq (Assign 0 (Var 8))
                (Seq mc_single_mul_code
                   (Seq (Assign 1 (Var 2)) (Seq (Assign 11 (Op Add [Var 11; Const 1])) (Seq (Delete [2; 4]) Continue)))))))) ∧
  mc_single_mul_code =
  Seq (Mul 0 2 0 2) (Seq (Add 0 4 0 (Reg 1) (Imm 0)) (Seq (Add 2 4 2 (Imm 0) (Reg 4)) (Seq (Delete [4]) Skip))) ∧
  mc_mul_by_single_code =
  Loop F [3; 0; 2; 4]
    (If Equal 9 (Reg 11)
       (Seq (Store 1 10) (Seq (Assign 10 (Op Add [Var 10; Const 1])) (Seq (Delete [3; 0; 2; 4; 11]) Skip)))
       (Seq (Load 2 11 In1)
          (Seq (Assign 0 (Var 8))
             (Seq (Assign 3 FALSE_CONST)
                (Seq mc_single_mul_add_code
                   (Seq (Store 0 10)
                      (Seq (Assign 1 (Var 2))
                         (Seq (Assign 10 (Op Add [Var 10; Const 1]))
                            (Seq (Assign 11 (Op Add [Var 11; Const 1])) (Seq (Delete [3; 0; 2; 4]) Continue)))))))))) ∧
  mc_single_mul_add_code =
  Seq (Mul 0 2 0 2)
    (Seq (Add 0 4 0 (Reg 1) (Imm 0))
       (Seq (Add 2 4 2 (Imm 0) (Reg 4))
          (Seq (Add 0 4 0 (Reg 3) (Imm 0)) (Seq (Add 2 4 2 (Imm 0) (Reg 4)) (Seq (Delete [4]) Skip))))) ∧
  mc_calc_d_code =
  Loop F []
    (If Less 1 (Imm 0) (Seq (Delete [1]) Skip)
       (Seq (Assign 1 (Op Add [Var 1; Var 1])) (Seq (Assign 2 (Op Add [Var 2; Var 2])) Continue))) ∧
  mc_div1_code =
  Seq (Assign 14 (Var 3))
    (Seq (Assign 2 FALSE_CONST)
       (Seq (Assign 10 (Var 2))
          (Seq (Load 9 10 In2)
             (Seq (Assign 10 (Var 0))
                (Seq (Assign 8 (Var 0))
                   (Seq mc_simple_div_code
                      (Seq (Assign 6 FALSE_CONST)
                         (Seq (Assign 0 (Var 8))
                            (Seq (Assign 3 (Var 14))
                               (If Equal 3 (Imm 0)
                                  (If Equal 2 (Imm 0) (Seq (Delete [8; 9; 10; 2; 14; 1]) Skip)
                                     (Seq (Assign 6 (Const 1)) (Seq (Delete [8; 9; 10; 2; 14; 1]) Skip)))
                                  (Seq (Assign 0 (Const 1))
                                     (Seq (Assign 10 FALSE_CONST)
                                        (Seq (Store 2 10)
                                           (If Equal 2 (Imm 0) (Seq (Delete [8; 9; 10; 2; 14; 1]) Skip)
                                              (Seq (Assign 6 (Const 1)) (Seq (Delete [8; 9; 10; 2; 14; 1]) Skip)))))))))))))))) ∧
  mc_simple_div_code =
  Loop F [0]
    (If Equal 10 (Imm 0) (Seq (Delete [0]) Skip)
       (Seq (Assign 10 (Op Sub [Var 10; Const 1]))
          (Seq (Load 0 10 In1) (Seq mc_single_div_code (Seq (Store 0 10) (Seq (Delete [0]) Continue)))))) ∧
  mc_single_div_code = Seq (Div 0 2 2 0 9) Skip ∧
  mc_div0_code =
  Seq (Assign 6 (Var 0))
    (If Equal 3 (Imm 0) (Seq (Assign 0 FALSE_CONST) (Seq (Delete [11; 10; 1]) Skip))
       (Seq (Assign 11 (Var 0))
          (Seq (Assign 10 (Var 1))
             (Seq (Assign 0 FALSE_CONST)
                (Seq mc_mul_zero_code
                   (Seq (Assign 10 (Var 11))
                      (Seq mc_copy_over_code (Seq (Assign 0 (Var 1)) (Seq (Delete [11; 10; 1]) Skip))))))))) ∧
  mc_copy_over_code =
  Loop F [0]
    (If Equal 10 (Imm 0) (Seq (Delete [0; 10]) Skip)
       (Seq (Assign 10 (Op Sub [Var 10; Const 1])) (Seq (Load 0 10 In1) (Seq (Store 0 10) (Seq (Delete [0]) Continue))))) ∧
  mc_mul_zero_code =
  Loop F []
    (If Equal 10 (Imm 0) (Seq (Delete [0]) Skip)
       (Seq (Assign 10 (Op Sub [Var 10; Const 1])) (Seq (Store 0 10) Continue))) ∧
  mc_compare_code =
  If Lower 10 (Reg 11) (Seq (Assign 10 (Const 1)) (Seq (Delete [9; 8; 11]) Skip))
    (If Lower 11 (Reg 10) (Seq (Assign 10 TRUE_CONST) (Seq (Delete [9; 8; 11]) Skip))
       (Seq mc_cmp_code (Seq (Delete [9; 8; 11]) Skip))) ∧
  mc_cmp_code =
  Loop F [9; 8]
    (If Equal 10 (Imm 0) (Seq (Delete [9; 8]) Skip)
       (Seq (Assign 10 (Op Sub [Var 10; Const 1]))
          (Seq (Load 8 10 In1)
             (Seq (Load 9 10 In2)
                (If Equal 8 (Reg 9) (Seq (Delete [9; 8]) Continue)
                   (If Lower 8 (Reg 9) (Seq (Assign 10 (Const 1)) (Seq (Delete [9; 8]) Skip))
                      (Seq (Assign 10 TRUE_CONST) (Seq (Delete [9; 8]) Skip))))))))
-/
theorem all_code_defs :
  (mc_iop_code =
  mini.If asm.Lower 3 (asm.Imm 2)
    (mini.Seq mc_isub_flip_code
       (mini.Seq (mini.Assign 2 (wordLang.Var 1))
          (mini.Seq (mini.Assign 1 (wordLang.Var 0))
             (mini.Seq mc_iadd_code
                (mini.Seq (mini.Delete [21, 17, 15, 14, 16, 19, 18, 20, 6, 13, 4, 11, 8, 12, 9, 7, 2, 3, 1, 0]) mini.Skip)))))
    (mini.If asm.Equal 3 (asm.Imm 4)
       (mini.Seq (mini.Assign 2 (wordLang.Var 1))
          (mini.Seq (mini.Assign 1 (wordLang.Var 0))
             (mini.Seq mc_imul_code
                (mini.Seq (mini.Delete [21, 17, 15, 14, 16, 19, 18, 20, 6, 13, 4, 11, 8, 12, 9, 7, 2, 3, 1, 0]) mini.Skip))))
       (mini.Seq (mini.Assign 3 (wordLang.Op asm.Sub [wordLang.Var 3, wordLang.Const 5]))
          (mini.Seq (mini.Assign 10 (wordLang.Var 0))
             (mini.Seq (mini.Assign 11 (wordLang.Var 1))
                (mini.Seq mc_idiv_code
                   (mini.Seq (mini.Assign 10 (wordLang.Var 11))
                      (mini.Seq (mini.Delete [21, 17, 15, 14, 16, 19, 18, 20, 6, 13, 4, 11, 8, 12, 9, 7, 2, 3, 1, 0]) mini.Skip)))))))) ∧
  (mc_isub_flip_code = mini.If asm.Equal 3 (asm.Imm 0) mini.Skip (mini.Seq (mini.Assign 1 (wordLang.Op asm.Xor [wordLang.Var 1, wordLang.Const 1])) mini.Skip)) ∧
  (mc_imul_code =
  mini.Seq (mini.Assign 10 (wordLang.Const 0))
    (mini.If asm.Equal 1 (asm.Imm 0) (mini.Seq (mini.Delete [13, 0, 3, 4, 11, 8, 12, 9, 7, 2, 1]) mini.Skip)
       (mini.If asm.Equal 2 (asm.Imm 0) (mini.Seq (mini.Delete [13, 0, 3, 4, 11, 8, 12, 9, 7, 2, 1]) mini.Skip)
          (mini.Seq (mini.Assign 0 (wordLang.Const 0))
             (mini.Seq (mini.Assign 10 (wordLang.Var 2))
                (mini.Seq (mini.Assign 10 (wordLang.ShiftN ast.Lsr (wordLang.Var 10) 1))
                   (mini.Seq mc_mul_zero_code
                      (mini.Seq (mini.Assign 10 (wordLang.Var 1))
                         (mini.Seq (mini.Assign 10 (wordLang.Op asm.And [wordLang.Var 10, wordLang.Const 1]))
                            (mini.Seq (mini.Assign 11 (wordLang.Var 2))
                               (mini.Seq (mini.Assign 11 (wordLang.Op asm.And [wordLang.Var 11, wordLang.Const 1]))
                                  (mini.Seq mc_imul1_code
                                     (mini.Seq (mini.Assign 7 (wordLang.Var 1))
                                        (mini.Seq (mini.Assign 7 (wordLang.ShiftN ast.Lsr (wordLang.Var 7) 1))
                                           (mini.Seq (mini.Assign 9 (wordLang.Var 2))
                                              (mini.Seq (mini.Assign 9 (wordLang.ShiftN ast.Lsr (wordLang.Var 9) 1))
                                                 (mini.Seq (mini.Assign 10 (wordLang.Const 0))
                                                    (mini.Seq (mini.Assign 12 (wordLang.Const 0))
                                                       (mini.Seq mc_mul_code
                                                          (mini.Seq (mini.Assign 8 (wordLang.Const 0))
                                                             (mini.Seq mc_fix_code
                                                                (mini.Seq (mini.Assign 10 (wordLang.ShiftN ast.Lsl (wordLang.Var 10) 1))
                                                                   (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [wordLang.Var 10, wordLang.Var 13]))
                                                                      (mini.Seq (mini.Delete [13, 0, 3, 4, 11, 8, 12, 9, 7, 2, 1])
                                                                         mini.Skip)))))))))))))))))))))))) ∧
  (mc_mul_code =
  mini.Loop False [1, 0, 2, 3, 4, 11, 8]
    (mini.If asm.Equal 7 (asm.Imm 0) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [wordLang.Var 10, wordLang.Var 9])) (mini.Seq (mini.Delete [1, 0, 2, 3, 4, 11, 8, 12, 9, 7]) mini.Skip))
       (mini.Seq (mini.Assign 7 (wordLang.Op asm.Sub [wordLang.Var 7, wordLang.Const 1]))
          (mini.Seq (mini.Load 8 12 In1)
             (mini.Seq (mini.Assign 12 (wordLang.Op asm.Add [wordLang.Var 12, wordLang.Const 1]))
                (mini.Seq (mini.Assign 11 (wordLang.Const 0))
                   (mini.Seq (mini.Assign 1 (wordLang.Var 11))
                      (mini.Seq mc_mul_pass_code
                         (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [wordLang.Var 10, wordLang.Var 9])) (mini.Seq (mini.Delete [1, 0, 2, 3, 4, 11, 8]) mini.Continue)))))))))) ∧
  (mc_mul_pass_code =
  mini.Loop False [0, 2, 3, 4]
    (mini.If asm.Equal 9 (asm.Reg 11)
       (mini.Seq (mini.Store 1 10) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [wordLang.Var 10, wordLang.Const 1])) (mini.Seq (mini.Delete [0, 2, 3, 4, 11, 8]) mini.Skip)))
       (mini.Seq (mini.Load 3 10 Out)
          (mini.Seq (mini.Load 2 11 In2)
             (mini.Seq (mini.Assign 0 (wordLang.Var 8))
                (mini.Seq mc_single_mul_add_code
                   (mini.Seq (mini.Store 0 10)
                      (mini.Seq (mini.Assign 1 (wordLang.Var 2))
                         (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [wordLang.Var 10, wordLang.Const 1]))
                            (mini.Seq (mini.Assign 11 (wordLang.Op asm.Add [wordLang.Var 11, wordLang.Const 1])) (mini.Seq (mini.Delete [0, 2, 3, 4]) mini.Continue))))))))))) ∧
  (mc_imul1_code = mini.If asm.Equal 10 (asm.Reg 11) (mini.Seq (mini.Assign 13 (wordLang.Const 0)) mini.Skip) (mini.Seq (mini.Assign 13 (wordLang.Const 1)) mini.Skip)) ∧
  (mc_iadd_code =
  mini.Seq (mini.Assign 10 (wordLang.Var 1))
    (mini.Seq (mini.Assign 10 (wordLang.Op asm.And [wordLang.Var 10, wordLang.Const 1]))
       (mini.Seq (mini.Assign 11 (wordLang.Var 2))
          (mini.Seq (mini.Assign 11 (wordLang.Op asm.And [wordLang.Var 11, wordLang.Const 1]))
             (mini.If asm.Equal 10 (asm.Reg 11)
                (mini.Seq (mini.Assign 1 (wordLang.ShiftN ast.Lsr (wordLang.Var 1) 1))
                   (mini.Seq (mini.Assign 2 (wordLang.ShiftN ast.Lsr (wordLang.Var 2) 1))
                      (mini.Seq mc_iadd1_code
                         (mini.Seq (mini.Assign 8 (wordLang.Const 0))
                            (mini.Seq (mini.Assign 9 (wordLang.Var 8))
                               (mini.Seq (mini.Assign 10 (wordLang.Var 8))
                                  (mini.Seq mc_add_code
                                     (mini.Seq mc_iadd3_code
                                        (mini.Seq (mini.Assign 10 (wordLang.ShiftN ast.Lsl (wordLang.Var 10) 1))
                                           (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [wordLang.Var 10, wordLang.Var 11]))
                                              (mini.Seq (mini.Delete [12, 9, 11, 0, 8, 3, 2, 1]) mini.Skip)))))))))))
                (mini.Seq (mini.Assign 12 (wordLang.Var 10))
                   (mini.Seq (mini.Assign 10 (wordLang.Var 1))
                      (mini.Seq (mini.Assign 10 (wordLang.ShiftN ast.Lsr (wordLang.Var 10) 1))
                         (mini.Seq (mini.Assign 11 (wordLang.Var 2))
                            (mini.Seq (mini.Assign 11 (wordLang.ShiftN ast.Lsr (wordLang.Var 11) 1))
                               (mini.Seq mc_compare_code
                                  (mini.If asm.Equal 10 (asm.Imm 0) (mini.Seq (mini.Delete [12, 9, 11, 0, 8, 3, 2, 1]) mini.Skip)
                                     (mini.Seq mc_iadd2_code
                                        (mini.Seq (mini.Assign 8 (wordLang.Const 0))
                                           (mini.Seq (mini.Assign 9 (wordLang.Var 8))
                                              (mini.Seq (mini.Assign 10 (wordLang.Var 8))
                                                 (mini.Seq (mini.Assign 1 (wordLang.ShiftN ast.Lsr (wordLang.Var 1) 1))
                                                    (mini.Seq (mini.Assign 2 (wordLang.ShiftN ast.Lsr (wordLang.Var 2) 1))
                                                       (mini.Seq mc_sub_code
                                                          (mini.Seq mc_iadd3_code
                                                             (mini.Seq (mini.Assign 10 (wordLang.ShiftN ast.Lsl (wordLang.Var 10) 1))
                                                                (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [wordLang.Var 10, wordLang.Var 12]))
                                                                   (mini.Seq (mini.Delete [12, 9, 11, 0, 8, 3, 2, 1]) mini.Skip))))))))))))))))))))))) ∧
  (mc_sub_code = mini.Seq (mini.Assign 2 (wordLang.Op asm.Sub [wordLang.Var 2, wordLang.Var 1])) (mini.Seq mc_sub_loop_code (mini.Seq mc_fix_code (mini.Seq (mini.Delete [3]) mini.Skip)))) ∧
  (mc_sub_loop_code =
  mini.Seq (mini.Assign 1 (wordLang.Op asm.Add [wordLang.Var 1, wordLang.Const 1]))
    (mini.Seq (mini.Assign 2 (wordLang.Op asm.Add [wordLang.Var 2, wordLang.Const 1]))
       (mini.Seq (mini.Assign 3 (wordLang.Const 1))
          (mini.Seq (mini.Assign 8 (wordLang.Op asm.Sub [wordLang.Var 8, (wordLang.Const 0)]))
             (mini.Seq mc_sub_loop1_code
                (mini.Seq (mini.Assign 1 (wordLang.Var 2)) (mini.Seq (mini.Assign 9 (wordLang.Const 0)) (mini.Seq mc_sub_loop2_code (mini.Seq (mini.Delete [3]) mini.Skip))))))))) ∧
  (mc_sub_loop2_code =
  mini.Loop False []
    (mini.If asm.Equal 1 (asm.Imm 1) (mini.Seq (mini.Assign 1 (wordLang.Const 0)) mini.Skip)
       (mini.Seq (mini.Assign 1 (wordLang.Op asm.Sub [wordLang.Var 1, wordLang.Const 1]))
          (mini.Seq (mini.Load 8 10 In1)
             (mini.Seq (mini.Sub 8 3 8 (asm.Reg 9) (asm.Reg 3)) (mini.Seq (mini.Store 8 10) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [wordLang.Var 10, wordLang.Const 1])) mini.Continue))))))) ∧
  (mc_sub_loop1_code =
  mini.Loop False []
    (mini.If asm.Equal 1 (asm.Imm 1) (mini.Seq (mini.Assign 1 (wordLang.Const 0)) mini.Skip)
       (mini.Seq (mini.Assign 1 (wordLang.Op asm.Sub [wordLang.Var 1, wordLang.Const 1]))
          (mini.Seq (mini.Load 8 10 In1)
             (mini.Seq (mini.Load 9 10 In2)
                (mini.Seq (mini.Sub 8 3 8 (asm.Reg 9) (asm.Reg 3))
                   (mini.Seq (mini.Store 8 10) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [wordLang.Var 10, wordLang.Const 1])) mini.Continue)))))))) ∧
  (mc_iadd2_code =
  mini.Seq (mini.Assign 0 (wordLang.Const 0))
    (mini.If asm.Equal 10 (asm.Imm 1)
       (mini.Seq mini.Swap (mini.Seq (mini.Assign 12 (wordLang.Op asm.Xor [wordLang.Var 12, wordLang.Const 1])) (mini.Seq (mini.Assign 0 (wordLang.Const 1)) (mini.Seq (mini.Delete [8, 10]) mini.Skip))))
       (mini.Seq (mini.Assign 8 (wordLang.Var 1)) (mini.Seq (mini.Assign 1 (wordLang.Var 2)) (mini.Seq (mini.Assign 2 (wordLang.Var 8)) (mini.Seq (mini.Delete [8, 10]) mini.Skip)))))) ∧
  (mc_iadd3_code = mini.If asm.Equal 0 (asm.Imm 0) (mini.Seq (mini.Delete [0]) mini.Skip) (mini.Seq mini.Swap (mini.Seq (mini.Delete [0]) mini.Skip))) ∧
  (mc_add_code = mini.Seq (mini.Assign 2 (wordLang.Op asm.Sub [wordLang.Var 2, wordLang.Var 1])) (mini.Seq mc_add_loop_code (mini.Seq (mini.Delete [3]) mini.Skip))) ∧
  (mc_add_loop_code =
  mini.Seq (mini.Assign 1 (wordLang.Op asm.Add [wordLang.Var 1, wordLang.Const 1]))
    (mini.Seq (mini.Assign 2 (wordLang.Op asm.Add [wordLang.Var 2, wordLang.Const 1]))
       (mini.Seq (mini.Assign 3 (wordLang.Const 0))
          (mini.Seq mc_add_loop1_code
             (mini.Seq (mini.Assign 1 (wordLang.Var 2))
                (mini.Seq (mini.Assign 9 (wordLang.Const 0))
                   (mini.Seq mc_add_loop2_code
                      (mini.If asm.Equal 3 (asm.Imm 0) (mini.Seq (mini.Delete [3]) mini.Skip)
                         (mini.Seq (mini.Assign 8 (wordLang.Const 1))
                            (mini.Seq (mini.Store 8 10) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [wordLang.Var 10, wordLang.Const 1])) (mini.Seq (mini.Delete [3]) mini.Skip)))))))))))) ∧
  (mc_add_loop2_code =
  mini.Loop False []
    (mini.If asm.Equal 1 (asm.Imm 1) (mini.Seq (mini.Assign 1 (wordLang.Const 0)) mini.Skip)
       (mini.Seq (mini.Assign 1 (wordLang.Op asm.Sub [wordLang.Var 1, wordLang.Const 1]))
          (mini.Seq (mini.Load 8 10 In1)
             (mini.Seq (mini.Add 8 3 8 (asm.Reg 9) (asm.Reg 3)) (mini.Seq (mini.Store 8 10) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [wordLang.Var 10, wordLang.Const 1])) mini.Continue))))))) ∧
  (mc_add_loop1_code =
  mini.Loop False []
    (mini.If asm.Equal 1 (asm.Imm 1) (mini.Seq (mini.Assign 1 (wordLang.Const 0)) mini.Skip)
       (mini.Seq (mini.Assign 1 (wordLang.Op asm.Sub [wordLang.Var 1, wordLang.Const 1]))
          (mini.Seq (mini.Load 8 10 In1)
             (mini.Seq (mini.Load 9 10 In2)
                (mini.Seq (mini.Add 8 3 8 (asm.Reg 9) (asm.Reg 3))
                   (mini.Seq (mini.Store 8 10) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [wordLang.Var 10, wordLang.Const 1])) mini.Continue)))))))) ∧
  (mc_iadd1_code =
  mini.Seq (mini.Assign 0 (wordLang.Const 0))
    (mini.If asm.Lower 1 (asm.Reg 2) (mini.Seq mini.Swap (mini.Seq (mini.Assign 0 (wordLang.Const 1)) (mini.Seq (mini.Delete [8]) mini.Skip)))
       (mini.Seq (mini.Assign 8 (wordLang.Var 1)) (mini.Seq (mini.Assign 1 (wordLang.Var 2)) (mini.Seq (mini.Assign 2 (wordLang.Var 8)) (mini.Seq (mini.Delete [8]) mini.Skip)))))) ∧
  (mc_idiv_code =
  mini.Seq (mini.Assign 0 (wordLang.ShiftN ast.Lsr (wordLang.Var 10) 1))
    (mini.Seq (mini.Assign 1 (wordLang.ShiftN ast.Lsr (wordLang.Var 11) 1))
       (mini.Seq (mini.Assign 10 (wordLang.Op asm.Xor [wordLang.Var 10, wordLang.Var 11]))
          (mini.Seq (mini.Assign 10 (wordLang.Op asm.And [wordLang.Var 10, wordLang.Const 1]))
             (mini.Seq (mini.Assign 20 (wordLang.Var 10))
                (mini.Seq (mini.Assign 21 (wordLang.Var 11))
                   (mini.Seq mc_div_code
                      (mini.Seq (mini.Assign 11 (wordLang.Var 21))
                         (mini.Seq mc_idiv0_code
                            (mini.Seq (mini.Delete [21, 17, 15, 14, 16, 12, 19, 18, 7, 9, 8, 4, 2, 1, 20, 6, 0, 10, 3]) mini.Skip)))))))))) ∧
  (mc_idiv0_code =
  mini.If asm.Equal 3 (asm.Imm 0)
    (mini.Seq (mini.Assign 10 (wordLang.Var 0))
       (mini.Seq (mini.Assign 8 (wordLang.Var 10))
          (mini.Seq mc_fix_code
             (mini.Seq (mini.Assign 11 (wordLang.Var 10))
                (mini.Seq (mini.Assign 2 (wordLang.Var 20))
                   (mini.Seq (mini.Assign 3 (wordLang.Var 2))
                      (mini.Seq mc_add1_call_code
                         (mini.If asm.Equal 11 (asm.Imm 0) (mini.Seq (mini.Delete [10, 9, 8, 4, 2, 1, 20, 6, 3, 0]) mini.Skip)
                            (mini.Seq (mini.Assign 11 (wordLang.ShiftN ast.Lsl (wordLang.Var 11) 1))
                               (mini.Seq (mini.Assign 11 (wordLang.Op asm.Add [wordLang.Var 11, wordLang.Var 3]))
                                  (mini.Seq (mini.Delete [10, 9, 8, 4, 2, 1, 20, 6, 3, 0]) mini.Skip)))))))))))
    (mini.Seq (mini.Assign 2 (wordLang.Var 20))
       (mini.Seq (mini.Assign 1 (wordLang.Var 11))
          (mini.Seq (mini.Assign 1 (wordLang.ShiftN ast.Lsr (wordLang.Var 1) 1))
             (mini.Seq mc_div_sub_call_code
                (mini.Seq mc_idiv_mod_header_code
                   (mini.Seq (mini.Assign 11 (wordLang.Var 6)) (mini.Seq (mini.Delete [10, 9, 8, 4, 2, 1, 20, 6, 3, 0]) mini.Skip)))))))) ∧
  (mc_idiv_mod_header_code =
  mini.If asm.Equal 6 (asm.Imm 0) (mini.Seq (mini.Delete [11]) mini.Skip)
    (mini.Seq (mini.Assign 6 (wordLang.ShiftN ast.Lsl (wordLang.Var 6) 1))
       (mini.If asm.Test 11 (asm.Imm 1) (mini.Seq (mini.Delete [11]) mini.Skip) (mini.Seq (mini.Assign 6 (wordLang.Op asm.Add [wordLang.Var 6, wordLang.Const 1])) (mini.Seq (mini.Delete [11]) mini.Skip))))) ∧
  (mc_div_sub_call_code =
  mini.If asm.Equal 2 (asm.Imm 0) (mini.Seq (mini.Delete [10, 3, 9, 8, 4, 2, 1]) mini.Skip)
    (mini.If asm.Equal 6 (asm.Imm 0) (mini.Seq (mini.Delete [10, 3, 9, 8, 4, 2, 1]) mini.Skip)
       (mini.Seq (mini.Assign 8 (wordLang.Var 6))
          (mini.Seq (mini.Assign 9 (wordLang.Var 6))
             (mini.Seq (mini.Assign 3 (wordLang.Var 1))
                (mini.Seq mc_div_sub1_code
                   (mini.Seq (mini.Assign 10 (wordLang.Var 3))
                      (mini.Seq mc_fix_code (mini.Seq (mini.Assign 6 (wordLang.Var 10)) (mini.Seq (mini.Delete [10, 3, 9, 8, 4, 2, 1]) mini.Skip)))))))))) ∧
  (mc_div_sub1_code = mini.Seq mc_div_sub_aux_code (mini.Seq (mini.Delete [4]) mini.Skip)) ∧
  (mc_div_sub_aux_code =
  mini.Seq (mini.Assign 10 (wordLang.Const 0))
    (mini.Seq (mini.Assign 1 (wordLang.Op asm.Add [wordLang.Var 1, wordLang.Const 1])) (mini.Seq (mini.Assign 4 (wordLang.Const 1)) (mini.Seq mc_div_sub_aux1_code mini.Skip)))) ∧
  (mc_div_sub_aux1_code =
  mini.Loop False []
    (mini.If asm.Equal 1 (asm.Imm 1) (mini.Seq (mini.Assign 1 (wordLang.Const 0)) mini.Skip)
       (mini.Seq (mini.Assign 1 (wordLang.Op asm.Sub [wordLang.Var 1, wordLang.Const 1]))
          (mini.Seq (mini.Load 8 10 In2)
             (mini.Seq (mini.Load 9 10 Out)
                (mini.Seq (mini.Sub 8 4 8 (asm.Reg 9) (asm.Reg 4))
                   (mini.Seq (mini.Store 8 10) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [wordLang.Var 10, wordLang.Const 1])) mini.Continue)))))))) ∧
  (mc_add1_call_code =
  mini.If asm.Equal 2 (asm.Imm 0) (mini.Seq (mini.Delete [0, 10, 6, 2]) mini.Skip)
    (mini.If asm.Equal 6 (asm.Imm 0) (mini.Seq (mini.Delete [0, 10, 6, 2]) mini.Skip)
       (mini.Seq (mini.Assign 2 (wordLang.Const 0))
          (mini.Seq (mini.Assign 10 (wordLang.Var 2))
             (mini.Seq (mini.Assign 2 (wordLang.Op asm.Xor [wordLang.Var 2, wordLang.Op asm.Sub [(wordLang.Const 0), wordLang.Const 1]]))
                (mini.Seq mc_add1_code (mini.Seq (mini.Delete [0, 10, 6, 2]) mini.Skip))))))) ∧
  (mc_add1_code =
  mini.Loop False [0]
    (mini.If asm.Equal 10 (asm.Reg 11)
       (mini.Seq (mini.Assign 0 (wordLang.Const 1))
          (mini.Seq (mini.Store 0 10) (mini.Seq (mini.Assign 11 (wordLang.Op asm.Add [wordLang.Var 11, wordLang.Const 1])) (mini.Seq (mini.Delete [0, 10, 2]) mini.Skip))))
       (mini.Seq (mini.Load 0 10 Out)
          (mini.If asm.Equal 0 (asm.Reg 2)
             (mini.Seq (mini.Assign 0 (wordLang.Const 0))
                (mini.Seq (mini.Store 0 10) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [wordLang.Var 10, wordLang.Const 1])) (mini.Seq (mini.Delete [0]) mini.Continue))))
             (mini.Seq (mini.Assign 0 (wordLang.Op asm.Add [wordLang.Var 0, wordLang.Const 1])) (mini.Seq (mini.Store 0 10) (mini.Seq (mini.Delete [0, 10, 2]) mini.Skip))))))) ∧
  (mc_div_code =
  mini.If asm.Lower 0 (asm.Reg 1) (mini.Seq mc_div0_code (mini.Seq (mini.Delete [17, 15, 14, 16, 4, 12, 11, 10, 8, 19, 18, 9, 7, 2, 1]) mini.Skip))
    (mini.If asm.Equal 1 (asm.Imm 1) (mini.Seq mc_div1_code (mini.Seq (mini.Delete [17, 15, 14, 16, 4, 12, 11, 10, 8, 19, 18, 9, 7, 2, 1]) mini.Skip))
       (mini.Seq (mini.Assign 18 (wordLang.Var 3))
          (mini.Seq (mini.Assign 19 (wordLang.Var 0))
             (mini.Seq (mini.Assign 7 (wordLang.Var 1))
                (mini.Seq (mini.Assign 9 (wordLang.Var 0))
                   (mini.Seq (mini.Assign 10 (wordLang.Var 1))
                      (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [wordLang.Var 10, wordLang.Const 1]))
                         (mini.Seq (mini.Load 1 10 In2)
                            (mini.Seq (mini.Assign 2 (wordLang.Const 1))
                               (mini.Seq mc_calc_d_code
                                  (mini.Seq mc_div3_code
                                     (mini.Seq (mini.Delete [17, 15, 14, 16, 4, 12, 11, 10, 8, 19, 18, 9, 7, 2, 1]) mini.Skip))))))))))))) ∧
  (mc_div3_code =
  mini.Seq (mini.Assign 1 (wordLang.Const 0))
    (mini.Seq (mini.Assign 8 (wordLang.Var 2))
       (mini.Seq (mini.Assign 10 (wordLang.Var 1))
          (mini.Seq (mini.Assign 11 (wordLang.Var 1))
             (mini.Seq mc_mul_by_single_code
                (mini.Seq (mini.Assign 1 (wordLang.Const 0))
                   (mini.Seq (mini.Store 1 10)
                      (mini.Seq (mini.Assign 0 (wordLang.Const 0))
                         (mini.Seq (mini.Assign 1 (wordLang.Var 0))
                            (mini.Seq (mini.Assign 3 (wordLang.Var 0))
                               (mini.Seq (mini.Assign 11 (wordLang.Var 0))
                                  (mini.Seq (mini.Assign 9 (wordLang.Var 7))
                                     (mini.Seq mc_top_two_code
                                        (mini.Seq (mini.Assign 7 (wordLang.Var 8))
                                           (mini.Seq (mini.Assign 11 (wordLang.Var 9))
                                              (mini.Seq (mini.Assign 10 (wordLang.Var 19))
                                                 (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [wordLang.Var 10, wordLang.Var 9]))
                                                    (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [wordLang.Var 10, (wordLang.Const 2)]))
                                                       (mini.Seq (mini.Assign 14 (wordLang.Var 0))
                                                          (mini.Seq (mini.Assign 15 (wordLang.Var 1))
                                                             (mini.Seq (mini.Assign 17 (wordLang.Var 10))
                                                                (mini.Seq mc_div_loop_code
                                                                   (mini.Seq (mini.Assign 8 (wordLang.Var 17))
                                                                      (mini.Seq (mini.Assign 11 (wordLang.Var 9))
                                                                         (mini.Seq (mini.Assign 10 (wordLang.Var 9))
                                                                            (mini.Seq mc_div2_code
                                                                               (mini.Seq
                                                                                  (mini.Delete
                                                                                     [17, 15, 14, 16, 4, 12, 1, 11, 10,
                                                                                      8, 19, 18, 9, 7, 2]) mini.Skip))))))))))))))))))))))))))) ∧
  (mc_div2_code =
  mini.Seq (mini.Assign 9 (wordLang.Var 7))
    (mini.Seq (mini.Assign 2 (wordLang.Const 0))
       (mini.Seq mc_simple_div1_code
          (mini.Seq (mini.Assign 9 (wordLang.Var 11))
             (mini.Seq (mini.Assign 10 (wordLang.Var 9))
                (mini.Seq (mini.Assign 7 (wordLang.Var 8))
                   (mini.Seq mc_fix_code
                      (mini.Seq (mini.Assign 6 (wordLang.Var 10))
                         (mini.Seq (mini.Assign 10 (wordLang.Var 9))
                            (mini.Seq (mini.Assign 3 (wordLang.Var 18))
                               (mini.Seq (mini.Assign 8 (wordLang.Var 7))
                                  (mini.If asm.Equal 3 (asm.Imm 0)
                                     (mini.Seq (mini.Assign 11 (wordLang.Const 0))
                                        (mini.Seq mc_copy_down_code
                                           (mini.Seq (mini.Assign 0 (wordLang.Var 7)) (mini.Seq (mini.Delete [2, 9, 18, 11, 10, 8, 7]) mini.Skip))))
                                     (mini.Seq (mini.Assign 0 (wordLang.Var 9)) (mini.Seq (mini.Delete [2, 9, 18, 11, 10, 8, 7]) mini.Skip)))))))))))))) ∧
  (mc_copy_down_code =
  mini.Loop False [0]
    (mini.If asm.Equal 8 (asm.Imm 0) (mini.Seq (mini.Delete [0, 11, 10, 8]) mini.Skip)
       (mini.Seq (mini.Load 0 10 Out)
          (mini.Seq (mini.Assign 8 (wordLang.Op asm.Sub [wordLang.Var 8, wordLang.Const 1]))
             (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [wordLang.Var 10, wordLang.Const 1]))
                (mini.Seq (mini.Store 0 11) (mini.Seq (mini.Assign 11 (wordLang.Op asm.Add [wordLang.Var 11, wordLang.Const 1])) (mini.Seq (mini.Delete [0]) mini.Continue)))))))) ∧
  (mc_fix_code =
  mini.Loop False []
    (mini.If asm.Equal 10 (asm.Imm 0) mini.Skip
       (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [wordLang.Var 10, wordLang.Const 1]))
          (mini.Seq (mini.Load 8 10 Out) (mini.If asm.Equal 8 (asm.Imm 0) mini.Continue (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [wordLang.Var 10, wordLang.Const 1])) mini.Skip)))))) ∧
  (mc_simple_div1_code =
  mini.Loop False [0]
    (mini.If asm.Equal 10 (asm.Imm 0) (mini.Seq (mini.Delete [0]) mini.Skip)
       (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [wordLang.Var 10, wordLang.Const 1]))
          (mini.Seq (mini.Load 0 10 Out) (mini.Seq mc_single_div_code (mini.Seq (mini.Store 0 10) (mini.Seq (mini.Delete [0]) mini.Continue))))))) ∧
  (mc_div_loop_code =
  mini.Loop False [16, 6, 2, 3, 0, 4, 12, 8, 1]
    (mini.If asm.Equal 10 (asm.Imm 0) (mini.Seq (mini.Delete [16, 6, 2, 3, 0, 4, 12, 8, 1]) mini.Skip)
       (mini.Seq (mini.Assign 6 (wordLang.Var 14))
          (mini.Seq (mini.Assign 3 (wordLang.Var 15))
             (mini.Seq (mini.Assign 14 (wordLang.Var 7))
                (mini.Seq (mini.Assign 15 (wordLang.Var 9))
                   (mini.Seq (mini.Assign 16 (wordLang.Var 10))
                      (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [wordLang.Var 10, wordLang.Var 9]))
                         (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [wordLang.Var 10, wordLang.Const 1]))
                            (mini.Seq (mini.Load 0 10 Out)
                               (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [wordLang.Var 10, wordLang.Const 1]))
                                  (mini.Seq (mini.Load 1 10 Out)
                                     (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [wordLang.Var 10, wordLang.Const 1]))
                                        (mini.Seq (mini.Load 2 10 Out)
                                           (mini.Seq (mini.Assign 11 (wordLang.Var 0))
                                              (mini.Seq (mini.Assign 10 (wordLang.Var 1))
                                                 (mini.Seq (mini.Assign 9 (wordLang.Var 2))
                                                    (mini.Seq (mini.Assign 7 (wordLang.Var 3))
                                                       (mini.Seq (mini.Assign 8 (wordLang.Var 6))
                                                          (mini.Seq mc_div_guess_code
                                                             (mini.Seq (mini.Assign 0 (wordLang.Var 6))
                                                                (mini.Seq (mini.Assign 6 (wordLang.Var 14))
                                                                   (mini.Seq (mini.Assign 9 (wordLang.Var 15))
                                                                      (mini.Seq (mini.Assign 10 (wordLang.Var 16))
                                                                         (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [wordLang.Var 10, wordLang.Const 1]))
                                                                            (mini.Seq (mini.Assign 15 (wordLang.Var 7))
                                                                               (mini.Seq (mini.Assign 14 (wordLang.Var 8))
                                                                                  (mini.Seq (mini.Assign 7 (wordLang.Var 0))
                                                                                     (mini.Seq mc_div_adjust_code
                                                                                        (mini.Seq
                                                                                           (mini.Assign 10
                                                                                              (wordLang.Op asm.Sub [wordLang.Var 10, wordLang.Var 9]))
                                                                                           (mini.Seq
                                                                                              (mini.Assign 10
                                                                                                 (wordLang.Op asm.Sub
                                                                                                    [wordLang.Var 10, wordLang.Const 1]))
                                                                                              (mini.Seq
                                                                                                 (mini.Assign 1 (wordLang.Const 0))
                                                                                                 (mini.Seq (mini.Assign 8 (wordLang.Var 1))
                                                                                                    (mini.Seq
                                                                                                       (mini.Assign 8
                                                                                                          (wordLang.Const 1))
                                                                                                       (mini.Seq
                                                                                                          (mini.Assign 11
                                                                                                             (wordLang.Var 1))
                                                                                                          (mini.Seq
                                                                                                             (mini.Assign 12
                                                                                                                (wordLang.Var 1))
                                                                                                             (mini.Seq
                                                                                                                mc_div_sub_loop_code
                                                                                                                (mini.Seq
                                                                                                                   (mini.Assign
                                                                                                                      10
                                                                                                                      (wordLang.Op
                                                                                                                         asm.Sub
                                                                                                                         [wordLang.Var
                                                                                                                            10,
                                                                                                                          wordLang.Const
                                                                                                                            1]))
                                                                                                                   (mini.Seq
                                                                                                                      (mini.Store
                                                                                                                         7
                                                                                                                         10)
                                                                                                                      (mini.Seq
                                                                                                                         (mini.Assign
                                                                                                                            10
                                                                                                                            (wordLang.Op
                                                                                                                               asm.Sub
                                                                                                                               [wordLang.Var
                                                                                                                                  10,
                                                                                                                                wordLang.Var
                                                                                                                                  9]))
                                                                                                                         (mini.Seq
                                                                                                                            (mini.Assign
                                                                                                                               7
                                                                                                                               (wordLang.Var
                                                                                                                                  6))
                                                                                                                            (mini.Seq
                                                                                                                               (mini.Delete
                                                                                                                                  [16,
                                                                                                                                   6,
                                                                                                                                   2,
                                                                                                                                   3,
                                                                                                                                   0,
                                                                                                                                   4,
                                                                                                                                   12,
                                                                                                                                   8,
                                                                                                                                   1])
                                                                                                                               mini.Continue)))))))))))))))))))))))))))))))))))))))))) ∧
  (mc_div_sub_loop_code =
  mini.Loop False [2, 3, 0, 4]
    (mini.If asm.Equal 9 (asm.Reg 11)
       (mini.Seq (mini.Assign 0 (wordLang.Var 12))
          (mini.Seq (mini.Load 3 10 Out)
             (mini.Seq mc_div_sub_code
                (mini.Seq (mini.Assign 1 (wordLang.Var 3))
                   (mini.Seq (mini.Store 1 10)
                      (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [wordLang.Var 10, wordLang.Const 1])) (mini.Seq (mini.Delete [2, 3, 0, 4, 12, 8, 1]) mini.Skip)))))))
       (mini.Seq (mini.Assign 0 (wordLang.Var 6))
          (mini.Seq (mini.Load 2 11 In2)
             (mini.Seq mc_single_mul_code
                (mini.Seq (mini.Assign 1 (wordLang.Var 12))
                   (mini.Seq (mini.Assign 12 (wordLang.Var 2))
                      (mini.Seq (mini.Assign 2 (wordLang.Var 0))
                         (mini.Seq (mini.Assign 0 (wordLang.Var 7))
                            (mini.Seq mc_single_mul_code
                               (mini.Seq (mini.Assign 1 (wordLang.Var 12))
                                  (mini.Seq (mini.Assign 12 (wordLang.Var 2))
                                     (mini.Seq (mini.Load 3 10 Out)
                                        (mini.Seq mc_div_sub_code
                                           (mini.Seq (mini.Assign 0 (wordLang.Var 1))
                                              (mini.Seq (mini.Assign 1 (wordLang.Var 3))
                                                 (mini.Seq (mini.Store 1 10)
                                                    (mini.Seq (mini.Assign 1 (wordLang.Var 0))
                                                       (mini.Seq (mini.Assign 11 (wordLang.Op asm.Add [wordLang.Var 11, wordLang.Const 1]))
                                                          (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [wordLang.Var 10, wordLang.Const 1]))
                                                             (mini.Seq (mini.Delete [2, 3, 0, 4]) mini.Continue))))))))))))))))))))) ∧
  (mc_div_sub_code = mini.Seq (mini.Sub 3 8 3 (asm.Reg 0) (asm.Reg 8)) mini.Skip) ∧
  (mc_div_adjust_code =
  mini.Seq (mini.Assign 1 (wordLang.Const 0))
    (mini.Seq (mini.Assign 8 (wordLang.Var 1))
       (mini.Seq (mini.Assign 11 (wordLang.Var 1))
          (mini.Seq (mini.Assign 12 (wordLang.Var 1))
             (mini.Seq mc_adjust_aux_code
                (mini.If asm.Equal 7 (asm.Imm 0) (mini.Seq (mini.Delete [8, 2, 3, 0, 4, 12, 1]) mini.Skip)
                   (mini.If asm.Equal 8 (asm.Imm 0) (mini.Seq (mini.Delete [8, 2, 3, 0, 4, 12, 1]) mini.Skip)
                      (mini.Seq (mini.Assign 7 (wordLang.Op asm.Sub [wordLang.Var 7, wordLang.Const 1])) (mini.Seq (mini.Delete [8, 2, 3, 0, 4, 12, 1]) mini.Skip))))))))) ∧
  (mc_adjust_aux_code =
  mini.Loop False [2, 3, 0, 4]
    (mini.If asm.Equal 9 (asm.Reg 11)
       (mini.Seq (mini.Assign 0 (wordLang.Var 12))
          (mini.Seq (mini.Load 3 10 Out)
             (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [wordLang.Var 10, wordLang.Const 1])) (mini.Seq mc_adj_cmp_code (mini.Seq (mini.Delete [2, 3, 0, 4, 12, 1]) mini.Skip)))))
       (mini.Seq (mini.Assign 0 (wordLang.Var 6))
          (mini.Seq (mini.Load 2 11 In2)
             (mini.Seq mc_single_mul_code
                (mini.Seq (mini.Assign 1 (wordLang.Var 12))
                   (mini.Seq (mini.Assign 12 (wordLang.Var 2))
                      (mini.Seq (mini.Assign 2 (wordLang.Var 0))
                         (mini.Seq (mini.Assign 0 (wordLang.Var 7))
                            (mini.Seq mc_single_mul_code
                               (mini.Seq (mini.Assign 1 (wordLang.Var 12))
                                  (mini.Seq (mini.Assign 12 (wordLang.Var 2))
                                     (mini.Seq (mini.Load 3 10 Out)
                                        (mini.Seq mc_adj_cmp_code
                                           (mini.Seq (mini.Assign 11 (wordLang.Op asm.Add [wordLang.Var 11, wordLang.Const 1]))
                                              (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [wordLang.Var 10, wordLang.Const 1]))
                                                 (mini.Seq (mini.Delete [2, 3, 0, 4]) mini.Continue))))))))))))))))) ∧
  (mc_adj_cmp_code =
  mini.If asm.Equal 0 (asm.Reg 3) mini.Skip (mini.Seq (mini.Assign 8 (wordLang.Const 1)) (mini.If asm.Lower 3 (asm.Reg 0) mini.Skip (mini.Seq (mini.Assign 8 (wordLang.Const 0)) mini.Skip)))) ∧
  (mc_div_guess_code =
  mini.Seq (mini.Assign 0 (wordLang.Var 10))
    (mini.Seq (mini.Assign 1 (wordLang.Var 8))
       (mini.Seq (mini.Assign 2 (wordLang.Var 11))
          (mini.Seq mc_div_r1_code (mini.Seq (mini.Assign 6 (wordLang.Var 0)) (mini.Seq mc_div_test_code (mini.Seq (mini.Delete [0, 3, 2, 1, 12, 4]) mini.Skip))))))) ∧
  (mc_div_test_code =
  mini.Loop False [0, 3, 2, 1, 12, 4]
    (mini.Seq mc_cmp_mul2_code
       (mini.If asm.Equal 0 (asm.Imm 0) (mini.Seq (mini.Delete [0, 3, 2, 1, 12, 4]) mini.Skip)
          (mini.Seq mc_sub1_code
             (mini.Seq (mini.Assign 0 (wordLang.Var 6))
                (mini.Seq (mini.Assign 1 (wordLang.Const 0))
                   (mini.Seq (mini.Assign 2 (wordLang.Var 8))
                      (mini.Seq (mini.Assign 3 (wordLang.Var 1))
                         (mini.Seq mc_single_mul_add_code
                            (mini.Seq (mini.Assign 2 (wordLang.Op asm.Add [wordLang.Var 2, wordLang.Const 1]))
                               (mini.Seq mc_cmp2_code
                                  (mini.If asm.Equal 1 (asm.Imm 0) (mini.Seq (mini.Delete [0, 3, 2, 1, 12, 4]) mini.Skip)
                                     (mini.Seq (mini.Delete [0, 3, 2, 1, 12, 4]) mini.Continue))))))))))))) ∧
  (mc_cmp2_code =
  mini.Seq (mini.Assign 1 (wordLang.Const 1))
    (mini.If asm.Equal 2 (asm.Reg 11)
       (mini.If asm.Equal 0 (asm.Reg 10) (mini.Seq (mini.Assign 1 (wordLang.Const 0)) mini.Skip)
          (mini.If asm.Lower 10 (asm.Reg 0) mini.Skip (mini.Seq (mini.Assign 1 (wordLang.Const 0)) mini.Skip)))
       (mini.If asm.Lower 11 (asm.Reg 2) mini.Skip (mini.Seq (mini.Assign 1 (wordLang.Const 0)) mini.Skip)))) ∧
  (mc_sub1_code = mini.If asm.Equal 6 (asm.Imm 0) mini.Skip (mini.Seq (mini.Assign 6 (wordLang.Op asm.Sub [wordLang.Var 6, wordLang.Const 1])) mini.Skip)) ∧
  (mc_cmp_mul2_code = mini.Seq mc_mul_by_single2_code (mini.Seq mc_cmp3_code (mini.Seq (mini.Delete [3, 2, 1, 12, 4]) mini.Skip))) ∧
  (mc_cmp3_code =
  mini.Seq (mini.Assign 0 (wordLang.Const 1))
    (mini.If asm.Equal 3 (asm.Reg 11)
       (mini.If asm.Equal 2 (asm.Reg 10)
          (mini.If asm.Equal 1 (asm.Reg 9) (mini.Seq (mini.Assign 0 (wordLang.Const 0)) mini.Skip)
             (mini.If asm.Lower 9 (asm.Reg 1) mini.Skip (mini.Seq (mini.Assign 0 (wordLang.Const 0)) mini.Skip)))
          (mini.If asm.Lower 10 (asm.Reg 2) mini.Skip (mini.Seq (mini.Assign 0 (wordLang.Const 0)) mini.Skip)))
       (mini.If asm.Lower 11 (asm.Reg 3) mini.Skip (mini.Seq (mini.Assign 0 (wordLang.Const 0)) mini.Skip)))) ∧
  (mc_mul_by_single2_code =
  mini.Seq (mini.Assign 0 (wordLang.Var 6))
    (mini.Seq (mini.Assign 1 (wordLang.Const 0))
       (mini.Seq (mini.Assign 2 (wordLang.Var 7))
          (mini.Seq mc_single_mul_code
             (mini.Seq (mini.Assign 12 (wordLang.Var 0))
                (mini.Seq (mini.Assign 0 (wordLang.Var 6))
                   (mini.Seq (mini.Assign 1 (wordLang.Var 2))
                      (mini.Seq (mini.Assign 2 (wordLang.Var 8))
                         (mini.Seq mc_single_mul_code
                            (mini.Seq (mini.Assign 3 (wordLang.Var 2))
                               (mini.Seq (mini.Assign 2 (wordLang.Var 0)) (mini.Seq (mini.Assign 1 (wordLang.Var 12)) (mini.Seq (mini.Delete [12, 0, 4]) mini.Skip))))))))))))) ∧
  (mc_div_r1_code =
  mini.If asm.Lower 2 (asm.Reg 1) (mini.Seq (mini.Div 0 2 2 0 1) mini.Skip)
    (mini.Seq (mini.Assign 0 (wordLang.Const 0)) (mini.Seq (mini.Assign 0 (wordLang.Op asm.Xor [wordLang.Var 0, wordLang.Op asm.Sub [(wordLang.Const 0), wordLang.Const 1]])) mini.Skip))) ∧
  (mc_top_two_code =
  mini.Loop False [2, 4]
    (mini.If asm.Equal 9 (asm.Reg 11) (mini.Seq (mini.Assign 1 (wordLang.Var 3)) (mini.Seq (mini.Delete [2, 4, 3]) mini.Skip))
       (mini.Seq (mini.Assign 3 (wordLang.Var 0))
          (mini.Seq (mini.Load 2 11 In2)
             (mini.Seq (mini.Assign 0 (wordLang.Var 8))
                (mini.Seq mc_single_mul_code
                   (mini.Seq (mini.Assign 1 (wordLang.Var 2)) (mini.Seq (mini.Assign 11 (wordLang.Op asm.Add [wordLang.Var 11, wordLang.Const 1])) (mini.Seq (mini.Delete [2, 4]) mini.Continue))))))))) ∧
  (mc_single_mul_code =
  mini.Seq (mini.Mul 0 2 0 2) (mini.Seq (mini.Add 0 4 0 (asm.Reg 1) (asm.Imm 0)) (mini.Seq (mini.Add 2 4 2 (asm.Imm 0) (asm.Reg 4)) (mini.Seq (mini.Delete [4]) mini.Skip)))) ∧
  (mc_mul_by_single_code =
  mini.Loop False [3, 0, 2, 4]
    (mini.If asm.Equal 9 (asm.Reg 11)
       (mini.Seq (mini.Store 1 10) (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [wordLang.Var 10, wordLang.Const 1])) (mini.Seq (mini.Delete [3, 0, 2, 4, 11]) mini.Skip)))
       (mini.Seq (mini.Load 2 11 In1)
          (mini.Seq (mini.Assign 0 (wordLang.Var 8))
             (mini.Seq (mini.Assign 3 (wordLang.Const 0))
                (mini.Seq mc_single_mul_add_code
                   (mini.Seq (mini.Store 0 10)
                      (mini.Seq (mini.Assign 1 (wordLang.Var 2))
                         (mini.Seq (mini.Assign 10 (wordLang.Op asm.Add [wordLang.Var 10, wordLang.Const 1]))
                            (mini.Seq (mini.Assign 11 (wordLang.Op asm.Add [wordLang.Var 11, wordLang.Const 1])) (mini.Seq (mini.Delete [3, 0, 2, 4]) mini.Continue))))))))))) ∧
  (mc_single_mul_add_code =
  mini.Seq (mini.Mul 0 2 0 2)
    (mini.Seq (mini.Add 0 4 0 (asm.Reg 1) (asm.Imm 0))
       (mini.Seq (mini.Add 2 4 2 (asm.Imm 0) (asm.Reg 4))
          (mini.Seq (mini.Add 0 4 0 (asm.Reg 3) (asm.Imm 0)) (mini.Seq (mini.Add 2 4 2 (asm.Imm 0) (asm.Reg 4)) (mini.Seq (mini.Delete [4]) mini.Skip)))))) ∧
  (mc_calc_d_code =
  mini.Loop False []
    (mini.If asm.Less 1 (asm.Imm 0) (mini.Seq (mini.Delete [1]) mini.Skip)
       (mini.Seq (mini.Assign 1 (wordLang.Op asm.Add [wordLang.Var 1, wordLang.Var 1])) (mini.Seq (mini.Assign 2 (wordLang.Op asm.Add [wordLang.Var 2, wordLang.Var 2])) mini.Continue)))) ∧
  (mc_div1_code =
  mini.Seq (mini.Assign 14 (wordLang.Var 3))
    (mini.Seq (mini.Assign 2 (wordLang.Const 0))
       (mini.Seq (mini.Assign 10 (wordLang.Var 2))
          (mini.Seq (mini.Load 9 10 In2)
             (mini.Seq (mini.Assign 10 (wordLang.Var 0))
                (mini.Seq (mini.Assign 8 (wordLang.Var 0))
                   (mini.Seq mc_simple_div_code
                      (mini.Seq (mini.Assign 6 (wordLang.Const 0))
                         (mini.Seq (mini.Assign 0 (wordLang.Var 8))
                            (mini.Seq (mini.Assign 3 (wordLang.Var 14))
                               (mini.If asm.Equal 3 (asm.Imm 0)
                                  (mini.If asm.Equal 2 (asm.Imm 0) (mini.Seq (mini.Delete [8, 9, 10, 2, 14, 1]) mini.Skip)
                                     (mini.Seq (mini.Assign 6 (wordLang.Const 1)) (mini.Seq (mini.Delete [8, 9, 10, 2, 14, 1]) mini.Skip)))
                                  (mini.Seq (mini.Assign 0 (wordLang.Const 1))
                                     (mini.Seq (mini.Assign 10 (wordLang.Const 0))
                                        (mini.Seq (mini.Store 2 10)
                                           (mini.If asm.Equal 2 (asm.Imm 0) (mini.Seq (mini.Delete [8, 9, 10, 2, 14, 1]) mini.Skip)
                                              (mini.Seq (mini.Assign 6 (wordLang.Const 1)) (mini.Seq (mini.Delete [8, 9, 10, 2, 14, 1]) mini.Skip))))))))))))))))) ∧
  (mc_simple_div_code =
  mini.Loop False [0]
    (mini.If asm.Equal 10 (asm.Imm 0) (mini.Seq (mini.Delete [0]) mini.Skip)
       (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [wordLang.Var 10, wordLang.Const 1]))
          (mini.Seq (mini.Load 0 10 In1) (mini.Seq mc_single_div_code (mini.Seq (mini.Store 0 10) (mini.Seq (mini.Delete [0]) mini.Continue))))))) ∧
  (mc_single_div_code = mini.Seq (mini.Div 0 2 2 0 9) mini.Skip) ∧
  (mc_div0_code =
  mini.Seq (mini.Assign 6 (wordLang.Var 0))
    (mini.If asm.Equal 3 (asm.Imm 0) (mini.Seq (mini.Assign 0 (wordLang.Const 0)) (mini.Seq (mini.Delete [11, 10, 1]) mini.Skip))
       (mini.Seq (mini.Assign 11 (wordLang.Var 0))
          (mini.Seq (mini.Assign 10 (wordLang.Var 1))
             (mini.Seq (mini.Assign 0 (wordLang.Const 0))
                (mini.Seq mc_mul_zero_code
                   (mini.Seq (mini.Assign 10 (wordLang.Var 11))
                      (mini.Seq mc_copy_over_code (mini.Seq (mini.Assign 0 (wordLang.Var 1)) (mini.Seq (mini.Delete [11, 10, 1]) mini.Skip)))))))))) ∧
  (mc_copy_over_code =
  mini.Loop False [0]
    (mini.If asm.Equal 10 (asm.Imm 0) (mini.Seq (mini.Delete [0, 10]) mini.Skip)
       (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [wordLang.Var 10, wordLang.Const 1])) (mini.Seq (mini.Load 0 10 In1) (mini.Seq (mini.Store 0 10) (mini.Seq (mini.Delete [0]) mini.Continue)))))) ∧
  (mc_mul_zero_code =
  mini.Loop False []
    (mini.If asm.Equal 10 (asm.Imm 0) (mini.Seq (mini.Delete [0]) mini.Skip)
       (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [wordLang.Var 10, wordLang.Const 1])) (mini.Seq (mini.Store 0 10) mini.Continue)))) ∧
  (mc_compare_code =
  mini.If asm.Lower 10 (asm.Reg 11) (mini.Seq (mini.Assign 10 (wordLang.Const 1)) (mini.Seq (mini.Delete [9, 8, 11]) mini.Skip))
    (mini.If asm.Lower 11 (asm.Reg 10) (mini.Seq (mini.Assign 10 (wordLang.Const 2)) (mini.Seq (mini.Delete [9, 8, 11]) mini.Skip))
       (mini.Seq mc_cmp_code (mini.Seq (mini.Delete [9, 8, 11]) mini.Skip)))) ∧
  (mc_cmp_code =
  mini.Loop False [9, 8]
    (mini.If asm.Equal 10 (asm.Imm 0) (mini.Seq (mini.Delete [9, 8]) mini.Skip)
       (mini.Seq (mini.Assign 10 (wordLang.Op asm.Sub [wordLang.Var 10, wordLang.Const 1]))
          (mini.Seq (mini.Load 8 10 In1)
             (mini.Seq (mini.Load 9 10 In2)
                (mini.If asm.Equal 8 (asm.Reg 9) (mini.Seq (mini.Delete [9, 8]) mini.Continue)
                   (mini.If asm.Lower 8 (asm.Reg 9) (mini.Seq (mini.Assign 10 (wordLang.Const 1)) (mini.Seq (mini.Delete [9, 8]) mini.Skip))
                      (mini.Seq (mini.Assign 10 (wordLang.Const 2)) (mini.Seq (mini.Delete [9, 8]) mini.Skip))))))))) := by
  repeat' apply And.intro
  all_goals rfl
end word_bignum

namespace Aux.M12PartH
open HOL word_bignum

/-- If `o` has a value, that value decides `P`. -/
def Dec3 (o : Option Bool) (P : Prop) : Prop :=
  (o = some true → P) ∧ (o = some false → ¬ P)

def and3 : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | some true, o => o
  | none, some false => some false
  | none, _ => none

theorem dec3_and {o o' : Option Bool} {P Q : Prop} (h : Dec3 o P) (h' : Dec3 o' Q) :
    Dec3 (and3 o o') (P ∧ Q) := by
  rcases o with _ | _ | _ <;> rcases o' with _ | _ | _ <;> simp_all [Dec3, and3]

theorem dec3_iff {o : Option Bool} {P Q : Prop} (h : Dec3 o P) (e : Q ↔ P) : Dec3 o Q := by
  rw [Dec3, e]; exact h

theorem dec3_none (P : Prop) : Dec3 none P := by simp [Dec3]
theorem dec3_true {P : Prop} (h : P) : Dec3 (some true) P := by simp [Dec3, h]

theorem dec3_nat (a b : Nat) : Dec3 (some (Nat.beq a b)) (a = b) := by
  constructor
  · intro h; exact Nat.eq_of_beq_eq_true (by simpa using h)
  · intro h; exact Nat.ne_of_beq_eq_false (by simpa using h)

def int3 (a b : Int) : Option Bool := some (@decide (a = b) (Int.instDecidableEq a b))
theorem dec3_int (a b : Int) : Dec3 (int3 a b) (a = b) := by simp [Dec3, int3]

def nats3 : List Nat → List Nat → Option Bool
  | [], [] => some true
  | a :: s, b :: t => and3 (some (Nat.beq a b)) (nats3 s t)
  | _, _ => some false
theorem dec3_nats (a b : List Nat) : Dec3 (nats3 a b) (a = b) := by
  induction a generalizing b with
  | nil => cases b <;> simp [nats3, Dec3]
  | cons x s ih =>
    cases b with
    | nil => simp [nats3, Dec3]
    | cons y t => exact dec3_iff (dec3_and (dec3_nat x y) (ih t)) (by simp)

def binop3 (a b : asm.binop) : Option Bool := some (Nat.beq a.ctorIdx b.ctorIdx)
theorem dec3_binop (a b : asm.binop) : Dec3 (binop3 a b) (a = b) := by
  cases a <;> cases b <;> simp [Dec3, binop3] <;> decide
def shift3 (a b : wordLang.shift) : Option Bool := some (Nat.beq a.ctorIdx b.ctorIdx)
theorem dec3_shift (a b : wordLang.shift) : Dec3 (shift3 a b) (a = b) := by
  cases a <;> cases b <;> simp [Dec3, shift3] <;> decide
def cmp3 (a b : asm.cmp) : Option Bool := some (Nat.beq a.ctorIdx b.ctorIdx)
theorem dec3_cmp (a b : asm.cmp) : Dec3 (cmp3 a b) (a = b) := by
  cases a <;> cases b <;> simp [Dec3, cmp3] <;> decide
def addr3 (a b : address) : Option Bool := some (Nat.beq a.ctorIdx b.ctorIdx)
theorem dec3_addr (a b : address) : Dec3 (addr3 a b) (a = b) := by
  cases a <;> cases b <;> simp [Dec3, addr3] <;> decide

def ri3 : asm.reg_imm → asm.reg_imm → Option Bool
  | .Reg a, .Reg b => some (Nat.beq a b)
  | .Imm a, .Imm b => int3 a b
  | _, _ => some false
theorem dec3_ri (a b : asm.reg_imm) : Dec3 (ri3 a b) (a = b) := by
  cases a <;> cases b
  · exact dec3_iff (dec3_nat _ _) (by simp)
  · simp [ri3, Dec3]
  · simp [ri3, Dec3]
  · exact dec3_iff (dec3_int _ _) (by simp)

def idx3 (a b : Nat) : Option Bool := match Nat.beq a b with | true => none | false => some false
theorem dec3_idx {α : Type} (f : α → Nat) (a b : α) : Dec3 (idx3 (f a) (f b)) (a = b) := by
  unfold idx3
  split
  · exact dec3_none _
  · rename_i h
    refine ⟨by simp, fun _ e => ?_⟩
    exact Nat.ne_of_beq_eq_false h (congrArg f e)

def exp3 : wordLang.exp → wordLang.exp → Option Bool
  | .Const a, .Const b => int3 a b
  | .Var a, .Var b => some (Nat.beq a b)
  | .Op o [a, b], .Op o' [a', b'] => and3 (binop3 o o') (and3 (exp3 a a') (exp3 b b'))
  | .Shift o a b, .Shift o' a' b' => and3 (shift3 o o') (and3 (exp3 a a') (exp3 b b'))
  | a, b => idx3 a.ctorIdx b.ctorIdx

theorem dec3_exp (a b : wordLang.exp) : Dec3 (exp3 a b) (a = b) := by
  fun_induction exp3 a b with
  | case1 a b => exact dec3_iff (dec3_int _ _) (by simp)
  | case2 a b => exact dec3_iff (dec3_nat _ _) (by simp)
  | case3 o a b o' a' b' h1 h2 =>
      exact dec3_iff (dec3_and (dec3_binop o o') (dec3_and h1 h2)) (by simp)
  | case4 o a b o' a' b' h1 h2 =>
      exact dec3_iff (dec3_and (dec3_shift o o') (dec3_and h1 h2)) (by simp)
  | case5 a b => exact dec3_idx wordLang.exp.ctorIdx a b

/-- Partial equality test on `mini`; it never decides equality of two `Loop` flags. -/
def mini3 : mini → mini → Option Bool
  | .Skip, .Skip => some true
  | .Assign n e, .Assign n' e' => and3 (some (Nat.beq n n')) (exp3 e e')
  | .Delete l, .Delete l' => nats3 l l'
  | .Seq a b, .Seq a' b' => and3 (mini3 a a') (mini3 b b')
  | .Load a b c, .Load a' b' c' =>
      and3 (some (Nat.beq a a')) (and3 (some (Nat.beq b b')) (addr3 c c'))
  | .Store a b, .Store a' b' => and3 (some (Nat.beq a a')) (some (Nat.beq b b'))
  | .If c r ri a b, .If c' r' ri' a' b' =>
      and3 (cmp3 c c') (and3 (some (Nat.beq r r')) (and3 (ri3 ri ri') (and3 (mini3 a a') (mini3 b b'))))
  | .Swap, .Swap => some true
  | .Add a b c d e, .Add a' b' c' d' e' =>
      and3 (some (Nat.beq a a')) (and3 (some (Nat.beq b b')) (and3 (some (Nat.beq c c'))
        (and3 (ri3 d d') (ri3 e e'))))
  | .Sub a b c d e, .Sub a' b' c' d' e' =>
      and3 (some (Nat.beq a a')) (and3 (some (Nat.beq b b')) (and3 (some (Nat.beq c c'))
        (and3 (ri3 d d') (ri3 e e'))))
  | .Mul a b c d, .Mul a' b' c' d' =>
      and3 (some (Nat.beq a a')) (and3 (some (Nat.beq b b')) (and3 (some (Nat.beq c c'))
        (some (Nat.beq d d'))))
  | .Div a b c d e, .Div a' b' c' d' e' =>
      and3 (some (Nat.beq a a')) (and3 (some (Nat.beq b b')) (and3 (some (Nat.beq c c'))
        (and3 (some (Nat.beq d d')) (some (Nat.beq e e')))))
  | .Loop _ l a, .Loop _ l' a' => and3 none (and3 (nats3 l l') (mini3 a a'))
  | .Continue, .Continue => some true
  | a, b => idx3 a.ctorIdx b.ctorIdx

theorem dec3_mini (a b : mini) : Dec3 (mini3 a b) (a = b) := by
  fun_induction mini3 a b with
  | case1 => exact dec3_true rfl
  | case2 => exact dec3_iff (dec3_and (dec3_nat _ _) (dec3_exp _ _)) (by simp)
  | case3 => exact dec3_iff (dec3_nats _ _) (by simp)
  | case4 _ _ _ _ h1 h2 => exact dec3_iff (dec3_and h1 h2) (by simp)
  | case5 => exact dec3_iff (dec3_and (dec3_nat _ _) (dec3_and (dec3_nat _ _) (dec3_addr _ _))) (by simp)
  | case6 => exact dec3_iff (dec3_and (dec3_nat _ _) (dec3_nat _ _)) (by simp)
  | case7 _ _ _ _ _ _ _ _ _ _ h1 h2 =>
      exact dec3_iff (dec3_and (dec3_cmp _ _) (dec3_and (dec3_nat _ _) (dec3_and (dec3_ri _ _)
        (dec3_and h1 h2)))) (by simp)
  | case8 => exact dec3_true rfl
  | case9 => exact dec3_iff (dec3_and (dec3_nat _ _) (dec3_and (dec3_nat _ _) (dec3_and (dec3_nat _ _)
        (dec3_and (dec3_ri _ _) (dec3_ri _ _))))) (by simp)
  | case10 => exact dec3_iff (dec3_and (dec3_nat _ _) (dec3_and (dec3_nat _ _) (dec3_and (dec3_nat _ _)
        (dec3_and (dec3_ri _ _) (dec3_ri _ _))))) (by simp)
  | case11 => exact dec3_iff (dec3_and (dec3_nat _ _) (dec3_and (dec3_nat _ _) (dec3_and (dec3_nat _ _)
        (dec3_nat _ _)))) (by simp)
  | case12 => exact dec3_iff (dec3_and (dec3_nat _ _) (dec3_and (dec3_nat _ _) (dec3_and (dec3_nat _ _)
        (dec3_and (dec3_nat _ _) (dec3_nat _ _))))) (by simp)
  | case13 f _ _ f' _ _ h =>
      exact dec3_iff (dec3_and (dec3_none (f = f')) (dec3_and (dec3_nats _ _) h)) (by simp)
  | case14 => exact dec3_true rfl
  | case15 a b => exact dec3_idx mini.ctorIdx a b

abbrev BigCode := List (mini × Nat × wordLang.prog)

def findCode (body : mini) (n : Nat) : BigCode → Option (Sum Nat Nat)
  | [] => some (.inr n)
  | (k, i, _) :: t => match mini3 k body with
      | some true => some (.inl i)
      | some false => findCode body n t
      | none => none

theorem findCode_sound (body : mini) (n : Nat) (cs : BigCode) (r : Sum Nat Nat)
    (h : findCode body n cs = some r) : has_compiled body (n, cs) = r := by
  induction cs with
  | nil => simpa [findCode, has_compiled, ALOOKUP] using h
  | cons c t ih =>
    obtain ⟨k, i, p⟩ := c
    have hd := dec3_mini k body
    unfold findCode at h
    split at h
    · rename_i he
      have := hd.1 he
      simp_all [has_compiled, ALOOKUP]
    · rename_i he
      have := hd.2 he
      simp_all [has_compiled, ALOOKUP]
    · simp at h

/-- `compile` with the code lookup done by the computable test `findCode`. -/
def compile3 (bits n : Nat) (l i : Nat) (cs : Nat × BigCode) :
    mini → Option (wordLang.prog × Nat × Nat × (Nat × BigCode))
  | .Loop _ _ body =>
      match cs with
      | (m, code) => match findCode body m code with
        | none => none
        | some (.inl index) => some (.Call (some ([i], (.LS (), .LN), .Skip, n, l)) (some index) [] none,
          l + 1, i + 1, (m, code))
        | some (.inr index) => match compile3 bits index 2 1 (m + 1, code) body with
          | none => none
          | some (c, _, _, (m', code')) => some (.Call (some ([i], (.LS (), .LN), .Skip, n, l)) (some index) [] none,
              l + 1, i + 1, (m', (body, index, c) :: code'))
  | .LoopBody b => compile3 bits n l i cs b
  | .Seq p q => match compile3 bits n l i cs p with
      | none => none
      | some (p, l, i, cs) => match compile3 bits n l i cs q with
        | none => none
        | some (q, l, i, cs) => some (.Seq p q, l, i, cs)
  | .If t r ri p q => match compile3 bits n l i cs p with
      | none => none
      | some (p, l, i, cs) => match compile3 bits n l i cs q with
        | none => none
        | some (q, l, i, cs) => match ri with
          | .Reg r2 => some (SeqTemp i r (SeqTemp (i + 1) r2 (.If t i (.Reg (i + 1)) p q)), l, i + 2, cs)
          | .Imm w => some (SeqTemp i r (.If t i (.Imm w) p q), l, i + 1, cs)
  | p => some (compile bits n l i cs p)

theorem compile3_sound (bits : Nat) (p : mini) : ∀ n l i cs r,
    compile3 bits n l i cs p = some r → compile bits n l i cs p = r := by
  induction p with
  | Loop f vs body ih =>
    rintro n l i ⟨m, code⟩ r h
    simp only [compile3] at h
    split at h
    · simp at h
    · rename_i he
      simp only [compile, findCode_sound _ _ _ _ he]
      simpa using h
    · rename_i he
      simp only [compile, findCode_sound _ _ _ _ he]
      split at h
      · simp at h
      · rename_i hc
        have := ih _ _ _ _ _ hc
        simp only [code_acc_next, this, install]
        simpa using h
  | LoopBody b ih => intro n l i cs r h; exact ih _ _ _ _ _ h
  | Seq p q ih1 ih2 =>
    intro n l i cs r h
    simp only [compile3] at h
    split at h
    · simp at h
    · rename_i h1
      split at h
      · simp at h
      · rename_i h2
        simp only [compile, ih1 _ _ _ _ _ h1, ih2 _ _ _ _ _ h2]
        simpa using h
  | If t r ri p q ih1 ih2 =>
    intro n l i cs r h
    simp only [compile3] at h
    split at h
    · simp at h
    · rename_i h1
      split at h
      · simp at h
      · rename_i h2
        simp only [compile, ih1 _ _ _ _ _ h1, ih2 _ _ _ _ _ h2]
        cases ri <;> simpa using h
  | _ => intro n l i cs r h; exact Option.some.inj h

def stubs3 (n : Nat) : Option (wordLang.prog × Nat × Nat × (Nat × BigCode)) →
    Option (List (Nat × Nat × wordLang.prog))
  | none => none
  | some (x1, _, _, (_, cs)) => some ((n, 1, .Seq x1 (.Return 0 [0])) ::
      MAP (fun (_, y, z) => (y, 1, wordLang.Seq z (.Return 0 [0]))) cs)

theorem stubs3_sound (bits n : Nat) (r : List (Nat × Nat × wordLang.prog))
    (h : stubs3 n (compile3 bits n 2 1 (n + 1, []) mc_iop_code) = some r) :
    generated_bignum_stubs bits n = r := by
  unfold stubs3 at h
  split at h
  · simp at h
  · rename_i hc
    simp only [generated_bignum_stubs, compile3_sound _ _ _ _ _ _ _ hc]
    simpa using h

end Aux.M12PartH

namespace word_bignum
set_option maxRecDepth 100000 in
/- HOL4:
generated_bignum_stubs bits n =
  [(n,1,
    Seq
      (Seq (Assign 242 (Lookup (Temp 3w)))
         (If Lower 242 (Imm 2)
            (Seq
               (Seq (Assign 2 (Lookup (Temp 3w)))
                  (If Equal 2 (Imm 0) Skip
                     (Seq (Seq (Assign 1 (Op Xor [Lookup (Temp 1w); Const 1])) (Set (Temp 1w) (Var 1))) Skip)))
               (Seq (Seq (Assign 3 (Lookup (Temp 1w))) (Set (Temp 2w) (Var 3)))
                  (Seq (Seq (Assign 4 (Lookup (Temp 0w))) (Set (Temp 1w) (Var 4)))
                     (Seq
                        (Seq (Seq (Assign 5 (Lookup (Temp 1w))) (Set (Temp 10w) (Var 5)))
                           (Seq (Seq (Assign 6 (Op And [Lookup (Temp 10w); Const 1])) (Set (Temp 10w) (Var 6)))
                              (Seq (Seq (Assign 7 (Lookup (Temp 2w))) (Set (Temp 11w) (Var 7)))
                                 (Seq (Seq (Assign 8 (Op And [Lookup (Temp 11w); Const 1])) (Set (Temp 11w) (Var 8)))
                                    (Seq (Assign 79 (Lookup (Temp 10w)))
                                       (Seq (Assign 80 (Lookup (Temp 11w)))
                                          (If Equal 79 (Reg 80)
                                             (Seq
                                                (Seq (Assign 9 (ShiftN Lsr (Lookup (Temp 1w)) 1))
                                                   (Set (Temp 1w) (Var 9)))
                                                (Seq
                                                   (Seq (Assign 10 (ShiftN Lsr (Lookup (Temp 2w)) 1))
                                                      (Set (Temp 2w) (Var 10)))
                                                   (Seq
                                                      (Seq (Seq (Assign 11 FALSE_CONST) (Set (Temp 0w) (Var 11)))
                                                         (Seq (Assign 17 (Lookup (Temp 1w)))
                                                            (Seq (Assign 18 (Lookup (Temp 2w)))
                                                               (If Lower 17 (Reg 18)
                                                                  (Seq
                                                                     (Seq (Assign 12 (Lookup (Temp 31w)))
                                                                        (Seq (Set (Temp 31w) (Lookup (Temp 30w)))
                                                                           (Set (Temp 30w) (Var 12))))
                                                                     (Seq
                                                                        (Seq (Assign 13 (Const 1))
                                                                           (Set (Temp 0w) (Var 13))) (Seq Skip Skip)))
                                                                  (Seq
                                                                     (Seq (Assign 14 (Lookup (Temp 1w)))
                                                                        (Set (Temp 8w) (Var 14)))
                                                                     (Seq
                                                                        (Seq (Assign 15 (Lookup (Temp 2w)))
                                                                           (Set (Temp 1w) (Var 15)))
                                                                        (Seq
                                                                           (Seq (Assign 16 (Lookup (Temp 8w)))
                                                                              (Set (Temp 2w) (Var 16))) (Seq Skip Skip))))))))
                                                      (Seq (Seq (Assign 19 FALSE_CONST) (Set (Temp 8w) (Var 19)))
                                                         (Seq
                                                            (Seq (Assign 20 (Lookup (Temp 8w))) (Set (Temp 9w) (Var 20)))
                                                            (Seq
                                                               (Seq (Assign 21 (Lookup (Temp 8w)))
                                                                  (Set (Temp 10w) (Var 21)))
                                                               (Seq
                                                                  (Seq
                                                                     (Seq
                                                                        (Assign 22
                                                                           (Op Sub [Lookup (Temp 2w); Lookup (Temp 1w)]))
                                                                        (Set (Temp 2w) (Var 22)))
                                                                     (Seq
                                                                        (Seq
                                                                           (Seq
                                                                              (Assign 23
                                                                                 (Op Add [Lookup (Temp 1w); Const 1]))
                                                                              (Set (Temp 1w) (Var 23)))
                                                                           (Seq
                                                                              (Seq
                                                                                 (Assign 24
                                                                                    (Op Add [Lookup (Temp 2w); Const 1]))
                                                                                 (Set (Temp 2w) (Var 24)))
                                                                              (Seq
                                                                                 (Seq (Assign 25 FALSE_CONST)
                                                                                    (Set (Temp 3w) (Var 25)))
                                                                                 (Seq
                                                                                    (Call
                                                                                       (SOME ([26],(⦕ 0 ⦖,LN),Skip,n,2))
                                                                                       (SOME (n + 1)) [] NONE)
                                                                                    (Seq
                                                                                       (Seq
                                                                                          (Assign 27 (Lookup (Temp 2w)))
                                                                                          (Set (Temp 1w) (Var 27)))
                                                                                       (Seq
                                                                                          (Seq (Assign 28 FALSE_CONST)
                                                                                             (Set (Temp 9w) (Var 28)))
                                                                                          (Seq
                                                                                             (Call
                                                                                                (SOME
                                                                                                   ([29],(⦕ 0 ⦖,LN),
                                                                                                    Skip,n,3))
                                                                                                (SOME (n + 2)) [] NONE)
                                                                                             (Seq
                                                                                                (Assign 34
                                                                                                   (Lookup (Temp 3w)))
                                                                                                (If Equal 34 (Imm 0)
                                                                                                   (Seq Skip Skip)
                                                                                                   (Seq
                                                                                                      (Seq
                                                                                                         (Assign 30
                                                                                                            (Const 1))
                                                                                                         (Set (Temp 8w)
                                                                                                            (Var 30)))
                                                                                                      (Seq
                                                                                                         (Seq
                                                                                                            (Assign 31
                                                                                                               (Lookup
                                                                                                                  (Temp
                                                                                                                     8w)))
                                                                                                            (Seq
                                                                                                               (Assign
                                                                                                                  32
                                                                                                                  (Op
                                                                                                                     Add
                                                                                                                     [Lookup
                                                                                                                        (Temp
                                                                                                                           29w);
                                                                                                                      ShiftN
                                                                                                                        Lsl
                                                                                                                        (Lookup
                                                                                                                           (Temp
                                                                                                                              10w))
                                                                                                                        (if
                                                                                                                           bits =
                                                                                                                           32
                                                                                                                         then
                                                                                                                           2
                                                                                                                         else
                                                                                                                           3)]))
                                                                                                               (Store
                                                                                                                  (Var
                                                                                                                     32)
                                                                                                                  31)))
                                                                                                         (Seq
                                                                                                            (Seq
                                                                                                               (Assign
                                                                                                                  33
                                                                                                                  (Op
                                                                                                                     Add
                                                                                                                     [Lookup
                                                                                                                        (Temp
                                                                                                                           10w);
                                                                                                                      Const
                                                                                                                        1]))
                                                                                                               (Set
                                                                                                                  (Temp
                                                                                                                     10w)
                                                                                                                  (Var
                                                                                                                     33)))
                                                                                                            (Seq Skip
                                                                                                               Skip)))))))))))))
                                                                        (Seq Skip Skip)))
                                                                  (Seq
                                                                     (Seq (Assign 36 (Lookup (Temp 0w)))
                                                                        (If Equal 36 (Imm 0) (Seq Skip Skip)
                                                                           (Seq
                                                                              (Seq (Assign 35 (Lookup (Temp 31w)))
                                                                                 (Seq
                                                                                    (Set (Temp 31w) (Lookup (Temp 30w)))
                                                                                    (Set (Temp 30w) (Var 35))))
                                                                              (Seq Skip Skip))))
                                                                     (Seq
                                                                        (Seq
                                                                           (Assign 37 (ShiftN Lsl (Lookup (Temp 10w)) 1))
                                                                           (Set (Temp 10w) (Var 37)))
                                                                        (Seq
                                                                           (Seq
                                                                              (Assign 38
                                                                                 (Op Add
                                                                                    [Lookup (Temp 10w);
                                                                                     Lookup (Temp 11w)]))
                                                                              (Set (Temp 10w) (Var 38))) (Seq Skip Skip)))))))))))
                                             (Seq (Seq (Assign 39 (Lookup (Temp 10w))) (Set (Temp 12w) (Var 39)))
                                                (Seq (Seq (Assign 40 (Lookup (Temp 1w))) (Set (Temp 10w) (Var 40)))
                                                   (Seq
                                                      (Seq (Assign 41 (ShiftN Lsr (Lookup (Temp 10w)) 1))
                                                         (Set (Temp 10w) (Var 41)))
                                                      (Seq
                                                         (Seq (Assign 42 (Lookup (Temp 2w))) (Set (Temp 11w) (Var 42)))
                                                         (Seq
                                                            (Seq (Assign 43 (ShiftN Lsr (Lookup (Temp 11w)) 1))
                                                               (Set (Temp 11w) (Var 43)))
                                                            (Seq
                                                               (Seq (Assign 49 (Lookup (Temp 10w)))
                                                                  (Seq (Assign 50 (Lookup (Temp 11w)))
                                                                     (If Lower 49 (Reg 50)
                                                                        (Seq
                                                                           (Seq (Assign 44 (Const 1))
                                                                              (Set (Temp 10w) (Var 44))) (Seq Skip Skip))
                                                                        (Seq (Assign 47 (Lookup (Temp 11w)))
                                                                           (Seq (Assign 48 (Lookup (Temp 10w)))
                                                                              (If Lower 47 (Reg 48)
                                                                                 (Seq
                                                                                    (Seq (Assign 45 TRUE_CONST)
                                                                                       (Set (Temp 10w) (Var 45)))
                                                                                    (Seq Skip Skip))
                                                                                 (Seq
                                                                                    (Call
                                                                                       (SOME ([46],(⦕ 0 ⦖,LN),Skip,n,4))
                                                                                       (SOME (n + 3)) [] NONE)
                                                                                    (Seq Skip Skip))))))))
                                                               (Seq (Assign 78 (Lookup (Temp 10w)))
                                                                  (If Equal 78 (Imm 0) (Seq Skip Skip)
                                                                     (Seq
                                                                        (Seq
                                                                           (Seq (Assign 51 FALSE_CONST)
                                                                              (Set (Temp 0w) (Var 51)))
                                                                           (Seq (Assign 58 (Lookup (Temp 10w)))
                                                                              (If Equal 58 (Imm 1)
                                                                                 (Seq
                                                                                    (Seq (Assign 52 (Lookup (Temp 31w)))
                                                                                       (Seq
                                                                                          (Set (Temp 31w)
                                                                                             (Lookup (Temp 30w)))
                                                                                          (Set (Temp 30w) (Var 52))))
                                                                                    (Seq
                                                                                       (Seq
                                                                                          (Assign 53
                                                                                             (Op Xor
                                                                                                [Lookup (Temp 12w);
                                                                                                 Const 1]))
                                                                                          (Set (Temp 12w) (Var 53)))
                                                                                       (Seq
                                                                                          (Seq (Assign 54 (Const 1))
                                                                                             (Set (Temp 0w) (Var 54)))
                                                                                          (Seq Skip Skip))))
                                                                                 (Seq
                                                                                    (Seq (Assign 55 (Lookup (Temp 1w)))
                                                                                       (Set (Temp 8w) (Var 55)))
                                                                                    (Seq
                                                                                       (Seq
                                                                                          (Assign 56 (Lookup (Temp 2w)))
                                                                                          (Set (Temp 1w) (Var 56)))
                                                                                       (Seq
                                                                                          (Seq
                                                                                             (Assign 57
                                                                                                (Lookup (Temp 8w)))
                                                                                             (Set (Temp 2w) (Var 57)))
                                                                                          (Seq Skip Skip)))))))
                                                                        (Seq
                                                                           (Seq (Assign 59 FALSE_CONST)
                                                                              (Set (Temp 8w) (Var 59)))
                                                                           (Seq
                                                                              (Seq (Assign 60 (Lookup (Temp 8w)))
                                                                                 (Set (Temp 9w) (Var 60)))
                                                                              (Seq
                                                                                 (Seq (Assign 61 (Lookup (Temp 8w)))
                                                                                    (Set (Temp 10w) (Var 61)))
                                                                                 (Seq
                                                                                    (Seq
                                                                                       (Assign 62
                                                                                          (ShiftN Lsr (Lookup (Temp 1w))
                                                                                             1))
                                                                                       (Set (Temp 1w) (Var 62)))
                                                                                    (Seq
                                                                                       (Seq
                                                                                          (Assign 63
                                                                                             (ShiftN Lsr
                                                                                                (Lookup (Temp 2w)) 1))
                                                                                          (Set (Temp 2w) (Var 63)))
                                                                                       (Seq
                                                                                          (Seq
                                                                                             (Seq
                                                                                                (Assign 64
                                                                                                   (Op Sub
                                                                                                      [Lookup (Temp 2w);
                                                                                                       Lookup (Temp 1w)]))
                                                                                                (Set (Temp 2w) (Var 64)))
                                                                                             (Seq
                                                                                                (Seq
                                                                                                   (Seq
                                                                                                      (Assign 65
                                                                                                         (Op Add
                                                                                                            [Lookup
                                                                                                               (Temp 1w);
                                                                                                             Const 1]))
                                                                                                      (Set (Temp 1w)
                                                                                                         (Var 65)))
                                                                                                   (Seq
                                                                                                      (Seq
                                                                                                         (Assign 66
                                                                                                            (Op Add
                                                                                                               [Lookup
                                                                                                                  (Temp
                                                                                                                     2w);
                                                                                                                Const 1]))
                                                                                                         (Set (Temp 2w)
                                                                                                            (Var 66)))
                                                                                                      (Seq
                                                                                                         (Seq
                                                                                                            (Assign 67
                                                                                                               (Const 1))
                                                                                                            (Set
                                                                                                               (Temp 3w)
                                                                                                               (Var 67)))
                                                                                                         (Seq
                                                                                                            (Seq
                                                                                                               (Assign
                                                                                                                  68
                                                                                                                  (Op
                                                                                                                     Sub
                                                                                                                     [Lookup
                                                                                                                        (Temp
                                                                                                                           8w);
                                                                                                                      FALSE_CONST]))
                                                                                                               (Set
                                                                                                                  (Temp
                                                                                                                     8w)
                                                                                                                  (Var
                                                                                                                     68)))
                                                                                                            (Seq
                                                                                                               (Call
                                                                                                                  (SOME
                                                                                                                     ([69],
                                                                                                                      (⦕
                                                                                                                         0
                                                                                                                       ⦖,
                                                                                                                       LN),
                                                                                                                      Skip,
                                                                                                                      n,
                                                                                                                      5))
                                                                                                                  (SOME
                                                                                                                     (n +
                                                                                                                      4))
                                                                                                                  []
                                                                                                                  NONE)
                                                                                                               (Seq
                                                                                                                  (Seq
                                                                                                                     (Assign
                                                                                                                        70
                                                                                                                        (Lookup
                                                                                                                           (Temp
                                                                                                                              2w)))
                                                                                                                     (Set
                                                                                                                        (Temp
                                                                                                                           1w)
                                                                                                                        (Var
                                                                                                                           70)))
                                                                                                                  (Seq
                                                                                                                     (Seq
                                                                                                                        (Assign
                                                                                                                           71
                                                                                                                           FALSE_CONST)
                                                                                                                        (Set
                                                                                                                           (Temp
                                                                                                                              9w)
                                                                                                                           (Var
                                                                                                                              71)))
                                                                                                                     (Seq
                                                                                                                        (Call
                                                                                                                           (SOME
                                                                                                                              ([72],
                                                                                                                               (⦕
                                                                                                                                  0
                                                                                                                                ⦖,
                                                                                                                                LN),
                                                                                                                               Skip,
                                                                                                                               n,
                                                                                                                               6))
                                                                                                                           (SOME
                                                                                                                              (n +
                                                                                                                               5))
                                                                                                                           []
                                                                                                                           NONE)
                                                                                                                        (Seq
                                                                                                                           Skip
                                                                                                                           Skip)))))))))
                                                                                                (Seq
                                                                                                   (Call
                                                                                                      (SOME
                                                                                                         ([73],
                                                                                                          (⦕ 0 ⦖,LN),
                                                                                                          Skip,n,7))
                                                                                                      (SOME (n + 6)) []
                                                                                                      NONE)
                                                                                                   (Seq Skip Skip))))
                                                                                          (Seq
                                                                                             (Seq
                                                                                                (Assign 75
                                                                                                   (Lookup (Temp 0w)))
                                                                                                (If Equal 75 (Imm 0)
                                                                                                   (Seq Skip Skip)
                                                                                                   (Seq
                                                                                                      (Seq
                                                                                                         (Assign 74
                                                                                                            (Lookup
                                                                                                               (Temp 31w)))
                                                                                                         (Seq
                                                                                                            (Set
                                                                                                               (Temp 31w)
                                                                                                               (Lookup
                                                                                                                  (Temp
                                                                                                                     30w)))
                                                                                                            (Set
                                                                                                               (Temp 30w)
                                                                                                               (Var 74))))
                                                                                                      (Seq Skip Skip))))
                                                                                             (Seq
                                                                                                (Seq
                                                                                                   (Assign 76
                                                                                                      (ShiftN Lsl
                                                                                                         (Lookup
                                                                                                            (Temp 10w))
                                                                                                         1))
                                                                                                   (Set (Temp 10w)
                                                                                                      (Var 76)))
                                                                                                (Seq
                                                                                                   (Seq
                                                                                                      (Assign 77
                                                                                                         (Op Add
                                                                                                            [Lookup
                                                                                                               (Temp 10w);
                                                                                                             Lookup
                                                                                                               (Temp 12w)]))
                                                                                                      (Set (Temp 10w)
                                                                                                         (Var 77)))
                                                                                                   (Seq Skip Skip))))))))))))))))))))))))))
                        (Seq Skip Skip)))))
            (Seq (Assign 241 (Lookup (Temp 3w)))
               (If Equal 241 (Imm 4)
                  (Seq (Seq (Assign 81 (Lookup (Temp 1w))) (Set (Temp 2w) (Var 81)))
                     (Seq (Seq (Assign 82 (Lookup (Temp 0w))) (Set (Temp 1w) (Var 82)))
                        (Seq
                           (Seq (Seq (Assign 83 FALSE_CONST) (Set (Temp 10w) (Var 83)))
                              (Seq (Assign 108 (Lookup (Temp 1w)))
                                 (If Equal 108 (Imm 0) (Seq Skip Skip)
                                    (Seq (Assign 107 (Lookup (Temp 2w)))
                                       (If Equal 107 (Imm 0) (Seq Skip Skip)
                                          (Seq (Seq (Assign 84 FALSE_CONST) (Set (Temp 0w) (Var 84)))
                                             (Seq (Seq (Assign 85 (Lookup (Temp 2w))) (Set (Temp 10w) (Var 85)))
                                                (Seq
                                                   (Seq (Assign 86 (ShiftN Lsr (Lookup (Temp 10w)) 1))
                                                      (Set (Temp 10w) (Var 86)))
                                                   (Seq (Call (SOME ([87],(⦕ 0 ⦖,LN),Skip,n,8)) (SOME (n + 7)) [] NONE)
                                                      (Seq
                                                         (Seq (Assign 88 (Lookup (Temp 1w))) (Set (Temp 10w) (Var 88)))
                                                         (Seq
                                                            (Seq (Assign 89 (Op And [Lookup (Temp 10w); Const 1]))
                                                               (Set (Temp 10w) (Var 89)))
                                                            (Seq
                                                               (Seq (Assign 90 (Lookup (Temp 2w)))
                                                                  (Set (Temp 11w) (Var 90)))
                                                               (Seq
                                                                  (Seq (Assign 91 (Op And [Lookup (Temp 11w); Const 1]))
                                                                     (Set (Temp 11w) (Var 91)))
                                                                  (Seq
                                                                     (Seq (Assign 94 (Lookup (Temp 10w)))
                                                                        (Seq (Assign 95 (Lookup (Temp 11w)))
                                                                           (If Equal 94 (Reg 95)
                                                                              (Seq
                                                                                 (Seq (Assign 92 FALSE_CONST)
                                                                                    (Set (Temp 13w) (Var 92))) Skip)
                                                                              (Seq
                                                                                 (Seq (Assign 93 (Const 1))
                                                                                    (Set (Temp 13w) (Var 93))) Skip))))
                                                                     (Seq
                                                                        (Seq (Assign 96 (Lookup (Temp 1w)))
                                                                           (Set (Temp 7w) (Var 96)))
                                                                        (Seq
                                                                           (Seq
                                                                              (Assign 97
                                                                                 (ShiftN Lsr (Lookup (Temp 7w)) 1))
                                                                              (Set (Temp 7w) (Var 97)))
                                                                           (Seq
                                                                              (Seq (Assign 98 (Lookup (Temp 2w)))
                                                                                 (Set (Temp 9w) (Var 98)))
                                                                              (Seq
                                                                                 (Seq
                                                                                    (Assign 99
                                                                                       (ShiftN Lsr (Lookup (Temp 9w)) 1))
                                                                                    (Set (Temp 9w) (Var 99)))
                                                                                 (Seq
                                                                                    (Seq (Assign 100 FALSE_CONST)
                                                                                       (Set (Temp 10w) (Var 100)))
                                                                                    (Seq
                                                                                       (Seq (Assign 101 FALSE_CONST)
                                                                                          (Set (Temp 12w) (Var 101)))
                                                                                       (Seq
                                                                                          (Call
                                                                                             (SOME
                                                                                                ([102],(⦕ 0 ⦖,LN),Skip,
                                                                                                 n,9)) (SOME (n + 8)) []
                                                                                             NONE)
                                                                                          (Seq
                                                                                             (Seq
                                                                                                (Assign 103 FALSE_CONST)
                                                                                                (Set (Temp 8w) (Var 103)))
                                                                                             (Seq
                                                                                                (Call
                                                                                                   (SOME
                                                                                                      ([104],(⦕ 0 ⦖,LN),
                                                                                                       Skip,n,10))
                                                                                                   (SOME (n + 6)) []
                                                                                                   NONE)
                                                                                                (Seq
                                                                                                   (Seq
                                                                                                      (Assign 105
                                                                                                         (ShiftN Lsl
                                                                                                            (Lookup
                                                                                                               (Temp 10w))
                                                                                                            1))
                                                                                                      (Set (Temp 10w)
                                                                                                         (Var 105)))
                                                                                                   (Seq
                                                                                                      (Seq
                                                                                                         (Assign 106
                                                                                                            (Op Add
                                                                                                               [Lookup
                                                                                                                  (Temp
                                                                                                                     10w);
                                                                                                                Lookup
                                                                                                                  (Temp
                                                                                                                     13w)]))
                                                                                                         (Set (Temp 10w)
                                                                                                            (Var 106)))
                                                                                                      (Seq Skip Skip))))))))))))))))))))))))))
                           (Seq Skip Skip))))
                  (Seq (Seq (Assign 109 (Op Sub [Lookup (Temp 3w); Const 5])) (Set (Temp 3w) (Var 109)))
                     (Seq (Seq (Assign 110 (Lookup (Temp 0w))) (Set (Temp 10w) (Var 110)))
                        (Seq (Seq (Assign 111 (Lookup (Temp 1w))) (Set (Temp 11w) (Var 111)))
                           (Seq
                              (Seq (Seq (Assign 112 (ShiftN Lsr (Lookup (Temp 10w)) 1)) (Set (Temp 0w) (Var 112)))
                                 (Seq (Seq (Assign 113 (ShiftN Lsr (Lookup (Temp 11w)) 1)) (Set (Temp 1w) (Var 113)))
                                    (Seq
                                       (Seq (Assign 114 (Op Xor [Lookup (Temp 10w); Lookup (Temp 11w)]))
                                          (Set (Temp 10w) (Var 114)))
                                       (Seq
                                          (Seq (Assign 115 (Op And [Lookup (Temp 10w); Const 1]))
                                             (Set (Temp 10w) (Var 115)))
                                          (Seq (Seq (Assign 116 (Lookup (Temp 10w))) (Set (Temp 20w) (Var 116)))
                                             (Seq (Seq (Assign 117 (Lookup (Temp 11w))) (Set (Temp 21w) (Var 117)))
                                                (Seq
                                                   (Seq (Assign 201 (Lookup (Temp 0w)))
                                                      (Seq (Assign 202 (Lookup (Temp 1w)))
                                                         (If Lower 201 (Reg 202)
                                                            (Seq
                                                               (Seq
                                                                  (Seq (Assign 118 (Lookup (Temp 0w)))
                                                                     (Set (Temp 6w) (Var 118)))
                                                                  (Seq (Assign 127 (Lookup (Temp 3w)))
                                                                     (If Equal 127 (Imm 0)
                                                                        (Seq
                                                                           (Seq (Assign 119 FALSE_CONST)
                                                                              (Set (Temp 0w) (Var 119))) (Seq Skip Skip))
                                                                        (Seq
                                                                           (Seq (Assign 120 (Lookup (Temp 0w)))
                                                                              (Set (Temp 11w) (Var 120)))
                                                                           (Seq
                                                                              (Seq (Assign 121 (Lookup (Temp 1w)))
                                                                                 (Set (Temp 10w) (Var 121)))
                                                                              (Seq
                                                                                 (Seq (Assign 122 FALSE_CONST)
                                                                                    (Set (Temp 0w) (Var 122)))
                                                                                 (Seq
                                                                                    (Call
                                                                                       (SOME
                                                                                          ([123],(⦕ 0 ⦖,LN),Skip,n,11))
                                                                                       (SOME (n + 7)) [] NONE)
                                                                                    (Seq
                                                                                       (Seq
                                                                                          (Assign 124
                                                                                             (Lookup (Temp 11w)))
                                                                                          (Set (Temp 10w) (Var 124)))
                                                                                       (Seq
                                                                                          (Call
                                                                                             (SOME
                                                                                                ([125],(⦕ 0 ⦖,LN),Skip,
                                                                                                 n,12)) (SOME (n + 10))
                                                                                             [] NONE)
                                                                                          (Seq
                                                                                             (Seq
                                                                                                (Assign 126
                                                                                                   (Lookup (Temp 1w)))
                                                                                                (Set (Temp 0w) (Var 126)))
                                                                                             (Seq Skip Skip)))))))))))
                                                               (Seq Skip Skip))
                                                            (Seq (Assign 200 (Lookup (Temp 1w)))
                                                               (If Equal 200 (Imm 1)
                                                                  (Seq
                                                                     (Seq
                                                                        (Seq (Assign 128 (Lookup (Temp 3w)))
                                                                           (Set (Temp 14w) (Var 128)))
                                                                        (Seq
                                                                           (Seq (Assign 129 FALSE_CONST)
                                                                              (Set (Temp 2w) (Var 129)))
                                                                           (Seq
                                                                              (Seq (Assign 130 (Lookup (Temp 2w)))
                                                                                 (Set (Temp 10w) (Var 130)))
                                                                              (Seq
                                                                                 (Seq
                                                                                    (Assign 131
                                                                                       (Op Add
                                                                                          [Lookup (Temp 30w);
                                                                                           ShiftN Lsl
                                                                                             (Lookup (Temp 10w))
                                                                                             (if bits = 32 then 2 else 3)]))
                                                                                    (Seq (Assign 132 (Load (Var 131)))
                                                                                       (Set (Temp 9w) (Var 132))))
                                                                                 (Seq
                                                                                    (Seq (Assign 133 (Lookup (Temp 0w)))
                                                                                       (Set (Temp 10w) (Var 133)))
                                                                                    (Seq
                                                                                       (Seq
                                                                                          (Assign 134 (Lookup (Temp 0w)))
                                                                                          (Set (Temp 8w) (Var 134)))
                                                                                       (Seq
                                                                                          (Call
                                                                                             (SOME
                                                                                                ([135],(⦕ 0 ⦖,LN),Skip,
                                                                                                 n,13)) (SOME (n + 11))
                                                                                             [] NONE)
                                                                                          (Seq
                                                                                             (Seq
                                                                                                (Assign 136 FALSE_CONST)
                                                                                                (Set (Temp 6w) (Var 136)))
                                                                                             (Seq
                                                                                                (Seq
                                                                                                   (Assign 137
                                                                                                      (Lookup (Temp 8w)))
                                                                                                   (Set (Temp 0w)
                                                                                                      (Var 137)))
                                                                                                (Seq
                                                                                                   (Seq
                                                                                                      (Assign 138
                                                                                                         (Lookup
                                                                                                            (Temp 14w)))
                                                                                                      (Set (Temp 3w)
                                                                                                         (Var 138)))
                                                                                                   (Seq
                                                                                                      (Assign 147
                                                                                                         (Lookup
                                                                                                            (Temp 3w)))
                                                                                                      (If Equal 147
                                                                                                         (Imm 0)
                                                                                                         (Seq
                                                                                                            (Assign 140
                                                                                                               (Lookup
                                                                                                                  (Temp
                                                                                                                     2w)))
                                                                                                            (If Equal
                                                                                                               140
                                                                                                               (Imm 0)
                                                                                                               (Seq Skip
                                                                                                                  Skip)
                                                                                                               (Seq
                                                                                                                  (Seq
                                                                                                                     (Assign
                                                                                                                        139
                                                                                                                        (Const
                                                                                                                           1))
                                                                                                                     (Set
                                                                                                                        (Temp
                                                                                                                           6w)
                                                                                                                        (Var
                                                                                                                           139)))
                                                                                                                  (Seq
                                                                                                                     Skip
                                                                                                                     Skip))))
                                                                                                         (Seq
                                                                                                            (Seq
                                                                                                               (Assign
                                                                                                                  141
                                                                                                                  (Const
                                                                                                                     1))
                                                                                                               (Set
                                                                                                                  (Temp
                                                                                                                     0w)
                                                                                                                  (Var
                                                                                                                     141)))
                                                                                                            (Seq
                                                                                                               (Seq
                                                                                                                  (Assign
                                                                                                                     142
                                                                                                                     FALSE_CONST)
                                                                                                                  (Set
                                                                                                                     (Temp
                                                                                                                        10w)
                                                                                                                     (Var
                                                                                                                        142)))
                                                                                                               (Seq
                                                                                                                  (Seq
                                                                                                                     (Assign
                                                                                                                        143
                                                                                                                        (Lookup
                                                                                                                           (Temp
                                                                                                                              2w)))
                                                                                                                     (Seq
                                                                                                                        (Assign
                                                                                                                           144
                                                                                                                           (Op
                                                                                                                              Add
                                                                                                                              [Lookup
                                                                                                                                 (Temp
                                                                                                                                    29w);
                                                                                                                               ShiftN
                                                                                                                                 Lsl
                                                                                                                                 (Lookup
                                                                                                                                    (Temp
                                                                                                                                       10w))
                                                                                                                                 (if
                                                                                                                                    bits =
                                                                                                                                    32
                                                                                                                                  then
                                                                                                                                    2
                                                                                                                                  else
                                                                                                                                    3)]))
                                                                                                                        (Store
                                                                                                                           (Var
                                                                                                                              144)
                                                                                                                           143)))
                                                                                                                  (Seq
                                                                                                                     (Assign
                                                                                                                        146
                                                                                                                        (Lookup
                                                                                                                           (Temp
                                                                                                                              2w)))
                                                                                                                     (If
                                                                                                                        Equal
                                                                                                                        146
                                                                                                                        (Imm
                                                                                                                           0)
                                                                                                                        (Seq
                                                                                                                           Skip
                                                                                                                           Skip)
                                                                                                                        (Seq
                                                                                                                           (Seq
                                                                                                                              (Assign
                                                                                                                                 145
                                                                                                                                 (Const
                                                                                                                                    1))
                                                                                                                              (Set
                                                                                                                                 (Temp
                                                                                                                                    6w)
                                                                                                                                 (Var
                                                                                                                                    145)))
                                                                                                                           (Seq
                                                                                                                              Skip
                                                                                                                              Skip)))))))))))))))))))
                                                                     (Seq Skip Skip))
                                                                  (Seq
                                                                     (Seq (Assign 148 (Lookup (Temp 3w)))
                                                                        (Set (Temp 18w) (Var 148)))
                                                                     (Seq
                                                                        (Seq (Assign 149 (Lookup (Temp 0w)))
                                                                           (Set (Temp 19w) (Var 149)))
                                                                        (Seq
                                                                           (Seq (Assign 150 (Lookup (Temp 1w)))
                                                                              (Set (Temp 7w) (Var 150)))
                                                                           (Seq
                                                                              (Seq (Assign 151 (Lookup (Temp 0w)))
                                                                                 (Set (Temp 9w) (Var 151)))
                                                                              (Seq
                                                                                 (Seq (Assign 152 (Lookup (Temp 1w)))
                                                                                    (Set (Temp 10w) (Var 152)))
                                                                                 (Seq
                                                                                    (Seq
                                                                                       (Assign 153
                                                                                          (Op Sub
                                                                                             [Lookup (Temp 10w);
                                                                                              Const 1]))
                                                                                       (Set (Temp 10w) (Var 153)))
                                                                                    (Seq
                                                                                       (Seq
                                                                                          (Assign 154
                                                                                             (Op Add
                                                                                                [Lookup (Temp 30w);
                                                                                                 ShiftN Lsl
                                                                                                   (Lookup (Temp 10w))
                                                                                                   (if bits = 32 then 2
                                                                                                    else 3)]))
                                                                                          (Seq
                                                                                             (Assign 155
                                                                                                (Load (Var 154)))
                                                                                             (Set (Temp 1w) (Var 155))))
                                                                                       (Seq
                                                                                          (Seq (Assign 156 (Const 1))
                                                                                             (Set (Temp 2w) (Var 156)))
                                                                                          (Seq
                                                                                             (Call
                                                                                                (SOME
                                                                                                   ([157],(⦕ 0 ⦖,LN),
                                                                                                    Skip,n,14))
                                                                                                (SOME (n + 12)) [] NONE)
                                                                                             (Seq
                                                                                                (Seq
                                                                                                   (Seq
                                                                                                      (Assign 158
                                                                                                         FALSE_CONST)
                                                                                                      (Set (Temp 1w)
                                                                                                         (Var 158)))
                                                                                                   (Seq
                                                                                                      (Seq
                                                                                                         (Assign 159
                                                                                                            (Lookup
                                                                                                               (Temp 2w)))
                                                                                                         (Set (Temp 8w)
                                                                                                            (Var 159)))
                                                                                                      (Seq
                                                                                                         (Seq
                                                                                                            (Assign 160
                                                                                                               (Lookup
                                                                                                                  (Temp
                                                                                                                     1w)))
                                                                                                            (Set
                                                                                                               (Temp 10w)
                                                                                                               (Var 160)))
                                                                                                         (Seq
                                                                                                            (Seq
                                                                                                               (Assign
                                                                                                                  161
                                                                                                                  (Lookup
                                                                                                                     (Temp
                                                                                                                        1w)))
                                                                                                               (Set
                                                                                                                  (Temp
                                                                                                                     11w)
                                                                                                                  (Var
                                                                                                                     161)))
                                                                                                            (Seq
                                                                                                               (Call
                                                                                                                  (SOME
                                                                                                                     ([162],
                                                                                                                      (⦕
                                                                                                                         0
                                                                                                                       ⦖,
                                                                                                                       LN),
                                                                                                                      Skip,
                                                                                                                      n,
                                                                                                                      15))
                                                                                                                  (SOME
                                                                                                                     (n +
                                                                                                                      13))
                                                                                                                  []
                                                                                                                  NONE)
                                                                                                               (Seq
                                                                                                                  (Seq
                                                                                                                     (Assign
                                                                                                                        163
                                                                                                                        FALSE_CONST)
                                                                                                                     (Set
                                                                                                                        (Temp
                                                                                                                           1w)
                                                                                                                        (Var
                                                                                                                           163)))
                                                                                                                  (Seq
                                                                                                                     (Seq
                                                                                                                        (Assign
                                                                                                                           164
                                                                                                                           (Lookup
                                                                                                                              (Temp
                                                                                                                                 1w)))
                                                                                                                        (Seq
                                                                                                                           (Assign
                                                                                                                              165
                                                                                                                              (Op
                                                                                                                                 Add
                                                                                                                                 [Lookup
                                                                                                                                    (Temp
                                                                                                                                       29w);
                                                                                                                                  ShiftN
                                                                                                                                    Lsl
                                                                                                                                    (Lookup
                                                                                                                                       (Temp
                                                                                                                                          10w))
                                                                                                                                    (if
                                                                                                                                       bits =
                                                                                                                                       32
                                                                                                                                     then
                                                                                                                                       2
                                                                                                                                     else
                                                                                                                                       3)]))
                                                                                                                           (Store
                                                                                                                              (Var
                                                                                                                                 165)
                                                                                                                              164)))
                                                                                                                     (Seq
                                                                                                                        (Seq
                                                                                                                           (Assign
                                                                                                                              166
                                                                                                                              FALSE_CONST)
                                                                                                                           (Set
                                                                                                                              (Temp
                                                                                                                                 0w)
                                                                                                                              (Var
                                                                                                                                 166)))
                                                                                                                        (Seq
                                                                                                                           (Seq
                                                                                                                              (Assign
                                                                                                                                 167
                                                                                                                                 (Lookup
                                                                                                                                    (Temp
                                                                                                                                       0w)))
                                                                                                                              (Set
                                                                                                                                 (Temp
                                                                                                                                    1w)
                                                                                                                                 (Var
                                                                                                                                    167)))
                                                                                                                           (Seq
                                                                                                                              (Seq
                                                                                                                                 (Assign
                                                                                                                                    168
                                                                                                                                    (Lookup
                                                                                                                                       (Temp
                                                                                                                                          0w)))
                                                                                                                                 (Set
                                                                                                                                    (Temp
                                                                                                                                       3w)
                                                                                                                                    (Var
                                                                                                                                       168)))
                                                                                                                              (Seq
                                                                                                                                 (Seq
                                                                                                                                    (Assign
                                                                                                                                       169
                                                                                                                                       (Lookup
                                                                                                                                          (Temp
                                                                                                                                             0w)))
                                                                                                                                    (Set
                                                                                                                                       (Temp
                                                                                                                                          11w)
                                                                                                                                       (Var
                                                                                                                                          169)))
                                                                                                                                 (Seq
                                                                                                                                    (Seq
                                                                                                                                       (Assign
                                                                                                                                          170
                                                                                                                                          (Lookup
                                                                                                                                             (Temp
                                                                                                                                                7w)))
                                                                                                                                       (Set
                                                                                                                                          (Temp
                                                                                                                                             9w)
                                                                                                                                          (Var
                                                                                                                                             170)))
                                                                                                                                    (Seq
                                                                                                                                       (Call
                                                                                                                                          (SOME
                                                                                                                                             ([171],
                                                                                                                                              (⦕
                                                                                                                                                 0
                                                                                                                                               ⦖,
                                                                                                                                               LN),
                                                                                                                                              Skip,
                                                                                                                                              n,
                                                                                                                                              16))
                                                                                                                                          (SOME
                                                                                                                                             (n +
                                                                                                                                              14))
                                                                                                                                          []
                                                                                                                                          NONE)
                                                                                                                                       (Seq
                                                                                                                                          (Seq
                                                                                                                                             (Assign
                                                                                                                                                172
                                                                                                                                                (Lookup
                                                                                                                                                   (Temp
                                                                                                                                                      8w)))
                                                                                                                                             (Set
                                                                                                                                                (Temp
                                                                                                                                                   7w)
                                                                                                                                                (Var
                                                                                                                                                   172)))
                                                                                                                                          (Seq
                                                                                                                                             (Seq
                                                                                                                                                (Assign
                                                                                                                                                   173
                                                                                                                                                   (Lookup
                                                                                                                                                      (Temp
                                                                                                                                                         9w)))
                                                                                                                                                (Set
                                                                                                                                                   (Temp
                                                                                                                                                      11w)
                                                                                                                                                   (Var
                                                                                                                                                      173)))
                                                                                                                                             (Seq
                                                                                                                                                (Seq
                                                                                                                                                   (Assign
                                                                                                                                                      174
                                                                                                                                                      (Lookup
                                                                                                                                                         (Temp
                                                                                                                                                            19w)))
                                                                                                                                                   (Set
                                                                                                                                                      (Temp
                                                                                                                                                         10w)
                                                                                                                                                      (Var
                                                                                                                                                         174)))
                                                                                                                                                (Seq
                                                                                                                                                   (Seq
                                                                                                                                                      (Assign
                                                                                                                                                         175
                                                                                                                                                         (Op
                                                                                                                                                            Sub
                                                                                                                                                            [Lookup
                                                                                                                                                               (Temp
                                                                                                                                                                  10w);
                                                                                                                                                             Lookup
                                                                                                                                                               (Temp
                                                                                                                                                                  9w)]))
                                                                                                                                                      (Set
                                                                                                                                                         (Temp
                                                                                                                                                            10w)
                                                                                                                                                         (Var
                                                                                                                                                            175)))
                                                                                                                                                   (Seq
                                                                                                                                                      (Seq
                                                                                                                                                         (Assign
                                                                                                                                                            176
                                                                                                                                                            (Op
                                                                                                                                                               Add
                                                                                                                                                               [Lookup
                                                                                                                                                                  (Temp
                                                                                                                                                                     10w);
                                                                                                                                                                TRUE_CONST]))
                                                                                                                                                         (Set
                                                                                                                                                            (Temp
                                                                                                                                                               10w)
                                                                                                                                                            (Var
                                                                                                                                                               176)))
                                                                                                                                                      (Seq
                                                                                                                                                         (Seq
                                                                                                                                                            (Assign
                                                                                                                                                               177
                                                                                                                                                               (Lookup
                                                                                                                                                                  (Temp
                                                                                                                                                                     0w)))
                                                                                                                                                            (Set
                                                                                                                                                               (Temp
                                                                                                                                                                  14w)
                                                                                                                                                               (Var
                                                                                                                                                                  177)))
                                                                                                                                                         (Seq
                                                                                                                                                            (Seq
                                                                                                                                                               (Assign
                                                                                                                                                                  178
                                                                                                                                                                  (Lookup
                                                                                                                                                                     (Temp
                                                                                                                                                                        1w)))
                                                                                                                                                               (Set
                                                                                                                                                                  (Temp
                                                                                                                                                                     15w)
                                                                                                                                                                  (Var
                                                                                                                                                                     178)))
                                                                                                                                                            (Seq
                                                                                                                                                               (Seq
                                                                                                                                                                  (Assign
                                                                                                                                                                     179
                                                                                                                                                                     (Lookup
                                                                                                                                                                        (Temp
                                                                                                                                                                           10w)))
                                                                                                                                                                  (Set
                                                                                                                                                                     (Temp
                                                                                                                                                                        17w)
                                                                                                                                                                     (Var
                                                                                                                                                                        179)))
                                                                                                                                                               (Seq
                                                                                                                                                                  (Call
                                                                                                                                                                     (SOME
                                                                                                                                                                        ([180],
                                                                                                                                                                         (⦕
                                                                                                                                                                            0
                                                                                                                                                                          ⦖,
                                                                                                                                                                          LN),
                                                                                                                                                                         Skip,
                                                                                                                                                                         n,
                                                                                                                                                                         17))
                                                                                                                                                                     (SOME
                                                                                                                                                                        (n +
                                                                                                                                                                         15))
                                                                                                                                                                     []
                                                                                                                                                                     NONE)
                                                                                                                                                                  (Seq
                                                                                                                                                                     (Seq
                                                                                                                                                                        (Assign
                                                                                                                                                                           181
                                                                                                                                                                           (Lookup
                                                                                                                                                                              (Temp
                                                                                                                                                                                 17w)))
                                                                                                                                                                        (Set
                                                                                                                                                                           (Temp
                                                                                                                                                                              8w)
                                                                                                                                                                           (Var
                                                                                                                                                                              181)))
                                                                                                                                                                     (Seq
                                                                                                                                                                        (Seq
                                                                                                                                                                           (Assign
                                                                                                                                                                              182
                                                                                                                                                                              (Lookup
                                                                                                                                                                                 (Temp
                                                                                                                                                                                    9w)))
                                                                                                                                                                           (Set
                                                                                                                                                                              (Temp
                                                                                                                                                                                 11w)
                                                                                                                                                                              (Var
                                                                                                                                                                                 182)))
                                                                                                                                                                        (Seq
                                                                                                                                                                           (Seq
                                                                                                                                                                              (Assign
                                                                                                                                                                                 183
                                                                                                                                                                                 (Lookup
                                                                                                                                                                                    (Temp
                                                                                                                                                                                       9w)))
                                                                                                                                                                              (Set
                                                                                                                                                                                 (Temp
                                                                                                                                                                                    10w)
                                                                                                                                                                                 (Var
                                                                                                                                                                                    183)))
                                                                                                                                                                           (Seq
                                                                                                                                                                              (Seq
                                                                                                                                                                                 (Seq
                                                                                                                                                                                    (Assign
                                                                                                                                                                                       184
                                                                                                                                                                                       (Lookup
                                                                                                                                                                                          (Temp
                                                                                                                                                                                             7w)))
                                                                                                                                                                                    (Set
                                                                                                                                                                                       (Temp
                                                                                                                                                                                          9w)
                                                                                                                                                                                       (Var
                                                                                                                                                                                          184)))
                                                                                                                                                                                 (Seq
                                                                                                                                                                                    (Seq
                                                                                                                                                                                       (Assign
                                                                                                                                                                                          185
                                                                                                                                                                                          FALSE_CONST)
                                                                                                                                                                                       (Set
                                                                                                                                                                                          (Temp
                                                                                                                                                                                             2w)
                                                                                                                                                                                          (Var
                                                                                                                                                                                             185)))
                                                                                                                                                                                    (Seq
                                                                                                                                                                                       (Call
                                                                                                                                                                                          (SOME
                                                                                                                                                                                             ([186],
                                                                                                                                                                                              (⦕
                                                                                                                                                                                                 0
                                                                                                                                                                                               ⦖,
                                                                                                                                                                                               LN),
                                                                                                                                                                                              Skip,
                                                                                                                                                                                              n,
                                                                                                                                                                                              18))
                                                                                                                                                                                          (SOME
                                                                                                                                                                                             (n +
                                                                                                                                                                                              19))
                                                                                                                                                                                          []
                                                                                                                                                                                          NONE)
                                                                                                                                                                                       (Seq
                                                                                                                                                                                          (Seq
                                                                                                                                                                                             (Assign
                                                                                                                                                                                                187
                                                                                                                                                                                                (Lookup
                                                                                                                                                                                                   (Temp
                                                                                                                                                                                                      11w)))
                                                                                                                                                                                             (Set
                                                                                                                                                                                                (Temp
                                                                                                                                                                                                   9w)
                                                                                                                                                                                                (Var
                                                                                                                                                                                                   187)))
                                                                                                                                                                                          (Seq
                                                                                                                                                                                             (Seq
                                                                                                                                                                                                (Assign
                                                                                                                                                                                                   188
                                                                                                                                                                                                   (Lookup
                                                                                                                                                                                                      (Temp
                                                                                                                                                                                                         9w)))
                                                                                                                                                                                                (Set
                                                                                                                                                                                                   (Temp
                                                                                                                                                                                                      10w)
                                                                                                                                                                                                   (Var
                                                                                                                                                                                                      188)))
                                                                                                                                                                                             (Seq
                                                                                                                                                                                                (Seq
                                                                                                                                                                                                   (Assign
                                                                                                                                                                                                      189
                                                                                                                                                                                                      (Lookup
                                                                                                                                                                                                         (Temp
                                                                                                                                                                                                            8w)))
                                                                                                                                                                                                   (Set
                                                                                                                                                                                                      (Temp
                                                                                                                                                                                                         7w)
                                                                                                                                                                                                      (Var
                                                                                                                                                                                                         189)))
                                                                                                                                                                                                (Seq
                                                                                                                                                                                                   (Call
                                                                                                                                                                                                      (SOME
                                                                                                                                                                                                         ([190],
                                                                                                                                                                                                          (⦕
                                                                                                                                                                                                             0
                                                                                                                                                                                                           ⦖,
                                                                                                                                                                                                           LN),
                                                                                                                                                                                                          Skip,
                                                                                                                                                                                                          n,
                                                                                                                                                                                                          19))
                                                                                                                                                                                                      (SOME
                                                                                                                                                                                                         (n +
                                                                                                                                                                                                          6))
                                                                                                                                                                                                      []
                                                                                                                                                                                                      NONE)
                                                                                                                                                                                                   (Seq
                                                                                                                                                                                                      (Seq
                                                                                                                                                                                                         (Assign
                                                                                                                                                                                                            191
                                                                                                                                                                                                            (Lookup
                                                                                                                                                                                                               (Temp
                                                                                                                                                                                                                  10w)))
                                                                                                                                                                                                         (Set
                                                                                                                                                                                                            (Temp
                                                                                                                                                                                                               6w)
                                                                                                                                                                                                            (Var
                                                                                                                                                                                                               191)))
                                                                                                                                                                                                      (Seq
                                                                                                                                                                                                         (Seq
                                                                                                                                                                                                            (Assign
                                                                                                                                                                                                               192
                                                                                                                                                                                                               (Lookup
                                                                                                                                                                                                                  (Temp
                                                                                                                                                                                                                     9w)))
                                                                                                                                                                                                            (Set
                                                                                                                                                                                                               (Temp
                                                                                                                                                                                                                  10w)
                                                                                                                                                                                                               (Var
                                                                                                                                                                                                                  192)))
                                                                                                                                                                                                         (Seq
                                                                                                                                                                                                            (Seq
                                                                                                                                                                                                               (Assign
                                                                                                                                                                                                                  193
                                                                                                                                                                                                                  (Lookup
                                                                                                                                                                                                                     (Temp
                                                                                                                                                                                                                        18w)))
                                                                                                                                                                                                               (Set
                                                                                                                                                                                                                  (Temp
                                                                                                                                                                                                                     3w)
                                                                                                                                                                                                                  (Var
                                                                                                                                                                                                                     193)))
                                                                                                                                                                                                            (Seq
                                                                                                                                                                                                               (Seq
                                                                                                                                                                                                                  (Assign
                                                                                                                                                                                                                     194
                                                                                                                                                                                                                     (Lookup
                                                                                                                                                                                                                        (Temp
                                                                                                                                                                                                                           7w)))
                                                                                                                                                                                                                  (Set
                                                                                                                                                                                                                     (Temp
                                                                                                                                                                                                                        8w)
                                                                                                                                                                                                                     (Var
                                                                                                                                                                                                                        194)))
                                                                                                                                                                                                               (Seq
                                                                                                                                                                                                                  (Assign
                                                                                                                                                                                                                     199
                                                                                                                                                                                                                     (Lookup
                                                                                                                                                                                                                        (Temp
                                                                                                                                                                                                                           3w)))
                                                                                                                                                                                                                  (If
                                                                                                                                                                                                                     Equal
                                                                                                                                                                                                                     199
                                                                                                                                                                                                                     (Imm
                                                                                                                                                                                                                        0)
                                                                                                                                                                                                                     (Seq
                                                                                                                                                                                                                        (Seq
                                                                                                                                                                                                                           (Assign
                                                                                                                                                                                                                              195
                                                                                                                                                                                                                              FALSE_CONST)
                                                                                                                                                                                                                           (Set
                                                                                                                                                                                                                              (Temp
                                                                                                                                                                                                                                 11w)
                                                                                                                                                                                                                              (Var
                                                                                                                                                                                                                                 195)))
                                                                                                                                                                                                                        (Seq
                                                                                                                                                                                                                           (Call
                                                                                                                                                                                                                              (SOME
                                                                                                                                                                                                                                 ([196],
                                                                                                                                                                                                                                  (⦕
                                                                                                                                                                                                                                     0
                                                                                                                                                                                                                                   ⦖,
                                                                                                                                                                                                                                   LN),
                                                                                                                                                                                                                                  Skip,
                                                                                                                                                                                                                                  n,
                                                                                                                                                                                                                                  20))
                                                                                                                                                                                                                              (SOME
                                                                                                                                                                                                                                 (n +
                                                                                                                                                                                                                                  20))
                                                                                                                                                                                                                              []
                                                                                                                                                                                                                              NONE)
                                                                                                                                                                                                                           (Seq
                                                                                                                                                                                                                              (Seq
                                                                                                                                                                                                                                 (Assign
                                                                                                                                                                                                                                    197
                                                                                                                                                                                                                                    (Lookup
                                                                                                                                                                                                                                       (Temp
                                                                                                                                                                                                                                          7w)))
                                                                                                                                                                                                                                 (Set
                                                                                                                                                                                                                                    (Temp
                                                                                                                                                                                                                                       0w)
                                                                                                                                                                                                                                    (Var
                                                                                                                                                                                                                                       197)))
                                                                                                                                                                                                                              (Seq
                                                                                                                                                                                                                                 Skip
                                                                                                                                                                                                                                 Skip))))
                                                                                                                                                                                                                     (Seq
                                                                                                                                                                                                                        (Seq
                                                                                                                                                                                                                           (Assign
                                                                                                                                                                                                                              198
                                                                                                                                                                                                                              (Lookup
                                                                                                                                                                                                                                 (Temp
                                                                                                                                                                                                                                    9w)))
                                                                                                                                                                                                                           (Set
                                                                                                                                                                                                                              (Temp
                                                                                                                                                                                                                                 0w)
                                                                                                                                                                                                                              (Var
                                                                                                                                                                                                                                 198)))
                                                                                                                                                                                                                        (Seq
                                                                                                                                                                                                                           Skip
                                                                                                                                                                                                                           Skip)))))))))))))))
                                                                                                                                                                              (Seq
                                                                                                                                                                                 Skip
                                                                                                                                                                                 Skip)))))))))))))))))))))))))))
                                                                                                (Seq Skip Skip))))))))))))))))
                                                   (Seq
                                                      (Seq (Assign 203 (Lookup (Temp 21w))) (Set (Temp 11w) (Var 203)))
                                                      (Seq
                                                         (Seq (Assign 239 (Lookup (Temp 3w)))
                                                            (If Equal 239 (Imm 0)
                                                               (Seq
                                                                  (Seq (Assign 204 (Lookup (Temp 0w)))
                                                                     (Set (Temp 10w) (Var 204)))
                                                                  (Seq
                                                                     (Seq (Assign 205 (Lookup (Temp 10w)))
                                                                        (Set (Temp 8w) (Var 205)))
                                                                     (Seq
                                                                        (Call (SOME ([206],(⦕ 0 ⦖,LN),Skip,n,21))
                                                                           (SOME (n + 6)) [] NONE)
                                                                        (Seq
                                                                           (Seq (Assign 207 (Lookup (Temp 10w)))
                                                                              (Set (Temp 11w) (Var 207)))
                                                                           (Seq
                                                                              (Seq (Assign 208 (Lookup (Temp 20w)))
                                                                                 (Set (Temp 2w) (Var 208)))
                                                                              (Seq
                                                                                 (Seq (Assign 209 (Lookup (Temp 2w)))
                                                                                    (Set (Temp 3w) (Var 209)))
                                                                                 (Seq
                                                                                    (Seq (Assign 215 (Lookup (Temp 2w)))
                                                                                       (If Equal 215 (Imm 0)
                                                                                          (Seq Skip Skip)
                                                                                          (Seq
                                                                                             (Assign 214
                                                                                                (Lookup (Temp 6w)))
                                                                                             (If Equal 214 (Imm 0)
                                                                                                (Seq Skip Skip)
                                                                                                (Seq
                                                                                                   (Seq
                                                                                                      (Assign 210
                                                                                                         FALSE_CONST)
                                                                                                      (Set (Temp 2w)
                                                                                                         (Var 210)))
                                                                                                   (Seq
                                                                                                      (Seq
                                                                                                         (Assign 211
                                                                                                            (Lookup
                                                                                                               (Temp 2w)))
                                                                                                         (Set (Temp 10w)
                                                                                                            (Var 211)))
                                                                                                      (Seq
                                                                                                         (Seq
                                                                                                            (Assign 212
                                                                                                               (Op Xor
                                                                                                                  [Lookup
                                                                                                                     (Temp
                                                                                                                        2w);
                                                                                                                   Op
                                                                                                                     Sub
                                                                                                                     [FALSE_CONST;
                                                                                                                      Const
                                                                                                                        1]]))
                                                                                                            (Set
                                                                                                               (Temp 2w)
                                                                                                               (Var 212)))
                                                                                                         (Seq
                                                                                                            (Call
                                                                                                               (SOME
                                                                                                                  ([213],
                                                                                                                   (⦕
                                                                                                                      0
                                                                                                                    ⦖,
                                                                                                                    LN),
                                                                                                                   Skip,
                                                                                                                   n,22))
                                                                                                               (SOME
                                                                                                                  (n +
                                                                                                                   21))
                                                                                                               [] NONE)
                                                                                                            (Seq Skip
                                                                                                               Skip)))))))))
                                                                                    (Seq
                                                                                       (Assign 218 (Lookup (Temp 11w)))
                                                                                       (If Equal 218 (Imm 0)
                                                                                          (Seq Skip Skip)
                                                                                          (Seq
                                                                                             (Seq
                                                                                                (Assign 216
                                                                                                   (ShiftN Lsl
                                                                                                      (Lookup (Temp 11w))
                                                                                                      1))
                                                                                                (Set (Temp 11w)
                                                                                                   (Var 216)))
                                                                                             (Seq
                                                                                                (Seq
                                                                                                   (Assign 217
                                                                                                      (Op Add
                                                                                                         [Lookup
                                                                                                            (Temp 11w);
                                                                                                          Lookup
                                                                                                            (Temp 3w)]))
                                                                                                   (Set (Temp 11w)
                                                                                                      (Var 217)))
                                                                                                (Seq Skip Skip))))))))))))
                                                               (Seq
                                                                  (Seq (Assign 219 (Lookup (Temp 20w)))
                                                                     (Set (Temp 2w) (Var 219)))
                                                                  (Seq
                                                                     (Seq (Assign 220 (Lookup (Temp 11w)))
                                                                        (Set (Temp 1w) (Var 220)))
                                                                     (Seq
                                                                        (Seq
                                                                           (Assign 221 (ShiftN Lsr (Lookup (Temp 1w)) 1))
                                                                           (Set (Temp 1w) (Var 221)))
                                                                        (Seq
                                                                           (Seq (Assign 233 (Lookup (Temp 2w)))
                                                                              (If Equal 233 (Imm 0) (Seq Skip Skip)
                                                                                 (Seq (Assign 232 (Lookup (Temp 6w)))
                                                                                    (If Equal 232 (Imm 0)
                                                                                       (Seq Skip Skip)
                                                                                       (Seq
                                                                                          (Seq
                                                                                             (Assign 222
                                                                                                (Lookup (Temp 6w)))
                                                                                             (Set (Temp 8w) (Var 222)))
                                                                                          (Seq
                                                                                             (Seq
                                                                                                (Assign 223
                                                                                                   (Lookup (Temp 6w)))
                                                                                                (Set (Temp 9w) (Var 223)))
                                                                                             (Seq
                                                                                                (Seq
                                                                                                   (Assign 224
                                                                                                      (Lookup (Temp 1w)))
                                                                                                   (Set (Temp 3w)
                                                                                                      (Var 224)))
                                                                                                (Seq
                                                                                                   (Seq
                                                                                                      (Seq
                                                                                                         (Seq
                                                                                                            (Assign 225
                                                                                                               FALSE_CONST)
                                                                                                            (Set
                                                                                                               (Temp 10w)
                                                                                                               (Var 225)))
                                                                                                         (Seq
                                                                                                            (Seq
                                                                                                               (Assign
                                                                                                                  226
                                                                                                                  (Op
                                                                                                                     Add
                                                                                                                     [Lookup
                                                                                                                        (Temp
                                                                                                                           1w);
                                                                                                                      Const
                                                                                                                        1]))
                                                                                                               (Set
                                                                                                                  (Temp
                                                                                                                     1w)
                                                                                                                  (Var
                                                                                                                     226)))
                                                                                                            (Seq
                                                                                                               (Seq
                                                                                                                  (Assign
                                                                                                                     227
                                                                                                                     (Const
                                                                                                                        1))
                                                                                                                  (Set
                                                                                                                     (Temp
                                                                                                                        4w)
                                                                                                                     (Var
                                                                                                                        227)))
                                                                                                               (Seq
                                                                                                                  (Call
                                                                                                                     (SOME
                                                                                                                        ([228],
                                                                                                                         (⦕
                                                                                                                            0
                                                                                                                          ⦖,
                                                                                                                          LN),
                                                                                                                         Skip,
                                                                                                                         n,
                                                                                                                         23))
                                                                                                                     (SOME
                                                                                                                        (n +
                                                                                                                         22))
                                                                                                                     []
                                                                                                                     NONE)
                                                                                                                  Skip))))
                                                                                                      (Seq Skip Skip))
                                                                                                   (Seq
                                                                                                      (Seq
                                                                                                         (Assign 229
                                                                                                            (Lookup
                                                                                                               (Temp 3w)))
                                                                                                         (Set (Temp 10w)
                                                                                                            (Var 229)))
                                                                                                      (Seq
                                                                                                         (Call
                                                                                                            (SOME
                                                                                                               ([230],
                                                                                                                (⦕ 0 ⦖,
                                                                                                                 LN),
                                                                                                                Skip,n,
                                                                                                                24))
                                                                                                            (SOME
                                                                                                               (n + 6))
                                                                                                            [] NONE)
                                                                                                         (Seq
                                                                                                            (Seq
                                                                                                               (Assign
                                                                                                                  231
                                                                                                                  (Lookup
                                                                                                                     (Temp
                                                                                                                        10w)))
                                                                                                               (Set
                                                                                                                  (Temp
                                                                                                                     6w)
                                                                                                                  (Var
                                                                                                                     231)))
                                                                                                            (Seq Skip
                                                                                                               Skip))))))))))))
                                                                           (Seq
                                                                              (Seq (Assign 237 (Lookup (Temp 6w)))
                                                                                 (If Equal 237 (Imm 0) (Seq Skip Skip)
                                                                                    (Seq
                                                                                       (Seq
                                                                                          (Assign 234
                                                                                             (ShiftN Lsl
                                                                                                (Lookup (Temp 6w)) 1))
                                                                                          (Set (Temp 6w) (Var 234)))
                                                                                       (Seq
                                                                                          (Assign 236
                                                                                             (Lookup (Temp 11w)))
                                                                                          (If Test 236 (Imm 1)
                                                                                             (Seq Skip Skip)
                                                                                             (Seq
                                                                                                (Seq
                                                                                                   (Assign 235
                                                                                                      (Op Add
                                                                                                         [Lookup
                                                                                                            (Temp 6w);
                                                                                                          Const 1]))
                                                                                                   (Set (Temp 6w)
                                                                                                      (Var 235)))
                                                                                                (Seq Skip Skip)))))))
                                                                              (Seq
                                                                                 (Seq (Assign 238 (Lookup (Temp 6w)))
                                                                                    (Set (Temp 11w) (Var 238)))
                                                                                 (Seq Skip Skip))))))))) (Seq Skip Skip))))))))))
                              (Seq (Seq (Assign 240 (Lookup (Temp 11w))) (Set (Temp 10w) (Var 240))) (Seq Skip Skip))))))))))
      (Return 0 [0]));
   (n + 22,1,
    Seq
      (Seq (Assign 15 (Lookup (Temp 1w)))
         (If Equal 15 (Imm 1) (Seq (Seq (Assign 1 FALSE_CONST) (Set (Temp 1w) (Var 1))) Skip)
            (Seq (Seq (Assign 2 (Op Sub [Lookup (Temp 1w); Const 1])) (Set (Temp 1w) (Var 2)))
               (Seq
                  (Seq
                     (Assign 3 (Op Add [Lookup (Temp 30w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                     (Seq (Assign 4 (Load (Var 3))) (Set (Temp 8w) (Var 4))))
                  (Seq
                     (Seq
                        (Assign 5
                           (Op Add [Lookup (Temp 29w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                        (Seq (Assign 6 (Load (Var 5))) (Set (Temp 9w) (Var 6))))
                     (Seq
                        (Seq (Assign 11 (Lookup (Temp 4w)))
                           (Seq (Assign 10 (Lookup (Temp 9w)))
                              (Seq (Assign 10 (Op Xor [Var 10; Const (-1)]))
                                 (Seq (Assign 9 (Lookup (Temp 8w)))
                                    (Seq (Inst (Arith (AddCarry 8 9 10 11)))
                                       (Seq (Set (Temp 8w) (Var 8)) (Set (Temp 4w) (Var 11))))))))
                        (Seq
                           (Seq (Assign 12 (Lookup (Temp 8w)))
                              (Seq
                                 (Assign 13
                                    (Op Add
                                       [Lookup (Temp 29w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                                 (Store (Var 13) 12)))
                           (Seq (Seq (Assign 14 (Op Add [Lookup (Temp 10w); Const 1])) (Set (Temp 10w) (Var 14)))
                              (Call NONE (SOME (n + 22)) [0] NONE))))))))) (Return 0 [0]));
   (n + 21,1,
    Seq
      (Seq (Assign 16 (Lookup (Temp 10w)))
         (Seq (Assign 17 (Lookup (Temp 11w)))
            (If Equal 16 (Reg 17)
               (Seq (Seq (Assign 1 (Const 1)) (Set (Temp 0w) (Var 1)))
                  (Seq
                     (Seq (Assign 2 (Lookup (Temp 0w)))
                        (Seq
                           (Assign 3
                              (Op Add [Lookup (Temp 29w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                           (Store (Var 3) 2)))
                     (Seq (Seq (Assign 4 (Op Add [Lookup (Temp 11w); Const 1])) (Set (Temp 11w) (Var 4)))
                        (Seq Skip Skip))))
               (Seq
                  (Seq
                     (Assign 5 (Op Add [Lookup (Temp 29w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                     (Seq (Assign 6 (Load (Var 5))) (Set (Temp 0w) (Var 6))))
                  (Seq (Assign 14 (Lookup (Temp 0w)))
                     (Seq (Assign 15 (Lookup (Temp 2w)))
                        (If Equal 14 (Reg 15)
                           (Seq (Seq (Assign 7 FALSE_CONST) (Set (Temp 0w) (Var 7)))
                              (Seq
                                 (Seq (Assign 8 (Lookup (Temp 0w)))
                                    (Seq
                                       (Assign 9
                                          (Op Add
                                             [Lookup (Temp 29w);
                                              ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                                       (Store (Var 9) 8)))
                                 (Seq (Seq (Assign 10 (Op Add [Lookup (Temp 10w); Const 1])) (Set (Temp 10w) (Var 10)))
                                    (Seq Skip (Call NONE (SOME (n + 21)) [0] NONE)))))
                           (Seq (Seq (Assign 11 (Op Add [Lookup (Temp 0w); Const 1])) (Set (Temp 0w) (Var 11)))
                              (Seq
                                 (Seq (Assign 12 (Lookup (Temp 0w)))
                                    (Seq
                                       (Assign 13
                                          (Op Add
                                             [Lookup (Temp 29w);
                                              ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                                       (Store (Var 13) 12))) (Seq Skip Skip)))))))))) (Return 0 [0]));
   (n + 20,1,
    Seq
      (Seq (Assign 8 (Lookup (Temp 8w)))
         (If Equal 8 (Imm 0) (Seq Skip Skip)
            (Seq
               (Seq (Assign 1 (Op Add [Lookup (Temp 29w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                  (Seq (Assign 2 (Load (Var 1))) (Set (Temp 0w) (Var 2))))
               (Seq (Seq (Assign 3 (Op Sub [Lookup (Temp 8w); Const 1])) (Set (Temp 8w) (Var 3)))
                  (Seq (Seq (Assign 4 (Op Add [Lookup (Temp 10w); Const 1])) (Set (Temp 10w) (Var 4)))
                     (Seq
                        (Seq (Assign 5 (Lookup (Temp 0w)))
                           (Seq
                              (Assign 6
                                 (Op Add
                                    [Lookup (Temp 29w); ShiftN Lsl (Lookup (Temp 11w)) (if bits = 32 then 2 else 3)]))
                              (Store (Var 6) 5)))
                        (Seq (Seq (Assign 7 (Op Add [Lookup (Temp 11w); Const 1])) (Set (Temp 11w) (Var 7)))
                           (Seq Skip (Call NONE (SOME (n + 20)) [0] NONE))))))))) (Return 0 [0]));
   (n + 19,1,
    Seq
      (Seq (Assign 11 (Lookup (Temp 10w)))
         (If Equal 11 (Imm 0) (Seq Skip Skip)
            (Seq (Seq (Assign 1 (Op Sub [Lookup (Temp 10w); Const 1])) (Set (Temp 10w) (Var 1)))
               (Seq
                  (Seq
                     (Assign 2 (Op Add [Lookup (Temp 29w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                     (Seq (Assign 3 (Load (Var 2))) (Set (Temp 0w) (Var 3))))
                  (Seq
                     (Seq
                        (Seq (Assign 8 (Lookup (Temp 9w)))
                           (Seq (Assign 7 (Lookup (Temp 0w)))
                              (Seq (Assign 6 (Lookup (Temp 2w)))
                                 (Seq
                                    (MustTerminate
                                       (Seq (Call (SOME ([4],(⦕ 0 ⦖,LN),Skip,n + 19,2)) (SOME 23) [6; 7; 8] NONE)
                                          (Assign 5 (Lookup (Temp 28w)))))
                                    (Seq (Set (Temp 0w) (Var 4)) (Set (Temp 2w) (Var 5))))))) Skip)
                     (Seq
                        (Seq (Assign 9 (Lookup (Temp 0w)))
                           (Seq
                              (Assign 10
                                 (Op Add
                                    [Lookup (Temp 29w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                              (Store (Var 10) 9))) (Seq Skip (Call NONE (SOME (n + 19)) [0] NONE)))))))) (Return 0 [0]));
   (n + 15,1,
    Seq
      (Seq (Assign 64 (Lookup (Temp 10w)))
         (If Equal 64 (Imm 0) (Seq Skip Skip)
            (Seq (Seq (Assign 1 (Lookup (Temp 14w))) (Set (Temp 6w) (Var 1)))
               (Seq (Seq (Assign 2 (Lookup (Temp 15w))) (Set (Temp 3w) (Var 2)))
                  (Seq (Seq (Assign 3 (Lookup (Temp 7w))) (Set (Temp 14w) (Var 3)))
                     (Seq (Seq (Assign 4 (Lookup (Temp 9w))) (Set (Temp 15w) (Var 4)))
                        (Seq (Seq (Assign 5 (Lookup (Temp 10w))) (Set (Temp 16w) (Var 5)))
                           (Seq (Seq (Assign 6 (Op Add [Lookup (Temp 10w); Lookup (Temp 9w)])) (Set (Temp 10w) (Var 6)))
                              (Seq (Seq (Assign 7 (Op Sub [Lookup (Temp 10w); Const 1])) (Set (Temp 10w) (Var 7)))
                                 (Seq
                                    (Seq
                                       (Assign 8
                                          (Op Add
                                             [Lookup (Temp 29w);
                                              ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                                       (Seq (Assign 9 (Load (Var 8))) (Set (Temp 0w) (Var 9))))
                                    (Seq
                                       (Seq (Assign 10 (Op Sub [Lookup (Temp 10w); Const 1])) (Set (Temp 10w) (Var 10)))
                                       (Seq
                                          (Seq
                                             (Assign 11
                                                (Op Add
                                                   [Lookup (Temp 29w);
                                                    ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                                             (Seq (Assign 12 (Load (Var 11))) (Set (Temp 1w) (Var 12))))
                                          (Seq
                                             (Seq (Assign 13 (Op Sub [Lookup (Temp 10w); Const 1]))
                                                (Set (Temp 10w) (Var 13)))
                                             (Seq
                                                (Seq
                                                   (Assign 14
                                                      (Op Add
                                                         [Lookup (Temp 29w);
                                                          ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                                                   (Seq (Assign 15 (Load (Var 14))) (Set (Temp 2w) (Var 15))))
                                                (Seq (Seq (Assign 16 (Lookup (Temp 0w))) (Set (Temp 11w) (Var 16)))
                                                   (Seq (Seq (Assign 17 (Lookup (Temp 1w))) (Set (Temp 10w) (Var 17)))
                                                      (Seq (Seq (Assign 18 (Lookup (Temp 2w))) (Set (Temp 9w) (Var 18)))
                                                         (Seq
                                                            (Seq (Assign 19 (Lookup (Temp 3w))) (Set (Temp 7w) (Var 19)))
                                                            (Seq
                                                               (Seq (Assign 20 (Lookup (Temp 6w)))
                                                                  (Set (Temp 8w) (Var 20)))
                                                               (Seq
                                                                  (Seq
                                                                     (Seq (Assign 21 (Lookup (Temp 10w)))
                                                                        (Set (Temp 0w) (Var 21)))
                                                                     (Seq
                                                                        (Seq (Assign 22 (Lookup (Temp 8w)))
                                                                           (Set (Temp 1w) (Var 22)))
                                                                        (Seq
                                                                           (Seq (Assign 23 (Lookup (Temp 11w)))
                                                                              (Set (Temp 2w) (Var 23)))
                                                                           (Seq
                                                                              (Seq (Assign 31 (Lookup (Temp 2w)))
                                                                                 (Seq (Assign 32 (Lookup (Temp 1w)))
                                                                                    (If Lower 31 (Reg 32)
                                                                                       (Seq
                                                                                          (Seq
                                                                                             (Assign 28
                                                                                                (Lookup (Temp 1w)))
                                                                                             (Seq
                                                                                                (Assign 27
                                                                                                   (Lookup (Temp 0w)))
                                                                                                (Seq
                                                                                                   (Assign 26
                                                                                                      (Lookup (Temp 2w)))
                                                                                                   (Seq
                                                                                                      (MustTerminate
                                                                                                         (Seq
                                                                                                            (Call
                                                                                                               (SOME
                                                                                                                  ([24],
                                                                                                                   (⦕
                                                                                                                      0
                                                                                                                    ⦖,
                                                                                                                    LN),
                                                                                                                   Skip,
                                                                                                                   n +
                                                                                                                   15,2))
                                                                                                               (SOME 23)
                                                                                                               [26; 27;
                                                                                                                28] NONE)
                                                                                                            (Assign 25
                                                                                                               (Lookup
                                                                                                                  (Temp
                                                                                                                     28w)))))
                                                                                                      (Seq
                                                                                                         (Set (Temp 0w)
                                                                                                            (Var 24))
                                                                                                         (Set (Temp 2w)
                                                                                                            (Var 25)))))))
                                                                                          Skip)
                                                                                       (Seq
                                                                                          (Seq (Assign 29 FALSE_CONST)
                                                                                             (Set (Temp 0w) (Var 29)))
                                                                                          (Seq
                                                                                             (Seq
                                                                                                (Assign 30
                                                                                                   (Op Xor
                                                                                                      [Lookup (Temp 0w);
                                                                                                       Op Sub
                                                                                                         [FALSE_CONST;
                                                                                                          Const 1]]))
                                                                                                (Set (Temp 0w) (Var 30)))
                                                                                             Skip)))))
                                                                              (Seq
                                                                                 (Seq (Assign 33 (Lookup (Temp 0w)))
                                                                                    (Set (Temp 6w) (Var 33)))
                                                                                 (Seq
                                                                                    (Call
                                                                                       (SOME
                                                                                          ([34],(⦕ 0 ⦖,LN),Skip,n + 15,3))
                                                                                       (SOME (n + 16)) [] NONE)
                                                                                    (Seq Skip Skip)))))))
                                                                  (Seq
                                                                     (Seq (Assign 35 (Lookup (Temp 6w)))
                                                                        (Set (Temp 0w) (Var 35)))
                                                                     (Seq
                                                                        (Seq (Assign 36 (Lookup (Temp 14w)))
                                                                           (Set (Temp 6w) (Var 36)))
                                                                        (Seq
                                                                           (Seq (Assign 37 (Lookup (Temp 15w)))
                                                                              (Set (Temp 9w) (Var 37)))
                                                                           (Seq
                                                                              (Seq (Assign 38 (Lookup (Temp 16w)))
                                                                                 (Set (Temp 10w) (Var 38)))
                                                                              (Seq
                                                                                 (Seq
                                                                                    (Assign 39
                                                                                       (Op Sub
                                                                                          [Lookup (Temp 10w); Const 1]))
                                                                                    (Set (Temp 10w) (Var 39)))
                                                                                 (Seq
                                                                                    (Seq (Assign 40 (Lookup (Temp 7w)))
                                                                                       (Set (Temp 15w) (Var 40)))
                                                                                    (Seq
                                                                                       (Seq
                                                                                          (Assign 41 (Lookup (Temp 8w)))
                                                                                          (Set (Temp 14w) (Var 41)))
                                                                                       (Seq
                                                                                          (Seq
                                                                                             (Assign 42
                                                                                                (Lookup (Temp 0w)))
                                                                                             (Set (Temp 7w) (Var 42)))
                                                                                          (Seq
                                                                                             (Seq
                                                                                                (Seq
                                                                                                   (Assign 43
                                                                                                      FALSE_CONST)
                                                                                                   (Set (Temp 1w)
                                                                                                      (Var 43)))
                                                                                                (Seq
                                                                                                   (Seq
                                                                                                      (Assign 44
                                                                                                         (Lookup
                                                                                                            (Temp 1w)))
                                                                                                      (Set (Temp 8w)
                                                                                                         (Var 44)))
                                                                                                   (Seq
                                                                                                      (Seq
                                                                                                         (Assign 45
                                                                                                            (Lookup
                                                                                                               (Temp 1w)))
                                                                                                         (Set (Temp 11w)
                                                                                                            (Var 45)))
                                                                                                      (Seq
                                                                                                         (Seq
                                                                                                            (Assign 46
                                                                                                               (Lookup
                                                                                                                  (Temp
                                                                                                                     1w)))
                                                                                                            (Set
                                                                                                               (Temp 12w)
                                                                                                               (Var 46)))
                                                                                                         (Seq
                                                                                                            (Call
                                                                                                               (SOME
                                                                                                                  ([47],
                                                                                                                   (⦕
                                                                                                                      0
                                                                                                                    ⦖,
                                                                                                                    LN),
                                                                                                                   Skip,
                                                                                                                   n +
                                                                                                                   15,4))
                                                                                                               (SOME
                                                                                                                  (n +
                                                                                                                   17))
                                                                                                               [] NONE)
                                                                                                            (Seq
                                                                                                               (Assign
                                                                                                                  50
                                                                                                                  (Lookup
                                                                                                                     (Temp
                                                                                                                        7w)))
                                                                                                               (If Equal
                                                                                                                  50
                                                                                                                  (Imm 0)
                                                                                                                  (Seq
                                                                                                                     Skip
                                                                                                                     Skip)
                                                                                                                  (Seq
                                                                                                                     (Assign
                                                                                                                        49
                                                                                                                        (Lookup
                                                                                                                           (Temp
                                                                                                                              8w)))
                                                                                                                     (If
                                                                                                                        Equal
                                                                                                                        49
                                                                                                                        (Imm
                                                                                                                           0)
                                                                                                                        (Seq
                                                                                                                           Skip
                                                                                                                           Skip)
                                                                                                                        (Seq
                                                                                                                           (Seq
                                                                                                                              (Assign
                                                                                                                                 48
                                                                                                                                 (Op
                                                                                                                                    Sub
                                                                                                                                    [Lookup
                                                                                                                                       (Temp
                                                                                                                                          7w);
                                                                                                                                     Const
                                                                                                                                       1]))
                                                                                                                              (Set
                                                                                                                                 (Temp
                                                                                                                                    7w)
                                                                                                                                 (Var
                                                                                                                                    48)))
                                                                                                                           (Seq
                                                                                                                              Skip
                                                                                                                              Skip)))))))))))
                                                                                             (Seq
                                                                                                (Seq
                                                                                                   (Assign 51
                                                                                                      (Op Sub
                                                                                                         [Lookup
                                                                                                            (Temp 10w);
                                                                                                          Lookup
                                                                                                            (Temp 9w)]))
                                                                                                   (Set (Temp 10w)
                                                                                                      (Var 51)))
                                                                                                (Seq
                                                                                                   (Seq
                                                                                                      (Assign 52
                                                                                                         (Op Sub
                                                                                                            [Lookup
                                                                                                               (Temp 10w);
                                                                                                             Const 1]))
                                                                                                      (Set (Temp 10w)
                                                                                                         (Var 52)))
                                                                                                   (Seq
                                                                                                      (Seq
                                                                                                         (Assign 53
                                                                                                            FALSE_CONST)
                                                                                                         (Set (Temp 1w)
                                                                                                            (Var 53)))
                                                                                                      (Seq
                                                                                                         (Seq
                                                                                                            (Assign 54
                                                                                                               (Lookup
                                                                                                                  (Temp
                                                                                                                     1w)))
                                                                                                            (Set
                                                                                                               (Temp 8w)
                                                                                                               (Var 54)))
                                                                                                         (Seq
                                                                                                            (Seq
                                                                                                               (Assign
                                                                                                                  55
                                                                                                                  (Const
                                                                                                                     1))
                                                                                                               (Set
                                                                                                                  (Temp
                                                                                                                     8w)
                                                                                                                  (Var
                                                                                                                     55)))
                                                                                                            (Seq
                                                                                                               (Seq
                                                                                                                  (Assign
                                                                                                                     56
                                                                                                                     (Lookup
                                                                                                                        (Temp
                                                                                                                           1w)))
                                                                                                                  (Set
                                                                                                                     (Temp
                                                                                                                        11w)
                                                                                                                     (Var
                                                                                                                        56)))
                                                                                                               (Seq
                                                                                                                  (Seq
                                                                                                                     (Assign
                                                                                                                        57
                                                                                                                        (Lookup
                                                                                                                           (Temp
                                                                                                                              1w)))
                                                                                                                     (Set
                                                                                                                        (Temp
                                                                                                                           12w)
                                                                                                                        (Var
                                                                                                                           57)))
                                                                                                                  (Seq
                                                                                                                     (Call
                                                                                                                        (SOME
                                                                                                                           ([58],
                                                                                                                            (⦕
                                                                                                                               0
                                                                                                                             ⦖,
                                                                                                                             LN),
                                                                                                                            Skip,
                                                                                                                            n +
                                                                                                                            15,
                                                                                                                            5))
                                                                                                                        (SOME
                                                                                                                           (n +
                                                                                                                            18))
                                                                                                                        []
                                                                                                                        NONE)
                                                                                                                     (Seq
                                                                                                                        (Seq
                                                                                                                           (Assign
                                                                                                                              59
                                                                                                                              (Op
                                                                                                                                 Sub
                                                                                                                                 [Lookup
                                                                                                                                    (Temp
                                                                                                                                       10w);
                                                                                                                                  Const
                                                                                                                                    1]))
                                                                                                                           (Set
                                                                                                                              (Temp
                                                                                                                                 10w)
                                                                                                                              (Var
                                                                                                                                 59)))
                                                                                                                        (Seq
                                                                                                                           (Seq
                                                                                                                              (Assign
                                                                                                                                 60
                                                                                                                                 (Lookup
                                                                                                                                    (Temp
                                                                                                                                       7w)))
                                                                                                                              (Seq
                                                                                                                                 (Assign
                                                                                                                                    61
                                                                                                                                    (Op
                                                                                                                                       Add
                                                                                                                                       [Lookup
                                                                                                                                          (Temp
                                                                                                                                             29w);
                                                                                                                                        ShiftN
                                                                                                                                          Lsl
                                                                                                                                          (Lookup
                                                                                                                                             (Temp
                                                                                                                                                10w))
                                                                                                                                          (if
                                                                                                                                             bits =
                                                                                                                                             32
                                                                                                                                           then
                                                                                                                                             2
                                                                                                                                           else
                                                                                                                                             3)]))
                                                                                                                                 (Store
                                                                                                                                    (Var
                                                                                                                                       61)
                                                                                                                                    60)))
                                                                                                                           (Seq
                                                                                                                              (Seq
                                                                                                                                 (Assign
                                                                                                                                    62
                                                                                                                                    (Op
                                                                                                                                       Sub
                                                                                                                                       [Lookup
                                                                                                                                          (Temp
                                                                                                                                             10w);
                                                                                                                                        Lookup
                                                                                                                                          (Temp
                                                                                                                                             9w)]))
                                                                                                                                 (Set
                                                                                                                                    (Temp
                                                                                                                                       10w)
                                                                                                                                    (Var
                                                                                                                                       62)))
                                                                                                                              (Seq
                                                                                                                                 (Seq
                                                                                                                                    (Assign
                                                                                                                                       63
                                                                                                                                       (Lookup
                                                                                                                                          (Temp
                                                                                                                                             6w)))
                                                                                                                                    (Set
                                                                                                                                       (Temp
                                                                                                                                          7w)
                                                                                                                                       (Var
                                                                                                                                          63)))
                                                                                                                                 (Seq
                                                                                                                                    Skip
                                                                                                                                    (Call
                                                                                                                                       NONE
                                                                                                                                       (SOME
                                                                                                                                          (n +
                                                                                                                                           15))
                                                                                                                                       [0]
                                                                                                                                       NONE)))))))))))))))))))))))))))))))))))))))))))
      (Return 0 [0]));
   (n + 18,1,
    Seq
      (Seq (Assign 64 (Lookup (Temp 9w)))
         (Seq (Assign 65 (Lookup (Temp 11w)))
            (If Equal 64 (Reg 65)
               (Seq (Seq (Assign 1 (Lookup (Temp 12w))) (Set (Temp 0w) (Var 1)))
                  (Seq
                     (Seq
                        (Assign 2
                           (Op Add [Lookup (Temp 29w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                        (Seq (Assign 3 (Load (Var 2))) (Set (Temp 3w) (Var 3))))
                     (Seq
                        (Seq
                           (Seq (Assign 8 (Lookup (Temp 8w)))
                              (Seq (Assign 7 (Lookup (Temp 0w)))
                                 (Seq (Assign 7 (Op Xor [Var 7; Const (-1)]))
                                    (Seq (Assign 6 (Lookup (Temp 3w)))
                                       (Seq (Inst (Arith (AddCarry 5 6 7 8)))
                                          (Seq (Set (Temp 3w) (Var 5)) (Set (Temp 8w) (Var 8)))))))) Skip)
                        (Seq (Seq (Assign 9 (Lookup (Temp 3w))) (Set (Temp 1w) (Var 9)))
                           (Seq
                              (Seq (Assign 10 (Lookup (Temp 1w)))
                                 (Seq
                                    (Assign 11
                                       (Op Add
                                          [Lookup (Temp 29w);
                                           ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                                    (Store (Var 11) 10)))
                              (Seq (Seq (Assign 12 (Op Add [Lookup (Temp 10w); Const 1])) (Set (Temp 10w) (Var 12)))
                                 (Seq Skip Skip)))))))
               (Seq (Seq (Assign 13 (Lookup (Temp 6w))) (Set (Temp 0w) (Var 13)))
                  (Seq
                     (Seq
                        (Assign 14
                           (Op Add [Lookup (Temp 30w); ShiftN Lsl (Lookup (Temp 11w)) (if bits = 32 then 2 else 3)]))
                        (Seq (Assign 15 (Load (Var 14))) (Set (Temp 2w) (Var 15))))
                     (Seq
                        (Seq
                           (Seq (Assign 19 (Lookup (Temp 2w)))
                              (Seq (Assign 18 (Lookup (Temp 0w)))
                                 (Seq (Inst (Arith (LongMul 16 17 18 19)))
                                    (Seq (Set (Temp 2w) (Var 16)) (Set (Temp 0w) (Var 17))))))
                           (Seq
                              (Seq (Assign 24 FALSE_CONST)
                                 (Seq (Assign 23 (Lookup (Temp 1w)))
                                    (Seq (Assign 22 (Lookup (Temp 0w)))
                                       (Seq (Inst (Arith (AddCarry 21 22 23 24)))
                                          (Seq (Set (Temp 0w) (Var 21)) (Set (Temp 4w) (Var 24)))))))
                              (Seq
                                 (Seq (Assign 29 (Lookup (Temp 4w)))
                                    (Seq (Assign 28 FALSE_CONST)
                                       (Seq (Assign 27 (Lookup (Temp 2w)))
                                          (Seq (Inst (Arith (AddCarry 26 27 28 29)))
                                             (Seq (Set (Temp 2w) (Var 26)) (Set (Temp 4w) (Var 29))))))) (Seq Skip Skip))))
                        (Seq (Seq (Assign 30 (Lookup (Temp 12w))) (Set (Temp 1w) (Var 30)))
                           (Seq (Seq (Assign 31 (Lookup (Temp 2w))) (Set (Temp 12w) (Var 31)))
                              (Seq (Seq (Assign 32 (Lookup (Temp 0w))) (Set (Temp 2w) (Var 32)))
                                 (Seq (Seq (Assign 33 (Lookup (Temp 7w))) (Set (Temp 0w) (Var 33)))
                                    (Seq
                                       (Seq
                                          (Seq (Assign 37 (Lookup (Temp 2w)))
                                             (Seq (Assign 36 (Lookup (Temp 0w)))
                                                (Seq (Inst (Arith (LongMul 34 35 36 37)))
                                                   (Seq (Set (Temp 2w) (Var 34)) (Set (Temp 0w) (Var 35))))))
                                          (Seq
                                             (Seq (Assign 42 FALSE_CONST)
                                                (Seq (Assign 41 (Lookup (Temp 1w)))
                                                   (Seq (Assign 40 (Lookup (Temp 0w)))
                                                      (Seq (Inst (Arith (AddCarry 39 40 41 42)))
                                                         (Seq (Set (Temp 0w) (Var 39)) (Set (Temp 4w) (Var 42)))))))
                                             (Seq
                                                (Seq (Assign 47 (Lookup (Temp 4w)))
                                                   (Seq (Assign 46 FALSE_CONST)
                                                      (Seq (Assign 45 (Lookup (Temp 2w)))
                                                         (Seq (Inst (Arith (AddCarry 44 45 46 47)))
                                                            (Seq (Set (Temp 2w) (Var 44)) (Set (Temp 4w) (Var 47)))))))
                                                (Seq Skip Skip))))
                                       (Seq (Seq (Assign 48 (Lookup (Temp 12w))) (Set (Temp 1w) (Var 48)))
                                          (Seq (Seq (Assign 49 (Lookup (Temp 2w))) (Set (Temp 12w) (Var 49)))
                                             (Seq
                                                (Seq
                                                   (Assign 50
                                                      (Op Add
                                                         [Lookup (Temp 29w);
                                                          ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                                                   (Seq (Assign 51 (Load (Var 50))) (Set (Temp 3w) (Var 51))))
                                                (Seq
                                                   (Seq
                                                      (Seq (Assign 56 (Lookup (Temp 8w)))
                                                         (Seq (Assign 55 (Lookup (Temp 0w)))
                                                            (Seq (Assign 55 (Op Xor [Var 55; Const (-1)]))
                                                               (Seq (Assign 54 (Lookup (Temp 3w)))
                                                                  (Seq (Inst (Arith (AddCarry 53 54 55 56)))
                                                                     (Seq (Set (Temp 3w) (Var 53))
                                                                        (Set (Temp 8w) (Var 56)))))))) Skip)
                                                   (Seq (Seq (Assign 57 (Lookup (Temp 1w))) (Set (Temp 0w) (Var 57)))
                                                      (Seq (Seq (Assign 58 (Lookup (Temp 3w))) (Set (Temp 1w) (Var 58)))
                                                         (Seq
                                                            (Seq (Assign 59 (Lookup (Temp 1w)))
                                                               (Seq
                                                                  (Assign 60
                                                                     (Op Add
                                                                        [Lookup (Temp 29w);
                                                                         ShiftN Lsl (Lookup (Temp 10w))
                                                                           (if bits = 32 then 2 else 3)]))
                                                                  (Store (Var 60) 59)))
                                                            (Seq
                                                               (Seq (Assign 61 (Lookup (Temp 0w)))
                                                                  (Set (Temp 1w) (Var 61)))
                                                               (Seq
                                                                  (Seq (Assign 62 (Op Add [Lookup (Temp 11w); Const 1]))
                                                                     (Set (Temp 11w) (Var 62)))
                                                                  (Seq
                                                                     (Seq
                                                                        (Assign 63 (Op Add [Lookup (Temp 10w); Const 1]))
                                                                        (Set (Temp 10w) (Var 63)))
                                                                     (Seq Skip (Call NONE (SOME (n + 18)) [0] NONE)))))))))))))))))))))))
      (Return 0 [0]));
   (n + 17,1,
    Seq
      (Seq (Assign 58 (Lookup (Temp 9w)))
         (Seq (Assign 59 (Lookup (Temp 11w)))
            (If Equal 58 (Reg 59)
               (Seq (Seq (Assign 1 (Lookup (Temp 12w))) (Set (Temp 0w) (Var 1)))
                  (Seq
                     (Seq
                        (Assign 2
                           (Op Add [Lookup (Temp 29w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                        (Seq (Assign 3 (Load (Var 2))) (Set (Temp 3w) (Var 3))))
                     (Seq (Seq (Assign 4 (Op Add [Lookup (Temp 10w); Const 1])) (Set (Temp 10w) (Var 4)))
                        (Seq
                           (Seq (Assign 9 (Lookup (Temp 0w)))
                              (Seq (Assign 10 (Lookup (Temp 3w)))
                                 (If Equal 9 (Reg 10) Skip
                                    (Seq (Seq (Assign 5 (Const 1)) (Set (Temp 8w) (Var 5)))
                                       (Seq (Assign 7 (Lookup (Temp 3w)))
                                          (Seq (Assign 8 (Lookup (Temp 0w)))
                                             (If Lower 7 (Reg 8) Skip
                                                (Seq (Seq (Assign 6 FALSE_CONST) (Set (Temp 8w) (Var 6))) Skip))))))))
                           (Seq Skip Skip)))))
               (Seq (Seq (Assign 11 (Lookup (Temp 6w))) (Set (Temp 0w) (Var 11)))
                  (Seq
                     (Seq
                        (Assign 12
                           (Op Add [Lookup (Temp 30w); ShiftN Lsl (Lookup (Temp 11w)) (if bits = 32 then 2 else 3)]))
                        (Seq (Assign 13 (Load (Var 12))) (Set (Temp 2w) (Var 13))))
                     (Seq
                        (Seq
                           (Seq (Assign 17 (Lookup (Temp 2w)))
                              (Seq (Assign 16 (Lookup (Temp 0w)))
                                 (Seq (Inst (Arith (LongMul 14 15 16 17)))
                                    (Seq (Set (Temp 2w) (Var 14)) (Set (Temp 0w) (Var 15))))))
                           (Seq
                              (Seq (Assign 22 FALSE_CONST)
                                 (Seq (Assign 21 (Lookup (Temp 1w)))
                                    (Seq (Assign 20 (Lookup (Temp 0w)))
                                       (Seq (Inst (Arith (AddCarry 19 20 21 22)))
                                          (Seq (Set (Temp 0w) (Var 19)) (Set (Temp 4w) (Var 22)))))))
                              (Seq
                                 (Seq (Assign 27 (Lookup (Temp 4w)))
                                    (Seq (Assign 26 FALSE_CONST)
                                       (Seq (Assign 25 (Lookup (Temp 2w)))
                                          (Seq (Inst (Arith (AddCarry 24 25 26 27)))
                                             (Seq (Set (Temp 2w) (Var 24)) (Set (Temp 4w) (Var 27))))))) (Seq Skip Skip))))
                        (Seq (Seq (Assign 28 (Lookup (Temp 12w))) (Set (Temp 1w) (Var 28)))
                           (Seq (Seq (Assign 29 (Lookup (Temp 2w))) (Set (Temp 12w) (Var 29)))
                              (Seq (Seq (Assign 30 (Lookup (Temp 0w))) (Set (Temp 2w) (Var 30)))
                                 (Seq (Seq (Assign 31 (Lookup (Temp 7w))) (Set (Temp 0w) (Var 31)))
                                    (Seq
                                       (Seq
                                          (Seq (Assign 35 (Lookup (Temp 2w)))
                                             (Seq (Assign 34 (Lookup (Temp 0w)))
                                                (Seq (Inst (Arith (LongMul 32 33 34 35)))
                                                   (Seq (Set (Temp 2w) (Var 32)) (Set (Temp 0w) (Var 33))))))
                                          (Seq
                                             (Seq (Assign 40 FALSE_CONST)
                                                (Seq (Assign 39 (Lookup (Temp 1w)))
                                                   (Seq (Assign 38 (Lookup (Temp 0w)))
                                                      (Seq (Inst (Arith (AddCarry 37 38 39 40)))
                                                         (Seq (Set (Temp 0w) (Var 37)) (Set (Temp 4w) (Var 40)))))))
                                             (Seq
                                                (Seq (Assign 45 (Lookup (Temp 4w)))
                                                   (Seq (Assign 44 FALSE_CONST)
                                                      (Seq (Assign 43 (Lookup (Temp 2w)))
                                                         (Seq (Inst (Arith (AddCarry 42 43 44 45)))
                                                            (Seq (Set (Temp 2w) (Var 42)) (Set (Temp 4w) (Var 45)))))))
                                                (Seq Skip Skip))))
                                       (Seq (Seq (Assign 46 (Lookup (Temp 12w))) (Set (Temp 1w) (Var 46)))
                                          (Seq (Seq (Assign 47 (Lookup (Temp 2w))) (Set (Temp 12w) (Var 47)))
                                             (Seq
                                                (Seq
                                                   (Assign 48
                                                      (Op Add
                                                         [Lookup (Temp 29w);
                                                          ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                                                   (Seq (Assign 49 (Load (Var 48))) (Set (Temp 3w) (Var 49))))
                                                (Seq
                                                   (Seq (Assign 54 (Lookup (Temp 0w)))
                                                      (Seq (Assign 55 (Lookup (Temp 3w)))
                                                         (If Equal 54 (Reg 55) Skip
                                                            (Seq (Seq (Assign 50 (Const 1)) (Set (Temp 8w) (Var 50)))
                                                               (Seq (Assign 52 (Lookup (Temp 3w)))
                                                                  (Seq (Assign 53 (Lookup (Temp 0w)))
                                                                     (If Lower 52 (Reg 53) Skip
                                                                        (Seq
                                                                           (Seq (Assign 51 FALSE_CONST)
                                                                              (Set (Temp 8w) (Var 51))) Skip))))))))
                                                   (Seq
                                                      (Seq (Assign 56 (Op Add [Lookup (Temp 11w); Const 1]))
                                                         (Set (Temp 11w) (Var 56)))
                                                      (Seq
                                                         (Seq (Assign 57 (Op Add [Lookup (Temp 10w); Const 1]))
                                                            (Set (Temp 10w) (Var 57)))
                                                         (Seq Skip (Call NONE (SOME (n + 17)) [0] NONE)))))))))))))))))))
      (Return 0 [0]));
   (n + 16,1,
    Seq
      (Seq
         (Seq
            (Seq (Seq (Assign 1 (Lookup (Temp 6w))) (Set (Temp 0w) (Var 1)))
               (Seq (Seq (Assign 2 FALSE_CONST) (Set (Temp 1w) (Var 2)))
                  (Seq (Seq (Assign 3 (Lookup (Temp 7w))) (Set (Temp 2w) (Var 3)))
                     (Seq
                        (Seq
                           (Seq (Assign 7 (Lookup (Temp 2w)))
                              (Seq (Assign 6 (Lookup (Temp 0w)))
                                 (Seq (Inst (Arith (LongMul 4 5 6 7)))
                                    (Seq (Set (Temp 2w) (Var 4)) (Set (Temp 0w) (Var 5))))))
                           (Seq
                              (Seq (Assign 12 FALSE_CONST)
                                 (Seq (Assign 11 (Lookup (Temp 1w)))
                                    (Seq (Assign 10 (Lookup (Temp 0w)))
                                       (Seq (Inst (Arith (AddCarry 9 10 11 12)))
                                          (Seq (Set (Temp 0w) (Var 9)) (Set (Temp 4w) (Var 12)))))))
                              (Seq
                                 (Seq (Assign 17 (Lookup (Temp 4w)))
                                    (Seq (Assign 16 FALSE_CONST)
                                       (Seq (Assign 15 (Lookup (Temp 2w)))
                                          (Seq (Inst (Arith (AddCarry 14 15 16 17)))
                                             (Seq (Set (Temp 2w) (Var 14)) (Set (Temp 4w) (Var 17))))))) (Seq Skip Skip))))
                        (Seq (Seq (Assign 18 (Lookup (Temp 0w))) (Set (Temp 12w) (Var 18)))
                           (Seq (Seq (Assign 19 (Lookup (Temp 6w))) (Set (Temp 0w) (Var 19)))
                              (Seq (Seq (Assign 20 (Lookup (Temp 2w))) (Set (Temp 1w) (Var 20)))
                                 (Seq (Seq (Assign 21 (Lookup (Temp 8w))) (Set (Temp 2w) (Var 21)))
                                    (Seq
                                       (Seq
                                          (Seq (Assign 25 (Lookup (Temp 2w)))
                                             (Seq (Assign 24 (Lookup (Temp 0w)))
                                                (Seq (Inst (Arith (LongMul 22 23 24 25)))
                                                   (Seq (Set (Temp 2w) (Var 22)) (Set (Temp 0w) (Var 23))))))
                                          (Seq
                                             (Seq (Assign 30 FALSE_CONST)
                                                (Seq (Assign 29 (Lookup (Temp 1w)))
                                                   (Seq (Assign 28 (Lookup (Temp 0w)))
                                                      (Seq (Inst (Arith (AddCarry 27 28 29 30)))
                                                         (Seq (Set (Temp 0w) (Var 27)) (Set (Temp 4w) (Var 30)))))))
                                             (Seq
                                                (Seq (Assign 35 (Lookup (Temp 4w)))
                                                   (Seq (Assign 34 FALSE_CONST)
                                                      (Seq (Assign 33 (Lookup (Temp 2w)))
                                                         (Seq (Inst (Arith (AddCarry 32 33 34 35)))
                                                            (Seq (Set (Temp 2w) (Var 32)) (Set (Temp 4w) (Var 35)))))))
                                                (Seq Skip Skip))))
                                       (Seq (Seq (Assign 36 (Lookup (Temp 2w))) (Set (Temp 3w) (Var 36)))
                                          (Seq (Seq (Assign 37 (Lookup (Temp 0w))) (Set (Temp 2w) (Var 37)))
                                             (Seq (Seq (Assign 38 (Lookup (Temp 12w))) (Set (Temp 1w) (Var 38)))
                                                (Seq Skip Skip)))))))))))))
            (Seq
               (Seq (Seq (Assign 39 (Const 1)) (Set (Temp 0w) (Var 39)))
                  (Seq (Assign 54 (Lookup (Temp 3w)))
                     (Seq (Assign 55 (Lookup (Temp 11w)))
                        (If Equal 54 (Reg 55)
                           (Seq (Assign 49 (Lookup (Temp 2w)))
                              (Seq (Assign 50 (Lookup (Temp 10w)))
                                 (If Equal 49 (Reg 50)
                                    (Seq (Assign 44 (Lookup (Temp 1w)))
                                       (Seq (Assign 45 (Lookup (Temp 9w)))
                                          (If Equal 44 (Reg 45)
                                             (Seq (Seq (Assign 40 FALSE_CONST) (Set (Temp 0w) (Var 40))) Skip)
                                             (Seq (Assign 42 (Lookup (Temp 9w)))
                                                (Seq (Assign 43 (Lookup (Temp 1w)))
                                                   (If Lower 42 (Reg 43) Skip
                                                      (Seq (Seq (Assign 41 FALSE_CONST) (Set (Temp 0w) (Var 41))) Skip)))))))
                                    (Seq (Assign 47 (Lookup (Temp 10w)))
                                       (Seq (Assign 48 (Lookup (Temp 2w)))
                                          (If Lower 47 (Reg 48) Skip
                                             (Seq (Seq (Assign 46 FALSE_CONST) (Set (Temp 0w) (Var 46))) Skip)))))))
                           (Seq (Assign 52 (Lookup (Temp 11w)))
                              (Seq (Assign 53 (Lookup (Temp 3w)))
                                 (If Lower 52 (Reg 53) Skip
                                    (Seq (Seq (Assign 51 FALSE_CONST) (Set (Temp 0w) (Var 51))) Skip))))))))
               (Seq Skip Skip)))
         (Seq (Assign 100 (Lookup (Temp 0w)))
            (If Equal 100 (Imm 0) (Seq Skip Skip)
               (Seq
                  (Seq (Assign 57 (Lookup (Temp 6w)))
                     (If Equal 57 (Imm 0) Skip
                        (Seq (Seq (Assign 56 (Op Sub [Lookup (Temp 6w); Const 1])) (Set (Temp 6w) (Var 56))) Skip)))
                  (Seq (Seq (Assign 58 (Lookup (Temp 6w))) (Set (Temp 0w) (Var 58)))
                     (Seq (Seq (Assign 59 FALSE_CONST) (Set (Temp 1w) (Var 59)))
                        (Seq (Seq (Assign 60 (Lookup (Temp 8w))) (Set (Temp 2w) (Var 60)))
                           (Seq (Seq (Assign 61 (Lookup (Temp 1w))) (Set (Temp 3w) (Var 61)))
                              (Seq
                                 (Seq
                                    (Seq (Assign 65 (Lookup (Temp 2w)))
                                       (Seq (Assign 64 (Lookup (Temp 0w)))
                                          (Seq (Inst (Arith (LongMul 62 63 64 65)))
                                             (Seq (Set (Temp 2w) (Var 62)) (Set (Temp 0w) (Var 63))))))
                                    (Seq
                                       (Seq (Assign 70 FALSE_CONST)
                                          (Seq (Assign 69 (Lookup (Temp 1w)))
                                             (Seq (Assign 68 (Lookup (Temp 0w)))
                                                (Seq (Inst (Arith (AddCarry 67 68 69 70)))
                                                   (Seq (Set (Temp 0w) (Var 67)) (Set (Temp 4w) (Var 70)))))))
                                       (Seq
                                          (Seq (Assign 75 (Lookup (Temp 4w)))
                                             (Seq (Assign 74 FALSE_CONST)
                                                (Seq (Assign 73 (Lookup (Temp 2w)))
                                                   (Seq (Inst (Arith (AddCarry 72 73 74 75)))
                                                      (Seq (Set (Temp 2w) (Var 72)) (Set (Temp 4w) (Var 75)))))))
                                          (Seq
                                             (Seq (Assign 80 FALSE_CONST)
                                                (Seq (Assign 79 (Lookup (Temp 3w)))
                                                   (Seq (Assign 78 (Lookup (Temp 0w)))
                                                      (Seq (Inst (Arith (AddCarry 77 78 79 80)))
                                                         (Seq (Set (Temp 0w) (Var 77)) (Set (Temp 4w) (Var 80)))))))
                                             (Seq
                                                (Seq (Assign 85 (Lookup (Temp 4w)))
                                                   (Seq (Assign 84 FALSE_CONST)
                                                      (Seq (Assign 83 (Lookup (Temp 2w)))
                                                         (Seq (Inst (Arith (AddCarry 82 83 84 85)))
                                                            (Seq (Set (Temp 2w) (Var 82)) (Set (Temp 4w) (Var 85)))))))
                                                (Seq Skip Skip))))))
                                 (Seq (Seq (Assign 86 (Op Add [Lookup (Temp 2w); Const 1])) (Set (Temp 2w) (Var 86)))
                                    (Seq
                                       (Seq (Seq (Assign 87 (Const 1)) (Set (Temp 1w) (Var 87)))
                                          (Seq (Assign 97 (Lookup (Temp 2w)))
                                             (Seq (Assign 98 (Lookup (Temp 11w)))
                                                (If Equal 97 (Reg 98)
                                                   (Seq (Assign 92 (Lookup (Temp 0w)))
                                                      (Seq (Assign 93 (Lookup (Temp 10w)))
                                                         (If Equal 92 (Reg 93)
                                                            (Seq (Seq (Assign 88 FALSE_CONST) (Set (Temp 1w) (Var 88)))
                                                               Skip)
                                                            (Seq (Assign 90 (Lookup (Temp 10w)))
                                                               (Seq (Assign 91 (Lookup (Temp 0w)))
                                                                  (If Lower 90 (Reg 91) Skip
                                                                     (Seq
                                                                        (Seq (Assign 89 FALSE_CONST)
                                                                           (Set (Temp 1w) (Var 89))) Skip)))))))
                                                   (Seq (Assign 95 (Lookup (Temp 11w)))
                                                      (Seq (Assign 96 (Lookup (Temp 2w)))
                                                         (If Lower 95 (Reg 96) Skip
                                                            (Seq (Seq (Assign 94 FALSE_CONST) (Set (Temp 1w) (Var 94)))
                                                               Skip))))))))
                                       (Seq (Assign 99 (Lookup (Temp 1w)))
                                          (If Equal 99 (Imm 0) (Seq Skip Skip)
                                             (Seq Skip (Call NONE (SOME (n + 16)) [0] NONE))))))))))))))) (Return 0 [0]));
   (n + 14,1,
    Seq
      (Seq (Assign 22 (Lookup (Temp 9w)))
         (Seq (Assign 23 (Lookup (Temp 11w)))
            (If Equal 22 (Reg 23) (Seq (Seq (Assign 1 (Lookup (Temp 3w))) (Set (Temp 1w) (Var 1))) (Seq Skip Skip))
               (Seq (Seq (Assign 2 (Lookup (Temp 0w))) (Set (Temp 3w) (Var 2)))
                  (Seq
                     (Seq
                        (Assign 3
                           (Op Add [Lookup (Temp 30w); ShiftN Lsl (Lookup (Temp 11w)) (if bits = 32 then 2 else 3)]))
                        (Seq (Assign 4 (Load (Var 3))) (Set (Temp 2w) (Var 4))))
                     (Seq (Seq (Assign 5 (Lookup (Temp 8w))) (Set (Temp 0w) (Var 5)))
                        (Seq
                           (Seq
                              (Seq (Assign 9 (Lookup (Temp 2w)))
                                 (Seq (Assign 8 (Lookup (Temp 0w)))
                                    (Seq (Inst (Arith (LongMul 6 7 8 9)))
                                       (Seq (Set (Temp 2w) (Var 6)) (Set (Temp 0w) (Var 7))))))
                              (Seq
                                 (Seq (Assign 14 FALSE_CONST)
                                    (Seq (Assign 13 (Lookup (Temp 1w)))
                                       (Seq (Assign 12 (Lookup (Temp 0w)))
                                          (Seq (Inst (Arith (AddCarry 11 12 13 14)))
                                             (Seq (Set (Temp 0w) (Var 11)) (Set (Temp 4w) (Var 14)))))))
                                 (Seq
                                    (Seq (Assign 19 (Lookup (Temp 4w)))
                                       (Seq (Assign 18 FALSE_CONST)
                                          (Seq (Assign 17 (Lookup (Temp 2w)))
                                             (Seq (Inst (Arith (AddCarry 16 17 18 19)))
                                                (Seq (Set (Temp 2w) (Var 16)) (Set (Temp 4w) (Var 19)))))))
                                    (Seq Skip Skip))))
                           (Seq (Seq (Assign 20 (Lookup (Temp 2w))) (Set (Temp 1w) (Var 20)))
                              (Seq (Seq (Assign 21 (Op Add [Lookup (Temp 11w); Const 1])) (Set (Temp 11w) (Var 21)))
                                 (Seq Skip (Call NONE (SOME (n + 14)) [0] NONE))))))))))) (Return 0 [0]));
   (n + 13,1,
    Seq
      (Seq (Assign 37 (Lookup (Temp 9w)))
         (Seq (Assign 38 (Lookup (Temp 11w)))
            (If Equal 37 (Reg 38)
               (Seq
                  (Seq (Assign 1 (Lookup (Temp 1w)))
                     (Seq
                        (Assign 2
                           (Op Add [Lookup (Temp 29w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                        (Store (Var 2) 1)))
                  (Seq (Seq (Assign 3 (Op Add [Lookup (Temp 10w); Const 1])) (Set (Temp 10w) (Var 3))) (Seq Skip Skip)))
               (Seq
                  (Seq
                     (Assign 4 (Op Add [Lookup (Temp 31w); ShiftN Lsl (Lookup (Temp 11w)) (if bits = 32 then 2 else 3)]))
                     (Seq (Assign 5 (Load (Var 4))) (Set (Temp 2w) (Var 5))))
                  (Seq (Seq (Assign 6 (Lookup (Temp 8w))) (Set (Temp 0w) (Var 6)))
                     (Seq (Seq (Assign 7 FALSE_CONST) (Set (Temp 3w) (Var 7)))
                        (Seq
                           (Seq
                              (Seq (Assign 11 (Lookup (Temp 2w)))
                                 (Seq (Assign 10 (Lookup (Temp 0w)))
                                    (Seq (Inst (Arith (LongMul 8 9 10 11)))
                                       (Seq (Set (Temp 2w) (Var 8)) (Set (Temp 0w) (Var 9))))))
                              (Seq
                                 (Seq (Assign 16 FALSE_CONST)
                                    (Seq (Assign 15 (Lookup (Temp 1w)))
                                       (Seq (Assign 14 (Lookup (Temp 0w)))
                                          (Seq (Inst (Arith (AddCarry 13 14 15 16)))
                                             (Seq (Set (Temp 0w) (Var 13)) (Set (Temp 4w) (Var 16)))))))
                                 (Seq
                                    (Seq (Assign 21 (Lookup (Temp 4w)))
                                       (Seq (Assign 20 FALSE_CONST)
                                          (Seq (Assign 19 (Lookup (Temp 2w)))
                                             (Seq (Inst (Arith (AddCarry 18 19 20 21)))
                                                (Seq (Set (Temp 2w) (Var 18)) (Set (Temp 4w) (Var 21)))))))
                                    (Seq
                                       (Seq (Assign 26 FALSE_CONST)
                                          (Seq (Assign 25 (Lookup (Temp 3w)))
                                             (Seq (Assign 24 (Lookup (Temp 0w)))
                                                (Seq (Inst (Arith (AddCarry 23 24 25 26)))
                                                   (Seq (Set (Temp 0w) (Var 23)) (Set (Temp 4w) (Var 26)))))))
                                       (Seq
                                          (Seq (Assign 31 (Lookup (Temp 4w)))
                                             (Seq (Assign 30 FALSE_CONST)
                                                (Seq (Assign 29 (Lookup (Temp 2w)))
                                                   (Seq (Inst (Arith (AddCarry 28 29 30 31)))
                                                      (Seq (Set (Temp 2w) (Var 28)) (Set (Temp 4w) (Var 31)))))))
                                          (Seq Skip Skip))))))
                           (Seq
                              (Seq (Assign 32 (Lookup (Temp 0w)))
                                 (Seq
                                    (Assign 33
                                       (Op Add
                                          [Lookup (Temp 29w);
                                           ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                                    (Store (Var 33) 32)))
                              (Seq (Seq (Assign 34 (Lookup (Temp 2w))) (Set (Temp 1w) (Var 34)))
                                 (Seq (Seq (Assign 35 (Op Add [Lookup (Temp 10w); Const 1])) (Set (Temp 10w) (Var 35)))
                                    (Seq
                                       (Seq (Assign 36 (Op Add [Lookup (Temp 11w); Const 1])) (Set (Temp 11w) (Var 36)))
                                       (Seq Skip (Call NONE (SOME (n + 13)) [0] NONE))))))))))))) (Return 0 [0]));
   (n + 12,1,
    Seq
      (Seq (Assign 3 (Lookup (Temp 1w)))
         (If Less 3 (Imm 0) (Seq Skip Skip)
            (Seq (Seq (Assign 1 (Op Add [Lookup (Temp 1w); Lookup (Temp 1w)])) (Set (Temp 1w) (Var 1)))
               (Seq (Seq (Assign 2 (Op Add [Lookup (Temp 2w); Lookup (Temp 2w)])) (Set (Temp 2w) (Var 2)))
                  (Call NONE (SOME (n + 12)) [0] NONE))))) (Return 0 [0]));
   (n + 11,1,
    Seq
      (Seq (Assign 11 (Lookup (Temp 10w)))
         (If Equal 11 (Imm 0) (Seq Skip Skip)
            (Seq (Seq (Assign 1 (Op Sub [Lookup (Temp 10w); Const 1])) (Set (Temp 10w) (Var 1)))
               (Seq
                  (Seq
                     (Assign 2 (Op Add [Lookup (Temp 31w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                     (Seq (Assign 3 (Load (Var 2))) (Set (Temp 0w) (Var 3))))
                  (Seq
                     (Seq
                        (Seq (Assign 8 (Lookup (Temp 9w)))
                           (Seq (Assign 7 (Lookup (Temp 0w)))
                              (Seq (Assign 6 (Lookup (Temp 2w)))
                                 (Seq
                                    (MustTerminate
                                       (Seq (Call (SOME ([4],(⦕ 0 ⦖,LN),Skip,n + 11,2)) (SOME 23) [6; 7; 8] NONE)
                                          (Assign 5 (Lookup (Temp 28w)))))
                                    (Seq (Set (Temp 0w) (Var 4)) (Set (Temp 2w) (Var 5))))))) Skip)
                     (Seq
                        (Seq (Assign 9 (Lookup (Temp 0w)))
                           (Seq
                              (Assign 10
                                 (Op Add
                                    [Lookup (Temp 29w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                              (Store (Var 10) 9))) (Seq Skip (Call NONE (SOME (n + 11)) [0] NONE)))))))) (Return 0 [0]));
   (n + 10,1,
    Seq
      (Seq (Assign 6 (Lookup (Temp 10w)))
         (If Equal 6 (Imm 0) (Seq Skip Skip)
            (Seq (Seq (Assign 1 (Op Sub [Lookup (Temp 10w); Const 1])) (Set (Temp 10w) (Var 1)))
               (Seq
                  (Seq
                     (Assign 2 (Op Add [Lookup (Temp 31w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                     (Seq (Assign 3 (Load (Var 2))) (Set (Temp 0w) (Var 3))))
                  (Seq
                     (Seq (Assign 4 (Lookup (Temp 0w)))
                        (Seq
                           (Assign 5
                              (Op Add [Lookup (Temp 29w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                           (Store (Var 5) 4))) (Seq Skip (Call NONE (SOME (n + 10)) [0] NONE))))))) (Return 0 [0]));
   (n + 8,1,
    Seq
      (Seq (Assign 10 (Lookup (Temp 7w)))
         (If Equal 10 (Imm 0)
            (Seq (Seq (Assign 1 (Op Add [Lookup (Temp 10w); Lookup (Temp 9w)])) (Set (Temp 10w) (Var 1)))
               (Seq Skip Skip))
            (Seq (Seq (Assign 2 (Op Sub [Lookup (Temp 7w); Const 1])) (Set (Temp 7w) (Var 2)))
               (Seq
                  (Seq
                     (Assign 3 (Op Add [Lookup (Temp 31w); ShiftN Lsl (Lookup (Temp 12w)) (if bits = 32 then 2 else 3)]))
                     (Seq (Assign 4 (Load (Var 3))) (Set (Temp 8w) (Var 4))))
                  (Seq (Seq (Assign 5 (Op Add [Lookup (Temp 12w); Const 1])) (Set (Temp 12w) (Var 5)))
                     (Seq (Seq (Assign 6 FALSE_CONST) (Set (Temp 11w) (Var 6)))
                        (Seq (Seq (Assign 7 (Lookup (Temp 11w))) (Set (Temp 1w) (Var 7)))
                           (Seq (Call (SOME ([8],(⦕ 0 ⦖,LN),Skip,n + 8,2)) (SOME (n + 9)) [] NONE)
                              (Seq
                                 (Seq (Assign 9 (Op Sub [Lookup (Temp 10w); Lookup (Temp 9w)])) (Set (Temp 10w) (Var 9)))
                                 (Seq Skip (Call NONE (SOME (n + 8)) [0] NONE))))))))))) (Return 0 [0]));
   (n + 9,1,
    Seq
      (Seq (Assign 38 (Lookup (Temp 9w)))
         (Seq (Assign 39 (Lookup (Temp 11w)))
            (If Equal 38 (Reg 39)
               (Seq
                  (Seq (Assign 1 (Lookup (Temp 1w)))
                     (Seq
                        (Assign 2
                           (Op Add [Lookup (Temp 29w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                        (Store (Var 2) 1)))
                  (Seq (Seq (Assign 3 (Op Add [Lookup (Temp 10w); Const 1])) (Set (Temp 10w) (Var 3))) (Seq Skip Skip)))
               (Seq
                  (Seq
                     (Assign 4 (Op Add [Lookup (Temp 29w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                     (Seq (Assign 5 (Load (Var 4))) (Set (Temp 3w) (Var 5))))
                  (Seq
                     (Seq
                        (Assign 6
                           (Op Add [Lookup (Temp 30w); ShiftN Lsl (Lookup (Temp 11w)) (if bits = 32 then 2 else 3)]))
                        (Seq (Assign 7 (Load (Var 6))) (Set (Temp 2w) (Var 7))))
                     (Seq (Seq (Assign 8 (Lookup (Temp 8w))) (Set (Temp 0w) (Var 8)))
                        (Seq
                           (Seq
                              (Seq (Assign 12 (Lookup (Temp 2w)))
                                 (Seq (Assign 11 (Lookup (Temp 0w)))
                                    (Seq (Inst (Arith (LongMul 9 10 11 12)))
                                       (Seq (Set (Temp 2w) (Var 9)) (Set (Temp 0w) (Var 10))))))
                              (Seq
                                 (Seq (Assign 17 FALSE_CONST)
                                    (Seq (Assign 16 (Lookup (Temp 1w)))
                                       (Seq (Assign 15 (Lookup (Temp 0w)))
                                          (Seq (Inst (Arith (AddCarry 14 15 16 17)))
                                             (Seq (Set (Temp 0w) (Var 14)) (Set (Temp 4w) (Var 17)))))))
                                 (Seq
                                    (Seq (Assign 22 (Lookup (Temp 4w)))
                                       (Seq (Assign 21 FALSE_CONST)
                                          (Seq (Assign 20 (Lookup (Temp 2w)))
                                             (Seq (Inst (Arith (AddCarry 19 20 21 22)))
                                                (Seq (Set (Temp 2w) (Var 19)) (Set (Temp 4w) (Var 22)))))))
                                    (Seq
                                       (Seq (Assign 27 FALSE_CONST)
                                          (Seq (Assign 26 (Lookup (Temp 3w)))
                                             (Seq (Assign 25 (Lookup (Temp 0w)))
                                                (Seq (Inst (Arith (AddCarry 24 25 26 27)))
                                                   (Seq (Set (Temp 0w) (Var 24)) (Set (Temp 4w) (Var 27)))))))
                                       (Seq
                                          (Seq (Assign 32 (Lookup (Temp 4w)))
                                             (Seq (Assign 31 FALSE_CONST)
                                                (Seq (Assign 30 (Lookup (Temp 2w)))
                                                   (Seq (Inst (Arith (AddCarry 29 30 31 32)))
                                                      (Seq (Set (Temp 2w) (Var 29)) (Set (Temp 4w) (Var 32)))))))
                                          (Seq Skip Skip))))))
                           (Seq
                              (Seq (Assign 33 (Lookup (Temp 0w)))
                                 (Seq
                                    (Assign 34
                                       (Op Add
                                          [Lookup (Temp 29w);
                                           ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                                    (Store (Var 34) 33)))
                              (Seq (Seq (Assign 35 (Lookup (Temp 2w))) (Set (Temp 1w) (Var 35)))
                                 (Seq (Seq (Assign 36 (Op Add [Lookup (Temp 10w); Const 1])) (Set (Temp 10w) (Var 36)))
                                    (Seq
                                       (Seq (Assign 37 (Op Add [Lookup (Temp 11w); Const 1])) (Set (Temp 11w) (Var 37)))
                                       (Seq Skip (Call NONE (SOME (n + 9)) [0] NONE))))))))))))) (Return 0 [0]));
   (n + 7,1,
    Seq
      (Seq (Assign 4 (Lookup (Temp 10w)))
         (If Equal 4 (Imm 0) (Seq Skip Skip)
            (Seq (Seq (Assign 1 (Op Sub [Lookup (Temp 10w); Const 1])) (Set (Temp 10w) (Var 1)))
               (Seq
                  (Seq (Assign 2 (Lookup (Temp 0w)))
                     (Seq
                        (Assign 3
                           (Op Add [Lookup (Temp 29w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                        (Store (Var 3) 2))) (Call NONE (SOME (n + 7)) [0] NONE))))) (Return 0 [0]));
   (n + 6,1,
    Seq
      (Seq (Assign 6 (Lookup (Temp 10w)))
         (If Equal 6 (Imm 0) Skip
            (Seq (Seq (Assign 1 (Op Sub [Lookup (Temp 10w); Const 1])) (Set (Temp 10w) (Var 1)))
               (Seq
                  (Seq
                     (Assign 2 (Op Add [Lookup (Temp 29w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                     (Seq (Assign 3 (Load (Var 2))) (Set (Temp 8w) (Var 3))))
                  (Seq (Assign 5 (Lookup (Temp 8w)))
                     (If Equal 5 (Imm 0) (Call NONE (SOME (n + 6)) [0] NONE)
                        (Seq (Seq (Assign 4 (Op Add [Lookup (Temp 10w); Const 1])) (Set (Temp 10w) (Var 4))) Skip)))))))
      (Return 0 [0]));
   (n + 5,1,
    Seq
      (Seq (Assign 13 (Lookup (Temp 1w)))
         (If Equal 13 (Imm 1) (Seq (Seq (Assign 1 FALSE_CONST) (Set (Temp 1w) (Var 1))) Skip)
            (Seq (Seq (Assign 2 (Op Sub [Lookup (Temp 1w); Const 1])) (Set (Temp 1w) (Var 2)))
               (Seq
                  (Seq
                     (Assign 3 (Op Add [Lookup (Temp 31w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                     (Seq (Assign 4 (Load (Var 3))) (Set (Temp 8w) (Var 4))))
                  (Seq
                     (Seq (Assign 9 (Lookup (Temp 3w)))
                        (Seq (Assign 8 (Lookup (Temp 9w)))
                           (Seq (Assign 8 (Op Xor [Var 8; Const (-1)]))
                              (Seq (Assign 7 (Lookup (Temp 8w)))
                                 (Seq (Inst (Arith (AddCarry 6 7 8 9)))
                                    (Seq (Set (Temp 8w) (Var 6)) (Set (Temp 3w) (Var 9))))))))
                     (Seq
                        (Seq (Assign 10 (Lookup (Temp 8w)))
                           (Seq
                              (Assign 11
                                 (Op Add
                                    [Lookup (Temp 29w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                              (Store (Var 11) 10)))
                        (Seq (Seq (Assign 12 (Op Add [Lookup (Temp 10w); Const 1])) (Set (Temp 10w) (Var 12)))
                           (Call NONE (SOME (n + 5)) [0] NONE)))))))) (Return 0 [0]));
   (n + 4,1,
    Seq
      (Seq (Assign 15 (Lookup (Temp 1w)))
         (If Equal 15 (Imm 1) (Seq (Seq (Assign 1 FALSE_CONST) (Set (Temp 1w) (Var 1))) Skip)
            (Seq (Seq (Assign 2 (Op Sub [Lookup (Temp 1w); Const 1])) (Set (Temp 1w) (Var 2)))
               (Seq
                  (Seq
                     (Assign 3 (Op Add [Lookup (Temp 31w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                     (Seq (Assign 4 (Load (Var 3))) (Set (Temp 8w) (Var 4))))
                  (Seq
                     (Seq
                        (Assign 5
                           (Op Add [Lookup (Temp 30w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                        (Seq (Assign 6 (Load (Var 5))) (Set (Temp 9w) (Var 6))))
                     (Seq
                        (Seq (Assign 11 (Lookup (Temp 3w)))
                           (Seq (Assign 10 (Lookup (Temp 9w)))
                              (Seq (Assign 10 (Op Xor [Var 10; Const (-1)]))
                                 (Seq (Assign 9 (Lookup (Temp 8w)))
                                    (Seq (Inst (Arith (AddCarry 8 9 10 11)))
                                       (Seq (Set (Temp 8w) (Var 8)) (Set (Temp 3w) (Var 11))))))))
                        (Seq
                           (Seq (Assign 12 (Lookup (Temp 8w)))
                              (Seq
                                 (Assign 13
                                    (Op Add
                                       [Lookup (Temp 29w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                                 (Store (Var 13) 12)))
                           (Seq (Seq (Assign 14 (Op Add [Lookup (Temp 10w); Const 1])) (Set (Temp 10w) (Var 14)))
                              (Call NONE (SOME (n + 4)) [0] NONE))))))))) (Return 0 [0]));
   (n + 3,1,
    Seq
      (Seq (Assign 12 (Lookup (Temp 10w)))
         (If Equal 12 (Imm 0) (Seq Skip Skip)
            (Seq (Seq (Assign 1 (Op Sub [Lookup (Temp 10w); Const 1])) (Set (Temp 10w) (Var 1)))
               (Seq
                  (Seq
                     (Assign 2 (Op Add [Lookup (Temp 31w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                     (Seq (Assign 3 (Load (Var 2))) (Set (Temp 8w) (Var 3))))
                  (Seq
                     (Seq
                        (Assign 4
                           (Op Add [Lookup (Temp 30w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                        (Seq (Assign 5 (Load (Var 4))) (Set (Temp 9w) (Var 5))))
                     (Seq (Assign 10 (Lookup (Temp 8w)))
                        (Seq (Assign 11 (Lookup (Temp 9w)))
                           (If Equal 10 (Reg 11) (Seq Skip (Call NONE (SOME (n + 3)) [0] NONE))
                              (Seq (Assign 8 (Lookup (Temp 8w)))
                                 (Seq (Assign 9 (Lookup (Temp 9w)))
                                    (If Lower 8 (Reg 9)
                                       (Seq (Seq (Assign 6 (Const 1)) (Set (Temp 10w) (Var 6))) (Seq Skip Skip))
                                       (Seq (Seq (Assign 7 TRUE_CONST) (Set (Temp 10w) (Var 7))) (Seq Skip Skip)))))))))))))
      (Return 0 [0]));
   (n + 2,1,
    Seq
      (Seq (Assign 13 (Lookup (Temp 1w)))
         (If Equal 13 (Imm 1) (Seq (Seq (Assign 1 FALSE_CONST) (Set (Temp 1w) (Var 1))) Skip)
            (Seq (Seq (Assign 2 (Op Sub [Lookup (Temp 1w); Const 1])) (Set (Temp 1w) (Var 2)))
               (Seq
                  (Seq
                     (Assign 3 (Op Add [Lookup (Temp 31w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                     (Seq (Assign 4 (Load (Var 3))) (Set (Temp 8w) (Var 4))))
                  (Seq
                     (Seq (Assign 9 (Lookup (Temp 3w)))
                        (Seq (Assign 8 (Lookup (Temp 9w)))
                           (Seq (Assign 7 (Lookup (Temp 8w)))
                              (Seq (Inst (Arith (AddCarry 6 7 8 9)))
                                 (Seq (Set (Temp 8w) (Var 6)) (Set (Temp 3w) (Var 9)))))))
                     (Seq
                        (Seq (Assign 10 (Lookup (Temp 8w)))
                           (Seq
                              (Assign 11
                                 (Op Add
                                    [Lookup (Temp 29w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                              (Store (Var 11) 10)))
                        (Seq (Seq (Assign 12 (Op Add [Lookup (Temp 10w); Const 1])) (Set (Temp 10w) (Var 12)))
                           (Call NONE (SOME (n + 2)) [0] NONE)))))))) (Return 0 [0]));
   (n + 1,1,
    Seq
      (Seq (Assign 15 (Lookup (Temp 1w)))
         (If Equal 15 (Imm 1) (Seq (Seq (Assign 1 FALSE_CONST) (Set (Temp 1w) (Var 1))) Skip)
            (Seq (Seq (Assign 2 (Op Sub [Lookup (Temp 1w); Const 1])) (Set (Temp 1w) (Var 2)))
               (Seq
                  (Seq
                     (Assign 3 (Op Add [Lookup (Temp 31w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                     (Seq (Assign 4 (Load (Var 3))) (Set (Temp 8w) (Var 4))))
                  (Seq
                     (Seq
                        (Assign 5
                           (Op Add [Lookup (Temp 30w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                        (Seq (Assign 6 (Load (Var 5))) (Set (Temp 9w) (Var 6))))
                     (Seq
                        (Seq (Assign 11 (Lookup (Temp 3w)))
                           (Seq (Assign 10 (Lookup (Temp 9w)))
                              (Seq (Assign 9 (Lookup (Temp 8w)))
                                 (Seq (Inst (Arith (AddCarry 8 9 10 11)))
                                    (Seq (Set (Temp 8w) (Var 8)) (Set (Temp 3w) (Var 11)))))))
                        (Seq
                           (Seq (Assign 12 (Lookup (Temp 8w)))
                              (Seq
                                 (Assign 13
                                    (Op Add
                                       [Lookup (Temp 29w); ShiftN Lsl (Lookup (Temp 10w)) (if bits = 32 then 2 else 3)]))
                                 (Store (Var 13) 12)))
                           (Seq (Seq (Assign 14 (Op Add [Lookup (Temp 10w); Const 1])) (Set (Temp 10w) (Var 14)))
                              (Call NONE (SOME (n + 1)) [0] NONE))))))))) (Return 0 [0]))]
-/
theorem generated_bignum_stubs_eq (bits n : Nat) :
  generated_bignum_stubs bits n =
  [(n,1,
    wordLang.Seq
      (wordLang.Seq (wordLang.Assign 242 (wordLang.Lookup (stackLang.Temp 3)))
         (wordLang.If asm.Lower 242 (asm.Imm 2)
            (wordLang.Seq
               (wordLang.Seq (wordLang.Assign 2 (wordLang.Lookup (stackLang.Temp 3)))
                  (wordLang.If asm.Equal 2 (asm.Imm 0) wordLang.Skip
                     (wordLang.Seq (wordLang.Seq (wordLang.Assign 1 (wordLang.Op asm.Xor [wordLang.Lookup (stackLang.Temp 1), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 1))) wordLang.Skip)))
               (wordLang.Seq (wordLang.Seq (wordLang.Assign 3 (wordLang.Lookup (stackLang.Temp 1))) (wordLang.Set (stackLang.Temp 2) (wordLang.Var 3)))
                  (wordLang.Seq (wordLang.Seq (wordLang.Assign 4 (wordLang.Lookup (stackLang.Temp 0))) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 4)))
                     (wordLang.Seq
                        (wordLang.Seq (wordLang.Seq (wordLang.Assign 5 (wordLang.Lookup (stackLang.Temp 1))) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 5)))
                           (wordLang.Seq (wordLang.Seq (wordLang.Assign 6 (wordLang.Op asm.And [wordLang.Lookup (stackLang.Temp 10), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 6)))
                              (wordLang.Seq (wordLang.Seq (wordLang.Assign 7 (wordLang.Lookup (stackLang.Temp 2))) (wordLang.Set (stackLang.Temp 11) (wordLang.Var 7)))
                                 (wordLang.Seq (wordLang.Seq (wordLang.Assign 8 (wordLang.Op asm.And [wordLang.Lookup (stackLang.Temp 11), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 11) (wordLang.Var 8)))
                                    (wordLang.Seq (wordLang.Assign 79 (wordLang.Lookup (stackLang.Temp 10)))
                                       (wordLang.Seq (wordLang.Assign 80 (wordLang.Lookup (stackLang.Temp 11)))
                                          (wordLang.If asm.Equal 79 (asm.Reg 80)
                                             (wordLang.Seq
                                                (wordLang.Seq (wordLang.Assign 9 (wordLang.ShiftN ast.Lsr (wordLang.Lookup (stackLang.Temp 1)) 1))
                                                   (wordLang.Set (stackLang.Temp 1) (wordLang.Var 9)))
                                                (wordLang.Seq
                                                   (wordLang.Seq (wordLang.Assign 10 (wordLang.ShiftN ast.Lsr (wordLang.Lookup (stackLang.Temp 2)) 1))
                                                      (wordLang.Set (stackLang.Temp 2) (wordLang.Var 10)))
                                                   (wordLang.Seq
                                                      (wordLang.Seq (wordLang.Seq (wordLang.Assign 11 (wordLang.Const 0)) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 11)))
                                                         (wordLang.Seq (wordLang.Assign 17 (wordLang.Lookup (stackLang.Temp 1)))
                                                            (wordLang.Seq (wordLang.Assign 18 (wordLang.Lookup (stackLang.Temp 2)))
                                                               (wordLang.If asm.Lower 17 (asm.Reg 18)
                                                                  (wordLang.Seq
                                                                     (wordLang.Seq (wordLang.Assign 12 (wordLang.Lookup (stackLang.Temp 31)))
                                                                        (wordLang.Seq (wordLang.Set (stackLang.Temp 31) (wordLang.Lookup (stackLang.Temp 30)))
                                                                           (wordLang.Set (stackLang.Temp 30) (wordLang.Var 12))))
                                                                     (wordLang.Seq
                                                                        (wordLang.Seq (wordLang.Assign 13 (wordLang.Const 1))
                                                                           (wordLang.Set (stackLang.Temp 0) (wordLang.Var 13))) (wordLang.Seq wordLang.Skip wordLang.Skip)))
                                                                  (wordLang.Seq
                                                                     (wordLang.Seq (wordLang.Assign 14 (wordLang.Lookup (stackLang.Temp 1)))
                                                                        (wordLang.Set (stackLang.Temp 8) (wordLang.Var 14)))
                                                                     (wordLang.Seq
                                                                        (wordLang.Seq (wordLang.Assign 15 (wordLang.Lookup (stackLang.Temp 2)))
                                                                           (wordLang.Set (stackLang.Temp 1) (wordLang.Var 15)))
                                                                        (wordLang.Seq
                                                                           (wordLang.Seq (wordLang.Assign 16 (wordLang.Lookup (stackLang.Temp 8)))
                                                                              (wordLang.Set (stackLang.Temp 2) (wordLang.Var 16))) (wordLang.Seq wordLang.Skip wordLang.Skip))))))))
                                                      (wordLang.Seq (wordLang.Seq (wordLang.Assign 19 (wordLang.Const 0)) (wordLang.Set (stackLang.Temp 8) (wordLang.Var 19)))
                                                         (wordLang.Seq
                                                            (wordLang.Seq (wordLang.Assign 20 (wordLang.Lookup (stackLang.Temp 8))) (wordLang.Set (stackLang.Temp 9) (wordLang.Var 20)))
                                                            (wordLang.Seq
                                                               (wordLang.Seq (wordLang.Assign 21 (wordLang.Lookup (stackLang.Temp 8)))
                                                                  (wordLang.Set (stackLang.Temp 10) (wordLang.Var 21)))
                                                               (wordLang.Seq
                                                                  (wordLang.Seq
                                                                     (wordLang.Seq
                                                                        (wordLang.Assign 22
                                                                           (wordLang.Op asm.Sub [wordLang.Lookup (stackLang.Temp 2), wordLang.Lookup (stackLang.Temp 1)]))
                                                                        (wordLang.Set (stackLang.Temp 2) (wordLang.Var 22)))
                                                                     (wordLang.Seq
                                                                        (wordLang.Seq
                                                                           (wordLang.Seq
                                                                              (wordLang.Assign 23
                                                                                 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 1), wordLang.Const 1]))
                                                                              (wordLang.Set (stackLang.Temp 1) (wordLang.Var 23)))
                                                                           (wordLang.Seq
                                                                              (wordLang.Seq
                                                                                 (wordLang.Assign 24
                                                                                    (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 2), wordLang.Const 1]))
                                                                                 (wordLang.Set (stackLang.Temp 2) (wordLang.Var 24)))
                                                                              (wordLang.Seq
                                                                                 (wordLang.Seq (wordLang.Assign 25 (wordLang.Const 0))
                                                                                    (wordLang.Set (stackLang.Temp 3) (wordLang.Var 25)))
                                                                                 (wordLang.Seq
                                                                                    (wordLang.Call
                                                                                       (some ([26],((sptree.insert 0 () HOL.spt.LN),HOL.spt.LN),wordLang.Skip,n,2))
                                                                                       (some (n + 1)) [] none)
                                                                                    (wordLang.Seq
                                                                                       (wordLang.Seq
                                                                                          (wordLang.Assign 27 (wordLang.Lookup (stackLang.Temp 2)))
                                                                                          (wordLang.Set (stackLang.Temp 1) (wordLang.Var 27)))
                                                                                       (wordLang.Seq
                                                                                          (wordLang.Seq (wordLang.Assign 28 (wordLang.Const 0))
                                                                                             (wordLang.Set (stackLang.Temp 9) (wordLang.Var 28)))
                                                                                          (wordLang.Seq
                                                                                             (wordLang.Call
                                                                                                (some
                                                                                                   ([29],((sptree.insert 0 () HOL.spt.LN),HOL.spt.LN),
                                                                                                    wordLang.Skip,n,3))
                                                                                                (some (n + 2)) [] none)
                                                                                             (wordLang.Seq
                                                                                                (wordLang.Assign 34
                                                                                                   (wordLang.Lookup (stackLang.Temp 3)))
                                                                                                (wordLang.If asm.Equal 34 (asm.Imm 0)
                                                                                                   (wordLang.Seq wordLang.Skip wordLang.Skip)
                                                                                                   (wordLang.Seq
                                                                                                      (wordLang.Seq
                                                                                                         (wordLang.Assign 30
                                                                                                            (wordLang.Const 1))
                                                                                                         (wordLang.Set (stackLang.Temp 8)
                                                                                                            (wordLang.Var 30)))
                                                                                                      (wordLang.Seq
                                                                                                         (wordLang.Seq
                                                                                                            (wordLang.Assign 31
                                                                                                               (wordLang.Lookup
                                                                                                                  (stackLang.Temp
                                                                                                                     8)))
                                                                                                            (wordLang.Seq
                                                                                                               (wordLang.Assign
                                                                                                                  32
                                                                                                                  (wordLang.Op
                                                                                                                     asm.Add
                                                                                                                     [wordLang.Lookup
                                                                                                                        (stackLang.Temp
                                                                                                                           29),
                                                                                                                      wordLang.ShiftN
                                                                                                                        ast.Lsl
                                                                                                                        (wordLang.Lookup
                                                                                                                           (stackLang.Temp
                                                                                                                              10))
                                                                                                                        (if
                                                                                                                           bits =
                                                                                                                           32
                                                                                                                         then
                                                                                                                           2
                                                                                                                         else
                                                                                                                           3)]))
                                                                                                               (wordLang.Store
                                                                                                                  (wordLang.Var
                                                                                                                     32)
                                                                                                                  31)))
                                                                                                         (wordLang.Seq
                                                                                                            (wordLang.Seq
                                                                                                               (wordLang.Assign
                                                                                                                  33
                                                                                                                  (wordLang.Op
                                                                                                                     asm.Add
                                                                                                                     [wordLang.Lookup
                                                                                                                        (stackLang.Temp
                                                                                                                           10),
                                                                                                                      wordLang.Const
                                                                                                                        1]))
                                                                                                               (wordLang.Set
                                                                                                                  (stackLang.Temp
                                                                                                                     10)
                                                                                                                  (wordLang.Var
                                                                                                                     33)))
                                                                                                            (wordLang.Seq wordLang.Skip
                                                                                                               wordLang.Skip)))))))))))))
                                                                        (wordLang.Seq wordLang.Skip wordLang.Skip)))
                                                                  (wordLang.Seq
                                                                     (wordLang.Seq (wordLang.Assign 36 (wordLang.Lookup (stackLang.Temp 0)))
                                                                        (wordLang.If asm.Equal 36 (asm.Imm 0) (wordLang.Seq wordLang.Skip wordLang.Skip)
                                                                           (wordLang.Seq
                                                                              (wordLang.Seq (wordLang.Assign 35 (wordLang.Lookup (stackLang.Temp 31)))
                                                                                 (wordLang.Seq
                                                                                    (wordLang.Set (stackLang.Temp 31) (wordLang.Lookup (stackLang.Temp 30)))
                                                                                    (wordLang.Set (stackLang.Temp 30) (wordLang.Var 35))))
                                                                              (wordLang.Seq wordLang.Skip wordLang.Skip))))
                                                                     (wordLang.Seq
                                                                        (wordLang.Seq
                                                                           (wordLang.Assign 37 (wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) 1))
                                                                           (wordLang.Set (stackLang.Temp 10) (wordLang.Var 37)))
                                                                        (wordLang.Seq
                                                                           (wordLang.Seq
                                                                              (wordLang.Assign 38
                                                                                 (wordLang.Op asm.Add
                                                                                    [wordLang.Lookup (stackLang.Temp 10),
                                                                                     wordLang.Lookup (stackLang.Temp 11)]))
                                                                              (wordLang.Set (stackLang.Temp 10) (wordLang.Var 38))) (wordLang.Seq wordLang.Skip wordLang.Skip)))))))))))
                                             (wordLang.Seq (wordLang.Seq (wordLang.Assign 39 (wordLang.Lookup (stackLang.Temp 10))) (wordLang.Set (stackLang.Temp 12) (wordLang.Var 39)))
                                                (wordLang.Seq (wordLang.Seq (wordLang.Assign 40 (wordLang.Lookup (stackLang.Temp 1))) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 40)))
                                                   (wordLang.Seq
                                                      (wordLang.Seq (wordLang.Assign 41 (wordLang.ShiftN ast.Lsr (wordLang.Lookup (stackLang.Temp 10)) 1))
                                                         (wordLang.Set (stackLang.Temp 10) (wordLang.Var 41)))
                                                      (wordLang.Seq
                                                         (wordLang.Seq (wordLang.Assign 42 (wordLang.Lookup (stackLang.Temp 2))) (wordLang.Set (stackLang.Temp 11) (wordLang.Var 42)))
                                                         (wordLang.Seq
                                                            (wordLang.Seq (wordLang.Assign 43 (wordLang.ShiftN ast.Lsr (wordLang.Lookup (stackLang.Temp 11)) 1))
                                                               (wordLang.Set (stackLang.Temp 11) (wordLang.Var 43)))
                                                            (wordLang.Seq
                                                               (wordLang.Seq (wordLang.Assign 49 (wordLang.Lookup (stackLang.Temp 10)))
                                                                  (wordLang.Seq (wordLang.Assign 50 (wordLang.Lookup (stackLang.Temp 11)))
                                                                     (wordLang.If asm.Lower 49 (asm.Reg 50)
                                                                        (wordLang.Seq
                                                                           (wordLang.Seq (wordLang.Assign 44 (wordLang.Const 1))
                                                                              (wordLang.Set (stackLang.Temp 10) (wordLang.Var 44))) (wordLang.Seq wordLang.Skip wordLang.Skip))
                                                                        (wordLang.Seq (wordLang.Assign 47 (wordLang.Lookup (stackLang.Temp 11)))
                                                                           (wordLang.Seq (wordLang.Assign 48 (wordLang.Lookup (stackLang.Temp 10)))
                                                                              (wordLang.If asm.Lower 47 (asm.Reg 48)
                                                                                 (wordLang.Seq
                                                                                    (wordLang.Seq (wordLang.Assign 45 (wordLang.Const 2))
                                                                                       (wordLang.Set (stackLang.Temp 10) (wordLang.Var 45)))
                                                                                    (wordLang.Seq wordLang.Skip wordLang.Skip))
                                                                                 (wordLang.Seq
                                                                                    (wordLang.Call
                                                                                       (some ([46],((sptree.insert 0 () HOL.spt.LN),HOL.spt.LN),wordLang.Skip,n,4))
                                                                                       (some (n + 3)) [] none)
                                                                                    (wordLang.Seq wordLang.Skip wordLang.Skip))))))))
                                                               (wordLang.Seq (wordLang.Assign 78 (wordLang.Lookup (stackLang.Temp 10)))
                                                                  (wordLang.If asm.Equal 78 (asm.Imm 0) (wordLang.Seq wordLang.Skip wordLang.Skip)
                                                                     (wordLang.Seq
                                                                        (wordLang.Seq
                                                                           (wordLang.Seq (wordLang.Assign 51 (wordLang.Const 0))
                                                                              (wordLang.Set (stackLang.Temp 0) (wordLang.Var 51)))
                                                                           (wordLang.Seq (wordLang.Assign 58 (wordLang.Lookup (stackLang.Temp 10)))
                                                                              (wordLang.If asm.Equal 58 (asm.Imm 1)
                                                                                 (wordLang.Seq
                                                                                    (wordLang.Seq (wordLang.Assign 52 (wordLang.Lookup (stackLang.Temp 31)))
                                                                                       (wordLang.Seq
                                                                                          (wordLang.Set (stackLang.Temp 31)
                                                                                             (wordLang.Lookup (stackLang.Temp 30)))
                                                                                          (wordLang.Set (stackLang.Temp 30) (wordLang.Var 52))))
                                                                                    (wordLang.Seq
                                                                                       (wordLang.Seq
                                                                                          (wordLang.Assign 53
                                                                                             (wordLang.Op asm.Xor
                                                                                                [wordLang.Lookup (stackLang.Temp 12),
                                                                                                 wordLang.Const 1]))
                                                                                          (wordLang.Set (stackLang.Temp 12) (wordLang.Var 53)))
                                                                                       (wordLang.Seq
                                                                                          (wordLang.Seq (wordLang.Assign 54 (wordLang.Const 1))
                                                                                             (wordLang.Set (stackLang.Temp 0) (wordLang.Var 54)))
                                                                                          (wordLang.Seq wordLang.Skip wordLang.Skip))))
                                                                                 (wordLang.Seq
                                                                                    (wordLang.Seq (wordLang.Assign 55 (wordLang.Lookup (stackLang.Temp 1)))
                                                                                       (wordLang.Set (stackLang.Temp 8) (wordLang.Var 55)))
                                                                                    (wordLang.Seq
                                                                                       (wordLang.Seq
                                                                                          (wordLang.Assign 56 (wordLang.Lookup (stackLang.Temp 2)))
                                                                                          (wordLang.Set (stackLang.Temp 1) (wordLang.Var 56)))
                                                                                       (wordLang.Seq
                                                                                          (wordLang.Seq
                                                                                             (wordLang.Assign 57
                                                                                                (wordLang.Lookup (stackLang.Temp 8)))
                                                                                             (wordLang.Set (stackLang.Temp 2) (wordLang.Var 57)))
                                                                                          (wordLang.Seq wordLang.Skip wordLang.Skip)))))))
                                                                        (wordLang.Seq
                                                                           (wordLang.Seq (wordLang.Assign 59 (wordLang.Const 0))
                                                                              (wordLang.Set (stackLang.Temp 8) (wordLang.Var 59)))
                                                                           (wordLang.Seq
                                                                              (wordLang.Seq (wordLang.Assign 60 (wordLang.Lookup (stackLang.Temp 8)))
                                                                                 (wordLang.Set (stackLang.Temp 9) (wordLang.Var 60)))
                                                                              (wordLang.Seq
                                                                                 (wordLang.Seq (wordLang.Assign 61 (wordLang.Lookup (stackLang.Temp 8)))
                                                                                    (wordLang.Set (stackLang.Temp 10) (wordLang.Var 61)))
                                                                                 (wordLang.Seq
                                                                                    (wordLang.Seq
                                                                                       (wordLang.Assign 62
                                                                                          (wordLang.ShiftN ast.Lsr (wordLang.Lookup (stackLang.Temp 1))
                                                                                             1))
                                                                                       (wordLang.Set (stackLang.Temp 1) (wordLang.Var 62)))
                                                                                    (wordLang.Seq
                                                                                       (wordLang.Seq
                                                                                          (wordLang.Assign 63
                                                                                             (wordLang.ShiftN ast.Lsr
                                                                                                (wordLang.Lookup (stackLang.Temp 2)) 1))
                                                                                          (wordLang.Set (stackLang.Temp 2) (wordLang.Var 63)))
                                                                                       (wordLang.Seq
                                                                                          (wordLang.Seq
                                                                                             (wordLang.Seq
                                                                                                (wordLang.Assign 64
                                                                                                   (wordLang.Op asm.Sub
                                                                                                      [wordLang.Lookup (stackLang.Temp 2),
                                                                                                       wordLang.Lookup (stackLang.Temp 1)]))
                                                                                                (wordLang.Set (stackLang.Temp 2) (wordLang.Var 64)))
                                                                                             (wordLang.Seq
                                                                                                (wordLang.Seq
                                                                                                   (wordLang.Seq
                                                                                                      (wordLang.Assign 65
                                                                                                         (wordLang.Op asm.Add
                                                                                                            [wordLang.Lookup
                                                                                                               (stackLang.Temp 1),
                                                                                                             wordLang.Const 1]))
                                                                                                      (wordLang.Set (stackLang.Temp 1)
                                                                                                         (wordLang.Var 65)))
                                                                                                   (wordLang.Seq
                                                                                                      (wordLang.Seq
                                                                                                         (wordLang.Assign 66
                                                                                                            (wordLang.Op asm.Add
                                                                                                               [wordLang.Lookup
                                                                                                                  (stackLang.Temp
                                                                                                                     2),
                                                                                                                wordLang.Const 1]))
                                                                                                         (wordLang.Set (stackLang.Temp 2)
                                                                                                            (wordLang.Var 66)))
                                                                                                      (wordLang.Seq
                                                                                                         (wordLang.Seq
                                                                                                            (wordLang.Assign 67
                                                                                                               (wordLang.Const 1))
                                                                                                            (wordLang.Set
                                                                                                               (stackLang.Temp 3)
                                                                                                               (wordLang.Var 67)))
                                                                                                         (wordLang.Seq
                                                                                                            (wordLang.Seq
                                                                                                               (wordLang.Assign
                                                                                                                  68
                                                                                                                  (wordLang.Op
                                                                                                                     asm.Sub
                                                                                                                     [wordLang.Lookup
                                                                                                                        (stackLang.Temp
                                                                                                                           8),
                                                                                                                      (wordLang.Const 0)]))
                                                                                                               (wordLang.Set
                                                                                                                  (stackLang.Temp
                                                                                                                     8)
                                                                                                                  (wordLang.Var
                                                                                                                     68)))
                                                                                                            (wordLang.Seq
                                                                                                               (wordLang.Call
                                                                                                                  (some
                                                                                                                     ([69],
                                                                                                                      ((sptree.insert 0 () HOL.spt.LN),
                                                                                                                       HOL.spt.LN),
                                                                                                                      wordLang.Skip,
                                                                                                                      n,
                                                                                                                      5))
                                                                                                                  (some
                                                                                                                     (n +
                                                                                                                      4))
                                                                                                                  []
                                                                                                                  none)
                                                                                                               (wordLang.Seq
                                                                                                                  (wordLang.Seq
                                                                                                                     (wordLang.Assign
                                                                                                                        70
                                                                                                                        (wordLang.Lookup
                                                                                                                           (stackLang.Temp
                                                                                                                              2)))
                                                                                                                     (wordLang.Set
                                                                                                                        (stackLang.Temp
                                                                                                                           1)
                                                                                                                        (wordLang.Var
                                                                                                                           70)))
                                                                                                                  (wordLang.Seq
                                                                                                                     (wordLang.Seq
                                                                                                                        (wordLang.Assign
                                                                                                                           71
                                                                                                                           (wordLang.Const 0))
                                                                                                                        (wordLang.Set
                                                                                                                           (stackLang.Temp
                                                                                                                              9)
                                                                                                                           (wordLang.Var
                                                                                                                              71)))
                                                                                                                     (wordLang.Seq
                                                                                                                        (wordLang.Call
                                                                                                                           (some
                                                                                                                              ([72],
                                                                                                                               ((sptree.insert 0 () HOL.spt.LN),
                                                                                                                                HOL.spt.LN),
                                                                                                                               wordLang.Skip,
                                                                                                                               n,
                                                                                                                               6))
                                                                                                                           (some
                                                                                                                              (n +
                                                                                                                               5))
                                                                                                                           []
                                                                                                                           none)
                                                                                                                        (wordLang.Seq
                                                                                                                           wordLang.Skip
                                                                                                                           wordLang.Skip)))))))))
                                                                                                (wordLang.Seq
                                                                                                   (wordLang.Call
                                                                                                      (some
                                                                                                         ([73],
                                                                                                          ((sptree.insert 0 () HOL.spt.LN),HOL.spt.LN),
                                                                                                          wordLang.Skip,n,7))
                                                                                                      (some (n + 6)) []
                                                                                                      none)
                                                                                                   (wordLang.Seq wordLang.Skip wordLang.Skip))))
                                                                                          (wordLang.Seq
                                                                                             (wordLang.Seq
                                                                                                (wordLang.Assign 75
                                                                                                   (wordLang.Lookup (stackLang.Temp 0)))
                                                                                                (wordLang.If asm.Equal 75 (asm.Imm 0)
                                                                                                   (wordLang.Seq wordLang.Skip wordLang.Skip)
                                                                                                   (wordLang.Seq
                                                                                                      (wordLang.Seq
                                                                                                         (wordLang.Assign 74
                                                                                                            (wordLang.Lookup
                                                                                                               (stackLang.Temp 31)))
                                                                                                         (wordLang.Seq
                                                                                                            (wordLang.Set
                                                                                                               (stackLang.Temp 31)
                                                                                                               (wordLang.Lookup
                                                                                                                  (stackLang.Temp
                                                                                                                     30)))
                                                                                                            (wordLang.Set
                                                                                                               (stackLang.Temp 30)
                                                                                                               (wordLang.Var 74))))
                                                                                                      (wordLang.Seq wordLang.Skip wordLang.Skip))))
                                                                                             (wordLang.Seq
                                                                                                (wordLang.Seq
                                                                                                   (wordLang.Assign 76
                                                                                                      (wordLang.ShiftN ast.Lsl
                                                                                                         (wordLang.Lookup
                                                                                                            (stackLang.Temp 10))
                                                                                                         1))
                                                                                                   (wordLang.Set (stackLang.Temp 10)
                                                                                                      (wordLang.Var 76)))
                                                                                                (wordLang.Seq
                                                                                                   (wordLang.Seq
                                                                                                      (wordLang.Assign 77
                                                                                                         (wordLang.Op asm.Add
                                                                                                            [wordLang.Lookup
                                                                                                               (stackLang.Temp 10),
                                                                                                             wordLang.Lookup
                                                                                                               (stackLang.Temp 12)]))
                                                                                                      (wordLang.Set (stackLang.Temp 10)
                                                                                                         (wordLang.Var 77)))
                                                                                                   (wordLang.Seq wordLang.Skip wordLang.Skip))))))))))))))))))))))))))
                        (wordLang.Seq wordLang.Skip wordLang.Skip)))))
            (wordLang.Seq (wordLang.Assign 241 (wordLang.Lookup (stackLang.Temp 3)))
               (wordLang.If asm.Equal 241 (asm.Imm 4)
                  (wordLang.Seq (wordLang.Seq (wordLang.Assign 81 (wordLang.Lookup (stackLang.Temp 1))) (wordLang.Set (stackLang.Temp 2) (wordLang.Var 81)))
                     (wordLang.Seq (wordLang.Seq (wordLang.Assign 82 (wordLang.Lookup (stackLang.Temp 0))) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 82)))
                        (wordLang.Seq
                           (wordLang.Seq (wordLang.Seq (wordLang.Assign 83 (wordLang.Const 0)) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 83)))
                              (wordLang.Seq (wordLang.Assign 108 (wordLang.Lookup (stackLang.Temp 1)))
                                 (wordLang.If asm.Equal 108 (asm.Imm 0) (wordLang.Seq wordLang.Skip wordLang.Skip)
                                    (wordLang.Seq (wordLang.Assign 107 (wordLang.Lookup (stackLang.Temp 2)))
                                       (wordLang.If asm.Equal 107 (asm.Imm 0) (wordLang.Seq wordLang.Skip wordLang.Skip)
                                          (wordLang.Seq (wordLang.Seq (wordLang.Assign 84 (wordLang.Const 0)) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 84)))
                                             (wordLang.Seq (wordLang.Seq (wordLang.Assign 85 (wordLang.Lookup (stackLang.Temp 2))) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 85)))
                                                (wordLang.Seq
                                                   (wordLang.Seq (wordLang.Assign 86 (wordLang.ShiftN ast.Lsr (wordLang.Lookup (stackLang.Temp 10)) 1))
                                                      (wordLang.Set (stackLang.Temp 10) (wordLang.Var 86)))
                                                   (wordLang.Seq (wordLang.Call (some ([87],((sptree.insert 0 () HOL.spt.LN),HOL.spt.LN),wordLang.Skip,n,8)) (some (n + 7)) [] none)
                                                      (wordLang.Seq
                                                         (wordLang.Seq (wordLang.Assign 88 (wordLang.Lookup (stackLang.Temp 1))) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 88)))
                                                         (wordLang.Seq
                                                            (wordLang.Seq (wordLang.Assign 89 (wordLang.Op asm.And [wordLang.Lookup (stackLang.Temp 10), wordLang.Const 1]))
                                                               (wordLang.Set (stackLang.Temp 10) (wordLang.Var 89)))
                                                            (wordLang.Seq
                                                               (wordLang.Seq (wordLang.Assign 90 (wordLang.Lookup (stackLang.Temp 2)))
                                                                  (wordLang.Set (stackLang.Temp 11) (wordLang.Var 90)))
                                                               (wordLang.Seq
                                                                  (wordLang.Seq (wordLang.Assign 91 (wordLang.Op asm.And [wordLang.Lookup (stackLang.Temp 11), wordLang.Const 1]))
                                                                     (wordLang.Set (stackLang.Temp 11) (wordLang.Var 91)))
                                                                  (wordLang.Seq
                                                                     (wordLang.Seq (wordLang.Assign 94 (wordLang.Lookup (stackLang.Temp 10)))
                                                                        (wordLang.Seq (wordLang.Assign 95 (wordLang.Lookup (stackLang.Temp 11)))
                                                                           (wordLang.If asm.Equal 94 (asm.Reg 95)
                                                                              (wordLang.Seq
                                                                                 (wordLang.Seq (wordLang.Assign 92 (wordLang.Const 0))
                                                                                    (wordLang.Set (stackLang.Temp 13) (wordLang.Var 92))) wordLang.Skip)
                                                                              (wordLang.Seq
                                                                                 (wordLang.Seq (wordLang.Assign 93 (wordLang.Const 1))
                                                                                    (wordLang.Set (stackLang.Temp 13) (wordLang.Var 93))) wordLang.Skip))))
                                                                     (wordLang.Seq
                                                                        (wordLang.Seq (wordLang.Assign 96 (wordLang.Lookup (stackLang.Temp 1)))
                                                                           (wordLang.Set (stackLang.Temp 7) (wordLang.Var 96)))
                                                                        (wordLang.Seq
                                                                           (wordLang.Seq
                                                                              (wordLang.Assign 97
                                                                                 (wordLang.ShiftN ast.Lsr (wordLang.Lookup (stackLang.Temp 7)) 1))
                                                                              (wordLang.Set (stackLang.Temp 7) (wordLang.Var 97)))
                                                                           (wordLang.Seq
                                                                              (wordLang.Seq (wordLang.Assign 98 (wordLang.Lookup (stackLang.Temp 2)))
                                                                                 (wordLang.Set (stackLang.Temp 9) (wordLang.Var 98)))
                                                                              (wordLang.Seq
                                                                                 (wordLang.Seq
                                                                                    (wordLang.Assign 99
                                                                                       (wordLang.ShiftN ast.Lsr (wordLang.Lookup (stackLang.Temp 9)) 1))
                                                                                    (wordLang.Set (stackLang.Temp 9) (wordLang.Var 99)))
                                                                                 (wordLang.Seq
                                                                                    (wordLang.Seq (wordLang.Assign 100 (wordLang.Const 0))
                                                                                       (wordLang.Set (stackLang.Temp 10) (wordLang.Var 100)))
                                                                                    (wordLang.Seq
                                                                                       (wordLang.Seq (wordLang.Assign 101 (wordLang.Const 0))
                                                                                          (wordLang.Set (stackLang.Temp 12) (wordLang.Var 101)))
                                                                                       (wordLang.Seq
                                                                                          (wordLang.Call
                                                                                             (some
                                                                                                ([102],((sptree.insert 0 () HOL.spt.LN),HOL.spt.LN),wordLang.Skip,
                                                                                                 n,9)) (some (n + 8)) []
                                                                                             none)
                                                                                          (wordLang.Seq
                                                                                             (wordLang.Seq
                                                                                                (wordLang.Assign 103 (wordLang.Const 0))
                                                                                                (wordLang.Set (stackLang.Temp 8) (wordLang.Var 103)))
                                                                                             (wordLang.Seq
                                                                                                (wordLang.Call
                                                                                                   (some
                                                                                                      ([104],((sptree.insert 0 () HOL.spt.LN),HOL.spt.LN),
                                                                                                       wordLang.Skip,n,10))
                                                                                                   (some (n + 6)) []
                                                                                                   none)
                                                                                                (wordLang.Seq
                                                                                                   (wordLang.Seq
                                                                                                      (wordLang.Assign 105
                                                                                                         (wordLang.ShiftN ast.Lsl
                                                                                                            (wordLang.Lookup
                                                                                                               (stackLang.Temp 10))
                                                                                                            1))
                                                                                                      (wordLang.Set (stackLang.Temp 10)
                                                                                                         (wordLang.Var 105)))
                                                                                                   (wordLang.Seq
                                                                                                      (wordLang.Seq
                                                                                                         (wordLang.Assign 106
                                                                                                            (wordLang.Op asm.Add
                                                                                                               [wordLang.Lookup
                                                                                                                  (stackLang.Temp
                                                                                                                     10),
                                                                                                                wordLang.Lookup
                                                                                                                  (stackLang.Temp
                                                                                                                     13)]))
                                                                                                         (wordLang.Set (stackLang.Temp 10)
                                                                                                            (wordLang.Var 106)))
                                                                                                      (wordLang.Seq wordLang.Skip wordLang.Skip))))))))))))))))))))))))))
                           (wordLang.Seq wordLang.Skip wordLang.Skip))))
                  (wordLang.Seq (wordLang.Seq (wordLang.Assign 109 (wordLang.Op asm.Sub [wordLang.Lookup (stackLang.Temp 3), wordLang.Const 5])) (wordLang.Set (stackLang.Temp 3) (wordLang.Var 109)))
                     (wordLang.Seq (wordLang.Seq (wordLang.Assign 110 (wordLang.Lookup (stackLang.Temp 0))) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 110)))
                        (wordLang.Seq (wordLang.Seq (wordLang.Assign 111 (wordLang.Lookup (stackLang.Temp 1))) (wordLang.Set (stackLang.Temp 11) (wordLang.Var 111)))
                           (wordLang.Seq
                              (wordLang.Seq (wordLang.Seq (wordLang.Assign 112 (wordLang.ShiftN ast.Lsr (wordLang.Lookup (stackLang.Temp 10)) 1)) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 112)))
                                 (wordLang.Seq (wordLang.Seq (wordLang.Assign 113 (wordLang.ShiftN ast.Lsr (wordLang.Lookup (stackLang.Temp 11)) 1)) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 113)))
                                    (wordLang.Seq
                                       (wordLang.Seq (wordLang.Assign 114 (wordLang.Op asm.Xor [wordLang.Lookup (stackLang.Temp 10), wordLang.Lookup (stackLang.Temp 11)]))
                                          (wordLang.Set (stackLang.Temp 10) (wordLang.Var 114)))
                                       (wordLang.Seq
                                          (wordLang.Seq (wordLang.Assign 115 (wordLang.Op asm.And [wordLang.Lookup (stackLang.Temp 10), wordLang.Const 1]))
                                             (wordLang.Set (stackLang.Temp 10) (wordLang.Var 115)))
                                          (wordLang.Seq (wordLang.Seq (wordLang.Assign 116 (wordLang.Lookup (stackLang.Temp 10))) (wordLang.Set (stackLang.Temp 20) (wordLang.Var 116)))
                                             (wordLang.Seq (wordLang.Seq (wordLang.Assign 117 (wordLang.Lookup (stackLang.Temp 11))) (wordLang.Set (stackLang.Temp 21) (wordLang.Var 117)))
                                                (wordLang.Seq
                                                   (wordLang.Seq (wordLang.Assign 201 (wordLang.Lookup (stackLang.Temp 0)))
                                                      (wordLang.Seq (wordLang.Assign 202 (wordLang.Lookup (stackLang.Temp 1)))
                                                         (wordLang.If asm.Lower 201 (asm.Reg 202)
                                                            (wordLang.Seq
                                                               (wordLang.Seq
                                                                  (wordLang.Seq (wordLang.Assign 118 (wordLang.Lookup (stackLang.Temp 0)))
                                                                     (wordLang.Set (stackLang.Temp 6) (wordLang.Var 118)))
                                                                  (wordLang.Seq (wordLang.Assign 127 (wordLang.Lookup (stackLang.Temp 3)))
                                                                     (wordLang.If asm.Equal 127 (asm.Imm 0)
                                                                        (wordLang.Seq
                                                                           (wordLang.Seq (wordLang.Assign 119 (wordLang.Const 0))
                                                                              (wordLang.Set (stackLang.Temp 0) (wordLang.Var 119))) (wordLang.Seq wordLang.Skip wordLang.Skip))
                                                                        (wordLang.Seq
                                                                           (wordLang.Seq (wordLang.Assign 120 (wordLang.Lookup (stackLang.Temp 0)))
                                                                              (wordLang.Set (stackLang.Temp 11) (wordLang.Var 120)))
                                                                           (wordLang.Seq
                                                                              (wordLang.Seq (wordLang.Assign 121 (wordLang.Lookup (stackLang.Temp 1)))
                                                                                 (wordLang.Set (stackLang.Temp 10) (wordLang.Var 121)))
                                                                              (wordLang.Seq
                                                                                 (wordLang.Seq (wordLang.Assign 122 (wordLang.Const 0))
                                                                                    (wordLang.Set (stackLang.Temp 0) (wordLang.Var 122)))
                                                                                 (wordLang.Seq
                                                                                    (wordLang.Call
                                                                                       (some
                                                                                          ([123],((sptree.insert 0 () HOL.spt.LN),HOL.spt.LN),wordLang.Skip,n,11))
                                                                                       (some (n + 7)) [] none)
                                                                                    (wordLang.Seq
                                                                                       (wordLang.Seq
                                                                                          (wordLang.Assign 124
                                                                                             (wordLang.Lookup (stackLang.Temp 11)))
                                                                                          (wordLang.Set (stackLang.Temp 10) (wordLang.Var 124)))
                                                                                       (wordLang.Seq
                                                                                          (wordLang.Call
                                                                                             (some
                                                                                                ([125],((sptree.insert 0 () HOL.spt.LN),HOL.spt.LN),wordLang.Skip,
                                                                                                 n,12)) (some (n + 10))
                                                                                             [] none)
                                                                                          (wordLang.Seq
                                                                                             (wordLang.Seq
                                                                                                (wordLang.Assign 126
                                                                                                   (wordLang.Lookup (stackLang.Temp 1)))
                                                                                                (wordLang.Set (stackLang.Temp 0) (wordLang.Var 126)))
                                                                                             (wordLang.Seq wordLang.Skip wordLang.Skip)))))))))))
                                                               (wordLang.Seq wordLang.Skip wordLang.Skip))
                                                            (wordLang.Seq (wordLang.Assign 200 (wordLang.Lookup (stackLang.Temp 1)))
                                                               (wordLang.If asm.Equal 200 (asm.Imm 1)
                                                                  (wordLang.Seq
                                                                     (wordLang.Seq
                                                                        (wordLang.Seq (wordLang.Assign 128 (wordLang.Lookup (stackLang.Temp 3)))
                                                                           (wordLang.Set (stackLang.Temp 14) (wordLang.Var 128)))
                                                                        (wordLang.Seq
                                                                           (wordLang.Seq (wordLang.Assign 129 (wordLang.Const 0))
                                                                              (wordLang.Set (stackLang.Temp 2) (wordLang.Var 129)))
                                                                           (wordLang.Seq
                                                                              (wordLang.Seq (wordLang.Assign 130 (wordLang.Lookup (stackLang.Temp 2)))
                                                                                 (wordLang.Set (stackLang.Temp 10) (wordLang.Var 130)))
                                                                              (wordLang.Seq
                                                                                 (wordLang.Seq
                                                                                    (wordLang.Assign 131
                                                                                       (wordLang.Op asm.Add
                                                                                          [wordLang.Lookup (stackLang.Temp 30),
                                                                                           wordLang.ShiftN ast.Lsl
                                                                                             (wordLang.Lookup (stackLang.Temp 10))
                                                                                             (if bits = 32 then 2 else 3)]))
                                                                                    (wordLang.Seq (wordLang.Assign 132 (wordLang.Load (wordLang.Var 131)))
                                                                                       (wordLang.Set (stackLang.Temp 9) (wordLang.Var 132))))
                                                                                 (wordLang.Seq
                                                                                    (wordLang.Seq (wordLang.Assign 133 (wordLang.Lookup (stackLang.Temp 0)))
                                                                                       (wordLang.Set (stackLang.Temp 10) (wordLang.Var 133)))
                                                                                    (wordLang.Seq
                                                                                       (wordLang.Seq
                                                                                          (wordLang.Assign 134 (wordLang.Lookup (stackLang.Temp 0)))
                                                                                          (wordLang.Set (stackLang.Temp 8) (wordLang.Var 134)))
                                                                                       (wordLang.Seq
                                                                                          (wordLang.Call
                                                                                             (some
                                                                                                ([135],((sptree.insert 0 () HOL.spt.LN),HOL.spt.LN),wordLang.Skip,
                                                                                                 n,13)) (some (n + 11))
                                                                                             [] none)
                                                                                          (wordLang.Seq
                                                                                             (wordLang.Seq
                                                                                                (wordLang.Assign 136 (wordLang.Const 0))
                                                                                                (wordLang.Set (stackLang.Temp 6) (wordLang.Var 136)))
                                                                                             (wordLang.Seq
                                                                                                (wordLang.Seq
                                                                                                   (wordLang.Assign 137
                                                                                                      (wordLang.Lookup (stackLang.Temp 8)))
                                                                                                   (wordLang.Set (stackLang.Temp 0)
                                                                                                      (wordLang.Var 137)))
                                                                                                (wordLang.Seq
                                                                                                   (wordLang.Seq
                                                                                                      (wordLang.Assign 138
                                                                                                         (wordLang.Lookup
                                                                                                            (stackLang.Temp 14)))
                                                                                                      (wordLang.Set (stackLang.Temp 3)
                                                                                                         (wordLang.Var 138)))
                                                                                                   (wordLang.Seq
                                                                                                      (wordLang.Assign 147
                                                                                                         (wordLang.Lookup
                                                                                                            (stackLang.Temp 3)))
                                                                                                      (wordLang.If asm.Equal 147
                                                                                                         (asm.Imm 0)
                                                                                                         (wordLang.Seq
                                                                                                            (wordLang.Assign 140
                                                                                                               (wordLang.Lookup
                                                                                                                  (stackLang.Temp
                                                                                                                     2)))
                                                                                                            (wordLang.If asm.Equal
                                                                                                               140
                                                                                                               (asm.Imm 0)
                                                                                                               (wordLang.Seq wordLang.Skip
                                                                                                                  wordLang.Skip)
                                                                                                               (wordLang.Seq
                                                                                                                  (wordLang.Seq
                                                                                                                     (wordLang.Assign
                                                                                                                        139
                                                                                                                        (wordLang.Const
                                                                                                                           1))
                                                                                                                     (wordLang.Set
                                                                                                                        (stackLang.Temp
                                                                                                                           6)
                                                                                                                        (wordLang.Var
                                                                                                                           139)))
                                                                                                                  (wordLang.Seq
                                                                                                                     wordLang.Skip
                                                                                                                     wordLang.Skip))))
                                                                                                         (wordLang.Seq
                                                                                                            (wordLang.Seq
                                                                                                               (wordLang.Assign
                                                                                                                  141
                                                                                                                  (wordLang.Const
                                                                                                                     1))
                                                                                                               (wordLang.Set
                                                                                                                  (stackLang.Temp
                                                                                                                     0)
                                                                                                                  (wordLang.Var
                                                                                                                     141)))
                                                                                                            (wordLang.Seq
                                                                                                               (wordLang.Seq
                                                                                                                  (wordLang.Assign
                                                                                                                     142
                                                                                                                     (wordLang.Const 0))
                                                                                                                  (wordLang.Set
                                                                                                                     (stackLang.Temp
                                                                                                                        10)
                                                                                                                     (wordLang.Var
                                                                                                                        142)))
                                                                                                               (wordLang.Seq
                                                                                                                  (wordLang.Seq
                                                                                                                     (wordLang.Assign
                                                                                                                        143
                                                                                                                        (wordLang.Lookup
                                                                                                                           (stackLang.Temp
                                                                                                                              2)))
                                                                                                                     (wordLang.Seq
                                                                                                                        (wordLang.Assign
                                                                                                                           144
                                                                                                                           (wordLang.Op
                                                                                                                              asm.Add
                                                                                                                              [wordLang.Lookup
                                                                                                                                 (stackLang.Temp
                                                                                                                                    29),
                                                                                                                               wordLang.ShiftN
                                                                                                                                 ast.Lsl
                                                                                                                                 (wordLang.Lookup
                                                                                                                                    (stackLang.Temp
                                                                                                                                       10))
                                                                                                                                 (if
                                                                                                                                    bits =
                                                                                                                                    32
                                                                                                                                  then
                                                                                                                                    2
                                                                                                                                  else
                                                                                                                                    3)]))
                                                                                                                        (wordLang.Store
                                                                                                                           (wordLang.Var
                                                                                                                              144)
                                                                                                                           143)))
                                                                                                                  (wordLang.Seq
                                                                                                                     (wordLang.Assign
                                                                                                                        146
                                                                                                                        (wordLang.Lookup
                                                                                                                           (stackLang.Temp
                                                                                                                              2)))
                                                                                                                     (wordLang.If
                                                                                                                        asm.Equal
                                                                                                                        146
                                                                                                                        (asm.Imm
                                                                                                                           0)
                                                                                                                        (wordLang.Seq
                                                                                                                           wordLang.Skip
                                                                                                                           wordLang.Skip)
                                                                                                                        (wordLang.Seq
                                                                                                                           (wordLang.Seq
                                                                                                                              (wordLang.Assign
                                                                                                                                 145
                                                                                                                                 (wordLang.Const
                                                                                                                                    1))
                                                                                                                              (wordLang.Set
                                                                                                                                 (stackLang.Temp
                                                                                                                                    6)
                                                                                                                                 (wordLang.Var
                                                                                                                                    145)))
                                                                                                                           (wordLang.Seq
                                                                                                                              wordLang.Skip
                                                                                                                              wordLang.Skip)))))))))))))))))))
                                                                     (wordLang.Seq wordLang.Skip wordLang.Skip))
                                                                  (wordLang.Seq
                                                                     (wordLang.Seq (wordLang.Assign 148 (wordLang.Lookup (stackLang.Temp 3)))
                                                                        (wordLang.Set (stackLang.Temp 18) (wordLang.Var 148)))
                                                                     (wordLang.Seq
                                                                        (wordLang.Seq (wordLang.Assign 149 (wordLang.Lookup (stackLang.Temp 0)))
                                                                           (wordLang.Set (stackLang.Temp 19) (wordLang.Var 149)))
                                                                        (wordLang.Seq
                                                                           (wordLang.Seq (wordLang.Assign 150 (wordLang.Lookup (stackLang.Temp 1)))
                                                                              (wordLang.Set (stackLang.Temp 7) (wordLang.Var 150)))
                                                                           (wordLang.Seq
                                                                              (wordLang.Seq (wordLang.Assign 151 (wordLang.Lookup (stackLang.Temp 0)))
                                                                                 (wordLang.Set (stackLang.Temp 9) (wordLang.Var 151)))
                                                                              (wordLang.Seq
                                                                                 (wordLang.Seq (wordLang.Assign 152 (wordLang.Lookup (stackLang.Temp 1)))
                                                                                    (wordLang.Set (stackLang.Temp 10) (wordLang.Var 152)))
                                                                                 (wordLang.Seq
                                                                                    (wordLang.Seq
                                                                                       (wordLang.Assign 153
                                                                                          (wordLang.Op asm.Sub
                                                                                             [wordLang.Lookup (stackLang.Temp 10),
                                                                                              wordLang.Const 1]))
                                                                                       (wordLang.Set (stackLang.Temp 10) (wordLang.Var 153)))
                                                                                    (wordLang.Seq
                                                                                       (wordLang.Seq
                                                                                          (wordLang.Assign 154
                                                                                             (wordLang.Op asm.Add
                                                                                                [wordLang.Lookup (stackLang.Temp 30),
                                                                                                 wordLang.ShiftN ast.Lsl
                                                                                                   (wordLang.Lookup (stackLang.Temp 10))
                                                                                                   (if bits = 32 then 2
                                                                                                    else 3)]))
                                                                                          (wordLang.Seq
                                                                                             (wordLang.Assign 155
                                                                                                (wordLang.Load (wordLang.Var 154)))
                                                                                             (wordLang.Set (stackLang.Temp 1) (wordLang.Var 155))))
                                                                                       (wordLang.Seq
                                                                                          (wordLang.Seq (wordLang.Assign 156 (wordLang.Const 1))
                                                                                             (wordLang.Set (stackLang.Temp 2) (wordLang.Var 156)))
                                                                                          (wordLang.Seq
                                                                                             (wordLang.Call
                                                                                                (some
                                                                                                   ([157],((sptree.insert 0 () HOL.spt.LN),HOL.spt.LN),
                                                                                                    wordLang.Skip,n,14))
                                                                                                (some (n + 12)) [] none)
                                                                                             (wordLang.Seq
                                                                                                (wordLang.Seq
                                                                                                   (wordLang.Seq
                                                                                                      (wordLang.Assign 158
                                                                                                         (wordLang.Const 0))
                                                                                                      (wordLang.Set (stackLang.Temp 1)
                                                                                                         (wordLang.Var 158)))
                                                                                                   (wordLang.Seq
                                                                                                      (wordLang.Seq
                                                                                                         (wordLang.Assign 159
                                                                                                            (wordLang.Lookup
                                                                                                               (stackLang.Temp 2)))
                                                                                                         (wordLang.Set (stackLang.Temp 8)
                                                                                                            (wordLang.Var 159)))
                                                                                                      (wordLang.Seq
                                                                                                         (wordLang.Seq
                                                                                                            (wordLang.Assign 160
                                                                                                               (wordLang.Lookup
                                                                                                                  (stackLang.Temp
                                                                                                                     1)))
                                                                                                            (wordLang.Set
                                                                                                               (stackLang.Temp 10)
                                                                                                               (wordLang.Var 160)))
                                                                                                         (wordLang.Seq
                                                                                                            (wordLang.Seq
                                                                                                               (wordLang.Assign
                                                                                                                  161
                                                                                                                  (wordLang.Lookup
                                                                                                                     (stackLang.Temp
                                                                                                                        1)))
                                                                                                               (wordLang.Set
                                                                                                                  (stackLang.Temp
                                                                                                                     11)
                                                                                                                  (wordLang.Var
                                                                                                                     161)))
                                                                                                            (wordLang.Seq
                                                                                                               (wordLang.Call
                                                                                                                  (some
                                                                                                                     ([162],
                                                                                                                      ((sptree.insert 0 () HOL.spt.LN),
                                                                                                                       HOL.spt.LN),
                                                                                                                      wordLang.Skip,
                                                                                                                      n,
                                                                                                                      15))
                                                                                                                  (some
                                                                                                                     (n +
                                                                                                                      13))
                                                                                                                  []
                                                                                                                  none)
                                                                                                               (wordLang.Seq
                                                                                                                  (wordLang.Seq
                                                                                                                     (wordLang.Assign
                                                                                                                        163
                                                                                                                        (wordLang.Const 0))
                                                                                                                     (wordLang.Set
                                                                                                                        (stackLang.Temp
                                                                                                                           1)
                                                                                                                        (wordLang.Var
                                                                                                                           163)))
                                                                                                                  (wordLang.Seq
                                                                                                                     (wordLang.Seq
                                                                                                                        (wordLang.Assign
                                                                                                                           164
                                                                                                                           (wordLang.Lookup
                                                                                                                              (stackLang.Temp
                                                                                                                                 1)))
                                                                                                                        (wordLang.Seq
                                                                                                                           (wordLang.Assign
                                                                                                                              165
                                                                                                                              (wordLang.Op
                                                                                                                                 asm.Add
                                                                                                                                 [wordLang.Lookup
                                                                                                                                    (stackLang.Temp
                                                                                                                                       29),
                                                                                                                                  wordLang.ShiftN
                                                                                                                                    ast.Lsl
                                                                                                                                    (wordLang.Lookup
                                                                                                                                       (stackLang.Temp
                                                                                                                                          10))
                                                                                                                                    (if
                                                                                                                                       bits =
                                                                                                                                       32
                                                                                                                                     then
                                                                                                                                       2
                                                                                                                                     else
                                                                                                                                       3)]))
                                                                                                                           (wordLang.Store
                                                                                                                              (wordLang.Var
                                                                                                                                 165)
                                                                                                                              164)))
                                                                                                                     (wordLang.Seq
                                                                                                                        (wordLang.Seq
                                                                                                                           (wordLang.Assign
                                                                                                                              166
                                                                                                                              (wordLang.Const 0))
                                                                                                                           (wordLang.Set
                                                                                                                              (stackLang.Temp
                                                                                                                                 0)
                                                                                                                              (wordLang.Var
                                                                                                                                 166)))
                                                                                                                        (wordLang.Seq
                                                                                                                           (wordLang.Seq
                                                                                                                              (wordLang.Assign
                                                                                                                                 167
                                                                                                                                 (wordLang.Lookup
                                                                                                                                    (stackLang.Temp
                                                                                                                                       0)))
                                                                                                                              (wordLang.Set
                                                                                                                                 (stackLang.Temp
                                                                                                                                    1)
                                                                                                                                 (wordLang.Var
                                                                                                                                    167)))
                                                                                                                           (wordLang.Seq
                                                                                                                              (wordLang.Seq
                                                                                                                                 (wordLang.Assign
                                                                                                                                    168
                                                                                                                                    (wordLang.Lookup
                                                                                                                                       (stackLang.Temp
                                                                                                                                          0)))
                                                                                                                                 (wordLang.Set
                                                                                                                                    (stackLang.Temp
                                                                                                                                       3)
                                                                                                                                    (wordLang.Var
                                                                                                                                       168)))
                                                                                                                              (wordLang.Seq
                                                                                                                                 (wordLang.Seq
                                                                                                                                    (wordLang.Assign
                                                                                                                                       169
                                                                                                                                       (wordLang.Lookup
                                                                                                                                          (stackLang.Temp
                                                                                                                                             0)))
                                                                                                                                    (wordLang.Set
                                                                                                                                       (stackLang.Temp
                                                                                                                                          11)
                                                                                                                                       (wordLang.Var
                                                                                                                                          169)))
                                                                                                                                 (wordLang.Seq
                                                                                                                                    (wordLang.Seq
                                                                                                                                       (wordLang.Assign
                                                                                                                                          170
                                                                                                                                          (wordLang.Lookup
                                                                                                                                             (stackLang.Temp
                                                                                                                                                7)))
                                                                                                                                       (wordLang.Set
                                                                                                                                          (stackLang.Temp
                                                                                                                                             9)
                                                                                                                                          (wordLang.Var
                                                                                                                                             170)))
                                                                                                                                    (wordLang.Seq
                                                                                                                                       (wordLang.Call
                                                                                                                                          (some
                                                                                                                                             ([171],
                                                                                                                                              ((sptree.insert 0 () HOL.spt.LN),
                                                                                                                                               HOL.spt.LN),
                                                                                                                                              wordLang.Skip,
                                                                                                                                              n,
                                                                                                                                              16))
                                                                                                                                          (some
                                                                                                                                             (n +
                                                                                                                                              14))
                                                                                                                                          []
                                                                                                                                          none)
                                                                                                                                       (wordLang.Seq
                                                                                                                                          (wordLang.Seq
                                                                                                                                             (wordLang.Assign
                                                                                                                                                172
                                                                                                                                                (wordLang.Lookup
                                                                                                                                                   (stackLang.Temp
                                                                                                                                                      8)))
                                                                                                                                             (wordLang.Set
                                                                                                                                                (stackLang.Temp
                                                                                                                                                   7)
                                                                                                                                                (wordLang.Var
                                                                                                                                                   172)))
                                                                                                                                          (wordLang.Seq
                                                                                                                                             (wordLang.Seq
                                                                                                                                                (wordLang.Assign
                                                                                                                                                   173
                                                                                                                                                   (wordLang.Lookup
                                                                                                                                                      (stackLang.Temp
                                                                                                                                                         9)))
                                                                                                                                                (wordLang.Set
                                                                                                                                                   (stackLang.Temp
                                                                                                                                                      11)
                                                                                                                                                   (wordLang.Var
                                                                                                                                                      173)))
                                                                                                                                             (wordLang.Seq
                                                                                                                                                (wordLang.Seq
                                                                                                                                                   (wordLang.Assign
                                                                                                                                                      174
                                                                                                                                                      (wordLang.Lookup
                                                                                                                                                         (stackLang.Temp
                                                                                                                                                            19)))
                                                                                                                                                   (wordLang.Set
                                                                                                                                                      (stackLang.Temp
                                                                                                                                                         10)
                                                                                                                                                      (wordLang.Var
                                                                                                                                                         174)))
                                                                                                                                                (wordLang.Seq
                                                                                                                                                   (wordLang.Seq
                                                                                                                                                      (wordLang.Assign
                                                                                                                                                         175
                                                                                                                                                         (wordLang.Op
                                                                                                                                                            asm.Sub
                                                                                                                                                            [wordLang.Lookup
                                                                                                                                                               (stackLang.Temp
                                                                                                                                                                  10),
                                                                                                                                                             wordLang.Lookup
                                                                                                                                                               (stackLang.Temp
                                                                                                                                                                  9)]))
                                                                                                                                                      (wordLang.Set
                                                                                                                                                         (stackLang.Temp
                                                                                                                                                            10)
                                                                                                                                                         (wordLang.Var
                                                                                                                                                            175)))
                                                                                                                                                   (wordLang.Seq
                                                                                                                                                      (wordLang.Seq
                                                                                                                                                         (wordLang.Assign
                                                                                                                                                            176
                                                                                                                                                            (wordLang.Op
                                                                                                                                                               asm.Add
                                                                                                                                                               [wordLang.Lookup
                                                                                                                                                                  (stackLang.Temp
                                                                                                                                                                     10),
                                                                                                                                                                (wordLang.Const 2)]))
                                                                                                                                                         (wordLang.Set
                                                                                                                                                            (stackLang.Temp
                                                                                                                                                               10)
                                                                                                                                                            (wordLang.Var
                                                                                                                                                               176)))
                                                                                                                                                      (wordLang.Seq
                                                                                                                                                         (wordLang.Seq
                                                                                                                                                            (wordLang.Assign
                                                                                                                                                               177
                                                                                                                                                               (wordLang.Lookup
                                                                                                                                                                  (stackLang.Temp
                                                                                                                                                                     0)))
                                                                                                                                                            (wordLang.Set
                                                                                                                                                               (stackLang.Temp
                                                                                                                                                                  14)
                                                                                                                                                               (wordLang.Var
                                                                                                                                                                  177)))
                                                                                                                                                         (wordLang.Seq
                                                                                                                                                            (wordLang.Seq
                                                                                                                                                               (wordLang.Assign
                                                                                                                                                                  178
                                                                                                                                                                  (wordLang.Lookup
                                                                                                                                                                     (stackLang.Temp
                                                                                                                                                                        1)))
                                                                                                                                                               (wordLang.Set
                                                                                                                                                                  (stackLang.Temp
                                                                                                                                                                     15)
                                                                                                                                                                  (wordLang.Var
                                                                                                                                                                     178)))
                                                                                                                                                            (wordLang.Seq
                                                                                                                                                               (wordLang.Seq
                                                                                                                                                                  (wordLang.Assign
                                                                                                                                                                     179
                                                                                                                                                                     (wordLang.Lookup
                                                                                                                                                                        (stackLang.Temp
                                                                                                                                                                           10)))
                                                                                                                                                                  (wordLang.Set
                                                                                                                                                                     (stackLang.Temp
                                                                                                                                                                        17)
                                                                                                                                                                     (wordLang.Var
                                                                                                                                                                        179)))
                                                                                                                                                               (wordLang.Seq
                                                                                                                                                                  (wordLang.Call
                                                                                                                                                                     (some
                                                                                                                                                                        ([180],
                                                                                                                                                                         ((sptree.insert 0 () HOL.spt.LN),
                                                                                                                                                                          HOL.spt.LN),
                                                                                                                                                                         wordLang.Skip,
                                                                                                                                                                         n,
                                                                                                                                                                         17))
                                                                                                                                                                     (some
                                                                                                                                                                        (n +
                                                                                                                                                                         15))
                                                                                                                                                                     []
                                                                                                                                                                     none)
                                                                                                                                                                  (wordLang.Seq
                                                                                                                                                                     (wordLang.Seq
                                                                                                                                                                        (wordLang.Assign
                                                                                                                                                                           181
                                                                                                                                                                           (wordLang.Lookup
                                                                                                                                                                              (stackLang.Temp
                                                                                                                                                                                 17)))
                                                                                                                                                                        (wordLang.Set
                                                                                                                                                                           (stackLang.Temp
                                                                                                                                                                              8)
                                                                                                                                                                           (wordLang.Var
                                                                                                                                                                              181)))
                                                                                                                                                                     (wordLang.Seq
                                                                                                                                                                        (wordLang.Seq
                                                                                                                                                                           (wordLang.Assign
                                                                                                                                                                              182
                                                                                                                                                                              (wordLang.Lookup
                                                                                                                                                                                 (stackLang.Temp
                                                                                                                                                                                    9)))
                                                                                                                                                                           (wordLang.Set
                                                                                                                                                                              (stackLang.Temp
                                                                                                                                                                                 11)
                                                                                                                                                                              (wordLang.Var
                                                                                                                                                                                 182)))
                                                                                                                                                                        (wordLang.Seq
                                                                                                                                                                           (wordLang.Seq
                                                                                                                                                                              (wordLang.Assign
                                                                                                                                                                                 183
                                                                                                                                                                                 (wordLang.Lookup
                                                                                                                                                                                    (stackLang.Temp
                                                                                                                                                                                       9)))
                                                                                                                                                                              (wordLang.Set
                                                                                                                                                                                 (stackLang.Temp
                                                                                                                                                                                    10)
                                                                                                                                                                                 (wordLang.Var
                                                                                                                                                                                    183)))
                                                                                                                                                                           (wordLang.Seq
                                                                                                                                                                              (wordLang.Seq
                                                                                                                                                                                 (wordLang.Seq
                                                                                                                                                                                    (wordLang.Assign
                                                                                                                                                                                       184
                                                                                                                                                                                       (wordLang.Lookup
                                                                                                                                                                                          (stackLang.Temp
                                                                                                                                                                                             7)))
                                                                                                                                                                                    (wordLang.Set
                                                                                                                                                                                       (stackLang.Temp
                                                                                                                                                                                          9)
                                                                                                                                                                                       (wordLang.Var
                                                                                                                                                                                          184)))
                                                                                                                                                                                 (wordLang.Seq
                                                                                                                                                                                    (wordLang.Seq
                                                                                                                                                                                       (wordLang.Assign
                                                                                                                                                                                          185
                                                                                                                                                                                          (wordLang.Const 0))
                                                                                                                                                                                       (wordLang.Set
                                                                                                                                                                                          (stackLang.Temp
                                                                                                                                                                                             2)
                                                                                                                                                                                          (wordLang.Var
                                                                                                                                                                                             185)))
                                                                                                                                                                                    (wordLang.Seq
                                                                                                                                                                                       (wordLang.Call
                                                                                                                                                                                          (some
                                                                                                                                                                                             ([186],
                                                                                                                                                                                              ((sptree.insert 0 () HOL.spt.LN),
                                                                                                                                                                                               HOL.spt.LN),
                                                                                                                                                                                              wordLang.Skip,
                                                                                                                                                                                              n,
                                                                                                                                                                                              18))
                                                                                                                                                                                          (some
                                                                                                                                                                                             (n +
                                                                                                                                                                                              19))
                                                                                                                                                                                          []
                                                                                                                                                                                          none)
                                                                                                                                                                                       (wordLang.Seq
                                                                                                                                                                                          (wordLang.Seq
                                                                                                                                                                                             (wordLang.Assign
                                                                                                                                                                                                187
                                                                                                                                                                                                (wordLang.Lookup
                                                                                                                                                                                                   (stackLang.Temp
                                                                                                                                                                                                      11)))
                                                                                                                                                                                             (wordLang.Set
                                                                                                                                                                                                (stackLang.Temp
                                                                                                                                                                                                   9)
                                                                                                                                                                                                (wordLang.Var
                                                                                                                                                                                                   187)))
                                                                                                                                                                                          (wordLang.Seq
                                                                                                                                                                                             (wordLang.Seq
                                                                                                                                                                                                (wordLang.Assign
                                                                                                                                                                                                   188
                                                                                                                                                                                                   (wordLang.Lookup
                                                                                                                                                                                                      (stackLang.Temp
                                                                                                                                                                                                         9)))
                                                                                                                                                                                                (wordLang.Set
                                                                                                                                                                                                   (stackLang.Temp
                                                                                                                                                                                                      10)
                                                                                                                                                                                                   (wordLang.Var
                                                                                                                                                                                                      188)))
                                                                                                                                                                                             (wordLang.Seq
                                                                                                                                                                                                (wordLang.Seq
                                                                                                                                                                                                   (wordLang.Assign
                                                                                                                                                                                                      189
                                                                                                                                                                                                      (wordLang.Lookup
                                                                                                                                                                                                         (stackLang.Temp
                                                                                                                                                                                                            8)))
                                                                                                                                                                                                   (wordLang.Set
                                                                                                                                                                                                      (stackLang.Temp
                                                                                                                                                                                                         7)
                                                                                                                                                                                                      (wordLang.Var
                                                                                                                                                                                                         189)))
                                                                                                                                                                                                (wordLang.Seq
                                                                                                                                                                                                   (wordLang.Call
                                                                                                                                                                                                      (some
                                                                                                                                                                                                         ([190],
                                                                                                                                                                                                          ((sptree.insert 0 () HOL.spt.LN),
                                                                                                                                                                                                           HOL.spt.LN),
                                                                                                                                                                                                          wordLang.Skip,
                                                                                                                                                                                                          n,
                                                                                                                                                                                                          19))
                                                                                                                                                                                                      (some
                                                                                                                                                                                                         (n +
                                                                                                                                                                                                          6))
                                                                                                                                                                                                      []
                                                                                                                                                                                                      none)
                                                                                                                                                                                                   (wordLang.Seq
                                                                                                                                                                                                      (wordLang.Seq
                                                                                                                                                                                                         (wordLang.Assign
                                                                                                                                                                                                            191
                                                                                                                                                                                                            (wordLang.Lookup
                                                                                                                                                                                                               (stackLang.Temp
                                                                                                                                                                                                                  10)))
                                                                                                                                                                                                         (wordLang.Set
                                                                                                                                                                                                            (stackLang.Temp
                                                                                                                                                                                                               6)
                                                                                                                                                                                                            (wordLang.Var
                                                                                                                                                                                                               191)))
                                                                                                                                                                                                      (wordLang.Seq
                                                                                                                                                                                                         (wordLang.Seq
                                                                                                                                                                                                            (wordLang.Assign
                                                                                                                                                                                                               192
                                                                                                                                                                                                               (wordLang.Lookup
                                                                                                                                                                                                                  (stackLang.Temp
                                                                                                                                                                                                                     9)))
                                                                                                                                                                                                            (wordLang.Set
                                                                                                                                                                                                               (stackLang.Temp
                                                                                                                                                                                                                  10)
                                                                                                                                                                                                               (wordLang.Var
                                                                                                                                                                                                                  192)))
                                                                                                                                                                                                         (wordLang.Seq
                                                                                                                                                                                                            (wordLang.Seq
                                                                                                                                                                                                               (wordLang.Assign
                                                                                                                                                                                                                  193
                                                                                                                                                                                                                  (wordLang.Lookup
                                                                                                                                                                                                                     (stackLang.Temp
                                                                                                                                                                                                                        18)))
                                                                                                                                                                                                               (wordLang.Set
                                                                                                                                                                                                                  (stackLang.Temp
                                                                                                                                                                                                                     3)
                                                                                                                                                                                                                  (wordLang.Var
                                                                                                                                                                                                                     193)))
                                                                                                                                                                                                            (wordLang.Seq
                                                                                                                                                                                                               (wordLang.Seq
                                                                                                                                                                                                                  (wordLang.Assign
                                                                                                                                                                                                                     194
                                                                                                                                                                                                                     (wordLang.Lookup
                                                                                                                                                                                                                        (stackLang.Temp
                                                                                                                                                                                                                           7)))
                                                                                                                                                                                                                  (wordLang.Set
                                                                                                                                                                                                                     (stackLang.Temp
                                                                                                                                                                                                                        8)
                                                                                                                                                                                                                     (wordLang.Var
                                                                                                                                                                                                                        194)))
                                                                                                                                                                                                               (wordLang.Seq
                                                                                                                                                                                                                  (wordLang.Assign
                                                                                                                                                                                                                     199
                                                                                                                                                                                                                     (wordLang.Lookup
                                                                                                                                                                                                                        (stackLang.Temp
                                                                                                                                                                                                                           3)))
                                                                                                                                                                                                                  (wordLang.If
                                                                                                                                                                                                                     asm.Equal
                                                                                                                                                                                                                     199
                                                                                                                                                                                                                     (asm.Imm
                                                                                                                                                                                                                        0)
                                                                                                                                                                                                                     (wordLang.Seq
                                                                                                                                                                                                                        (wordLang.Seq
                                                                                                                                                                                                                           (wordLang.Assign
                                                                                                                                                                                                                              195
                                                                                                                                                                                                                              (wordLang.Const 0))
                                                                                                                                                                                                                           (wordLang.Set
                                                                                                                                                                                                                              (stackLang.Temp
                                                                                                                                                                                                                                 11)
                                                                                                                                                                                                                              (wordLang.Var
                                                                                                                                                                                                                                 195)))
                                                                                                                                                                                                                        (wordLang.Seq
                                                                                                                                                                                                                           (wordLang.Call
                                                                                                                                                                                                                              (some
                                                                                                                                                                                                                                 ([196],
                                                                                                                                                                                                                                  ((sptree.insert 0 () HOL.spt.LN),
                                                                                                                                                                                                                                   HOL.spt.LN),
                                                                                                                                                                                                                                  wordLang.Skip,
                                                                                                                                                                                                                                  n,
                                                                                                                                                                                                                                  20))
                                                                                                                                                                                                                              (some
                                                                                                                                                                                                                                 (n +
                                                                                                                                                                                                                                  20))
                                                                                                                                                                                                                              []
                                                                                                                                                                                                                              none)
                                                                                                                                                                                                                           (wordLang.Seq
                                                                                                                                                                                                                              (wordLang.Seq
                                                                                                                                                                                                                                 (wordLang.Assign
                                                                                                                                                                                                                                    197
                                                                                                                                                                                                                                    (wordLang.Lookup
                                                                                                                                                                                                                                       (stackLang.Temp
                                                                                                                                                                                                                                          7)))
                                                                                                                                                                                                                                 (wordLang.Set
                                                                                                                                                                                                                                    (stackLang.Temp
                                                                                                                                                                                                                                       0)
                                                                                                                                                                                                                                    (wordLang.Var
                                                                                                                                                                                                                                       197)))
                                                                                                                                                                                                                              (wordLang.Seq
                                                                                                                                                                                                                                 wordLang.Skip
                                                                                                                                                                                                                                 wordLang.Skip))))
                                                                                                                                                                                                                     (wordLang.Seq
                                                                                                                                                                                                                        (wordLang.Seq
                                                                                                                                                                                                                           (wordLang.Assign
                                                                                                                                                                                                                              198
                                                                                                                                                                                                                              (wordLang.Lookup
                                                                                                                                                                                                                                 (stackLang.Temp
                                                                                                                                                                                                                                    9)))
                                                                                                                                                                                                                           (wordLang.Set
                                                                                                                                                                                                                              (stackLang.Temp
                                                                                                                                                                                                                                 0)
                                                                                                                                                                                                                              (wordLang.Var
                                                                                                                                                                                                                                 198)))
                                                                                                                                                                                                                        (wordLang.Seq
                                                                                                                                                                                                                           wordLang.Skip
                                                                                                                                                                                                                           wordLang.Skip)))))))))))))))
                                                                                                                                                                              (wordLang.Seq
                                                                                                                                                                                 wordLang.Skip
                                                                                                                                                                                 wordLang.Skip)))))))))))))))))))))))))))
                                                                                                (wordLang.Seq wordLang.Skip wordLang.Skip))))))))))))))))
                                                   (wordLang.Seq
                                                      (wordLang.Seq (wordLang.Assign 203 (wordLang.Lookup (stackLang.Temp 21))) (wordLang.Set (stackLang.Temp 11) (wordLang.Var 203)))
                                                      (wordLang.Seq
                                                         (wordLang.Seq (wordLang.Assign 239 (wordLang.Lookup (stackLang.Temp 3)))
                                                            (wordLang.If asm.Equal 239 (asm.Imm 0)
                                                               (wordLang.Seq
                                                                  (wordLang.Seq (wordLang.Assign 204 (wordLang.Lookup (stackLang.Temp 0)))
                                                                     (wordLang.Set (stackLang.Temp 10) (wordLang.Var 204)))
                                                                  (wordLang.Seq
                                                                     (wordLang.Seq (wordLang.Assign 205 (wordLang.Lookup (stackLang.Temp 10)))
                                                                        (wordLang.Set (stackLang.Temp 8) (wordLang.Var 205)))
                                                                     (wordLang.Seq
                                                                        (wordLang.Call (some ([206],((sptree.insert 0 () HOL.spt.LN),HOL.spt.LN),wordLang.Skip,n,21))
                                                                           (some (n + 6)) [] none)
                                                                        (wordLang.Seq
                                                                           (wordLang.Seq (wordLang.Assign 207 (wordLang.Lookup (stackLang.Temp 10)))
                                                                              (wordLang.Set (stackLang.Temp 11) (wordLang.Var 207)))
                                                                           (wordLang.Seq
                                                                              (wordLang.Seq (wordLang.Assign 208 (wordLang.Lookup (stackLang.Temp 20)))
                                                                                 (wordLang.Set (stackLang.Temp 2) (wordLang.Var 208)))
                                                                              (wordLang.Seq
                                                                                 (wordLang.Seq (wordLang.Assign 209 (wordLang.Lookup (stackLang.Temp 2)))
                                                                                    (wordLang.Set (stackLang.Temp 3) (wordLang.Var 209)))
                                                                                 (wordLang.Seq
                                                                                    (wordLang.Seq (wordLang.Assign 215 (wordLang.Lookup (stackLang.Temp 2)))
                                                                                       (wordLang.If asm.Equal 215 (asm.Imm 0)
                                                                                          (wordLang.Seq wordLang.Skip wordLang.Skip)
                                                                                          (wordLang.Seq
                                                                                             (wordLang.Assign 214
                                                                                                (wordLang.Lookup (stackLang.Temp 6)))
                                                                                             (wordLang.If asm.Equal 214 (asm.Imm 0)
                                                                                                (wordLang.Seq wordLang.Skip wordLang.Skip)
                                                                                                (wordLang.Seq
                                                                                                   (wordLang.Seq
                                                                                                      (wordLang.Assign 210
                                                                                                         (wordLang.Const 0))
                                                                                                      (wordLang.Set (stackLang.Temp 2)
                                                                                                         (wordLang.Var 210)))
                                                                                                   (wordLang.Seq
                                                                                                      (wordLang.Seq
                                                                                                         (wordLang.Assign 211
                                                                                                            (wordLang.Lookup
                                                                                                               (stackLang.Temp 2)))
                                                                                                         (wordLang.Set (stackLang.Temp 10)
                                                                                                            (wordLang.Var 211)))
                                                                                                      (wordLang.Seq
                                                                                                         (wordLang.Seq
                                                                                                            (wordLang.Assign 212
                                                                                                               (wordLang.Op asm.Xor
                                                                                                                  [wordLang.Lookup
                                                                                                                     (stackLang.Temp
                                                                                                                        2),
                                                                                                                   wordLang.Op
                                                                                                                     asm.Sub
                                                                                                                     [(wordLang.Const 0),
                                                                                                                      wordLang.Const
                                                                                                                        1]]))
                                                                                                            (wordLang.Set
                                                                                                               (stackLang.Temp 2)
                                                                                                               (wordLang.Var 212)))
                                                                                                         (wordLang.Seq
                                                                                                            (wordLang.Call
                                                                                                               (some
                                                                                                                  ([213],
                                                                                                                   ((sptree.insert 0 () HOL.spt.LN),
                                                                                                                    HOL.spt.LN),
                                                                                                                   wordLang.Skip,
                                                                                                                   n,22))
                                                                                                               (some
                                                                                                                  (n +
                                                                                                                   21))
                                                                                                               [] none)
                                                                                                            (wordLang.Seq wordLang.Skip
                                                                                                               wordLang.Skip)))))))))
                                                                                    (wordLang.Seq
                                                                                       (wordLang.Assign 218 (wordLang.Lookup (stackLang.Temp 11)))
                                                                                       (wordLang.If asm.Equal 218 (asm.Imm 0)
                                                                                          (wordLang.Seq wordLang.Skip wordLang.Skip)
                                                                                          (wordLang.Seq
                                                                                             (wordLang.Seq
                                                                                                (wordLang.Assign 216
                                                                                                   (wordLang.ShiftN ast.Lsl
                                                                                                      (wordLang.Lookup (stackLang.Temp 11))
                                                                                                      1))
                                                                                                (wordLang.Set (stackLang.Temp 11)
                                                                                                   (wordLang.Var 216)))
                                                                                             (wordLang.Seq
                                                                                                (wordLang.Seq
                                                                                                   (wordLang.Assign 217
                                                                                                      (wordLang.Op asm.Add
                                                                                                         [wordLang.Lookup
                                                                                                            (stackLang.Temp 11),
                                                                                                          wordLang.Lookup
                                                                                                            (stackLang.Temp 3)]))
                                                                                                   (wordLang.Set (stackLang.Temp 11)
                                                                                                      (wordLang.Var 217)))
                                                                                                (wordLang.Seq wordLang.Skip wordLang.Skip))))))))))))
                                                               (wordLang.Seq
                                                                  (wordLang.Seq (wordLang.Assign 219 (wordLang.Lookup (stackLang.Temp 20)))
                                                                     (wordLang.Set (stackLang.Temp 2) (wordLang.Var 219)))
                                                                  (wordLang.Seq
                                                                     (wordLang.Seq (wordLang.Assign 220 (wordLang.Lookup (stackLang.Temp 11)))
                                                                        (wordLang.Set (stackLang.Temp 1) (wordLang.Var 220)))
                                                                     (wordLang.Seq
                                                                        (wordLang.Seq
                                                                           (wordLang.Assign 221 (wordLang.ShiftN ast.Lsr (wordLang.Lookup (stackLang.Temp 1)) 1))
                                                                           (wordLang.Set (stackLang.Temp 1) (wordLang.Var 221)))
                                                                        (wordLang.Seq
                                                                           (wordLang.Seq (wordLang.Assign 233 (wordLang.Lookup (stackLang.Temp 2)))
                                                                              (wordLang.If asm.Equal 233 (asm.Imm 0) (wordLang.Seq wordLang.Skip wordLang.Skip)
                                                                                 (wordLang.Seq (wordLang.Assign 232 (wordLang.Lookup (stackLang.Temp 6)))
                                                                                    (wordLang.If asm.Equal 232 (asm.Imm 0)
                                                                                       (wordLang.Seq wordLang.Skip wordLang.Skip)
                                                                                       (wordLang.Seq
                                                                                          (wordLang.Seq
                                                                                             (wordLang.Assign 222
                                                                                                (wordLang.Lookup (stackLang.Temp 6)))
                                                                                             (wordLang.Set (stackLang.Temp 8) (wordLang.Var 222)))
                                                                                          (wordLang.Seq
                                                                                             (wordLang.Seq
                                                                                                (wordLang.Assign 223
                                                                                                   (wordLang.Lookup (stackLang.Temp 6)))
                                                                                                (wordLang.Set (stackLang.Temp 9) (wordLang.Var 223)))
                                                                                             (wordLang.Seq
                                                                                                (wordLang.Seq
                                                                                                   (wordLang.Assign 224
                                                                                                      (wordLang.Lookup (stackLang.Temp 1)))
                                                                                                   (wordLang.Set (stackLang.Temp 3)
                                                                                                      (wordLang.Var 224)))
                                                                                                (wordLang.Seq
                                                                                                   (wordLang.Seq
                                                                                                      (wordLang.Seq
                                                                                                         (wordLang.Seq
                                                                                                            (wordLang.Assign 225
                                                                                                               (wordLang.Const 0))
                                                                                                            (wordLang.Set
                                                                                                               (stackLang.Temp 10)
                                                                                                               (wordLang.Var 225)))
                                                                                                         (wordLang.Seq
                                                                                                            (wordLang.Seq
                                                                                                               (wordLang.Assign
                                                                                                                  226
                                                                                                                  (wordLang.Op
                                                                                                                     asm.Add
                                                                                                                     [wordLang.Lookup
                                                                                                                        (stackLang.Temp
                                                                                                                           1),
                                                                                                                      wordLang.Const
                                                                                                                        1]))
                                                                                                               (wordLang.Set
                                                                                                                  (stackLang.Temp
                                                                                                                     1)
                                                                                                                  (wordLang.Var
                                                                                                                     226)))
                                                                                                            (wordLang.Seq
                                                                                                               (wordLang.Seq
                                                                                                                  (wordLang.Assign
                                                                                                                     227
                                                                                                                     (wordLang.Const
                                                                                                                        1))
                                                                                                                  (wordLang.Set
                                                                                                                     (stackLang.Temp
                                                                                                                        4)
                                                                                                                     (wordLang.Var
                                                                                                                        227)))
                                                                                                               (wordLang.Seq
                                                                                                                  (wordLang.Call
                                                                                                                     (some
                                                                                                                        ([228],
                                                                                                                         ((sptree.insert 0 () HOL.spt.LN),
                                                                                                                          HOL.spt.LN),
                                                                                                                         wordLang.Skip,
                                                                                                                         n,
                                                                                                                         23))
                                                                                                                     (some
                                                                                                                        (n +
                                                                                                                         22))
                                                                                                                     []
                                                                                                                     none)
                                                                                                                  wordLang.Skip))))
                                                                                                      (wordLang.Seq wordLang.Skip wordLang.Skip))
                                                                                                   (wordLang.Seq
                                                                                                      (wordLang.Seq
                                                                                                         (wordLang.Assign 229
                                                                                                            (wordLang.Lookup
                                                                                                               (stackLang.Temp 3)))
                                                                                                         (wordLang.Set (stackLang.Temp 10)
                                                                                                            (wordLang.Var 229)))
                                                                                                      (wordLang.Seq
                                                                                                         (wordLang.Call
                                                                                                            (some
                                                                                                               ([230],
                                                                                                                ((sptree.insert 0 () HOL.spt.LN),
                                                                                                                 HOL.spt.LN),
                                                                                                                wordLang.Skip,n,
                                                                                                                24))
                                                                                                            (some
                                                                                                               (n + 6))
                                                                                                            [] none)
                                                                                                         (wordLang.Seq
                                                                                                            (wordLang.Seq
                                                                                                               (wordLang.Assign
                                                                                                                  231
                                                                                                                  (wordLang.Lookup
                                                                                                                     (stackLang.Temp
                                                                                                                        10)))
                                                                                                               (wordLang.Set
                                                                                                                  (stackLang.Temp
                                                                                                                     6)
                                                                                                                  (wordLang.Var
                                                                                                                     231)))
                                                                                                            (wordLang.Seq wordLang.Skip
                                                                                                               wordLang.Skip))))))))))))
                                                                           (wordLang.Seq
                                                                              (wordLang.Seq (wordLang.Assign 237 (wordLang.Lookup (stackLang.Temp 6)))
                                                                                 (wordLang.If asm.Equal 237 (asm.Imm 0) (wordLang.Seq wordLang.Skip wordLang.Skip)
                                                                                    (wordLang.Seq
                                                                                       (wordLang.Seq
                                                                                          (wordLang.Assign 234
                                                                                             (wordLang.ShiftN ast.Lsl
                                                                                                (wordLang.Lookup (stackLang.Temp 6)) 1))
                                                                                          (wordLang.Set (stackLang.Temp 6) (wordLang.Var 234)))
                                                                                       (wordLang.Seq
                                                                                          (wordLang.Assign 236
                                                                                             (wordLang.Lookup (stackLang.Temp 11)))
                                                                                          (wordLang.If asm.Test 236 (asm.Imm 1)
                                                                                             (wordLang.Seq wordLang.Skip wordLang.Skip)
                                                                                             (wordLang.Seq
                                                                                                (wordLang.Seq
                                                                                                   (wordLang.Assign 235
                                                                                                      (wordLang.Op asm.Add
                                                                                                         [wordLang.Lookup
                                                                                                            (stackLang.Temp 6),
                                                                                                          wordLang.Const 1]))
                                                                                                   (wordLang.Set (stackLang.Temp 6)
                                                                                                      (wordLang.Var 235)))
                                                                                                (wordLang.Seq wordLang.Skip wordLang.Skip)))))))
                                                                              (wordLang.Seq
                                                                                 (wordLang.Seq (wordLang.Assign 238 (wordLang.Lookup (stackLang.Temp 6)))
                                                                                    (wordLang.Set (stackLang.Temp 11) (wordLang.Var 238)))
                                                                                 (wordLang.Seq wordLang.Skip wordLang.Skip))))))))) (wordLang.Seq wordLang.Skip wordLang.Skip))))))))))
                              (wordLang.Seq (wordLang.Seq (wordLang.Assign 240 (wordLang.Lookup (stackLang.Temp 11))) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 240))) (wordLang.Seq wordLang.Skip wordLang.Skip))))))))))
      (wordLang.Return 0 [0])),
   (n + 22,1,
    wordLang.Seq
      (wordLang.Seq (wordLang.Assign 15 (wordLang.Lookup (stackLang.Temp 1)))
         (wordLang.If asm.Equal 15 (asm.Imm 1) (wordLang.Seq (wordLang.Seq (wordLang.Assign 1 (wordLang.Const 0)) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 1))) wordLang.Skip)
            (wordLang.Seq (wordLang.Seq (wordLang.Assign 2 (wordLang.Op asm.Sub [wordLang.Lookup (stackLang.Temp 1), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 2)))
               (wordLang.Seq
                  (wordLang.Seq
                     (wordLang.Assign 3 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 30), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                     (wordLang.Seq (wordLang.Assign 4 (wordLang.Load (wordLang.Var 3))) (wordLang.Set (stackLang.Temp 8) (wordLang.Var 4))))
                  (wordLang.Seq
                     (wordLang.Seq
                        (wordLang.Assign 5
                           (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 29), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                        (wordLang.Seq (wordLang.Assign 6 (wordLang.Load (wordLang.Var 5))) (wordLang.Set (stackLang.Temp 9) (wordLang.Var 6))))
                     (wordLang.Seq
                        (wordLang.Seq (wordLang.Assign 11 (wordLang.Lookup (stackLang.Temp 4)))
                           (wordLang.Seq (wordLang.Assign 10 (wordLang.Lookup (stackLang.Temp 9)))
                              (wordLang.Seq (wordLang.Assign 10 (wordLang.Op asm.Xor [wordLang.Var 10, wordLang.Const (-1)]))
                                 (wordLang.Seq (wordLang.Assign 9 (wordLang.Lookup (stackLang.Temp 8)))
                                    (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 8 9 10 11)))
                                       (wordLang.Seq (wordLang.Set (stackLang.Temp 8) (wordLang.Var 8)) (wordLang.Set (stackLang.Temp 4) (wordLang.Var 11))))))))
                        (wordLang.Seq
                           (wordLang.Seq (wordLang.Assign 12 (wordLang.Lookup (stackLang.Temp 8)))
                              (wordLang.Seq
                                 (wordLang.Assign 13
                                    (wordLang.Op asm.Add
                                       [wordLang.Lookup (stackLang.Temp 29), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                                 (wordLang.Store (wordLang.Var 13) 12)))
                           (wordLang.Seq (wordLang.Seq (wordLang.Assign 14 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 10), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 14)))
                              (wordLang.Call none (some (n + 22)) [0] none))))))))) (wordLang.Return 0 [0])),
   (n + 21,1,
    wordLang.Seq
      (wordLang.Seq (wordLang.Assign 16 (wordLang.Lookup (stackLang.Temp 10)))
         (wordLang.Seq (wordLang.Assign 17 (wordLang.Lookup (stackLang.Temp 11)))
            (wordLang.If asm.Equal 16 (asm.Reg 17)
               (wordLang.Seq (wordLang.Seq (wordLang.Assign 1 (wordLang.Const 1)) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 1)))
                  (wordLang.Seq
                     (wordLang.Seq (wordLang.Assign 2 (wordLang.Lookup (stackLang.Temp 0)))
                        (wordLang.Seq
                           (wordLang.Assign 3
                              (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 29), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                           (wordLang.Store (wordLang.Var 3) 2)))
                     (wordLang.Seq (wordLang.Seq (wordLang.Assign 4 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 11), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 11) (wordLang.Var 4)))
                        (wordLang.Seq wordLang.Skip wordLang.Skip))))
               (wordLang.Seq
                  (wordLang.Seq
                     (wordLang.Assign 5 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 29), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                     (wordLang.Seq (wordLang.Assign 6 (wordLang.Load (wordLang.Var 5))) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 6))))
                  (wordLang.Seq (wordLang.Assign 14 (wordLang.Lookup (stackLang.Temp 0)))
                     (wordLang.Seq (wordLang.Assign 15 (wordLang.Lookup (stackLang.Temp 2)))
                        (wordLang.If asm.Equal 14 (asm.Reg 15)
                           (wordLang.Seq (wordLang.Seq (wordLang.Assign 7 (wordLang.Const 0)) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 7)))
                              (wordLang.Seq
                                 (wordLang.Seq (wordLang.Assign 8 (wordLang.Lookup (stackLang.Temp 0)))
                                    (wordLang.Seq
                                       (wordLang.Assign 9
                                          (wordLang.Op asm.Add
                                             [wordLang.Lookup (stackLang.Temp 29),
                                              wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                                       (wordLang.Store (wordLang.Var 9) 8)))
                                 (wordLang.Seq (wordLang.Seq (wordLang.Assign 10 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 10), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 10)))
                                    (wordLang.Seq wordLang.Skip (wordLang.Call none (some (n + 21)) [0] none)))))
                           (wordLang.Seq (wordLang.Seq (wordLang.Assign 11 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 0), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 11)))
                              (wordLang.Seq
                                 (wordLang.Seq (wordLang.Assign 12 (wordLang.Lookup (stackLang.Temp 0)))
                                    (wordLang.Seq
                                       (wordLang.Assign 13
                                          (wordLang.Op asm.Add
                                             [wordLang.Lookup (stackLang.Temp 29),
                                              wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                                       (wordLang.Store (wordLang.Var 13) 12))) (wordLang.Seq wordLang.Skip wordLang.Skip)))))))))) (wordLang.Return 0 [0])),
   (n + 20,1,
    wordLang.Seq
      (wordLang.Seq (wordLang.Assign 8 (wordLang.Lookup (stackLang.Temp 8)))
         (wordLang.If asm.Equal 8 (asm.Imm 0) (wordLang.Seq wordLang.Skip wordLang.Skip)
            (wordLang.Seq
               (wordLang.Seq (wordLang.Assign 1 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 29), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                  (wordLang.Seq (wordLang.Assign 2 (wordLang.Load (wordLang.Var 1))) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 2))))
               (wordLang.Seq (wordLang.Seq (wordLang.Assign 3 (wordLang.Op asm.Sub [wordLang.Lookup (stackLang.Temp 8), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 8) (wordLang.Var 3)))
                  (wordLang.Seq (wordLang.Seq (wordLang.Assign 4 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 10), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 4)))
                     (wordLang.Seq
                        (wordLang.Seq (wordLang.Assign 5 (wordLang.Lookup (stackLang.Temp 0)))
                           (wordLang.Seq
                              (wordLang.Assign 6
                                 (wordLang.Op asm.Add
                                    [wordLang.Lookup (stackLang.Temp 29), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 11)) (if bits = 32 then 2 else 3)]))
                              (wordLang.Store (wordLang.Var 6) 5)))
                        (wordLang.Seq (wordLang.Seq (wordLang.Assign 7 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 11), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 11) (wordLang.Var 7)))
                           (wordLang.Seq wordLang.Skip (wordLang.Call none (some (n + 20)) [0] none))))))))) (wordLang.Return 0 [0])),
   (n + 19,1,
    wordLang.Seq
      (wordLang.Seq (wordLang.Assign 11 (wordLang.Lookup (stackLang.Temp 10)))
         (wordLang.If asm.Equal 11 (asm.Imm 0) (wordLang.Seq wordLang.Skip wordLang.Skip)
            (wordLang.Seq (wordLang.Seq (wordLang.Assign 1 (wordLang.Op asm.Sub [wordLang.Lookup (stackLang.Temp 10), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 1)))
               (wordLang.Seq
                  (wordLang.Seq
                     (wordLang.Assign 2 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 29), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                     (wordLang.Seq (wordLang.Assign 3 (wordLang.Load (wordLang.Var 2))) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 3))))
                  (wordLang.Seq
                     (wordLang.Seq
                        (wordLang.Seq (wordLang.Assign 8 (wordLang.Lookup (stackLang.Temp 9)))
                           (wordLang.Seq (wordLang.Assign 7 (wordLang.Lookup (stackLang.Temp 0)))
                              (wordLang.Seq (wordLang.Assign 6 (wordLang.Lookup (stackLang.Temp 2)))
                                 (wordLang.Seq
                                    (wordLang.MustTerminate
                                       (wordLang.Seq (wordLang.Call (some ([4],((sptree.insert 0 () HOL.spt.LN),HOL.spt.LN),wordLang.Skip,n + 19,2)) (some 23) [6, 7, 8] none)
                                          (wordLang.Assign 5 (wordLang.Lookup (stackLang.Temp 28)))))
                                    (wordLang.Seq (wordLang.Set (stackLang.Temp 0) (wordLang.Var 4)) (wordLang.Set (stackLang.Temp 2) (wordLang.Var 5))))))) wordLang.Skip)
                     (wordLang.Seq
                        (wordLang.Seq (wordLang.Assign 9 (wordLang.Lookup (stackLang.Temp 0)))
                           (wordLang.Seq
                              (wordLang.Assign 10
                                 (wordLang.Op asm.Add
                                    [wordLang.Lookup (stackLang.Temp 29), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                              (wordLang.Store (wordLang.Var 10) 9))) (wordLang.Seq wordLang.Skip (wordLang.Call none (some (n + 19)) [0] none)))))))) (wordLang.Return 0 [0])),
   (n + 15,1,
    wordLang.Seq
      (wordLang.Seq (wordLang.Assign 64 (wordLang.Lookup (stackLang.Temp 10)))
         (wordLang.If asm.Equal 64 (asm.Imm 0) (wordLang.Seq wordLang.Skip wordLang.Skip)
            (wordLang.Seq (wordLang.Seq (wordLang.Assign 1 (wordLang.Lookup (stackLang.Temp 14))) (wordLang.Set (stackLang.Temp 6) (wordLang.Var 1)))
               (wordLang.Seq (wordLang.Seq (wordLang.Assign 2 (wordLang.Lookup (stackLang.Temp 15))) (wordLang.Set (stackLang.Temp 3) (wordLang.Var 2)))
                  (wordLang.Seq (wordLang.Seq (wordLang.Assign 3 (wordLang.Lookup (stackLang.Temp 7))) (wordLang.Set (stackLang.Temp 14) (wordLang.Var 3)))
                     (wordLang.Seq (wordLang.Seq (wordLang.Assign 4 (wordLang.Lookup (stackLang.Temp 9))) (wordLang.Set (stackLang.Temp 15) (wordLang.Var 4)))
                        (wordLang.Seq (wordLang.Seq (wordLang.Assign 5 (wordLang.Lookup (stackLang.Temp 10))) (wordLang.Set (stackLang.Temp 16) (wordLang.Var 5)))
                           (wordLang.Seq (wordLang.Seq (wordLang.Assign 6 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 10), wordLang.Lookup (stackLang.Temp 9)])) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 6)))
                              (wordLang.Seq (wordLang.Seq (wordLang.Assign 7 (wordLang.Op asm.Sub [wordLang.Lookup (stackLang.Temp 10), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 7)))
                                 (wordLang.Seq
                                    (wordLang.Seq
                                       (wordLang.Assign 8
                                          (wordLang.Op asm.Add
                                             [wordLang.Lookup (stackLang.Temp 29),
                                              wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                                       (wordLang.Seq (wordLang.Assign 9 (wordLang.Load (wordLang.Var 8))) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 9))))
                                    (wordLang.Seq
                                       (wordLang.Seq (wordLang.Assign 10 (wordLang.Op asm.Sub [wordLang.Lookup (stackLang.Temp 10), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 10)))
                                       (wordLang.Seq
                                          (wordLang.Seq
                                             (wordLang.Assign 11
                                                (wordLang.Op asm.Add
                                                   [wordLang.Lookup (stackLang.Temp 29),
                                                    wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                                             (wordLang.Seq (wordLang.Assign 12 (wordLang.Load (wordLang.Var 11))) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 12))))
                                          (wordLang.Seq
                                             (wordLang.Seq (wordLang.Assign 13 (wordLang.Op asm.Sub [wordLang.Lookup (stackLang.Temp 10), wordLang.Const 1]))
                                                (wordLang.Set (stackLang.Temp 10) (wordLang.Var 13)))
                                             (wordLang.Seq
                                                (wordLang.Seq
                                                   (wordLang.Assign 14
                                                      (wordLang.Op asm.Add
                                                         [wordLang.Lookup (stackLang.Temp 29),
                                                          wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                                                   (wordLang.Seq (wordLang.Assign 15 (wordLang.Load (wordLang.Var 14))) (wordLang.Set (stackLang.Temp 2) (wordLang.Var 15))))
                                                (wordLang.Seq (wordLang.Seq (wordLang.Assign 16 (wordLang.Lookup (stackLang.Temp 0))) (wordLang.Set (stackLang.Temp 11) (wordLang.Var 16)))
                                                   (wordLang.Seq (wordLang.Seq (wordLang.Assign 17 (wordLang.Lookup (stackLang.Temp 1))) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 17)))
                                                      (wordLang.Seq (wordLang.Seq (wordLang.Assign 18 (wordLang.Lookup (stackLang.Temp 2))) (wordLang.Set (stackLang.Temp 9) (wordLang.Var 18)))
                                                         (wordLang.Seq
                                                            (wordLang.Seq (wordLang.Assign 19 (wordLang.Lookup (stackLang.Temp 3))) (wordLang.Set (stackLang.Temp 7) (wordLang.Var 19)))
                                                            (wordLang.Seq
                                                               (wordLang.Seq (wordLang.Assign 20 (wordLang.Lookup (stackLang.Temp 6)))
                                                                  (wordLang.Set (stackLang.Temp 8) (wordLang.Var 20)))
                                                               (wordLang.Seq
                                                                  (wordLang.Seq
                                                                     (wordLang.Seq (wordLang.Assign 21 (wordLang.Lookup (stackLang.Temp 10)))
                                                                        (wordLang.Set (stackLang.Temp 0) (wordLang.Var 21)))
                                                                     (wordLang.Seq
                                                                        (wordLang.Seq (wordLang.Assign 22 (wordLang.Lookup (stackLang.Temp 8)))
                                                                           (wordLang.Set (stackLang.Temp 1) (wordLang.Var 22)))
                                                                        (wordLang.Seq
                                                                           (wordLang.Seq (wordLang.Assign 23 (wordLang.Lookup (stackLang.Temp 11)))
                                                                              (wordLang.Set (stackLang.Temp 2) (wordLang.Var 23)))
                                                                           (wordLang.Seq
                                                                              (wordLang.Seq (wordLang.Assign 31 (wordLang.Lookup (stackLang.Temp 2)))
                                                                                 (wordLang.Seq (wordLang.Assign 32 (wordLang.Lookup (stackLang.Temp 1)))
                                                                                    (wordLang.If asm.Lower 31 (asm.Reg 32)
                                                                                       (wordLang.Seq
                                                                                          (wordLang.Seq
                                                                                             (wordLang.Assign 28
                                                                                                (wordLang.Lookup (stackLang.Temp 1)))
                                                                                             (wordLang.Seq
                                                                                                (wordLang.Assign 27
                                                                                                   (wordLang.Lookup (stackLang.Temp 0)))
                                                                                                (wordLang.Seq
                                                                                                   (wordLang.Assign 26
                                                                                                      (wordLang.Lookup (stackLang.Temp 2)))
                                                                                                   (wordLang.Seq
                                                                                                      (wordLang.MustTerminate
                                                                                                         (wordLang.Seq
                                                                                                            (wordLang.Call
                                                                                                               (some
                                                                                                                  ([24],
                                                                                                                   ((sptree.insert 0 () HOL.spt.LN),
                                                                                                                    HOL.spt.LN),
                                                                                                                   wordLang.Skip,
                                                                                                                   n +
                                                                                                                   15,2))
                                                                                                               (some 23)
                                                                                                               [26, 27,
                                                                                                                28] none)
                                                                                                            (wordLang.Assign 25
                                                                                                               (wordLang.Lookup
                                                                                                                  (stackLang.Temp
                                                                                                                     28)))))
                                                                                                      (wordLang.Seq
                                                                                                         (wordLang.Set (stackLang.Temp 0)
                                                                                                            (wordLang.Var 24))
                                                                                                         (wordLang.Set (stackLang.Temp 2)
                                                                                                            (wordLang.Var 25)))))))
                                                                                          wordLang.Skip)
                                                                                       (wordLang.Seq
                                                                                          (wordLang.Seq (wordLang.Assign 29 (wordLang.Const 0))
                                                                                             (wordLang.Set (stackLang.Temp 0) (wordLang.Var 29)))
                                                                                          (wordLang.Seq
                                                                                             (wordLang.Seq
                                                                                                (wordLang.Assign 30
                                                                                                   (wordLang.Op asm.Xor
                                                                                                      [wordLang.Lookup (stackLang.Temp 0),
                                                                                                       wordLang.Op asm.Sub
                                                                                                         [(wordLang.Const 0),
                                                                                                          wordLang.Const 1]]))
                                                                                                (wordLang.Set (stackLang.Temp 0) (wordLang.Var 30)))
                                                                                             wordLang.Skip)))))
                                                                              (wordLang.Seq
                                                                                 (wordLang.Seq (wordLang.Assign 33 (wordLang.Lookup (stackLang.Temp 0)))
                                                                                    (wordLang.Set (stackLang.Temp 6) (wordLang.Var 33)))
                                                                                 (wordLang.Seq
                                                                                    (wordLang.Call
                                                                                       (some
                                                                                          ([34],((sptree.insert 0 () HOL.spt.LN),HOL.spt.LN),wordLang.Skip,n + 15,3))
                                                                                       (some (n + 16)) [] none)
                                                                                    (wordLang.Seq wordLang.Skip wordLang.Skip)))))))
                                                                  (wordLang.Seq
                                                                     (wordLang.Seq (wordLang.Assign 35 (wordLang.Lookup (stackLang.Temp 6)))
                                                                        (wordLang.Set (stackLang.Temp 0) (wordLang.Var 35)))
                                                                     (wordLang.Seq
                                                                        (wordLang.Seq (wordLang.Assign 36 (wordLang.Lookup (stackLang.Temp 14)))
                                                                           (wordLang.Set (stackLang.Temp 6) (wordLang.Var 36)))
                                                                        (wordLang.Seq
                                                                           (wordLang.Seq (wordLang.Assign 37 (wordLang.Lookup (stackLang.Temp 15)))
                                                                              (wordLang.Set (stackLang.Temp 9) (wordLang.Var 37)))
                                                                           (wordLang.Seq
                                                                              (wordLang.Seq (wordLang.Assign 38 (wordLang.Lookup (stackLang.Temp 16)))
                                                                                 (wordLang.Set (stackLang.Temp 10) (wordLang.Var 38)))
                                                                              (wordLang.Seq
                                                                                 (wordLang.Seq
                                                                                    (wordLang.Assign 39
                                                                                       (wordLang.Op asm.Sub
                                                                                          [wordLang.Lookup (stackLang.Temp 10), wordLang.Const 1]))
                                                                                    (wordLang.Set (stackLang.Temp 10) (wordLang.Var 39)))
                                                                                 (wordLang.Seq
                                                                                    (wordLang.Seq (wordLang.Assign 40 (wordLang.Lookup (stackLang.Temp 7)))
                                                                                       (wordLang.Set (stackLang.Temp 15) (wordLang.Var 40)))
                                                                                    (wordLang.Seq
                                                                                       (wordLang.Seq
                                                                                          (wordLang.Assign 41 (wordLang.Lookup (stackLang.Temp 8)))
                                                                                          (wordLang.Set (stackLang.Temp 14) (wordLang.Var 41)))
                                                                                       (wordLang.Seq
                                                                                          (wordLang.Seq
                                                                                             (wordLang.Assign 42
                                                                                                (wordLang.Lookup (stackLang.Temp 0)))
                                                                                             (wordLang.Set (stackLang.Temp 7) (wordLang.Var 42)))
                                                                                          (wordLang.Seq
                                                                                             (wordLang.Seq
                                                                                                (wordLang.Seq
                                                                                                   (wordLang.Assign 43
                                                                                                      (wordLang.Const 0))
                                                                                                   (wordLang.Set (stackLang.Temp 1)
                                                                                                      (wordLang.Var 43)))
                                                                                                (wordLang.Seq
                                                                                                   (wordLang.Seq
                                                                                                      (wordLang.Assign 44
                                                                                                         (wordLang.Lookup
                                                                                                            (stackLang.Temp 1)))
                                                                                                      (wordLang.Set (stackLang.Temp 8)
                                                                                                         (wordLang.Var 44)))
                                                                                                   (wordLang.Seq
                                                                                                      (wordLang.Seq
                                                                                                         (wordLang.Assign 45
                                                                                                            (wordLang.Lookup
                                                                                                               (stackLang.Temp 1)))
                                                                                                         (wordLang.Set (stackLang.Temp 11)
                                                                                                            (wordLang.Var 45)))
                                                                                                      (wordLang.Seq
                                                                                                         (wordLang.Seq
                                                                                                            (wordLang.Assign 46
                                                                                                               (wordLang.Lookup
                                                                                                                  (stackLang.Temp
                                                                                                                     1)))
                                                                                                            (wordLang.Set
                                                                                                               (stackLang.Temp 12)
                                                                                                               (wordLang.Var 46)))
                                                                                                         (wordLang.Seq
                                                                                                            (wordLang.Call
                                                                                                               (some
                                                                                                                  ([47],
                                                                                                                   ((sptree.insert 0 () HOL.spt.LN),
                                                                                                                    HOL.spt.LN),
                                                                                                                   wordLang.Skip,
                                                                                                                   n +
                                                                                                                   15,4))
                                                                                                               (some
                                                                                                                  (n +
                                                                                                                   17))
                                                                                                               [] none)
                                                                                                            (wordLang.Seq
                                                                                                               (wordLang.Assign
                                                                                                                  50
                                                                                                                  (wordLang.Lookup
                                                                                                                     (stackLang.Temp
                                                                                                                        7)))
                                                                                                               (wordLang.If asm.Equal
                                                                                                                  50
                                                                                                                  (asm.Imm 0)
                                                                                                                  (wordLang.Seq
                                                                                                                     wordLang.Skip
                                                                                                                     wordLang.Skip)
                                                                                                                  (wordLang.Seq
                                                                                                                     (wordLang.Assign
                                                                                                                        49
                                                                                                                        (wordLang.Lookup
                                                                                                                           (stackLang.Temp
                                                                                                                              8)))
                                                                                                                     (wordLang.If
                                                                                                                        asm.Equal
                                                                                                                        49
                                                                                                                        (asm.Imm
                                                                                                                           0)
                                                                                                                        (wordLang.Seq
                                                                                                                           wordLang.Skip
                                                                                                                           wordLang.Skip)
                                                                                                                        (wordLang.Seq
                                                                                                                           (wordLang.Seq
                                                                                                                              (wordLang.Assign
                                                                                                                                 48
                                                                                                                                 (wordLang.Op
                                                                                                                                    asm.Sub
                                                                                                                                    [wordLang.Lookup
                                                                                                                                       (stackLang.Temp
                                                                                                                                          7),
                                                                                                                                     wordLang.Const
                                                                                                                                       1]))
                                                                                                                              (wordLang.Set
                                                                                                                                 (stackLang.Temp
                                                                                                                                    7)
                                                                                                                                 (wordLang.Var
                                                                                                                                    48)))
                                                                                                                           (wordLang.Seq
                                                                                                                              wordLang.Skip
                                                                                                                              wordLang.Skip)))))))))))
                                                                                             (wordLang.Seq
                                                                                                (wordLang.Seq
                                                                                                   (wordLang.Assign 51
                                                                                                      (wordLang.Op asm.Sub
                                                                                                         [wordLang.Lookup
                                                                                                            (stackLang.Temp 10),
                                                                                                          wordLang.Lookup
                                                                                                            (stackLang.Temp 9)]))
                                                                                                   (wordLang.Set (stackLang.Temp 10)
                                                                                                      (wordLang.Var 51)))
                                                                                                (wordLang.Seq
                                                                                                   (wordLang.Seq
                                                                                                      (wordLang.Assign 52
                                                                                                         (wordLang.Op asm.Sub
                                                                                                            [wordLang.Lookup
                                                                                                               (stackLang.Temp 10),
                                                                                                             wordLang.Const 1]))
                                                                                                      (wordLang.Set (stackLang.Temp 10)
                                                                                                         (wordLang.Var 52)))
                                                                                                   (wordLang.Seq
                                                                                                      (wordLang.Seq
                                                                                                         (wordLang.Assign 53
                                                                                                            (wordLang.Const 0))
                                                                                                         (wordLang.Set (stackLang.Temp 1)
                                                                                                            (wordLang.Var 53)))
                                                                                                      (wordLang.Seq
                                                                                                         (wordLang.Seq
                                                                                                            (wordLang.Assign 54
                                                                                                               (wordLang.Lookup
                                                                                                                  (stackLang.Temp
                                                                                                                     1)))
                                                                                                            (wordLang.Set
                                                                                                               (stackLang.Temp 8)
                                                                                                               (wordLang.Var 54)))
                                                                                                         (wordLang.Seq
                                                                                                            (wordLang.Seq
                                                                                                               (wordLang.Assign
                                                                                                                  55
                                                                                                                  (wordLang.Const
                                                                                                                     1))
                                                                                                               (wordLang.Set
                                                                                                                  (stackLang.Temp
                                                                                                                     8)
                                                                                                                  (wordLang.Var
                                                                                                                     55)))
                                                                                                            (wordLang.Seq
                                                                                                               (wordLang.Seq
                                                                                                                  (wordLang.Assign
                                                                                                                     56
                                                                                                                     (wordLang.Lookup
                                                                                                                        (stackLang.Temp
                                                                                                                           1)))
                                                                                                                  (wordLang.Set
                                                                                                                     (stackLang.Temp
                                                                                                                        11)
                                                                                                                     (wordLang.Var
                                                                                                                        56)))
                                                                                                               (wordLang.Seq
                                                                                                                  (wordLang.Seq
                                                                                                                     (wordLang.Assign
                                                                                                                        57
                                                                                                                        (wordLang.Lookup
                                                                                                                           (stackLang.Temp
                                                                                                                              1)))
                                                                                                                     (wordLang.Set
                                                                                                                        (stackLang.Temp
                                                                                                                           12)
                                                                                                                        (wordLang.Var
                                                                                                                           57)))
                                                                                                                  (wordLang.Seq
                                                                                                                     (wordLang.Call
                                                                                                                        (some
                                                                                                                           ([58],
                                                                                                                            ((sptree.insert 0 () HOL.spt.LN),
                                                                                                                             HOL.spt.LN),
                                                                                                                            wordLang.Skip,
                                                                                                                            n +
                                                                                                                            15,
                                                                                                                            5))
                                                                                                                        (some
                                                                                                                           (n +
                                                                                                                            18))
                                                                                                                        []
                                                                                                                        none)
                                                                                                                     (wordLang.Seq
                                                                                                                        (wordLang.Seq
                                                                                                                           (wordLang.Assign
                                                                                                                              59
                                                                                                                              (wordLang.Op
                                                                                                                                 asm.Sub
                                                                                                                                 [wordLang.Lookup
                                                                                                                                    (stackLang.Temp
                                                                                                                                       10),
                                                                                                                                  wordLang.Const
                                                                                                                                    1]))
                                                                                                                           (wordLang.Set
                                                                                                                              (stackLang.Temp
                                                                                                                                 10)
                                                                                                                              (wordLang.Var
                                                                                                                                 59)))
                                                                                                                        (wordLang.Seq
                                                                                                                           (wordLang.Seq
                                                                                                                              (wordLang.Assign
                                                                                                                                 60
                                                                                                                                 (wordLang.Lookup
                                                                                                                                    (stackLang.Temp
                                                                                                                                       7)))
                                                                                                                              (wordLang.Seq
                                                                                                                                 (wordLang.Assign
                                                                                                                                    61
                                                                                                                                    (wordLang.Op
                                                                                                                                       asm.Add
                                                                                                                                       [wordLang.Lookup
                                                                                                                                          (stackLang.Temp
                                                                                                                                             29),
                                                                                                                                        wordLang.ShiftN
                                                                                                                                          ast.Lsl
                                                                                                                                          (wordLang.Lookup
                                                                                                                                             (stackLang.Temp
                                                                                                                                                10))
                                                                                                                                          (if
                                                                                                                                             bits =
                                                                                                                                             32
                                                                                                                                           then
                                                                                                                                             2
                                                                                                                                           else
                                                                                                                                             3)]))
                                                                                                                                 (wordLang.Store
                                                                                                                                    (wordLang.Var
                                                                                                                                       61)
                                                                                                                                    60)))
                                                                                                                           (wordLang.Seq
                                                                                                                              (wordLang.Seq
                                                                                                                                 (wordLang.Assign
                                                                                                                                    62
                                                                                                                                    (wordLang.Op
                                                                                                                                       asm.Sub
                                                                                                                                       [wordLang.Lookup
                                                                                                                                          (stackLang.Temp
                                                                                                                                             10),
                                                                                                                                        wordLang.Lookup
                                                                                                                                          (stackLang.Temp
                                                                                                                                             9)]))
                                                                                                                                 (wordLang.Set
                                                                                                                                    (stackLang.Temp
                                                                                                                                       10)
                                                                                                                                    (wordLang.Var
                                                                                                                                       62)))
                                                                                                                              (wordLang.Seq
                                                                                                                                 (wordLang.Seq
                                                                                                                                    (wordLang.Assign
                                                                                                                                       63
                                                                                                                                       (wordLang.Lookup
                                                                                                                                          (stackLang.Temp
                                                                                                                                             6)))
                                                                                                                                    (wordLang.Set
                                                                                                                                       (stackLang.Temp
                                                                                                                                          7)
                                                                                                                                       (wordLang.Var
                                                                                                                                          63)))
                                                                                                                                 (wordLang.Seq
                                                                                                                                    wordLang.Skip
                                                                                                                                    (wordLang.Call
                                                                                                                                       none
                                                                                                                                       (some
                                                                                                                                          (n +
                                                                                                                                           15))
                                                                                                                                       [0]
                                                                                                                                       none)))))))))))))))))))))))))))))))))))))))))))
      (wordLang.Return 0 [0])),
   (n + 18,1,
    wordLang.Seq
      (wordLang.Seq (wordLang.Assign 64 (wordLang.Lookup (stackLang.Temp 9)))
         (wordLang.Seq (wordLang.Assign 65 (wordLang.Lookup (stackLang.Temp 11)))
            (wordLang.If asm.Equal 64 (asm.Reg 65)
               (wordLang.Seq (wordLang.Seq (wordLang.Assign 1 (wordLang.Lookup (stackLang.Temp 12))) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 1)))
                  (wordLang.Seq
                     (wordLang.Seq
                        (wordLang.Assign 2
                           (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 29), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                        (wordLang.Seq (wordLang.Assign 3 (wordLang.Load (wordLang.Var 2))) (wordLang.Set (stackLang.Temp 3) (wordLang.Var 3))))
                     (wordLang.Seq
                        (wordLang.Seq
                           (wordLang.Seq (wordLang.Assign 8 (wordLang.Lookup (stackLang.Temp 8)))
                              (wordLang.Seq (wordLang.Assign 7 (wordLang.Lookup (stackLang.Temp 0)))
                                 (wordLang.Seq (wordLang.Assign 7 (wordLang.Op asm.Xor [wordLang.Var 7, wordLang.Const (-1)]))
                                    (wordLang.Seq (wordLang.Assign 6 (wordLang.Lookup (stackLang.Temp 3)))
                                       (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 5 6 7 8)))
                                          (wordLang.Seq (wordLang.Set (stackLang.Temp 3) (wordLang.Var 5)) (wordLang.Set (stackLang.Temp 8) (wordLang.Var 8)))))))) wordLang.Skip)
                        (wordLang.Seq (wordLang.Seq (wordLang.Assign 9 (wordLang.Lookup (stackLang.Temp 3))) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 9)))
                           (wordLang.Seq
                              (wordLang.Seq (wordLang.Assign 10 (wordLang.Lookup (stackLang.Temp 1)))
                                 (wordLang.Seq
                                    (wordLang.Assign 11
                                       (wordLang.Op asm.Add
                                          [wordLang.Lookup (stackLang.Temp 29),
                                           wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                                    (wordLang.Store (wordLang.Var 11) 10)))
                              (wordLang.Seq (wordLang.Seq (wordLang.Assign 12 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 10), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 12)))
                                 (wordLang.Seq wordLang.Skip wordLang.Skip)))))))
               (wordLang.Seq (wordLang.Seq (wordLang.Assign 13 (wordLang.Lookup (stackLang.Temp 6))) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 13)))
                  (wordLang.Seq
                     (wordLang.Seq
                        (wordLang.Assign 14
                           (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 30), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 11)) (if bits = 32 then 2 else 3)]))
                        (wordLang.Seq (wordLang.Assign 15 (wordLang.Load (wordLang.Var 14))) (wordLang.Set (stackLang.Temp 2) (wordLang.Var 15))))
                     (wordLang.Seq
                        (wordLang.Seq
                           (wordLang.Seq (wordLang.Assign 19 (wordLang.Lookup (stackLang.Temp 2)))
                              (wordLang.Seq (wordLang.Assign 18 (wordLang.Lookup (stackLang.Temp 0)))
                                 (wordLang.Seq (wordLang.Inst (asm.Arith (asm.LongMul 16 17 18 19)))
                                    (wordLang.Seq (wordLang.Set (stackLang.Temp 2) (wordLang.Var 16)) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 17))))))
                           (wordLang.Seq
                              (wordLang.Seq (wordLang.Assign 24 (wordLang.Const 0))
                                 (wordLang.Seq (wordLang.Assign 23 (wordLang.Lookup (stackLang.Temp 1)))
                                    (wordLang.Seq (wordLang.Assign 22 (wordLang.Lookup (stackLang.Temp 0)))
                                       (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 21 22 23 24)))
                                          (wordLang.Seq (wordLang.Set (stackLang.Temp 0) (wordLang.Var 21)) (wordLang.Set (stackLang.Temp 4) (wordLang.Var 24)))))))
                              (wordLang.Seq
                                 (wordLang.Seq (wordLang.Assign 29 (wordLang.Lookup (stackLang.Temp 4)))
                                    (wordLang.Seq (wordLang.Assign 28 (wordLang.Const 0))
                                       (wordLang.Seq (wordLang.Assign 27 (wordLang.Lookup (stackLang.Temp 2)))
                                          (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 26 27 28 29)))
                                             (wordLang.Seq (wordLang.Set (stackLang.Temp 2) (wordLang.Var 26)) (wordLang.Set (stackLang.Temp 4) (wordLang.Var 29))))))) (wordLang.Seq wordLang.Skip wordLang.Skip))))
                        (wordLang.Seq (wordLang.Seq (wordLang.Assign 30 (wordLang.Lookup (stackLang.Temp 12))) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 30)))
                           (wordLang.Seq (wordLang.Seq (wordLang.Assign 31 (wordLang.Lookup (stackLang.Temp 2))) (wordLang.Set (stackLang.Temp 12) (wordLang.Var 31)))
                              (wordLang.Seq (wordLang.Seq (wordLang.Assign 32 (wordLang.Lookup (stackLang.Temp 0))) (wordLang.Set (stackLang.Temp 2) (wordLang.Var 32)))
                                 (wordLang.Seq (wordLang.Seq (wordLang.Assign 33 (wordLang.Lookup (stackLang.Temp 7))) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 33)))
                                    (wordLang.Seq
                                       (wordLang.Seq
                                          (wordLang.Seq (wordLang.Assign 37 (wordLang.Lookup (stackLang.Temp 2)))
                                             (wordLang.Seq (wordLang.Assign 36 (wordLang.Lookup (stackLang.Temp 0)))
                                                (wordLang.Seq (wordLang.Inst (asm.Arith (asm.LongMul 34 35 36 37)))
                                                   (wordLang.Seq (wordLang.Set (stackLang.Temp 2) (wordLang.Var 34)) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 35))))))
                                          (wordLang.Seq
                                             (wordLang.Seq (wordLang.Assign 42 (wordLang.Const 0))
                                                (wordLang.Seq (wordLang.Assign 41 (wordLang.Lookup (stackLang.Temp 1)))
                                                   (wordLang.Seq (wordLang.Assign 40 (wordLang.Lookup (stackLang.Temp 0)))
                                                      (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 39 40 41 42)))
                                                         (wordLang.Seq (wordLang.Set (stackLang.Temp 0) (wordLang.Var 39)) (wordLang.Set (stackLang.Temp 4) (wordLang.Var 42)))))))
                                             (wordLang.Seq
                                                (wordLang.Seq (wordLang.Assign 47 (wordLang.Lookup (stackLang.Temp 4)))
                                                   (wordLang.Seq (wordLang.Assign 46 (wordLang.Const 0))
                                                      (wordLang.Seq (wordLang.Assign 45 (wordLang.Lookup (stackLang.Temp 2)))
                                                         (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 44 45 46 47)))
                                                            (wordLang.Seq (wordLang.Set (stackLang.Temp 2) (wordLang.Var 44)) (wordLang.Set (stackLang.Temp 4) (wordLang.Var 47)))))))
                                                (wordLang.Seq wordLang.Skip wordLang.Skip))))
                                       (wordLang.Seq (wordLang.Seq (wordLang.Assign 48 (wordLang.Lookup (stackLang.Temp 12))) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 48)))
                                          (wordLang.Seq (wordLang.Seq (wordLang.Assign 49 (wordLang.Lookup (stackLang.Temp 2))) (wordLang.Set (stackLang.Temp 12) (wordLang.Var 49)))
                                             (wordLang.Seq
                                                (wordLang.Seq
                                                   (wordLang.Assign 50
                                                      (wordLang.Op asm.Add
                                                         [wordLang.Lookup (stackLang.Temp 29),
                                                          wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                                                   (wordLang.Seq (wordLang.Assign 51 (wordLang.Load (wordLang.Var 50))) (wordLang.Set (stackLang.Temp 3) (wordLang.Var 51))))
                                                (wordLang.Seq
                                                   (wordLang.Seq
                                                      (wordLang.Seq (wordLang.Assign 56 (wordLang.Lookup (stackLang.Temp 8)))
                                                         (wordLang.Seq (wordLang.Assign 55 (wordLang.Lookup (stackLang.Temp 0)))
                                                            (wordLang.Seq (wordLang.Assign 55 (wordLang.Op asm.Xor [wordLang.Var 55, wordLang.Const (-1)]))
                                                               (wordLang.Seq (wordLang.Assign 54 (wordLang.Lookup (stackLang.Temp 3)))
                                                                  (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 53 54 55 56)))
                                                                     (wordLang.Seq (wordLang.Set (stackLang.Temp 3) (wordLang.Var 53))
                                                                        (wordLang.Set (stackLang.Temp 8) (wordLang.Var 56)))))))) wordLang.Skip)
                                                   (wordLang.Seq (wordLang.Seq (wordLang.Assign 57 (wordLang.Lookup (stackLang.Temp 1))) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 57)))
                                                      (wordLang.Seq (wordLang.Seq (wordLang.Assign 58 (wordLang.Lookup (stackLang.Temp 3))) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 58)))
                                                         (wordLang.Seq
                                                            (wordLang.Seq (wordLang.Assign 59 (wordLang.Lookup (stackLang.Temp 1)))
                                                               (wordLang.Seq
                                                                  (wordLang.Assign 60
                                                                     (wordLang.Op asm.Add
                                                                        [wordLang.Lookup (stackLang.Temp 29),
                                                                         wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10))
                                                                           (if bits = 32 then 2 else 3)]))
                                                                  (wordLang.Store (wordLang.Var 60) 59)))
                                                            (wordLang.Seq
                                                               (wordLang.Seq (wordLang.Assign 61 (wordLang.Lookup (stackLang.Temp 0)))
                                                                  (wordLang.Set (stackLang.Temp 1) (wordLang.Var 61)))
                                                               (wordLang.Seq
                                                                  (wordLang.Seq (wordLang.Assign 62 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 11), wordLang.Const 1]))
                                                                     (wordLang.Set (stackLang.Temp 11) (wordLang.Var 62)))
                                                                  (wordLang.Seq
                                                                     (wordLang.Seq
                                                                        (wordLang.Assign 63 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 10), wordLang.Const 1]))
                                                                        (wordLang.Set (stackLang.Temp 10) (wordLang.Var 63)))
                                                                     (wordLang.Seq wordLang.Skip (wordLang.Call none (some (n + 18)) [0] none)))))))))))))))))))))))
      (wordLang.Return 0 [0])),
   (n + 17,1,
    wordLang.Seq
      (wordLang.Seq (wordLang.Assign 58 (wordLang.Lookup (stackLang.Temp 9)))
         (wordLang.Seq (wordLang.Assign 59 (wordLang.Lookup (stackLang.Temp 11)))
            (wordLang.If asm.Equal 58 (asm.Reg 59)
               (wordLang.Seq (wordLang.Seq (wordLang.Assign 1 (wordLang.Lookup (stackLang.Temp 12))) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 1)))
                  (wordLang.Seq
                     (wordLang.Seq
                        (wordLang.Assign 2
                           (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 29), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                        (wordLang.Seq (wordLang.Assign 3 (wordLang.Load (wordLang.Var 2))) (wordLang.Set (stackLang.Temp 3) (wordLang.Var 3))))
                     (wordLang.Seq (wordLang.Seq (wordLang.Assign 4 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 10), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 4)))
                        (wordLang.Seq
                           (wordLang.Seq (wordLang.Assign 9 (wordLang.Lookup (stackLang.Temp 0)))
                              (wordLang.Seq (wordLang.Assign 10 (wordLang.Lookup (stackLang.Temp 3)))
                                 (wordLang.If asm.Equal 9 (asm.Reg 10) wordLang.Skip
                                    (wordLang.Seq (wordLang.Seq (wordLang.Assign 5 (wordLang.Const 1)) (wordLang.Set (stackLang.Temp 8) (wordLang.Var 5)))
                                       (wordLang.Seq (wordLang.Assign 7 (wordLang.Lookup (stackLang.Temp 3)))
                                          (wordLang.Seq (wordLang.Assign 8 (wordLang.Lookup (stackLang.Temp 0)))
                                             (wordLang.If asm.Lower 7 (asm.Reg 8) wordLang.Skip
                                                (wordLang.Seq (wordLang.Seq (wordLang.Assign 6 (wordLang.Const 0)) (wordLang.Set (stackLang.Temp 8) (wordLang.Var 6))) wordLang.Skip))))))))
                           (wordLang.Seq wordLang.Skip wordLang.Skip)))))
               (wordLang.Seq (wordLang.Seq (wordLang.Assign 11 (wordLang.Lookup (stackLang.Temp 6))) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 11)))
                  (wordLang.Seq
                     (wordLang.Seq
                        (wordLang.Assign 12
                           (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 30), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 11)) (if bits = 32 then 2 else 3)]))
                        (wordLang.Seq (wordLang.Assign 13 (wordLang.Load (wordLang.Var 12))) (wordLang.Set (stackLang.Temp 2) (wordLang.Var 13))))
                     (wordLang.Seq
                        (wordLang.Seq
                           (wordLang.Seq (wordLang.Assign 17 (wordLang.Lookup (stackLang.Temp 2)))
                              (wordLang.Seq (wordLang.Assign 16 (wordLang.Lookup (stackLang.Temp 0)))
                                 (wordLang.Seq (wordLang.Inst (asm.Arith (asm.LongMul 14 15 16 17)))
                                    (wordLang.Seq (wordLang.Set (stackLang.Temp 2) (wordLang.Var 14)) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 15))))))
                           (wordLang.Seq
                              (wordLang.Seq (wordLang.Assign 22 (wordLang.Const 0))
                                 (wordLang.Seq (wordLang.Assign 21 (wordLang.Lookup (stackLang.Temp 1)))
                                    (wordLang.Seq (wordLang.Assign 20 (wordLang.Lookup (stackLang.Temp 0)))
                                       (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 19 20 21 22)))
                                          (wordLang.Seq (wordLang.Set (stackLang.Temp 0) (wordLang.Var 19)) (wordLang.Set (stackLang.Temp 4) (wordLang.Var 22)))))))
                              (wordLang.Seq
                                 (wordLang.Seq (wordLang.Assign 27 (wordLang.Lookup (stackLang.Temp 4)))
                                    (wordLang.Seq (wordLang.Assign 26 (wordLang.Const 0))
                                       (wordLang.Seq (wordLang.Assign 25 (wordLang.Lookup (stackLang.Temp 2)))
                                          (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 24 25 26 27)))
                                             (wordLang.Seq (wordLang.Set (stackLang.Temp 2) (wordLang.Var 24)) (wordLang.Set (stackLang.Temp 4) (wordLang.Var 27))))))) (wordLang.Seq wordLang.Skip wordLang.Skip))))
                        (wordLang.Seq (wordLang.Seq (wordLang.Assign 28 (wordLang.Lookup (stackLang.Temp 12))) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 28)))
                           (wordLang.Seq (wordLang.Seq (wordLang.Assign 29 (wordLang.Lookup (stackLang.Temp 2))) (wordLang.Set (stackLang.Temp 12) (wordLang.Var 29)))
                              (wordLang.Seq (wordLang.Seq (wordLang.Assign 30 (wordLang.Lookup (stackLang.Temp 0))) (wordLang.Set (stackLang.Temp 2) (wordLang.Var 30)))
                                 (wordLang.Seq (wordLang.Seq (wordLang.Assign 31 (wordLang.Lookup (stackLang.Temp 7))) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 31)))
                                    (wordLang.Seq
                                       (wordLang.Seq
                                          (wordLang.Seq (wordLang.Assign 35 (wordLang.Lookup (stackLang.Temp 2)))
                                             (wordLang.Seq (wordLang.Assign 34 (wordLang.Lookup (stackLang.Temp 0)))
                                                (wordLang.Seq (wordLang.Inst (asm.Arith (asm.LongMul 32 33 34 35)))
                                                   (wordLang.Seq (wordLang.Set (stackLang.Temp 2) (wordLang.Var 32)) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 33))))))
                                          (wordLang.Seq
                                             (wordLang.Seq (wordLang.Assign 40 (wordLang.Const 0))
                                                (wordLang.Seq (wordLang.Assign 39 (wordLang.Lookup (stackLang.Temp 1)))
                                                   (wordLang.Seq (wordLang.Assign 38 (wordLang.Lookup (stackLang.Temp 0)))
                                                      (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 37 38 39 40)))
                                                         (wordLang.Seq (wordLang.Set (stackLang.Temp 0) (wordLang.Var 37)) (wordLang.Set (stackLang.Temp 4) (wordLang.Var 40)))))))
                                             (wordLang.Seq
                                                (wordLang.Seq (wordLang.Assign 45 (wordLang.Lookup (stackLang.Temp 4)))
                                                   (wordLang.Seq (wordLang.Assign 44 (wordLang.Const 0))
                                                      (wordLang.Seq (wordLang.Assign 43 (wordLang.Lookup (stackLang.Temp 2)))
                                                         (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 42 43 44 45)))
                                                            (wordLang.Seq (wordLang.Set (stackLang.Temp 2) (wordLang.Var 42)) (wordLang.Set (stackLang.Temp 4) (wordLang.Var 45)))))))
                                                (wordLang.Seq wordLang.Skip wordLang.Skip))))
                                       (wordLang.Seq (wordLang.Seq (wordLang.Assign 46 (wordLang.Lookup (stackLang.Temp 12))) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 46)))
                                          (wordLang.Seq (wordLang.Seq (wordLang.Assign 47 (wordLang.Lookup (stackLang.Temp 2))) (wordLang.Set (stackLang.Temp 12) (wordLang.Var 47)))
                                             (wordLang.Seq
                                                (wordLang.Seq
                                                   (wordLang.Assign 48
                                                      (wordLang.Op asm.Add
                                                         [wordLang.Lookup (stackLang.Temp 29),
                                                          wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                                                   (wordLang.Seq (wordLang.Assign 49 (wordLang.Load (wordLang.Var 48))) (wordLang.Set (stackLang.Temp 3) (wordLang.Var 49))))
                                                (wordLang.Seq
                                                   (wordLang.Seq (wordLang.Assign 54 (wordLang.Lookup (stackLang.Temp 0)))
                                                      (wordLang.Seq (wordLang.Assign 55 (wordLang.Lookup (stackLang.Temp 3)))
                                                         (wordLang.If asm.Equal 54 (asm.Reg 55) wordLang.Skip
                                                            (wordLang.Seq (wordLang.Seq (wordLang.Assign 50 (wordLang.Const 1)) (wordLang.Set (stackLang.Temp 8) (wordLang.Var 50)))
                                                               (wordLang.Seq (wordLang.Assign 52 (wordLang.Lookup (stackLang.Temp 3)))
                                                                  (wordLang.Seq (wordLang.Assign 53 (wordLang.Lookup (stackLang.Temp 0)))
                                                                     (wordLang.If asm.Lower 52 (asm.Reg 53) wordLang.Skip
                                                                        (wordLang.Seq
                                                                           (wordLang.Seq (wordLang.Assign 51 (wordLang.Const 0))
                                                                              (wordLang.Set (stackLang.Temp 8) (wordLang.Var 51))) wordLang.Skip))))))))
                                                   (wordLang.Seq
                                                      (wordLang.Seq (wordLang.Assign 56 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 11), wordLang.Const 1]))
                                                         (wordLang.Set (stackLang.Temp 11) (wordLang.Var 56)))
                                                      (wordLang.Seq
                                                         (wordLang.Seq (wordLang.Assign 57 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 10), wordLang.Const 1]))
                                                            (wordLang.Set (stackLang.Temp 10) (wordLang.Var 57)))
                                                         (wordLang.Seq wordLang.Skip (wordLang.Call none (some (n + 17)) [0] none)))))))))))))))))))
      (wordLang.Return 0 [0])),
   (n + 16,1,
    wordLang.Seq
      (wordLang.Seq
         (wordLang.Seq
            (wordLang.Seq (wordLang.Seq (wordLang.Assign 1 (wordLang.Lookup (stackLang.Temp 6))) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 1)))
               (wordLang.Seq (wordLang.Seq (wordLang.Assign 2 (wordLang.Const 0)) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 2)))
                  (wordLang.Seq (wordLang.Seq (wordLang.Assign 3 (wordLang.Lookup (stackLang.Temp 7))) (wordLang.Set (stackLang.Temp 2) (wordLang.Var 3)))
                     (wordLang.Seq
                        (wordLang.Seq
                           (wordLang.Seq (wordLang.Assign 7 (wordLang.Lookup (stackLang.Temp 2)))
                              (wordLang.Seq (wordLang.Assign 6 (wordLang.Lookup (stackLang.Temp 0)))
                                 (wordLang.Seq (wordLang.Inst (asm.Arith (asm.LongMul 4 5 6 7)))
                                    (wordLang.Seq (wordLang.Set (stackLang.Temp 2) (wordLang.Var 4)) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 5))))))
                           (wordLang.Seq
                              (wordLang.Seq (wordLang.Assign 12 (wordLang.Const 0))
                                 (wordLang.Seq (wordLang.Assign 11 (wordLang.Lookup (stackLang.Temp 1)))
                                    (wordLang.Seq (wordLang.Assign 10 (wordLang.Lookup (stackLang.Temp 0)))
                                       (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 9 10 11 12)))
                                          (wordLang.Seq (wordLang.Set (stackLang.Temp 0) (wordLang.Var 9)) (wordLang.Set (stackLang.Temp 4) (wordLang.Var 12)))))))
                              (wordLang.Seq
                                 (wordLang.Seq (wordLang.Assign 17 (wordLang.Lookup (stackLang.Temp 4)))
                                    (wordLang.Seq (wordLang.Assign 16 (wordLang.Const 0))
                                       (wordLang.Seq (wordLang.Assign 15 (wordLang.Lookup (stackLang.Temp 2)))
                                          (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 14 15 16 17)))
                                             (wordLang.Seq (wordLang.Set (stackLang.Temp 2) (wordLang.Var 14)) (wordLang.Set (stackLang.Temp 4) (wordLang.Var 17))))))) (wordLang.Seq wordLang.Skip wordLang.Skip))))
                        (wordLang.Seq (wordLang.Seq (wordLang.Assign 18 (wordLang.Lookup (stackLang.Temp 0))) (wordLang.Set (stackLang.Temp 12) (wordLang.Var 18)))
                           (wordLang.Seq (wordLang.Seq (wordLang.Assign 19 (wordLang.Lookup (stackLang.Temp 6))) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 19)))
                              (wordLang.Seq (wordLang.Seq (wordLang.Assign 20 (wordLang.Lookup (stackLang.Temp 2))) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 20)))
                                 (wordLang.Seq (wordLang.Seq (wordLang.Assign 21 (wordLang.Lookup (stackLang.Temp 8))) (wordLang.Set (stackLang.Temp 2) (wordLang.Var 21)))
                                    (wordLang.Seq
                                       (wordLang.Seq
                                          (wordLang.Seq (wordLang.Assign 25 (wordLang.Lookup (stackLang.Temp 2)))
                                             (wordLang.Seq (wordLang.Assign 24 (wordLang.Lookup (stackLang.Temp 0)))
                                                (wordLang.Seq (wordLang.Inst (asm.Arith (asm.LongMul 22 23 24 25)))
                                                   (wordLang.Seq (wordLang.Set (stackLang.Temp 2) (wordLang.Var 22)) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 23))))))
                                          (wordLang.Seq
                                             (wordLang.Seq (wordLang.Assign 30 (wordLang.Const 0))
                                                (wordLang.Seq (wordLang.Assign 29 (wordLang.Lookup (stackLang.Temp 1)))
                                                   (wordLang.Seq (wordLang.Assign 28 (wordLang.Lookup (stackLang.Temp 0)))
                                                      (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 27 28 29 30)))
                                                         (wordLang.Seq (wordLang.Set (stackLang.Temp 0) (wordLang.Var 27)) (wordLang.Set (stackLang.Temp 4) (wordLang.Var 30)))))))
                                             (wordLang.Seq
                                                (wordLang.Seq (wordLang.Assign 35 (wordLang.Lookup (stackLang.Temp 4)))
                                                   (wordLang.Seq (wordLang.Assign 34 (wordLang.Const 0))
                                                      (wordLang.Seq (wordLang.Assign 33 (wordLang.Lookup (stackLang.Temp 2)))
                                                         (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 32 33 34 35)))
                                                            (wordLang.Seq (wordLang.Set (stackLang.Temp 2) (wordLang.Var 32)) (wordLang.Set (stackLang.Temp 4) (wordLang.Var 35)))))))
                                                (wordLang.Seq wordLang.Skip wordLang.Skip))))
                                       (wordLang.Seq (wordLang.Seq (wordLang.Assign 36 (wordLang.Lookup (stackLang.Temp 2))) (wordLang.Set (stackLang.Temp 3) (wordLang.Var 36)))
                                          (wordLang.Seq (wordLang.Seq (wordLang.Assign 37 (wordLang.Lookup (stackLang.Temp 0))) (wordLang.Set (stackLang.Temp 2) (wordLang.Var 37)))
                                             (wordLang.Seq (wordLang.Seq (wordLang.Assign 38 (wordLang.Lookup (stackLang.Temp 12))) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 38)))
                                                (wordLang.Seq wordLang.Skip wordLang.Skip)))))))))))))
            (wordLang.Seq
               (wordLang.Seq (wordLang.Seq (wordLang.Assign 39 (wordLang.Const 1)) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 39)))
                  (wordLang.Seq (wordLang.Assign 54 (wordLang.Lookup (stackLang.Temp 3)))
                     (wordLang.Seq (wordLang.Assign 55 (wordLang.Lookup (stackLang.Temp 11)))
                        (wordLang.If asm.Equal 54 (asm.Reg 55)
                           (wordLang.Seq (wordLang.Assign 49 (wordLang.Lookup (stackLang.Temp 2)))
                              (wordLang.Seq (wordLang.Assign 50 (wordLang.Lookup (stackLang.Temp 10)))
                                 (wordLang.If asm.Equal 49 (asm.Reg 50)
                                    (wordLang.Seq (wordLang.Assign 44 (wordLang.Lookup (stackLang.Temp 1)))
                                       (wordLang.Seq (wordLang.Assign 45 (wordLang.Lookup (stackLang.Temp 9)))
                                          (wordLang.If asm.Equal 44 (asm.Reg 45)
                                             (wordLang.Seq (wordLang.Seq (wordLang.Assign 40 (wordLang.Const 0)) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 40))) wordLang.Skip)
                                             (wordLang.Seq (wordLang.Assign 42 (wordLang.Lookup (stackLang.Temp 9)))
                                                (wordLang.Seq (wordLang.Assign 43 (wordLang.Lookup (stackLang.Temp 1)))
                                                   (wordLang.If asm.Lower 42 (asm.Reg 43) wordLang.Skip
                                                      (wordLang.Seq (wordLang.Seq (wordLang.Assign 41 (wordLang.Const 0)) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 41))) wordLang.Skip)))))))
                                    (wordLang.Seq (wordLang.Assign 47 (wordLang.Lookup (stackLang.Temp 10)))
                                       (wordLang.Seq (wordLang.Assign 48 (wordLang.Lookup (stackLang.Temp 2)))
                                          (wordLang.If asm.Lower 47 (asm.Reg 48) wordLang.Skip
                                             (wordLang.Seq (wordLang.Seq (wordLang.Assign 46 (wordLang.Const 0)) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 46))) wordLang.Skip)))))))
                           (wordLang.Seq (wordLang.Assign 52 (wordLang.Lookup (stackLang.Temp 11)))
                              (wordLang.Seq (wordLang.Assign 53 (wordLang.Lookup (stackLang.Temp 3)))
                                 (wordLang.If asm.Lower 52 (asm.Reg 53) wordLang.Skip
                                    (wordLang.Seq (wordLang.Seq (wordLang.Assign 51 (wordLang.Const 0)) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 51))) wordLang.Skip))))))))
               (wordLang.Seq wordLang.Skip wordLang.Skip)))
         (wordLang.Seq (wordLang.Assign 100 (wordLang.Lookup (stackLang.Temp 0)))
            (wordLang.If asm.Equal 100 (asm.Imm 0) (wordLang.Seq wordLang.Skip wordLang.Skip)
               (wordLang.Seq
                  (wordLang.Seq (wordLang.Assign 57 (wordLang.Lookup (stackLang.Temp 6)))
                     (wordLang.If asm.Equal 57 (asm.Imm 0) wordLang.Skip
                        (wordLang.Seq (wordLang.Seq (wordLang.Assign 56 (wordLang.Op asm.Sub [wordLang.Lookup (stackLang.Temp 6), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 6) (wordLang.Var 56))) wordLang.Skip)))
                  (wordLang.Seq (wordLang.Seq (wordLang.Assign 58 (wordLang.Lookup (stackLang.Temp 6))) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 58)))
                     (wordLang.Seq (wordLang.Seq (wordLang.Assign 59 (wordLang.Const 0)) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 59)))
                        (wordLang.Seq (wordLang.Seq (wordLang.Assign 60 (wordLang.Lookup (stackLang.Temp 8))) (wordLang.Set (stackLang.Temp 2) (wordLang.Var 60)))
                           (wordLang.Seq (wordLang.Seq (wordLang.Assign 61 (wordLang.Lookup (stackLang.Temp 1))) (wordLang.Set (stackLang.Temp 3) (wordLang.Var 61)))
                              (wordLang.Seq
                                 (wordLang.Seq
                                    (wordLang.Seq (wordLang.Assign 65 (wordLang.Lookup (stackLang.Temp 2)))
                                       (wordLang.Seq (wordLang.Assign 64 (wordLang.Lookup (stackLang.Temp 0)))
                                          (wordLang.Seq (wordLang.Inst (asm.Arith (asm.LongMul 62 63 64 65)))
                                             (wordLang.Seq (wordLang.Set (stackLang.Temp 2) (wordLang.Var 62)) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 63))))))
                                    (wordLang.Seq
                                       (wordLang.Seq (wordLang.Assign 70 (wordLang.Const 0))
                                          (wordLang.Seq (wordLang.Assign 69 (wordLang.Lookup (stackLang.Temp 1)))
                                             (wordLang.Seq (wordLang.Assign 68 (wordLang.Lookup (stackLang.Temp 0)))
                                                (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 67 68 69 70)))
                                                   (wordLang.Seq (wordLang.Set (stackLang.Temp 0) (wordLang.Var 67)) (wordLang.Set (stackLang.Temp 4) (wordLang.Var 70)))))))
                                       (wordLang.Seq
                                          (wordLang.Seq (wordLang.Assign 75 (wordLang.Lookup (stackLang.Temp 4)))
                                             (wordLang.Seq (wordLang.Assign 74 (wordLang.Const 0))
                                                (wordLang.Seq (wordLang.Assign 73 (wordLang.Lookup (stackLang.Temp 2)))
                                                   (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 72 73 74 75)))
                                                      (wordLang.Seq (wordLang.Set (stackLang.Temp 2) (wordLang.Var 72)) (wordLang.Set (stackLang.Temp 4) (wordLang.Var 75)))))))
                                          (wordLang.Seq
                                             (wordLang.Seq (wordLang.Assign 80 (wordLang.Const 0))
                                                (wordLang.Seq (wordLang.Assign 79 (wordLang.Lookup (stackLang.Temp 3)))
                                                   (wordLang.Seq (wordLang.Assign 78 (wordLang.Lookup (stackLang.Temp 0)))
                                                      (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 77 78 79 80)))
                                                         (wordLang.Seq (wordLang.Set (stackLang.Temp 0) (wordLang.Var 77)) (wordLang.Set (stackLang.Temp 4) (wordLang.Var 80)))))))
                                             (wordLang.Seq
                                                (wordLang.Seq (wordLang.Assign 85 (wordLang.Lookup (stackLang.Temp 4)))
                                                   (wordLang.Seq (wordLang.Assign 84 (wordLang.Const 0))
                                                      (wordLang.Seq (wordLang.Assign 83 (wordLang.Lookup (stackLang.Temp 2)))
                                                         (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 82 83 84 85)))
                                                            (wordLang.Seq (wordLang.Set (stackLang.Temp 2) (wordLang.Var 82)) (wordLang.Set (stackLang.Temp 4) (wordLang.Var 85)))))))
                                                (wordLang.Seq wordLang.Skip wordLang.Skip))))))
                                 (wordLang.Seq (wordLang.Seq (wordLang.Assign 86 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 2), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 2) (wordLang.Var 86)))
                                    (wordLang.Seq
                                       (wordLang.Seq (wordLang.Seq (wordLang.Assign 87 (wordLang.Const 1)) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 87)))
                                          (wordLang.Seq (wordLang.Assign 97 (wordLang.Lookup (stackLang.Temp 2)))
                                             (wordLang.Seq (wordLang.Assign 98 (wordLang.Lookup (stackLang.Temp 11)))
                                                (wordLang.If asm.Equal 97 (asm.Reg 98)
                                                   (wordLang.Seq (wordLang.Assign 92 (wordLang.Lookup (stackLang.Temp 0)))
                                                      (wordLang.Seq (wordLang.Assign 93 (wordLang.Lookup (stackLang.Temp 10)))
                                                         (wordLang.If asm.Equal 92 (asm.Reg 93)
                                                            (wordLang.Seq (wordLang.Seq (wordLang.Assign 88 (wordLang.Const 0)) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 88)))
                                                               wordLang.Skip)
                                                            (wordLang.Seq (wordLang.Assign 90 (wordLang.Lookup (stackLang.Temp 10)))
                                                               (wordLang.Seq (wordLang.Assign 91 (wordLang.Lookup (stackLang.Temp 0)))
                                                                  (wordLang.If asm.Lower 90 (asm.Reg 91) wordLang.Skip
                                                                     (wordLang.Seq
                                                                        (wordLang.Seq (wordLang.Assign 89 (wordLang.Const 0))
                                                                           (wordLang.Set (stackLang.Temp 1) (wordLang.Var 89))) wordLang.Skip)))))))
                                                   (wordLang.Seq (wordLang.Assign 95 (wordLang.Lookup (stackLang.Temp 11)))
                                                      (wordLang.Seq (wordLang.Assign 96 (wordLang.Lookup (stackLang.Temp 2)))
                                                         (wordLang.If asm.Lower 95 (asm.Reg 96) wordLang.Skip
                                                            (wordLang.Seq (wordLang.Seq (wordLang.Assign 94 (wordLang.Const 0)) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 94)))
                                                               wordLang.Skip))))))))
                                       (wordLang.Seq (wordLang.Assign 99 (wordLang.Lookup (stackLang.Temp 1)))
                                          (wordLang.If asm.Equal 99 (asm.Imm 0) (wordLang.Seq wordLang.Skip wordLang.Skip)
                                             (wordLang.Seq wordLang.Skip (wordLang.Call none (some (n + 16)) [0] none))))))))))))))) (wordLang.Return 0 [0])),
   (n + 14,1,
    wordLang.Seq
      (wordLang.Seq (wordLang.Assign 22 (wordLang.Lookup (stackLang.Temp 9)))
         (wordLang.Seq (wordLang.Assign 23 (wordLang.Lookup (stackLang.Temp 11)))
            (wordLang.If asm.Equal 22 (asm.Reg 23) (wordLang.Seq (wordLang.Seq (wordLang.Assign 1 (wordLang.Lookup (stackLang.Temp 3))) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 1))) (wordLang.Seq wordLang.Skip wordLang.Skip))
               (wordLang.Seq (wordLang.Seq (wordLang.Assign 2 (wordLang.Lookup (stackLang.Temp 0))) (wordLang.Set (stackLang.Temp 3) (wordLang.Var 2)))
                  (wordLang.Seq
                     (wordLang.Seq
                        (wordLang.Assign 3
                           (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 30), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 11)) (if bits = 32 then 2 else 3)]))
                        (wordLang.Seq (wordLang.Assign 4 (wordLang.Load (wordLang.Var 3))) (wordLang.Set (stackLang.Temp 2) (wordLang.Var 4))))
                     (wordLang.Seq (wordLang.Seq (wordLang.Assign 5 (wordLang.Lookup (stackLang.Temp 8))) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 5)))
                        (wordLang.Seq
                           (wordLang.Seq
                              (wordLang.Seq (wordLang.Assign 9 (wordLang.Lookup (stackLang.Temp 2)))
                                 (wordLang.Seq (wordLang.Assign 8 (wordLang.Lookup (stackLang.Temp 0)))
                                    (wordLang.Seq (wordLang.Inst (asm.Arith (asm.LongMul 6 7 8 9)))
                                       (wordLang.Seq (wordLang.Set (stackLang.Temp 2) (wordLang.Var 6)) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 7))))))
                              (wordLang.Seq
                                 (wordLang.Seq (wordLang.Assign 14 (wordLang.Const 0))
                                    (wordLang.Seq (wordLang.Assign 13 (wordLang.Lookup (stackLang.Temp 1)))
                                       (wordLang.Seq (wordLang.Assign 12 (wordLang.Lookup (stackLang.Temp 0)))
                                          (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 11 12 13 14)))
                                             (wordLang.Seq (wordLang.Set (stackLang.Temp 0) (wordLang.Var 11)) (wordLang.Set (stackLang.Temp 4) (wordLang.Var 14)))))))
                                 (wordLang.Seq
                                    (wordLang.Seq (wordLang.Assign 19 (wordLang.Lookup (stackLang.Temp 4)))
                                       (wordLang.Seq (wordLang.Assign 18 (wordLang.Const 0))
                                          (wordLang.Seq (wordLang.Assign 17 (wordLang.Lookup (stackLang.Temp 2)))
                                             (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 16 17 18 19)))
                                                (wordLang.Seq (wordLang.Set (stackLang.Temp 2) (wordLang.Var 16)) (wordLang.Set (stackLang.Temp 4) (wordLang.Var 19)))))))
                                    (wordLang.Seq wordLang.Skip wordLang.Skip))))
                           (wordLang.Seq (wordLang.Seq (wordLang.Assign 20 (wordLang.Lookup (stackLang.Temp 2))) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 20)))
                              (wordLang.Seq (wordLang.Seq (wordLang.Assign 21 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 11), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 11) (wordLang.Var 21)))
                                 (wordLang.Seq wordLang.Skip (wordLang.Call none (some (n + 14)) [0] none))))))))))) (wordLang.Return 0 [0])),
   (n + 13,1,
    wordLang.Seq
      (wordLang.Seq (wordLang.Assign 37 (wordLang.Lookup (stackLang.Temp 9)))
         (wordLang.Seq (wordLang.Assign 38 (wordLang.Lookup (stackLang.Temp 11)))
            (wordLang.If asm.Equal 37 (asm.Reg 38)
               (wordLang.Seq
                  (wordLang.Seq (wordLang.Assign 1 (wordLang.Lookup (stackLang.Temp 1)))
                     (wordLang.Seq
                        (wordLang.Assign 2
                           (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 29), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                        (wordLang.Store (wordLang.Var 2) 1)))
                  (wordLang.Seq (wordLang.Seq (wordLang.Assign 3 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 10), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 3))) (wordLang.Seq wordLang.Skip wordLang.Skip)))
               (wordLang.Seq
                  (wordLang.Seq
                     (wordLang.Assign 4 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 31), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 11)) (if bits = 32 then 2 else 3)]))
                     (wordLang.Seq (wordLang.Assign 5 (wordLang.Load (wordLang.Var 4))) (wordLang.Set (stackLang.Temp 2) (wordLang.Var 5))))
                  (wordLang.Seq (wordLang.Seq (wordLang.Assign 6 (wordLang.Lookup (stackLang.Temp 8))) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 6)))
                     (wordLang.Seq (wordLang.Seq (wordLang.Assign 7 (wordLang.Const 0)) (wordLang.Set (stackLang.Temp 3) (wordLang.Var 7)))
                        (wordLang.Seq
                           (wordLang.Seq
                              (wordLang.Seq (wordLang.Assign 11 (wordLang.Lookup (stackLang.Temp 2)))
                                 (wordLang.Seq (wordLang.Assign 10 (wordLang.Lookup (stackLang.Temp 0)))
                                    (wordLang.Seq (wordLang.Inst (asm.Arith (asm.LongMul 8 9 10 11)))
                                       (wordLang.Seq (wordLang.Set (stackLang.Temp 2) (wordLang.Var 8)) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 9))))))
                              (wordLang.Seq
                                 (wordLang.Seq (wordLang.Assign 16 (wordLang.Const 0))
                                    (wordLang.Seq (wordLang.Assign 15 (wordLang.Lookup (stackLang.Temp 1)))
                                       (wordLang.Seq (wordLang.Assign 14 (wordLang.Lookup (stackLang.Temp 0)))
                                          (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 13 14 15 16)))
                                             (wordLang.Seq (wordLang.Set (stackLang.Temp 0) (wordLang.Var 13)) (wordLang.Set (stackLang.Temp 4) (wordLang.Var 16)))))))
                                 (wordLang.Seq
                                    (wordLang.Seq (wordLang.Assign 21 (wordLang.Lookup (stackLang.Temp 4)))
                                       (wordLang.Seq (wordLang.Assign 20 (wordLang.Const 0))
                                          (wordLang.Seq (wordLang.Assign 19 (wordLang.Lookup (stackLang.Temp 2)))
                                             (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 18 19 20 21)))
                                                (wordLang.Seq (wordLang.Set (stackLang.Temp 2) (wordLang.Var 18)) (wordLang.Set (stackLang.Temp 4) (wordLang.Var 21)))))))
                                    (wordLang.Seq
                                       (wordLang.Seq (wordLang.Assign 26 (wordLang.Const 0))
                                          (wordLang.Seq (wordLang.Assign 25 (wordLang.Lookup (stackLang.Temp 3)))
                                             (wordLang.Seq (wordLang.Assign 24 (wordLang.Lookup (stackLang.Temp 0)))
                                                (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 23 24 25 26)))
                                                   (wordLang.Seq (wordLang.Set (stackLang.Temp 0) (wordLang.Var 23)) (wordLang.Set (stackLang.Temp 4) (wordLang.Var 26)))))))
                                       (wordLang.Seq
                                          (wordLang.Seq (wordLang.Assign 31 (wordLang.Lookup (stackLang.Temp 4)))
                                             (wordLang.Seq (wordLang.Assign 30 (wordLang.Const 0))
                                                (wordLang.Seq (wordLang.Assign 29 (wordLang.Lookup (stackLang.Temp 2)))
                                                   (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 28 29 30 31)))
                                                      (wordLang.Seq (wordLang.Set (stackLang.Temp 2) (wordLang.Var 28)) (wordLang.Set (stackLang.Temp 4) (wordLang.Var 31)))))))
                                          (wordLang.Seq wordLang.Skip wordLang.Skip))))))
                           (wordLang.Seq
                              (wordLang.Seq (wordLang.Assign 32 (wordLang.Lookup (stackLang.Temp 0)))
                                 (wordLang.Seq
                                    (wordLang.Assign 33
                                       (wordLang.Op asm.Add
                                          [wordLang.Lookup (stackLang.Temp 29),
                                           wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                                    (wordLang.Store (wordLang.Var 33) 32)))
                              (wordLang.Seq (wordLang.Seq (wordLang.Assign 34 (wordLang.Lookup (stackLang.Temp 2))) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 34)))
                                 (wordLang.Seq (wordLang.Seq (wordLang.Assign 35 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 10), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 35)))
                                    (wordLang.Seq
                                       (wordLang.Seq (wordLang.Assign 36 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 11), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 11) (wordLang.Var 36)))
                                       (wordLang.Seq wordLang.Skip (wordLang.Call none (some (n + 13)) [0] none))))))))))))) (wordLang.Return 0 [0])),
   (n + 12,1,
    wordLang.Seq
      (wordLang.Seq (wordLang.Assign 3 (wordLang.Lookup (stackLang.Temp 1)))
         (wordLang.If asm.Less 3 (asm.Imm 0) (wordLang.Seq wordLang.Skip wordLang.Skip)
            (wordLang.Seq (wordLang.Seq (wordLang.Assign 1 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 1), wordLang.Lookup (stackLang.Temp 1)])) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 1)))
               (wordLang.Seq (wordLang.Seq (wordLang.Assign 2 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 2), wordLang.Lookup (stackLang.Temp 2)])) (wordLang.Set (stackLang.Temp 2) (wordLang.Var 2)))
                  (wordLang.Call none (some (n + 12)) [0] none))))) (wordLang.Return 0 [0])),
   (n + 11,1,
    wordLang.Seq
      (wordLang.Seq (wordLang.Assign 11 (wordLang.Lookup (stackLang.Temp 10)))
         (wordLang.If asm.Equal 11 (asm.Imm 0) (wordLang.Seq wordLang.Skip wordLang.Skip)
            (wordLang.Seq (wordLang.Seq (wordLang.Assign 1 (wordLang.Op asm.Sub [wordLang.Lookup (stackLang.Temp 10), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 1)))
               (wordLang.Seq
                  (wordLang.Seq
                     (wordLang.Assign 2 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 31), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                     (wordLang.Seq (wordLang.Assign 3 (wordLang.Load (wordLang.Var 2))) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 3))))
                  (wordLang.Seq
                     (wordLang.Seq
                        (wordLang.Seq (wordLang.Assign 8 (wordLang.Lookup (stackLang.Temp 9)))
                           (wordLang.Seq (wordLang.Assign 7 (wordLang.Lookup (stackLang.Temp 0)))
                              (wordLang.Seq (wordLang.Assign 6 (wordLang.Lookup (stackLang.Temp 2)))
                                 (wordLang.Seq
                                    (wordLang.MustTerminate
                                       (wordLang.Seq (wordLang.Call (some ([4],((sptree.insert 0 () HOL.spt.LN),HOL.spt.LN),wordLang.Skip,n + 11,2)) (some 23) [6, 7, 8] none)
                                          (wordLang.Assign 5 (wordLang.Lookup (stackLang.Temp 28)))))
                                    (wordLang.Seq (wordLang.Set (stackLang.Temp 0) (wordLang.Var 4)) (wordLang.Set (stackLang.Temp 2) (wordLang.Var 5))))))) wordLang.Skip)
                     (wordLang.Seq
                        (wordLang.Seq (wordLang.Assign 9 (wordLang.Lookup (stackLang.Temp 0)))
                           (wordLang.Seq
                              (wordLang.Assign 10
                                 (wordLang.Op asm.Add
                                    [wordLang.Lookup (stackLang.Temp 29), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                              (wordLang.Store (wordLang.Var 10) 9))) (wordLang.Seq wordLang.Skip (wordLang.Call none (some (n + 11)) [0] none)))))))) (wordLang.Return 0 [0])),
   (n + 10,1,
    wordLang.Seq
      (wordLang.Seq (wordLang.Assign 6 (wordLang.Lookup (stackLang.Temp 10)))
         (wordLang.If asm.Equal 6 (asm.Imm 0) (wordLang.Seq wordLang.Skip wordLang.Skip)
            (wordLang.Seq (wordLang.Seq (wordLang.Assign 1 (wordLang.Op asm.Sub [wordLang.Lookup (stackLang.Temp 10), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 1)))
               (wordLang.Seq
                  (wordLang.Seq
                     (wordLang.Assign 2 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 31), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                     (wordLang.Seq (wordLang.Assign 3 (wordLang.Load (wordLang.Var 2))) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 3))))
                  (wordLang.Seq
                     (wordLang.Seq (wordLang.Assign 4 (wordLang.Lookup (stackLang.Temp 0)))
                        (wordLang.Seq
                           (wordLang.Assign 5
                              (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 29), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                           (wordLang.Store (wordLang.Var 5) 4))) (wordLang.Seq wordLang.Skip (wordLang.Call none (some (n + 10)) [0] none))))))) (wordLang.Return 0 [0])),
   (n + 8,1,
    wordLang.Seq
      (wordLang.Seq (wordLang.Assign 10 (wordLang.Lookup (stackLang.Temp 7)))
         (wordLang.If asm.Equal 10 (asm.Imm 0)
            (wordLang.Seq (wordLang.Seq (wordLang.Assign 1 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 10), wordLang.Lookup (stackLang.Temp 9)])) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 1)))
               (wordLang.Seq wordLang.Skip wordLang.Skip))
            (wordLang.Seq (wordLang.Seq (wordLang.Assign 2 (wordLang.Op asm.Sub [wordLang.Lookup (stackLang.Temp 7), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 7) (wordLang.Var 2)))
               (wordLang.Seq
                  (wordLang.Seq
                     (wordLang.Assign 3 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 31), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 12)) (if bits = 32 then 2 else 3)]))
                     (wordLang.Seq (wordLang.Assign 4 (wordLang.Load (wordLang.Var 3))) (wordLang.Set (stackLang.Temp 8) (wordLang.Var 4))))
                  (wordLang.Seq (wordLang.Seq (wordLang.Assign 5 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 12), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 12) (wordLang.Var 5)))
                     (wordLang.Seq (wordLang.Seq (wordLang.Assign 6 (wordLang.Const 0)) (wordLang.Set (stackLang.Temp 11) (wordLang.Var 6)))
                        (wordLang.Seq (wordLang.Seq (wordLang.Assign 7 (wordLang.Lookup (stackLang.Temp 11))) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 7)))
                           (wordLang.Seq (wordLang.Call (some ([8],((sptree.insert 0 () HOL.spt.LN),HOL.spt.LN),wordLang.Skip,n + 8,2)) (some (n + 9)) [] none)
                              (wordLang.Seq
                                 (wordLang.Seq (wordLang.Assign 9 (wordLang.Op asm.Sub [wordLang.Lookup (stackLang.Temp 10), wordLang.Lookup (stackLang.Temp 9)])) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 9)))
                                 (wordLang.Seq wordLang.Skip (wordLang.Call none (some (n + 8)) [0] none))))))))))) (wordLang.Return 0 [0])),
   (n + 9,1,
    wordLang.Seq
      (wordLang.Seq (wordLang.Assign 38 (wordLang.Lookup (stackLang.Temp 9)))
         (wordLang.Seq (wordLang.Assign 39 (wordLang.Lookup (stackLang.Temp 11)))
            (wordLang.If asm.Equal 38 (asm.Reg 39)
               (wordLang.Seq
                  (wordLang.Seq (wordLang.Assign 1 (wordLang.Lookup (stackLang.Temp 1)))
                     (wordLang.Seq
                        (wordLang.Assign 2
                           (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 29), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                        (wordLang.Store (wordLang.Var 2) 1)))
                  (wordLang.Seq (wordLang.Seq (wordLang.Assign 3 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 10), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 3))) (wordLang.Seq wordLang.Skip wordLang.Skip)))
               (wordLang.Seq
                  (wordLang.Seq
                     (wordLang.Assign 4 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 29), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                     (wordLang.Seq (wordLang.Assign 5 (wordLang.Load (wordLang.Var 4))) (wordLang.Set (stackLang.Temp 3) (wordLang.Var 5))))
                  (wordLang.Seq
                     (wordLang.Seq
                        (wordLang.Assign 6
                           (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 30), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 11)) (if bits = 32 then 2 else 3)]))
                        (wordLang.Seq (wordLang.Assign 7 (wordLang.Load (wordLang.Var 6))) (wordLang.Set (stackLang.Temp 2) (wordLang.Var 7))))
                     (wordLang.Seq (wordLang.Seq (wordLang.Assign 8 (wordLang.Lookup (stackLang.Temp 8))) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 8)))
                        (wordLang.Seq
                           (wordLang.Seq
                              (wordLang.Seq (wordLang.Assign 12 (wordLang.Lookup (stackLang.Temp 2)))
                                 (wordLang.Seq (wordLang.Assign 11 (wordLang.Lookup (stackLang.Temp 0)))
                                    (wordLang.Seq (wordLang.Inst (asm.Arith (asm.LongMul 9 10 11 12)))
                                       (wordLang.Seq (wordLang.Set (stackLang.Temp 2) (wordLang.Var 9)) (wordLang.Set (stackLang.Temp 0) (wordLang.Var 10))))))
                              (wordLang.Seq
                                 (wordLang.Seq (wordLang.Assign 17 (wordLang.Const 0))
                                    (wordLang.Seq (wordLang.Assign 16 (wordLang.Lookup (stackLang.Temp 1)))
                                       (wordLang.Seq (wordLang.Assign 15 (wordLang.Lookup (stackLang.Temp 0)))
                                          (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 14 15 16 17)))
                                             (wordLang.Seq (wordLang.Set (stackLang.Temp 0) (wordLang.Var 14)) (wordLang.Set (stackLang.Temp 4) (wordLang.Var 17)))))))
                                 (wordLang.Seq
                                    (wordLang.Seq (wordLang.Assign 22 (wordLang.Lookup (stackLang.Temp 4)))
                                       (wordLang.Seq (wordLang.Assign 21 (wordLang.Const 0))
                                          (wordLang.Seq (wordLang.Assign 20 (wordLang.Lookup (stackLang.Temp 2)))
                                             (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 19 20 21 22)))
                                                (wordLang.Seq (wordLang.Set (stackLang.Temp 2) (wordLang.Var 19)) (wordLang.Set (stackLang.Temp 4) (wordLang.Var 22)))))))
                                    (wordLang.Seq
                                       (wordLang.Seq (wordLang.Assign 27 (wordLang.Const 0))
                                          (wordLang.Seq (wordLang.Assign 26 (wordLang.Lookup (stackLang.Temp 3)))
                                             (wordLang.Seq (wordLang.Assign 25 (wordLang.Lookup (stackLang.Temp 0)))
                                                (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 24 25 26 27)))
                                                   (wordLang.Seq (wordLang.Set (stackLang.Temp 0) (wordLang.Var 24)) (wordLang.Set (stackLang.Temp 4) (wordLang.Var 27)))))))
                                       (wordLang.Seq
                                          (wordLang.Seq (wordLang.Assign 32 (wordLang.Lookup (stackLang.Temp 4)))
                                             (wordLang.Seq (wordLang.Assign 31 (wordLang.Const 0))
                                                (wordLang.Seq (wordLang.Assign 30 (wordLang.Lookup (stackLang.Temp 2)))
                                                   (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 29 30 31 32)))
                                                      (wordLang.Seq (wordLang.Set (stackLang.Temp 2) (wordLang.Var 29)) (wordLang.Set (stackLang.Temp 4) (wordLang.Var 32)))))))
                                          (wordLang.Seq wordLang.Skip wordLang.Skip))))))
                           (wordLang.Seq
                              (wordLang.Seq (wordLang.Assign 33 (wordLang.Lookup (stackLang.Temp 0)))
                                 (wordLang.Seq
                                    (wordLang.Assign 34
                                       (wordLang.Op asm.Add
                                          [wordLang.Lookup (stackLang.Temp 29),
                                           wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                                    (wordLang.Store (wordLang.Var 34) 33)))
                              (wordLang.Seq (wordLang.Seq (wordLang.Assign 35 (wordLang.Lookup (stackLang.Temp 2))) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 35)))
                                 (wordLang.Seq (wordLang.Seq (wordLang.Assign 36 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 10), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 36)))
                                    (wordLang.Seq
                                       (wordLang.Seq (wordLang.Assign 37 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 11), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 11) (wordLang.Var 37)))
                                       (wordLang.Seq wordLang.Skip (wordLang.Call none (some (n + 9)) [0] none))))))))))))) (wordLang.Return 0 [0])),
   (n + 7,1,
    wordLang.Seq
      (wordLang.Seq (wordLang.Assign 4 (wordLang.Lookup (stackLang.Temp 10)))
         (wordLang.If asm.Equal 4 (asm.Imm 0) (wordLang.Seq wordLang.Skip wordLang.Skip)
            (wordLang.Seq (wordLang.Seq (wordLang.Assign 1 (wordLang.Op asm.Sub [wordLang.Lookup (stackLang.Temp 10), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 1)))
               (wordLang.Seq
                  (wordLang.Seq (wordLang.Assign 2 (wordLang.Lookup (stackLang.Temp 0)))
                     (wordLang.Seq
                        (wordLang.Assign 3
                           (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 29), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                        (wordLang.Store (wordLang.Var 3) 2))) (wordLang.Call none (some (n + 7)) [0] none))))) (wordLang.Return 0 [0])),
   (n + 6,1,
    wordLang.Seq
      (wordLang.Seq (wordLang.Assign 6 (wordLang.Lookup (stackLang.Temp 10)))
         (wordLang.If asm.Equal 6 (asm.Imm 0) wordLang.Skip
            (wordLang.Seq (wordLang.Seq (wordLang.Assign 1 (wordLang.Op asm.Sub [wordLang.Lookup (stackLang.Temp 10), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 1)))
               (wordLang.Seq
                  (wordLang.Seq
                     (wordLang.Assign 2 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 29), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                     (wordLang.Seq (wordLang.Assign 3 (wordLang.Load (wordLang.Var 2))) (wordLang.Set (stackLang.Temp 8) (wordLang.Var 3))))
                  (wordLang.Seq (wordLang.Assign 5 (wordLang.Lookup (stackLang.Temp 8)))
                     (wordLang.If asm.Equal 5 (asm.Imm 0) (wordLang.Call none (some (n + 6)) [0] none)
                        (wordLang.Seq (wordLang.Seq (wordLang.Assign 4 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 10), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 4))) wordLang.Skip)))))))
      (wordLang.Return 0 [0])),
   (n + 5,1,
    wordLang.Seq
      (wordLang.Seq (wordLang.Assign 13 (wordLang.Lookup (stackLang.Temp 1)))
         (wordLang.If asm.Equal 13 (asm.Imm 1) (wordLang.Seq (wordLang.Seq (wordLang.Assign 1 (wordLang.Const 0)) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 1))) wordLang.Skip)
            (wordLang.Seq (wordLang.Seq (wordLang.Assign 2 (wordLang.Op asm.Sub [wordLang.Lookup (stackLang.Temp 1), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 2)))
               (wordLang.Seq
                  (wordLang.Seq
                     (wordLang.Assign 3 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 31), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                     (wordLang.Seq (wordLang.Assign 4 (wordLang.Load (wordLang.Var 3))) (wordLang.Set (stackLang.Temp 8) (wordLang.Var 4))))
                  (wordLang.Seq
                     (wordLang.Seq (wordLang.Assign 9 (wordLang.Lookup (stackLang.Temp 3)))
                        (wordLang.Seq (wordLang.Assign 8 (wordLang.Lookup (stackLang.Temp 9)))
                           (wordLang.Seq (wordLang.Assign 8 (wordLang.Op asm.Xor [wordLang.Var 8, wordLang.Const (-1)]))
                              (wordLang.Seq (wordLang.Assign 7 (wordLang.Lookup (stackLang.Temp 8)))
                                 (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 6 7 8 9)))
                                    (wordLang.Seq (wordLang.Set (stackLang.Temp 8) (wordLang.Var 6)) (wordLang.Set (stackLang.Temp 3) (wordLang.Var 9))))))))
                     (wordLang.Seq
                        (wordLang.Seq (wordLang.Assign 10 (wordLang.Lookup (stackLang.Temp 8)))
                           (wordLang.Seq
                              (wordLang.Assign 11
                                 (wordLang.Op asm.Add
                                    [wordLang.Lookup (stackLang.Temp 29), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                              (wordLang.Store (wordLang.Var 11) 10)))
                        (wordLang.Seq (wordLang.Seq (wordLang.Assign 12 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 10), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 12)))
                           (wordLang.Call none (some (n + 5)) [0] none)))))))) (wordLang.Return 0 [0])),
   (n + 4,1,
    wordLang.Seq
      (wordLang.Seq (wordLang.Assign 15 (wordLang.Lookup (stackLang.Temp 1)))
         (wordLang.If asm.Equal 15 (asm.Imm 1) (wordLang.Seq (wordLang.Seq (wordLang.Assign 1 (wordLang.Const 0)) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 1))) wordLang.Skip)
            (wordLang.Seq (wordLang.Seq (wordLang.Assign 2 (wordLang.Op asm.Sub [wordLang.Lookup (stackLang.Temp 1), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 2)))
               (wordLang.Seq
                  (wordLang.Seq
                     (wordLang.Assign 3 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 31), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                     (wordLang.Seq (wordLang.Assign 4 (wordLang.Load (wordLang.Var 3))) (wordLang.Set (stackLang.Temp 8) (wordLang.Var 4))))
                  (wordLang.Seq
                     (wordLang.Seq
                        (wordLang.Assign 5
                           (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 30), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                        (wordLang.Seq (wordLang.Assign 6 (wordLang.Load (wordLang.Var 5))) (wordLang.Set (stackLang.Temp 9) (wordLang.Var 6))))
                     (wordLang.Seq
                        (wordLang.Seq (wordLang.Assign 11 (wordLang.Lookup (stackLang.Temp 3)))
                           (wordLang.Seq (wordLang.Assign 10 (wordLang.Lookup (stackLang.Temp 9)))
                              (wordLang.Seq (wordLang.Assign 10 (wordLang.Op asm.Xor [wordLang.Var 10, wordLang.Const (-1)]))
                                 (wordLang.Seq (wordLang.Assign 9 (wordLang.Lookup (stackLang.Temp 8)))
                                    (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 8 9 10 11)))
                                       (wordLang.Seq (wordLang.Set (stackLang.Temp 8) (wordLang.Var 8)) (wordLang.Set (stackLang.Temp 3) (wordLang.Var 11))))))))
                        (wordLang.Seq
                           (wordLang.Seq (wordLang.Assign 12 (wordLang.Lookup (stackLang.Temp 8)))
                              (wordLang.Seq
                                 (wordLang.Assign 13
                                    (wordLang.Op asm.Add
                                       [wordLang.Lookup (stackLang.Temp 29), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                                 (wordLang.Store (wordLang.Var 13) 12)))
                           (wordLang.Seq (wordLang.Seq (wordLang.Assign 14 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 10), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 14)))
                              (wordLang.Call none (some (n + 4)) [0] none))))))))) (wordLang.Return 0 [0])),
   (n + 3,1,
    wordLang.Seq
      (wordLang.Seq (wordLang.Assign 12 (wordLang.Lookup (stackLang.Temp 10)))
         (wordLang.If asm.Equal 12 (asm.Imm 0) (wordLang.Seq wordLang.Skip wordLang.Skip)
            (wordLang.Seq (wordLang.Seq (wordLang.Assign 1 (wordLang.Op asm.Sub [wordLang.Lookup (stackLang.Temp 10), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 1)))
               (wordLang.Seq
                  (wordLang.Seq
                     (wordLang.Assign 2 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 31), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                     (wordLang.Seq (wordLang.Assign 3 (wordLang.Load (wordLang.Var 2))) (wordLang.Set (stackLang.Temp 8) (wordLang.Var 3))))
                  (wordLang.Seq
                     (wordLang.Seq
                        (wordLang.Assign 4
                           (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 30), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                        (wordLang.Seq (wordLang.Assign 5 (wordLang.Load (wordLang.Var 4))) (wordLang.Set (stackLang.Temp 9) (wordLang.Var 5))))
                     (wordLang.Seq (wordLang.Assign 10 (wordLang.Lookup (stackLang.Temp 8)))
                        (wordLang.Seq (wordLang.Assign 11 (wordLang.Lookup (stackLang.Temp 9)))
                           (wordLang.If asm.Equal 10 (asm.Reg 11) (wordLang.Seq wordLang.Skip (wordLang.Call none (some (n + 3)) [0] none))
                              (wordLang.Seq (wordLang.Assign 8 (wordLang.Lookup (stackLang.Temp 8)))
                                 (wordLang.Seq (wordLang.Assign 9 (wordLang.Lookup (stackLang.Temp 9)))
                                    (wordLang.If asm.Lower 8 (asm.Reg 9)
                                       (wordLang.Seq (wordLang.Seq (wordLang.Assign 6 (wordLang.Const 1)) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 6))) (wordLang.Seq wordLang.Skip wordLang.Skip))
                                       (wordLang.Seq (wordLang.Seq (wordLang.Assign 7 (wordLang.Const 2)) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 7))) (wordLang.Seq wordLang.Skip wordLang.Skip)))))))))))))
      (wordLang.Return 0 [0])),
   (n + 2,1,
    wordLang.Seq
      (wordLang.Seq (wordLang.Assign 13 (wordLang.Lookup (stackLang.Temp 1)))
         (wordLang.If asm.Equal 13 (asm.Imm 1) (wordLang.Seq (wordLang.Seq (wordLang.Assign 1 (wordLang.Const 0)) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 1))) wordLang.Skip)
            (wordLang.Seq (wordLang.Seq (wordLang.Assign 2 (wordLang.Op asm.Sub [wordLang.Lookup (stackLang.Temp 1), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 2)))
               (wordLang.Seq
                  (wordLang.Seq
                     (wordLang.Assign 3 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 31), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                     (wordLang.Seq (wordLang.Assign 4 (wordLang.Load (wordLang.Var 3))) (wordLang.Set (stackLang.Temp 8) (wordLang.Var 4))))
                  (wordLang.Seq
                     (wordLang.Seq (wordLang.Assign 9 (wordLang.Lookup (stackLang.Temp 3)))
                        (wordLang.Seq (wordLang.Assign 8 (wordLang.Lookup (stackLang.Temp 9)))
                           (wordLang.Seq (wordLang.Assign 7 (wordLang.Lookup (stackLang.Temp 8)))
                              (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 6 7 8 9)))
                                 (wordLang.Seq (wordLang.Set (stackLang.Temp 8) (wordLang.Var 6)) (wordLang.Set (stackLang.Temp 3) (wordLang.Var 9)))))))
                     (wordLang.Seq
                        (wordLang.Seq (wordLang.Assign 10 (wordLang.Lookup (stackLang.Temp 8)))
                           (wordLang.Seq
                              (wordLang.Assign 11
                                 (wordLang.Op asm.Add
                                    [wordLang.Lookup (stackLang.Temp 29), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                              (wordLang.Store (wordLang.Var 11) 10)))
                        (wordLang.Seq (wordLang.Seq (wordLang.Assign 12 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 10), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 12)))
                           (wordLang.Call none (some (n + 2)) [0] none)))))))) (wordLang.Return 0 [0])),
   (n + 1,1,
    wordLang.Seq
      (wordLang.Seq (wordLang.Assign 15 (wordLang.Lookup (stackLang.Temp 1)))
         (wordLang.If asm.Equal 15 (asm.Imm 1) (wordLang.Seq (wordLang.Seq (wordLang.Assign 1 (wordLang.Const 0)) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 1))) wordLang.Skip)
            (wordLang.Seq (wordLang.Seq (wordLang.Assign 2 (wordLang.Op asm.Sub [wordLang.Lookup (stackLang.Temp 1), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 1) (wordLang.Var 2)))
               (wordLang.Seq
                  (wordLang.Seq
                     (wordLang.Assign 3 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 31), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                     (wordLang.Seq (wordLang.Assign 4 (wordLang.Load (wordLang.Var 3))) (wordLang.Set (stackLang.Temp 8) (wordLang.Var 4))))
                  (wordLang.Seq
                     (wordLang.Seq
                        (wordLang.Assign 5
                           (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 30), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                        (wordLang.Seq (wordLang.Assign 6 (wordLang.Load (wordLang.Var 5))) (wordLang.Set (stackLang.Temp 9) (wordLang.Var 6))))
                     (wordLang.Seq
                        (wordLang.Seq (wordLang.Assign 11 (wordLang.Lookup (stackLang.Temp 3)))
                           (wordLang.Seq (wordLang.Assign 10 (wordLang.Lookup (stackLang.Temp 9)))
                              (wordLang.Seq (wordLang.Assign 9 (wordLang.Lookup (stackLang.Temp 8)))
                                 (wordLang.Seq (wordLang.Inst (asm.Arith (asm.AddCarry 8 9 10 11)))
                                    (wordLang.Seq (wordLang.Set (stackLang.Temp 8) (wordLang.Var 8)) (wordLang.Set (stackLang.Temp 3) (wordLang.Var 11)))))))
                        (wordLang.Seq
                           (wordLang.Seq (wordLang.Assign 12 (wordLang.Lookup (stackLang.Temp 8)))
                              (wordLang.Seq
                                 (wordLang.Assign 13
                                    (wordLang.Op asm.Add
                                       [wordLang.Lookup (stackLang.Temp 29), wordLang.ShiftN ast.Lsl (wordLang.Lookup (stackLang.Temp 10)) (if bits = 32 then 2 else 3)]))
                                 (wordLang.Store (wordLang.Var 13) 12)))
                           (wordLang.Seq (wordLang.Seq (wordLang.Assign 14 (wordLang.Op asm.Add [wordLang.Lookup (stackLang.Temp 10), wordLang.Const 1])) (wordLang.Set (stackLang.Temp 10) (wordLang.Var 14)))
                              (wordLang.Call none (some (n + 1)) [0] none))))))))) (wordLang.Return 0 [0]))] := by
  apply Aux.M12PartH.stubs3_sound
  with_unfolding_all rfl
end word_bignum
