import CakeML.Compiler.Backend.StackLang

open Classical
noncomputable section
namespace wordLang
open HOL backend_common
open asm (inst reg_imm binop cmp memop addr binop_size cmp_size reg_imm_size memop_size inst_size)
open stackLang (store_name store_name_size)

/- HOL4: Type shift = ``:ast$shift`` -/
abbrev shift := ast.shift

/- HOL4:
  exp = Const int
      | Var num
      | Lookup store_name
      | Load exp
      | Op binop (exp list)
      | Shift shift exp exp
-/
inductive exp where
  | Const : Int → exp
  | Var : Nat → exp
  | Lookup : store_name → exp
  | Load : exp → exp
  | Op : binop → List exp → exp
  | Shift : shift → exp → exp → exp
  deriving Inhabited
export exp (Const Var Lookup Load Op Shift)

/- HOL4: exp_CONS is the datatype representation constructor for exp -/
def exp_CONS : Int ⊕ Nat ⊕ store_name ⊕ exp ⊕
    (binop × List exp) ⊕ (shift × exp × exp) → exp :=
  fun x => match x with
    | .inl a => .Const a
    | .inr x => match x with
      | .inl a => .Var a
      | .inr x => match x with
        | .inl a => .Lookup a
        | .inr x => match x with
          | .inl a => .Load a
          | .inr x => match x with
            | .inl p => .Op p.1 p.2
            | .inr p => .Shift p.1 p.2.1 p.2.2

/- HOL4: Overload ShiftN = “λsh e n. Shift sh e (Const (& n))” -/
abbrev ShiftN (sh : shift) (e : exp) (n : Nat) := Shift sh e (Const (Int.ofNat n))

/- HOL4: Type cutsets = “:num_set # num_set” -/
abbrev cutsets := HOL.num_set × HOL.num_set

/- HOL4:
  prog = Skip
       | Move num ((num # num) list)
       | Inst inst
       | Assign num exp
       | Get num store_name
       | Set store_name exp
       | Store exp num
       | MustTerminate wordLang$prog
       | Call ((num list # cutsets # wordLang$prog # num # num) option)
              (num option) (num list) ((num # wordLang$prog # num # num) option)
       | Seq wordLang$prog wordLang$prog
       | If cmp num reg_imm wordLang$prog wordLang$prog
       | Loop num_set wordLang$prog num_set
       | Alloc num cutsets
       | StoreConsts num num num num ((bool # int) list)
       | Raise num
       | Return num (num list)
       | Break num
       | Continue num
       | Tick
       | OpCurrHeap binop num num
       | LocValue num num
       | Install num num num num num cutsets
       | DataBufferWrite num num
       | FFI mlstring num num num num cutsets
       | ShareInst memop num exp
       | PtrEq num num num int int
-/
inductive prog where
  | Skip
  | Move : Nat → List (Nat × Nat) → prog
  | Inst : inst → prog
  | Assign : Nat → exp → prog
  | Get : Nat → store_name → prog
  | Set : store_name → exp → prog
  | Store : exp → Nat → prog
  | MustTerminate : prog → prog
  | Call : Option (List Nat × cutsets × prog × Nat × Nat) → Option Nat → List Nat →
      Option (Nat × prog × Nat × Nat) → prog
  | Seq : prog → prog → prog
  | If : cmp → Nat → reg_imm → prog → prog → prog
  | Loop : HOL.num_set → prog → HOL.num_set → prog
  | Alloc : Nat → cutsets → prog
  | StoreConsts : Nat → Nat → Nat → Nat → List (Prop × Int) → prog
  | Raise : Nat → prog
  | Return : Nat → List Nat → prog
  | Break : Nat → prog
  | Continue : Nat → prog
  | Tick
  | OpCurrHeap : binop → Nat → Nat → prog
  | LocValue : Nat → Nat → prog
  | Install : Nat → Nat → Nat → Nat → Nat → cutsets → prog
  | DataBufferWrite : Nat → Nat → prog
  | FFI : mlstring.mlstring → Nat → Nat → Nat → Nat → cutsets → prog
  | ShareInst : memop → Nat → exp → prog
  | PtrEq : Nat → Nat → Nat → Int → Int → prog
  deriving Inhabited
export prog (Skip Move Inst Assign Get Set Store MustTerminate Call Seq If Loop Alloc StoreConsts
  Raise Return Break Continue Tick OpCurrHeap LocValue Install DataBufferWrite FFI ShareInst PtrEq)

/- HOL4: raise_stub_location = word_num_stubs - 2 -/
def raise_stub_location : Nat := word_num_stubs - 2
/- HOL4: store_consts_stub_location = word_num_stubs - 1 -/
def store_consts_stub_location : Nat := word_num_stubs - 1

/- HOL4:
  (every_var_exp P (Var num) = P num) ∧
  (every_var_exp P (Load exp) = every_var_exp P exp) ∧
  (every_var_exp P (Op wop ls) = EVERY (every_var_exp P) ls) ∧
  (every_var_exp P (Shift sh e1 e2) = (every_var_exp P e1 ∧ every_var_exp P e2)) ∧
  (every_var_exp P expr = T)
-/
def every_var_exp (P : Nat → Prop) : exp → Prop
  | .Var n => P n
  | .Load e => every_var_exp P e
  | .Op _ es => ∀ e ∈ es, every_var_exp P e
  | .Shift _ e f => every_var_exp P e ∧ every_var_exp P f
  | _ => True

/- HOL4: (every_var_imm P (Reg r) = P r) ∧ (every_var_imm P _ = T) -/
def every_var_imm (P : Nat → Prop) : reg_imm → Prop
  | .Reg r => P r
  | _ => True

/- HOL4:
  (every_var_inst (bits:num) P (Const reg w) = P reg) ∧
  (every_var_inst bits P (Arith (Binop bop r1 r2 ri)) = (P r1 ∧ P r2 ∧ every_var_imm P ri)) ∧
  (every_var_inst bits P (Arith (Shift shift r1 r2 ri)) = (P r1 ∧ P r2 ∧ every_var_imm P ri)) ∧
  (every_var_inst bits P (Arith (Div r1 r2 r3)) = (P r1 ∧ P r2 ∧ P r3)) ∧
  (every_var_inst bits P (Arith (AddCarry r1 r2 r3 r4)) = (P r1 ∧ P r2 ∧ P r3 ∧ P r4)) ∧
  (every_var_inst bits P (Arith (AddOverflow r1 r2 r3 r4)) = (P r1 ∧ P r2 ∧ P r3 ∧ P r4)) ∧
  (every_var_inst bits P (Arith (SubOverflow r1 r2 r3 r4)) = (P r1 ∧ P r2 ∧ P r3 ∧ P r4)) ∧
  (every_var_inst bits P (Arith (LongMul r1 r2 r3 r4)) = (P r1 ∧ P r2 ∧ P r3 ∧ P r4)) ∧
  (every_var_inst bits P (Arith (LongDiv r1 r2 r3 r4 r5)) = (P r1 ∧ P r2 ∧ P r3 ∧ P r4 ∧ P r5)) ∧
  (every_var_inst bits P (Arith (IMul rd ra rb ro)) = (P rd ∧ P ra ∧ P rb ∧ P ro)) ∧
  (every_var_inst bits P (Arith (IDiv rq rr ra rb)) = (P rq ∧ P rr ∧ P ra ∧ P rb)) ∧
  (every_var_inst bits P (Mem Load r (Addr a w)) = (P r ∧ P a)) ∧
  (every_var_inst bits P (Mem Store r (Addr a w)) = (P r ∧ P a)) ∧
  (every_var_inst bits P (Mem Load32 r (Addr a w)) = (P r ∧ P a)) ∧
  (every_var_inst bits P (Mem Store32 r (Addr a w)) = (P r ∧ P a)) ∧
  (every_var_inst bits P (Mem Load8 r (Addr a w)) = (P r ∧ P a)) ∧
  (every_var_inst bits P (Mem Store8 r (Addr a w)) = (P r ∧ P a)) ∧
  (every_var_inst bits P (FP (FPLess r d1 d2)) = P r) ∧
  (every_var_inst bits P (FP (FPLessEqual r d1 d2)) = P r) ∧
  (every_var_inst bits P (FP (FPEqual r d1 d2)) = P r) ∧
  (every_var_inst bits P (FP (FPMovToReg r1 r2 d):inst) = if bits = 64 then P r1 else (P r1 ∧ P r2)) ∧
  (every_var_inst bits P (FP (FPMovFromReg d r1 r2)) = if bits = 64 then P r1 else (P r1 ∧ P r2)) ∧
  (every_var_inst bits P inst = T)
-/
def every_var_inst (bits : Nat) (P : Nat → Prop) : inst → Prop
  | .Const r _ => P r
  | .Arith (.Binop _ a b i) | .Arith (.Shift _ a b i) => P a ∧ P b ∧ every_var_imm P i
  | .Arith (.Div a b c) => P a ∧ P b ∧ P c
  | .Arith (.AddCarry a b c d) | .Arith (.AddOverflow a b c d)
  | .Arith (.SubOverflow a b c d) | .Arith (.LongMul a b c d)
  | .Arith (.IMul a b c d) | .Arith (.IDiv a b c d) => P a ∧ P b ∧ P c ∧ P d
  | .Arith (.LongDiv a b c d e) => P a ∧ P b ∧ P c ∧ P d ∧ P e
  | .Mem .Load r (.Addr a _) | .Mem .Store r (.Addr a _)
  | .Mem .Load32 r (.Addr a _) | .Mem .Store32 r (.Addr a _)
  | .Mem .Load8 r (.Addr a _) | .Mem .Store8 r (.Addr a _) => P r ∧ P a
  | .FP (.FPLess r _ _) | .FP (.FPLessEqual r _ _) | .FP (.FPEqual r _ _) => P r
  | .FP (.FPMovToReg r s _) | .FP (.FPMovFromReg _ r s) => if bits = 64 then P r else P r ∧ P s
  | _ => True

/- HOL4:
  every_name P (t:cutsets) ⇔
  EVERY P (MAP FST (toAList (FST t))) ∧ EVERY P (MAP FST (toAList (SND t)))
-/
def every_name (P : Nat → Prop) (t : cutsets) : Prop :=
  EVERY P (MAP Prod.fst (sptree.toAList t.1)) ∧ EVERY P (MAP Prod.fst (sptree.toAList t.2))

/- HOL4:
  (every_var bits P (Skip:prog) ⇔ T) ∧
  (every_var bits P (Move pri ls) = (EVERY P (MAP FST ls) ∧ EVERY P (MAP SND ls))) ∧
  (every_var bits P (Inst i) = every_var_inst (bits) P i) ∧
  (every_var bits P (Assign num exp) = (P num ∧ every_var_exp P exp)) ∧
  (every_var bits P (Get num store) = P num) ∧
  (every_var bits P (Store exp num) = (P num ∧ every_var_exp P exp)) ∧
  (every_var bits P (LocValue r _) = P r) ∧
  (every_var bits P (Install r1 r2 r3 r4 r5 names) =
    (P r1 ∧ P r2 ∧ P r3 ∧ P r4 ∧ P r5 ∧ every_name P names)) ∧
  (every_var bits P (DataBufferWrite r1 r2) = (P r1 ∧ P r2)) ∧
  (every_var bits P (FFI ffi_index cptr clen ptr len names) =
    (P cptr ∧ P clen ∧ P ptr ∧ P len ∧ every_name P names)) ∧
  (every_var bits P (MustTerminate s1) = every_var bits P s1) ∧
  (every_var bits P (Call ret dest args h) =
    ((EVERY P args) ∧
    (case ret of NONE => T | SOME (v,cutset,ret_handler,l1,l2) =>
      (EVERY P v ∧ every_name P cutset ∧ every_var bits P ret_handler ∧
      (case h of NONE => T | SOME (v,prog,l1,l2) => (P v ∧ every_var bits P prog)))))) ∧
  (every_var bits P (Seq s1 s2) = (every_var bits P s1 ∧ every_var bits P s2)) ∧
  (every_var bits P (If cmp r1 ri e2 e3) =
    (P r1 ∧ every_var_imm P ri ∧ every_var bits P e2 ∧ every_var bits P e3)) ∧
  (every_var bits P (Alloc num numset) = (P num ∧ every_name P numset)) ∧
  (every_var bits P (StoreConsts a b c d ws) = (P a ∧ P b ∧ P c ∧ P d)) ∧
  (every_var bits P (Raise num) = P num) ∧
  (every_var bits P (Return num1 ns) = (P num1 ∧ EVERY P ns)) ∧
  (every_var bits P (OpCurrHeap _ num1 num2) = (P num1 ∧ P num2)) ∧
  (every_var bits P Tick = T) ∧
  (every_var bits P (Set n exp) = every_var_exp P exp) ∧
  (every_var bits P (ShareInst op num exp) = (P num /\ every_var_exp P exp)) /\
  (every_var bits P (wordLang$Loop names body exit_names) =
    (EVERY P (MAP FST (toAList names)) ∧ every_var bits P body ∧
     EVERY P (MAP FST (toAList exit_names)))) ∧
  (every_var bits P (PtrEq dst v1 v2 t f) = (P dst ∧ P v1 ∧ P v2)) ∧
  (every_var bits P p = T)
-/
def every_var (bits : Nat) (P : Nat → Prop) : prog → Prop
  | .Move _ ls => EVERY P (MAP Prod.fst ls) ∧ EVERY P (MAP Prod.snd ls)
  | .Inst i => every_var_inst bits P i
  | .Assign n e | .Store e n | .ShareInst _ n e => P n ∧ every_var_exp P e
  | .Get n _ | .LocValue n _ | .Raise n => P n
  | .Set _ e => every_var_exp P e
  | .Install a b c d e ns => P a ∧ P b ∧ P c ∧ P d ∧ P e ∧ every_name P ns
  | .DataBufferWrite a b | .OpCurrHeap _ a b => P a ∧ P b
  | .FFI _ a b c d ns => P a ∧ P b ∧ P c ∧ P d ∧ every_name P ns
  | .MustTerminate p => every_var bits P p
  | .Call r _ args h => EVERY P args ∧
      match r with
      | none => True
      | some (vs, ns, p, _, _) => EVERY P vs ∧ every_name P ns ∧ every_var bits P p ∧
          match h with
          | none => True
          | some (v, q, _, _) => P v ∧ every_var bits P q
  | .Seq p q => every_var bits P p ∧ every_var bits P q
  | .If _ r i p q => P r ∧ every_var_imm P i ∧ every_var bits P p ∧ every_var bits P q
  | .Alloc n ns => P n ∧ every_name P ns
  | .StoreConsts a b c d _ => P a ∧ P b ∧ P c ∧ P d
  | .Return n ns => P n ∧ EVERY P ns
  | .Loop ns p es => EVERY P (MAP Prod.fst (sptree.toAList ns)) ∧ every_var bits P p ∧
      EVERY P (MAP Prod.fst (sptree.toAList es))
  | .PtrEq a b c _ _ => P a ∧ P b ∧ P c
  | _ => True

/- HOL4:
  (every_stack_var P (FFI ffi_index cptr clen ptr len names) = every_name P names) ∧
  (every_stack_var P (Install _ _ _ _ _ names) = every_name P names) ∧
  (every_stack_var P (Call ret dest args h) =
    (case ret of NONE => T | SOME (v,cutset,ret_handler,l1,l2) =>
      every_name P cutset ∧ every_stack_var P ret_handler ∧
    (case h of NONE => T | SOME (v,prog,l1,l2) => every_stack_var P prog))) ∧
  (every_stack_var P (Alloc num numset) = every_name P numset) ∧
  (every_stack_var P (MustTerminate s1) = every_stack_var P s1) ∧
  (every_stack_var P (Seq s1 s2) = (every_stack_var P s1 ∧ every_stack_var P s2)) ∧
  (every_stack_var P (If cmp r1 ri e2 e3) = (every_stack_var P e2 ∧ every_stack_var P e3)) ∧
  (every_stack_var P (wordLang$Loop names body exit_names) = every_stack_var P body) ∧
  (every_stack_var P p = T)
-/
def every_stack_var (P : Nat → Prop) : prog → Prop
  | .FFI _ _ _ _ _ ns | .Install _ _ _ _ _ ns | .Alloc _ ns => every_name P ns
  | .Call r _ _ h => match r with
      | none => True
      | some (_, ns, p, _, _) => every_name P ns ∧ every_stack_var P p ∧
          match h with
          | none => True
          | some (_, q, _, _) => every_stack_var P q
  | .MustTerminate p | .Loop _ p _ => every_stack_var P p
  | .Seq p q | .If _ _ _ p q => every_stack_var P p ∧ every_stack_var P q
  | _ => True

/- HOL4:
  (max_var_exp (Var num) = num) ∧
  (max_var_exp (Load exp) = max_var_exp exp) ∧
  (max_var_exp (Op wop ls) = MAX_LIST (MAP (max_var_exp) ls)) ∧
  (max_var_exp (Shift sh exp1 exp2) = MAX (max_var_exp exp1) (max_var_exp exp2)) ∧
  (max_var_exp exp = 0:num)
-/
mutual
def max_var_exp : exp → Nat
  | .Var n => n
  | .Load e => max_var_exp e
  | .Op _ es => Aux.max_var_exps es
  | .Shift _ e f => MAX (max_var_exp e) (max_var_exp f)
  | _ => 0
/- HOL4: MAX_LIST (MAP max_var_exp es) -/
def Aux.max_var_exps : List exp → Nat
  | [] => 0
  | e :: es => MAX (max_var_exp e) (Aux.max_var_exps es)
end

/- HOL4:
  (max_var_inst (bits:num) Skip = 0) ∧
  (max_var_inst bits (Const reg w) = reg) ∧
  (max_var_inst bits (Arith (Binop bop r1 r2 ri)) =
    case ri of Reg r => max3 r1 r2 r | _ => MAX r1 r2) ∧
  (max_var_inst bits (Arith (Shift shift r1 r2 n)) =
    case n of Reg r => max3 r1 r2 r | _ => MAX r1 r2) ∧
  (max_var_inst bits (Arith (Div r1 r2 r3)) = max3 r1 r2 r3) ∧
  (max_var_inst bits (Arith (AddCarry r1 r2 r3 r4)) = MAX (MAX r1 r2) (MAX r3 r4)) ∧
  (max_var_inst bits (Arith (AddOverflow r1 r2 r3 r4)) = MAX (MAX r1 r2) (MAX r3 r4)) ∧
  (max_var_inst bits (Arith (SubOverflow r1 r2 r3 r4)) = MAX (MAX r1 r2) (MAX r3 r4)) ∧
  (max_var_inst bits (Arith (LongMul r1 r2 r3 r4)) = MAX (MAX r1 r2) (MAX r3 r4)) ∧
  (max_var_inst bits (Arith (LongDiv r1 r2 r3 r4 r5)) = MAX (MAX (MAX r1 r2) (MAX r3 r4)) r5) ∧
  (max_var_inst bits (Arith (IMul rd ra rb ro)) = MAX (MAX rd ra) (MAX rb ro)) ∧
  (max_var_inst bits (Arith (IDiv rq rr ra rb)) = MAX (MAX rq rr) (MAX ra rb)) ∧
  (max_var_inst bits (Mem Load r (Addr a w)) = MAX a r) ∧
  (max_var_inst bits (Mem Store r (Addr a w)) = MAX a r) ∧
  (max_var_inst bits (Mem Load32 r (Addr a w)) = MAX a r) ∧
  (max_var_inst bits (Mem Store32 r (Addr a w)) = MAX a r) ∧
  (max_var_inst bits (Mem Load8 r (Addr a w)) = MAX a r) ∧
  (max_var_inst bits (Mem Store8 r (Addr a w)) = MAX a r) ∧
  (max_var_inst bits (FP (FPLess r d1 d2)) = r) ∧
  (max_var_inst bits (FP (FPLessEqual r d1 d2)) = r) ∧
  (max_var_inst bits (FP (FPEqual r d1 d2)) = r) ∧
  (max_var_inst bits (FP (FPMovToReg r1 r2 d):inst) = if bits = 64 then r1 else MAX r1 r2) ∧
  (max_var_inst bits (FP (FPMovFromReg d r1 r2)) = if bits = 64 then r1 else MAX r1 r2) ∧
  (max_var_inst bits _ = 0)
-/
def max_var_inst (bits : Nat) : inst → Nat
  | .Const r _ => r
  | .Arith (.Binop _ a b i) | .Arith (.Shift _ a b i) =>
      match i with | .Reg r => misc.max3 a b r | _ => MAX a b
  | .Arith (.Div a b c) => misc.max3 a b c
  | .Arith (.AddCarry a b c d) | .Arith (.AddOverflow a b c d)
  | .Arith (.SubOverflow a b c d) | .Arith (.LongMul a b c d)
  | .Arith (.IMul a b c d) | .Arith (.IDiv a b c d) => MAX (MAX a b) (MAX c d)
  | .Arith (.LongDiv a b c d e) => MAX (MAX (MAX a b) (MAX c d)) e
  | .Mem .Load r (.Addr a _) | .Mem .Store r (.Addr a _)
  | .Mem .Load32 r (.Addr a _) | .Mem .Store32 r (.Addr a _)
  | .Mem .Load8 r (.Addr a _) | .Mem .Store8 r (.Addr a _) => MAX a r
  | .FP (.FPLess r _ _) | .FP (.FPLessEqual r _ _) | .FP (.FPEqual r _ _) => r
  | .FP (.FPMovToReg r s _) | .FP (.FPMovFromReg _ r s) => if bits = 64 then r else MAX r s
  | _ => 0

/- HOL4:
  cutsets_max (c:cutsets) =
    MAX (MAX_LIST (MAP FST (toAList (FST c)))) (MAX_LIST (MAP FST (toAList (SND c))))
-/
def cutsets_max (c : cutsets) : Nat :=
  MAX (MAX_LIST (MAP Prod.fst (sptree.toAList c.1))) (MAX_LIST (MAP Prod.fst (sptree.toAList c.2)))

/- HOL4:
  (max_var bits (Skip:prog) = 0) ∧
  (max_var bits (Move pri ls) = MAX_LIST (MAP FST ls ++ MAP SND ls)) ∧
  (max_var bits (Inst i) = max_var_inst (bits) i) ∧
  (max_var bits (Assign num exp) = MAX num (max_var_exp exp)) ∧
  (max_var bits (Get num store) = num) ∧
  (max_var bits (Store exp num) = MAX num (max_var_exp exp)) ∧
  (max_var bits (Call ret dest args h) =
    let n = MAX_LIST args in case ret of NONE => n | SOME (v,cutset,ret_handler,l1,l2) =>
      let cutset_max = MAX n (cutsets_max cutset) in
      let ret_max = max3 (MAX_LIST v) cutset_max (max_var bits ret_handler) in
      (case h of NONE => ret_max | SOME (v,prog,l1,l2) => max3 v ret_max (max_var bits prog))) ∧
  (max_var bits (Seq s1 s2) = MAX (max_var bits s1) (max_var bits s2)) ∧
  (max_var bits (MustTerminate s1) = max_var bits s1) ∧
  (max_var bits (If cmp r1 ri e2 e3) =
    let r = case ri of Reg r => MAX r r1 | _ => r1 in max3 r (max_var bits e2) (max_var bits e3)) ∧
  (max_var bits (Alloc num numset) = MAX num (cutsets_max numset)) ∧
  (max_var bits (StoreConsts a b c d ws) = MAX_LIST [a;b;c;d]) ∧
  (max_var bits (Install r1 r2 r3 r4 r5 numset) = MAX_LIST [r1;r2;r3;r4;r5;cutsets_max numset]) ∧
  (max_var bits (DataBufferWrite r1 r2) = MAX r1 r2) ∧
  (max_var bits (FFI ffi_index ptr1 len1 ptr2 len2 numset) = MAX_LIST [ptr1;len1;ptr2;len2;cutsets_max numset]) ∧
  (max_var bits (Raise num) = num) ∧
  (max_var bits (OpCurrHeap _ num1 num2) = MAX num1 num2) ∧
  (max_var bits (Return num1 ns) = MAX_LIST (num1::ns)) ∧
  (max_var bits Tick = 0) ∧ (max_var bits (LocValue r l1) = r) ∧
  (max_var bits (Set n exp) = max_var_exp exp) ∧
  (max_var bits (ShareInst op num exp) = MAX num (max_var_exp exp)) /\
  (max_var bits (Loop names body exit_names) =
    max3 (MAX_LIST (MAP FST (toAList names))) (max_var bits body)
         (MAX_LIST (MAP FST (toAList exit_names)))) /\
  (max_var bits (PtrEq dst v1 v2 t f) = MAX_LIST [dst;v1;v2]) /\
  (max_var bits p = 0)
-/
def max_var (bits : Nat) : prog → Nat
  | .Move _ ls => MAX_LIST (MAP Prod.fst ls ++ MAP Prod.snd ls)
  | .Inst i => max_var_inst bits i
  | .Assign n e | .Store e n | .ShareInst _ n e => MAX n (max_var_exp e)
  | .Get n _ | .LocValue n _ | .Raise n => n
  | .Call r _ args h =>
      let n := MAX_LIST args
      match r with
      | none => n
      | some (vs, ns, p, _, _) =>
          let rm := misc.max3 (MAX_LIST vs) (MAX n (cutsets_max ns)) (max_var bits p)
          match h with | none => rm | some (v, q, _, _) => misc.max3 v rm (max_var bits q)
  | .Seq p q => MAX (max_var bits p) (max_var bits q)
  | .MustTerminate p => max_var bits p
  | .If _ r i p q =>
      let r := match i with | .Reg s => MAX s r | _ => r
      misc.max3 r (max_var bits p) (max_var bits q)
  | .Alloc n ns => MAX n (cutsets_max ns)
  | .StoreConsts a b c d _ => MAX_LIST [a,b,c,d]
  | .Install a b c d e ns => MAX_LIST [a,b,c,d,e,cutsets_max ns]
  | .DataBufferWrite a b | .OpCurrHeap _ a b => MAX a b
  | .FFI _ a b c d ns => MAX_LIST [a,b,c,d,cutsets_max ns]
  | .Return n ns => MAX_LIST (n :: ns)
  | .Set _ e => max_var_exp e
  | .Loop ns p es => misc.max3 (MAX_LIST (MAP Prod.fst (sptree.toAList ns))) (max_var bits p)
      (MAX_LIST (MAP Prod.fst (sptree.toAList es)))
  | .PtrEq a b c _ _ => MAX_LIST [a,b,c]
  | _ => 0

/- HOL4:
  (exp_to_addr (Var ad) = SOME $ Addr ad 0) /\
  (exp_to_addr (Op Add [Var ad;Const offset]) = SOME $ Addr ad offset) /\
  (exp_to_addr _ = NONE)
-/
def exp_to_addr : exp → Option addr
  | .Var ad => some (.Addr ad 0)
  | .Op .Add [.Var ad, .Const offset] => some (.Addr ad offset)
  | _ => none

/- HOL4:
  (∀a0. exp_size (Const a0) = 1) ∧ (∀a0. exp_size (Var a0) = 1 + a0) ∧
  (∀a0. exp_size (Lookup a0) = 1 + store_name_size a0) ∧
  (∀a0. exp_size (Load a0) = 1 + exp_size a0) ∧
  (∀a0 a1. exp_size (Op a0 a1) = 1 + (binop_size a0 + list_size exp_size a1)) ∧
  ∀a0 a1 a2. exp_size (Shift a0 a1 a2) = 1 + (shift_size a0 + (exp_size a1 + exp_size a2))
-/
mutual
def exp_size : exp → Nat
  | .Const _ => 1
  | .Var n => 1 + n
  | .Lookup s => 1 + store_name_size s
  | .Load e => 1 + exp_size e
  | .Op b es => 1 + (binop_size b + Aux.exp_list_size es)
  | .Shift sh e f => 1 + (ast.shift_size sh + (exp_size e + exp_size f))
/- HOL4: list_size exp_size es -/
def Aux.exp_list_size : List exp → Nat
  | [] => 0
  | e :: es => 1 + (exp_size e + Aux.exp_list_size es)
end

/- HOL4:
  prog_size Skip = 0 ∧
  (∀a0 a1. prog_size (Move a0 a1) = 1 + (a0 + list_size (pair_size (λx. x) (λx. x)) a1)) ∧
  (∀a0. prog_size (Inst a0) = 1 + inst_size a0) ∧
  (∀a0 a1. prog_size (Assign a0 a1) = 1 + (a0 + exp_size a1)) ∧
  (∀a0 a1. prog_size (Get a0 a1) = 1 + (a0 + store_name_size a1)) ∧
  (∀a0 a1. prog_size (Set a0 a1) = 1 + (store_name_size a0 + exp_size a1)) ∧
  (∀a0 a1. prog_size (Store a0 a1) = 1 + (exp_size a0 + a1)) ∧
  (∀a0. prog_size (MustTerminate a0) = 1 + prog_size a0) ∧
  (∀a0 a1 a2 a3. prog_size (Call a0 a1 a2 a3) =
    1 + (option_size (pair_size (list_size (λx. x))
      (pair_size (pair_size (spt_size one_size) (spt_size one_size))
        (pair_size prog_size (pair_size (λx. x) (λx. x))))) a0 +
      (option_size (λx. x) a1 + (list_size (λx. x) a2 +
        option_size (pair_size (λa. a) (pair_size prog_size (pair_size (λx. x) (λx. x)))) a3)))) ∧
  (∀a0 a1. prog_size (Seq a0 a1) = 1 + (prog_size a0 + prog_size a1)) ∧
  (∀a0 a1 a2 a3 a4. prog_size (If a0 a1 a2 a3 a4) =
    1 + (cmp_size a0 + (a1 + (reg_imm_size a2 + (prog_size a3 + prog_size a4))))) ∧
  (∀a0 a1 a2. prog_size (Loop a0 a1 a2) = 1 + (spt_size one_size a0 + (prog_size a1 + spt_size one_size a2))) ∧
  (∀a0 a1. prog_size (Alloc a0 a1) = 1 + (a0 + pair_size (spt_size one_size) (spt_size one_size) a1)) ∧
  (∀a0 a1 a2 a3 a4. prog_size (StoreConsts a0 a1 a2 a3 a4) =
    1 + (a0 + (a1 + (a2 + (a3 + list_size (pair_size bool_size (λv. 0)) a4))))) ∧
  (∀a0. prog_size (Raise a0) = 1 + a0) ∧
  (∀a0 a1. prog_size (Return a0 a1) = 1 + (a0 + list_size (λx. x) a1)) ∧
  (∀a0. prog_size (Break a0) = 1 + a0) ∧ (∀a0. prog_size (Continue a0) = 1 + a0) ∧ prog_size Tick = 0 ∧
  (∀a0 a1 a2. prog_size (OpCurrHeap a0 a1 a2) = 1 + (binop_size a0 + (a1 + a2))) ∧
  (∀a0 a1. prog_size (LocValue a0 a1) = 1 + (a0 + a1)) ∧
  (∀a0 a1 a2 a3 a4 a5. prog_size (Install a0 a1 a2 a3 a4 a5) =
    1 + (a0 + (a1 + (a2 + (a3 + (a4 + pair_size (spt_size one_size) (spt_size one_size) a5)))))) ∧
  (∀a0 a1. prog_size (DataBufferWrite a0 a1) = 1 + (a0 + a1)) ∧
  (∀a0 a1 a2 a3 a4 a5. prog_size (FFI a0 a1 a2 a3 a4 a5) =
    1 + (mlstring_size a0 + (a1 + (a2 + (a3 + (a4 + pair_size (spt_size one_size) (spt_size one_size) a5)))))) ∧
  (∀a0 a1 a2. prog_size (ShareInst a0 a1 a2) = 1 + (memop_size a0 + (a1 + exp_size a2))) ∧
  ∀a0 a1 a2 a3 a4. prog_size (PtrEq a0 a1 a2 a3 a4) = 1 + (a0 + (a1 + a2))
-/
def prog_size : prog → Nat
  | .Skip | .Tick => 0
  | .Move n ls => 1 + (n + list_size (pair_size id id) ls)
  | .Inst i => 1 + inst_size i
  | .Assign n e => 1 + (n + exp_size e)
  | .Get n s => 1 + (n + store_name_size s)
  | .Set s e => 1 + (store_name_size s + exp_size e)
  | .Store e n => 1 + (exp_size e + n)
  | .MustTerminate p => 1 + prog_size p
  | .Call r d args h =>
      let rs := match r with
        | none => 0
        | some (vs, ns, p, a, b) => 1 + (1 + (list_size id vs +
            (1 + (pair_size (sptree.spt_size one_size) (sptree.spt_size one_size) ns +
              (1 + (prog_size p + (1 + (a + b))))))))
      let hs := match h with
        | none => 0
        | some (v, p, a, b) => 1 + (1 + (v + (1 + (prog_size p + (1 + (a + b))))))
      1 + (rs + (option_size id d + (list_size id args + hs)))
  | .Seq p q => 1 + (prog_size p + prog_size q)
  | .If c r i p q => 1 + (cmp_size c + (r + (reg_imm_size i + (prog_size p + prog_size q))))
  | .Loop ns p es => 1 + (sptree.spt_size one_size ns + (prog_size p + sptree.spt_size one_size es))
  | .Alloc n ns => 1 + (n + pair_size (sptree.spt_size one_size) (sptree.spt_size one_size) ns)
  | .StoreConsts a b c d ws => 1 + (a + (b + (c + (d + list_size (pair_size bool_size (fun _ => 0)) ws))))
  | .Raise n | .Break n | .Continue n => 1 + n
  | .Return n vs => 1 + (n + list_size id vs)
  | .OpCurrHeap op a b => 1 + (binop_size op + (a + b))
  | .LocValue a b | .DataBufferWrite a b => 1 + (a + b)
  | .Install a b c d e ns => 1 + (a + (b + (c + (d + (e +
      pair_size (sptree.spt_size one_size) (sptree.spt_size one_size) ns)))))
  | .FFI s a b c d ns => 1 + (mlstring.mlstring_size s + (a + (b + (c + (d +
      pair_size (sptree.spt_size one_size) (sptree.spt_size one_size) ns)))))
  | .ShareInst m n e => 1 + (memop_size m + (n + exp_size e))
  | .PtrEq a b c _ _ => 1 + (a + (b + c))

/- HOL4:
  exp_CASE (Const a) f f0 f1 f2 f3 f4 = f a ∧
  exp_CASE (Var a) f f0 f1 f2 f3 f4 = f0 a ∧
  exp_CASE (Lookup a) f f0 f1 f2 f3 f4 = f1 a ∧
  exp_CASE (Load a) f f0 f1 f2 f3 f4 = f2 a ∧
  exp_CASE (Op a b) f f0 f1 f2 f3 f4 = f3 a b ∧
  exp_CASE (Shift a b c) f f0 f1 f2 f3 f4 = f4 a b c
-/
def exp_CASE {α : Type} (e : exp) (f : Int → α) (f0 : Nat → α)
    (f1 : store_name → α) (f2 : exp → α) (f3 : binop → List exp → α)
    (f4 : shift → exp → exp → α) : α :=
  match e with
  | .Const a => f a
  | .Var a => f0 a
  | .Lookup a => f1 a
  | .Load a => f2 a
  | .Op a b => f3 a b
  | .Shift a b c => f4 a b c

/- HOL4: prog_CASE, branches in datatype constructor order -/
def prog_CASE {α : Type} (p : prog) (v : α) (f0 : Nat → List (Nat × Nat) → α)
    (f1 : inst → α) (f2 : Nat → exp → α) (f3 : Nat → store_name → α)
    (f4 : store_name → exp → α) (f5 : exp → Nat → α) (f6 : prog → α)
    (f7 : Option (List Nat × cutsets × prog × Nat × Nat) → Option Nat → List Nat →
      Option (Nat × prog × Nat × Nat) → α)
    (f8 : prog → prog → α) (f9 : cmp → Nat → reg_imm → prog → prog → α)
    (f10 : HOL.num_set → prog → HOL.num_set → α) (f11 : Nat → cutsets → α)
    (f12 : Nat → Nat → Nat → Nat → List (Prop × Int) → α) (f13 : Nat → α)
    (f14 : Nat → List Nat → α) (f15 f16 : Nat → α) (v0 : α)
    (f17 : binop → Nat → Nat → α) (f18 : Nat → Nat → α)
    (f19 : Nat → Nat → Nat → Nat → Nat → cutsets → α) (f20 : Nat → Nat → α)
    (f21 : mlstring.mlstring → Nat → Nat → Nat → Nat → cutsets → α)
    (f22 : memop → Nat → exp → α) (f23 : Nat → Nat → Nat → Int → Int → α) : α :=
  match p with
  | .Skip => v
  | .Move a b => f0 a b
  | .Inst a => f1 a
  | .Assign a b => f2 a b
  | .Get a b => f3 a b
  | .Set a b => f4 a b
  | .Store a b => f5 a b
  | .MustTerminate a => f6 a
  | .Call a b c d => f7 a b c d
  | .Seq a b => f8 a b
  | .If a b c d e => f9 a b c d e
  | .Loop a b c => f10 a b c
  | .Alloc a b => f11 a b
  | .StoreConsts a b c d e => f12 a b c d e
  | .Raise a => f13 a
  | .Return a b => f14 a b
  | .Break a => f15 a
  | .Continue a => f16 a
  | .Tick => v0
  | .OpCurrHeap a b c => f17 a b c
  | .LocValue a b => f18 a b
  | .Install a b c d e f => f19 a b c d e f
  | .DataBufferWrite a b => f20 a b
  | .FFI a b c d e f => f21 a b c d e f
  | .ShareInst a b c => f22 a b c
  | .PtrEq a b c d e => f23 a b c d e

/- HOL4: raise_stub_location = 5 -/
theorem raise_stub_location_eq : raise_stub_location = 5 := by rfl
/- HOL4: store_consts_stub_location = 6 -/
theorem store_consts_stub_location_eq : store_consts_stub_location = 6 := by rfl

end wordLang
