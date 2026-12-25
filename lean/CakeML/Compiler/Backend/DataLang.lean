import CakeML.Compiler.Backend.ClosLang
import CakeML.Misc.Misc
import CakeML.Prelude.WordLangSizes

open Classical
noncomputable section
namespace dataLang
open HOL closLang

/- HOL4:
  (op_space_reset (IntOp (Smallnum _)) = F) /\
  (op_space_reset (IntOp Add) = T) /\
  (op_space_reset (IntOp Sub) = T) /\
  (op_space_reset (IntOp Mult) = T) /\
  (op_space_reset (IntOp Div) = T) /\
  (op_space_reset (IntOp Mod) = T) /\
  (op_space_reset (IntOp Less) = T) /\
  (op_space_reset (IntOp LessEq) = T) /\
  (op_space_reset (IntOp Greater) = T) /\
  (op_space_reset (IntOp GreaterEq) = T) /\
  (op_space_reset (BlockOp Equal) = T) /\
  (op_space_reset (BlockOp PolyCompare) = T) /\
  (op_space_reset (BlockOp ListAppend) = T) /\
  (op_space_reset (BlockOp (FromList _)) = T) /\
  (op_space_reset (MemOp RefArray) = T) /\
  (op_space_reset (MemOp (RefByte _)) = T) /\
  (op_space_reset (BlockOp (ConsExtend _)) = T) /\
  (op_space_reset (MemOp (CopyWord new_flag)) = new_flag) /\
  (op_space_reset (MemOp (CopyByte new_flag)) = new_flag) /\
  (op_space_reset (MemOp ConfigGC) = T) /\
  (op_space_reset (FFI _) = T) /\
  (op_space_reset _ = F)
-/
def op_space_reset : op → Prop
  | .IntOp .Add | .IntOp .Sub | .IntOp .Mult | .IntOp .Div | .IntOp .Mod
  | .IntOp .Less | .IntOp .LessEq | .IntOp .Greater | .IntOp .GreaterEq => True
  | .BlockOp .Equal | .BlockOp .PolyCompare | .BlockOp .ListAppend
  | .BlockOp (.FromList _) | .BlockOp (.ConsExtend _) => True
  | .MemOp .RefArray | .MemOp (.RefByte _) | .MemOp .ConfigGC | .FFI _ => True
  | .MemOp (.CopyWord b) | .MemOp (.CopyByte b) => b
  | _ => False

/- HOL4:
  op_requires_names op = (op_space_reset op ∨ (∃n. op = FFI n) ∨
                         (∃new_flag. op = (MemOp (CopyByte new_flag))) ∨
                         (∃new_flag. op = MemOp (CopyWord new_flag)) ∨
                         (op = MemOp XorByte) ∨
                         (∃neq. op = MemOp (ScanByte neq)) ∨
                         (op = IntOp (Smallnum SmallDiv)) ∨
                         (op = IntOp (Smallnum SmallMod)) ∨
                         (∃b cmp. op = MemOp (StringCmp b cmp)) ∨
                         (op = Install))
-/
def op_requires_names (op : op) : Prop :=
  op_space_reset op ∨ (∃ n, op = .FFI n) ∨
  (∃ b, op = .MemOp (.CopyByte b)) ∨ (∃ b, op = .MemOp (.CopyWord b)) ∨
  op = .MemOp .XorByte ∨ (∃ b, op = .MemOp (.ScanByte b)) ∨
  op = .IntOp (.Smallnum .SmallDiv) ∨ op = .IntOp (.Smallnum .SmallMod) ∨
  (∃ b c, op = .MemOp (.StringCmp b c)) ∨ op = .Install

/- HOL4:
  prog = Skip
       | Move num num
       | Call ((num list # num_set) option) (num option) (num list)
              ((num # prog) option)
       | Assign num op (num list) (num_set option)
       | Seq prog prog
       | If num prog prog
       | MakeSpace num num_set
       | Raise num
       | Return (num list)
       | Tick
       | Force ((num # num_set) option) num num
-/
inductive prog where
  | Skip
  | Move : Nat → Nat → prog
  | Call : Option (List Nat × num_set) → Option Nat → List Nat → Option (Nat × prog) → prog
  | Assign : Nat → op → List Nat → Option num_set → prog
  | Seq : prog → prog → prog
  | If : Nat → prog → prog → prog
  | MakeSpace : Nat → num_set → prog
  | Raise : Nat → prog
  | Return : List Nat → prog
  | Tick
  | Force : Option (Nat × num_set) → Nat → Nat → prog
  deriving Inhabited
export prog (Skip Move Call Assign Seq If MakeSpace Raise Return Tick Force)

/- HOL4: mk_ticks n e = FUNPOW (Seq Tick) n e -/
def mk_ticks (n : Nat) (e : prog) : prog := FUNPOW (Seq Tick) n e

/- HOL4:
  prog_size Skip = 0 ∧
  (∀a0 a1. prog_size (Move a0 a1) = 1 + (a0 + a1)) ∧
  (∀a0 a1 a2 a3. prog_size (Call a0 a1 a2 a3) =
    1 + (option_size (pair_size (list_size (λx. x)) (spt_size one_size)) a0 +
    (option_size (λx. x) a1 + (list_size (λx. x) a2 + option_size (pair_size (λa. a) prog_size) a3)))) ∧
  (∀a0 a1 a2 a3. prog_size (Assign a0 a1 a2 a3) =
    1 + (a0 + (op_size a1 + (list_size (λx. x) a2 + option_size (spt_size one_size) a3))))) ∧
  (∀a0 a1. prog_size (Seq a0 a1) = 1 + (prog_size a0 + prog_size a1)) ∧
  (∀a0 a1 a2. prog_size (If a0 a1 a2) = 1 + (a0 + (prog_size a1 + prog_size a2))) ∧
  (∀a0 a1. prog_size (MakeSpace a0 a1) = 1 + (a0 + spt_size one_size a1)) ∧
  (∀a0. prog_size (Raise a0) = 1 + a0) ∧
  (∀a0. prog_size (Return a0) = 1 + list_size (λx. x) a0) ∧ prog_size Tick = 0 ∧
  ∀a0 a1 a2. prog_size (Force a0 a1 a2) =
    1 + (option_size (pair_size (λx. x) (spt_size one_size)) a0 + (a1 + a2))
-/
def prog_size : prog → Nat
  | .Skip | .Tick => 0
  | .Move a b => 1 + (a + b)
  | .Call r d args h => 1 + (option_size (pair_size (list_size id) (sptree.spt_size one_size)) r +
      (option_size id d + (list_size id args +
        (match h with | none => 0 | some (v, p) => 1 + (1 + (v + prog_size p))))))
  | .Assign v op args ns => 1 + (v + (closLang.op_size op +
      (list_size id args + option_size (sptree.spt_size one_size) ns)))
  | .Seq p q => 1 + (prog_size p + prog_size q)
  | .If v p q => 1 + (v + (prog_size p + prog_size q))
  | .MakeSpace n ns => 1 + (n + sptree.spt_size one_size ns)
  | .Raise n => 1 + n
  | .Return vs => 1 + list_size id vs
  | .Force r a b => 1 + (option_size (pair_size id (sptree.spt_size one_size)) r + (a + b))

/- HOL4:
  prog_CASE Skip v f f0 f1 f2 f3 f4 f5 f6 v0 f7 = v ∧
  prog_CASE (Move a b) v f f0 f1 f2 f3 f4 f5 f6 v0 f7 = f a b ∧
  prog_CASE (Call a b c d) v f f0 f1 f2 f3 f4 f5 f6 v0 f7 = f0 a b c d ∧
  prog_CASE (Assign a b c d) v f f0 f1 f2 f3 f4 f5 f6 v0 f7 = f1 a b c d ∧
  prog_CASE (Seq a b) v f f0 f1 f2 f3 f4 f5 f6 v0 f7 = f2 a b ∧
  prog_CASE (If a b c) v f f0 f1 f2 f3 f4 f5 f6 v0 f7 = f3 a b c ∧
  prog_CASE (MakeSpace a b) v f f0 f1 f2 f3 f4 f5 f6 v0 f7 = f4 a b ∧
  prog_CASE (Raise a) v f f0 f1 f2 f3 f4 f5 f6 v0 f7 = f5 a ∧
  prog_CASE (Return a) v f f0 f1 f2 f3 f4 f5 f6 v0 f7 = f6 a ∧
  prog_CASE Tick v f f0 f1 f2 f3 f4 f5 f6 v0 f7 = v0 ∧
  prog_CASE (Force a b c) v f f0 f1 f2 f3 f4 f5 f6 v0 f7 = f7 a b c
-/
def prog_CASE {α : Type} (p : prog) (v : α) (f : Nat → Nat → α)
    (f0 : Option (List Nat × num_set) → Option Nat → List Nat → Option (Nat × prog) → α)
    (f1 : Nat → op → List Nat → Option num_set → α) (f2 : prog → prog → α)
    (f3 : Nat → prog → prog → α) (f4 : Nat → num_set → α) (f5 : Nat → α)
    (f6 : List Nat → α) (v0 : α) (f7 : Option (Nat × num_set) → Nat → Nat → α) : α :=
  match p with
  | .Skip => v
  | .Move a b => f a b
  | .Call a b c d => f0 a b c d
  | .Assign a b c d => f1 a b c d
  | .Seq a b => f2 a b
  | .If a b c => f3 a b c
  | .MakeSpace a b => f4 a b
  | .Raise a => f5 a
  | .Return a => f6 a
  | .Tick => v0
  | .Force a b c => f7 a b c

end dataLang
