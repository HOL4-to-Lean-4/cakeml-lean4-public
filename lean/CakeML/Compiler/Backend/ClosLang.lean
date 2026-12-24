import CakeML.Prelude.BackendSizes

/-! Translation of CakeML `compiler/backend/closLangScript.sml`: the closLang intermediate language.
The constructors `Int`, `Add`, `Sub`, `Div`, `Mod` are not exported into the namespace, since they
clash with Lean names (write `.Int i`, `int_op.Add`, ...). -/

open Classical
noncomputable section
namespace closLang
open HOL backend_common

/- HOL4: const = ConstCons num (const list)
        | ConstInt int
        | ConstStr mlstring
        | ConstWord64 word64 -/
inductive const where
  | ConstCons : Nat → List const → const
  | ConstInt : Int → const
  | ConstStr : mlstring.mlstring → const
  | ConstWord64 : word64 → const
export const (ConstCons ConstInt ConstStr ConstWord64)
instance : Inhabited const := ⟨.ConstInt 0⟩

/- HOL4: const_part = Con num (num list)
             | Int int
             | Str mlstring
             | W64 word64 -/
inductive const_part where
  | Con : Nat → List Nat → const_part
  | Int : _root_.Int → const_part
  | Str : mlstring.mlstring → const_part
  | W64 : word64 → const_part
export const_part (Con Str W64)
instance : Inhabited const_part := ⟨.Int 0⟩

/- HOL4: int_op
     = Const int          (* integer *)
     | Add                (* + over the integers *)
     | Sub                (* - over the integers *)
     | Mult               (* * over the integers *)
     | Div                (* div over the integers *)
     | Mod                (* mod over the integers *)
     | Less               (* < over the integers *)
     | LessEq             (* <= over the integers *)
     | Greater            (* > over the integers *)
     | GreaterEq          (* >= over the integers *)
     | IsSmallnum bool    (* fits in a tagged integer; T permits negatives *)
     | Smallnum smallnum_op -/
inductive int_op where
  | Const : _root_.Int → int_op
  | Add
  | Sub
  | Mult
  | Div
  | Mod
  | Less
  | LessEq
  | Greater
  | GreaterEq
  | IsSmallnum : Prop → int_op
  | Smallnum : smallnum_op → int_op
  deriving Inhabited
export int_op (Const Mult Less LessEq Greater GreaterEq IsSmallnum Smallnum)

/- HOL4: word_op
     = WordOpw word_size opw
     | WordShift word_size shift num
     | WordShiftVar word_size shift
     | WordTest word_size ast$test
     | WordFromInt
     | WordToInt
     | WordFromWord bool
     | FP_cmp fp_cmp
     | FP_uop fp_uop
     | FP_bop fp_bop
     | FP_top fp_top -/
inductive word_op where
  | WordOpw : ast.word_size → opw → word_op
  | WordShift : ast.word_size → ast.shift → Nat → word_op
  | WordShiftVar : ast.word_size → ast.shift → word_op
  | WordTest : ast.word_size → ast.test → word_op
  | WordFromInt
  | WordToInt
  | WordFromWord : Prop → word_op
  | FP_cmp : fpSem.fp_cmp_t → word_op
  | FP_uop : fpSem.fp_uop → word_op
  | FP_bop : fpSem.fp_bop → word_op
  | FP_top : fpSem.fp_top → word_op
export word_op (WordOpw WordShift WordShiftVar WordTest WordFromInt WordToInt WordFromWord
  FP_cmp FP_uop FP_bop FP_top)
instance : Inhabited word_op := ⟨.WordFromInt⟩

/- HOL4: block_op
     = Cons num          (* construct a Block with given tag *)
     | ElemAt num        (* same as El but for constant index *)
     | TagLenEq num num  (* check Block's tag and length *)
     | LenEq num         (* check Block's length *)
     | TagEq num         (* check Block's tag *)
     | LengthBlock       (* get length of Block *)
     | BoolTest ast$test (* tests for bools *)
     | BoolNot           (* boolean not *)
     | BoundsCheckBlock  (* check that vector index is within bounds *)
     | ConsExtend num    (* construct a Block with given tag. The first three
                            arguments should be a block followed by two numbers
                            indicating the first element, and how many, should be
                            copied into the end of the new block. The fourth
                            argument is the total size of the new block. *)
     | FromList num      (* convert list to packed Block *)
     | ListAppend        (* appends two lists *)
     | Constant const    (* produces a constant value *)
     | Equal             (* structural equality *)
     | PolyCompare       (* polymorphic comparison *)
     | PtrEqual          (* pointer equality: true implies structural equality,
                            but may spuriously return false; consumes one bit
                            of the state's ptr_eq_oracle on every answer *)
     | EqualConst const_part (* equal to integer/string/word constant *)
     | Build (const_part list)  (* implementation of Constant above *) -/
inductive block_op where
  | Cons : Nat → block_op
  | ElemAt : Nat → block_op
  | TagLenEq : Nat → Nat → block_op
  | LenEq : Nat → block_op
  | TagEq : Nat → block_op
  | LengthBlock
  | BoolTest : ast.test → block_op
  | BoolNot
  | BoundsCheckBlock
  | ConsExtend : Nat → block_op
  | FromList : Nat → block_op
  | ListAppend
  | Constant : const → block_op
  | Equal
  | PolyCompare
  | PtrEqual
  | EqualConst : const_part → block_op
  | Build : List const_part → block_op
  deriving Inhabited
export block_op (Cons ElemAt TagLenEq LenEq TagEq LengthBlock BoolTest BoolNot BoundsCheckBlock
  ConsExtend FromList ListAppend Constant Equal PolyCompare PtrEqual EqualConst Build)

/- HOL4: glob_op
     = Global num    (* load global var with index *)
     | SetGlobal num (* assign a value to a global *)
     | AllocGlobal   (* make space for a new global *)
     | GlobalsPtr    (* get pointer to globals array *)
     | SetGlobalsPtr (* set pointer to globals array *) -/
inductive glob_op where
  | Global : Nat → glob_op
  | SetGlobal : Nat → glob_op
  | AllocGlobal
  | GlobalsPtr
  | SetGlobalsPtr
  deriving Inhabited
export glob_op (Global SetGlobal AllocGlobal GlobalsPtr SetGlobalsPtr)

/- HOL4: mem_op
     = Ref           (* makes a reference/array *)
     | Update        (* updates a reference/array *)
     | El            (* read index from block of reference/array *)
     | Length        (* get length of reference *)
     | LengthByte    (* get length of byte array *)
     | RefByte bool  (* makes a byte array, T = immutable/compare-by-contents *)
     | RefArray      (* makes an array by replicating a value *)
     | ScanByte bool (* T finds the first unequal byte; F finds the first equal byte *)
     | DerefByte     (* loads a byte from a byte array *)
     | UpdateByte    (* updates a byte array *)
     | DerefBit      (* read a bit from a byte array *)
     | UpdateBit     (* update a bit of a byte array *)
     | ConcatByteVec (* concatenate list of byte vectors *)
     | CopyWord bool (* copy a slice of an array/vector, T allocates a vector *)
     | CopyByte bool (* copy a slice of a byte array, T means target should be allocated *)
     | FromListByte  (* convert list of chars to ByteVector *)
     | ToListByte    (* convert ByteVector to list of chars *)
     | LengthByteVec (* get length of ByteVector *)
     | DerefByteVec  (* load a byte from a ByteVector *)
     | StringCmp bool ast$opb (* string comparisons *)
     | XorByte       (* xor a btye vector into a byte array *)
     | BoundsCheckArray
     | BoundsCheckBit
     | BoundsCheckByte bool (* T = loose (<=) bound *)
     | MutCons num num (* allocate a cons with a mutable hole, tag, index of hole *)
     | UpdateCons    (* mutate the hole in a MutCons *)
     | FinaliseCons  (* turns a stack of MutCons into Cons *)
     | ConfigGC -/
inductive mem_op where
  | Ref
  | Update
  | El
  | Length
  | LengthByte
  | RefByte : Prop → mem_op
  | RefArray
  | ScanByte : Prop → mem_op
  | DerefByte
  | UpdateByte
  | DerefBit
  | UpdateBit
  | ConcatByteVec
  | CopyWord : Prop → mem_op
  | CopyByte : Prop → mem_op
  | FromListByte
  | ToListByte
  | LengthByteVec
  | DerefByteVec
  | StringCmp : Prop → ast.opb → mem_op
  | XorByte
  | BoundsCheckArray
  | BoundsCheckBit
  | BoundsCheckByte : Prop → mem_op
  | MutCons : Nat → Nat → mem_op
  | UpdateCons
  | FinaliseCons
  | ConfigGC
  deriving Inhabited
export mem_op (Ref Update El Length LengthByte RefByte RefArray ScanByte DerefByte UpdateByte
  DerefBit UpdateBit ConcatByteVec CopyWord CopyByte FromListByte ToListByte LengthByteVec
  DerefByteVec StringCmp XorByte BoundsCheckArray BoundsCheckBit BoundsCheckByte MutCons UpdateCons
  FinaliseCons ConfigGC)

/- HOL4: op = Label num     (* constructs a CodePtr *)
     | FFI mlstring    (* calls the FFI *)
     | IntOp int_op
     | WordOp word_op
     | BlockOp block_op
     | GlobOp glob_op
     | MemOp mem_op
     | Install       (* installs new code at runtime *)
     | ThunkOp thunk_op -/
inductive op where
  | Label : Nat → op
  | FFI : mlstring.mlstring → op
  | IntOp : int_op → op
  | WordOp : word_op → op
  | BlockOp : block_op → op
  | GlobOp : glob_op → op
  | MemOp : mem_op → op
  | Install
  | ThunkOp : ast.thunk_op → op
  deriving Inhabited
export op (Label FFI IntOp WordOp BlockOp GlobOp MemOp Install ThunkOp)

/- HOL4: exp = Var tra num
      | If tra exp exp exp
      | Let tra (exp list) exp
      | Raise tra exp
      | Handle tra exp exp
      | Tick tra exp
      | Call tra num (* ticks *) num (* loc *) (exp list) (* args *)
      | App tra (num option) exp (exp list)
      | Fn mlstring (num option) (num list option) num exp
      | Letrec (mlstring list) (num option) (num list option) ((num # exp) list) exp
      | Op tra op (exp list) -/
inductive exp where
  | Var : tra → Nat → exp
  | If : tra → exp → exp → exp → exp
  | Let : tra → List exp → exp → exp
  | Raise : tra → exp → exp
  | Handle : tra → exp → exp → exp
  | Tick : tra → exp → exp
  | Call : tra → Nat → Nat → List exp → exp
  | App : tra → Option Nat → exp → List exp → exp
  | Fn : mlstring.mlstring → Option Nat → Option (List Nat) → Nat → exp → exp
  | Letrec : List mlstring.mlstring → Option Nat → Option (List Nat) → List (Nat × exp) → exp → exp
  | Op : tra → op → List exp → exp
export exp (Var If Let Raise Handle Tick Call App Fn Letrec Op)
instance : Inhabited exp := ⟨.Var .None 0⟩

/-! ## Case constants of the operator types (mentioned by the saved `case_eq` theorems) -/

/- HOL4: const_part_CASE (Con a0 a1) f f1 f2 f3 = f a0 a1 ∧ const_part_CASE (Int a) f f1 f2 f3 = f1 a ∧
  const_part_CASE (Str a) f f1 f2 f3 = f2 a ∧ const_part_CASE (W64 a) f f1 f2 f3 = f3 a -/
def const_part_CASE {α : Type} (x : const_part) (f : Nat → List Nat → α) (f0 : _root_.Int → α)
    (f1 : mlstring.mlstring → α) (f2 : word64 → α) : α :=
  match x with
  | .Con a b => f a b
  | .Int a => f0 a
  | .Str a => f1 a
  | .W64 a => f2 a

/- HOL4: const_CASE (ConstCons a0 a1) f f1 f2 f3 = f a0 a1 ∧ const_CASE (ConstInt a) f f1 f2 f3 = f1 a ∧
  const_CASE (ConstStr a) f f1 f2 f3 = f2 a ∧ const_CASE (ConstWord64 a) f f1 f2 f3 = f3 a -/
def const_CASE {α : Type} (x : const) (f : Nat → List const → α) (f0 : _root_.Int → α)
    (f1 : mlstring.mlstring → α) (f2 : word64 → α) : α :=
  match x with
  | .ConstCons a b => f a b
  | .ConstInt a => f0 a
  | .ConstStr a => f1 a
  | .ConstWord64 a => f2 a

/- HOL4: int_op_CASE x f v v0 v1 v2 v3 v4 v5 v6 v7 f0 f1: the branches are in constructor order -/
def int_op_CASE {α : Type} (x : int_op) (f : _root_.Int → α) (v v0 v1 v2 v3 v4 v5 v6 v7 : α)
    (f0 : Prop → α) (f1 : smallnum_op → α) : α :=
  match x with
  | .Const a => f a
  | .Add => v
  | .Sub => v0
  | .Mult => v1
  | .Div => v2
  | .Mod => v3
  | .Less => v4
  | .LessEq => v5
  | .Greater => v6
  | .GreaterEq => v7
  | .IsSmallnum a => f0 a
  | .Smallnum a => f1 a

/- HOL4: word_op_CASE x f f0 f1 f2 v v0 f3 f4 f5 f6 f7: the branches are in constructor order -/
def word_op_CASE {α : Type} (x : word_op) (f : ast.word_size → opw → α)
    (f0 : ast.word_size → ast.shift → Nat → α) (f1 : ast.word_size → ast.shift → α)
    (f2 : ast.word_size → ast.test → α) (v v0 : α) (f3 : Prop → α) (f4 : fpSem.fp_cmp_t → α)
    (f5 : fpSem.fp_uop → α) (f6 : fpSem.fp_bop → α) (f7 : fpSem.fp_top → α) : α :=
  match x with
  | .WordOpw a b => f a b
  | .WordShift a b c => f0 a b c
  | .WordShiftVar a b => f1 a b
  | .WordTest a b => f2 a b
  | .WordFromInt => v
  | .WordToInt => v0
  | .WordFromWord a => f3 a
  | .FP_cmp a => f4 a
  | .FP_uop a => f5 a
  | .FP_bop a => f6 a
  | .FP_top a => f7 a

/- HOL4: block_op_CASE x f f0 f1 f2 f3 v f4 v0 v1 f5 f6 v2 f7 v3 v4 v5 f8 f9: the branches are in
  constructor order -/
def block_op_CASE {α : Type} (x : block_op) (f f0 : Nat → α) (f1 : Nat → Nat → α) (f2 f3 : Nat → α)
    (v : α) (f4 : ast.test → α) (v0 v1 : α) (f5 f6 : Nat → α) (v2 : α) (f7 : const → α)
    (v3 v4 v5 : α) (f8 : const_part → α) (f9 : List const_part → α) : α :=
  match x with
  | .Cons a => f a
  | .ElemAt a => f0 a
  | .TagLenEq a b => f1 a b
  | .LenEq a => f2 a
  | .TagEq a => f3 a
  | .LengthBlock => v
  | .BoolTest a => f4 a
  | .BoolNot => v0
  | .BoundsCheckBlock => v1
  | .ConsExtend a => f5 a
  | .FromList a => f6 a
  | .ListAppend => v2
  | .Constant a => f7 a
  | .Equal => v3
  | .PolyCompare => v4
  | .PtrEqual => v5
  | .EqualConst a => f8 a
  | .Build a => f9 a

/- HOL4: glob_op_CASE x f f0 v v0 v1: the branches are in constructor order -/
def glob_op_CASE {α : Type} (x : glob_op) (f f0 : Nat → α) (v v0 v1 : α) : α :=
  match x with
  | .Global a => f a
  | .SetGlobal a => f0 a
  | .AllocGlobal => v
  | .GlobalsPtr => v0
  | .SetGlobalsPtr => v1

/- HOL4: mem_op_CASE x v v0 v1 v2 v3 f v4 f0 v5 v6 v7 v8 v9 f1 f2 v10 v11 v12 v13 f3 v14 v15 v16 f4 f5
  v17 v18 v19: the branches are in constructor order -/
def mem_op_CASE {α : Type} (x : mem_op) (v v0 v1 v2 v3 : α) (f : Prop → α) (v4 : α) (f0 : Prop → α)
    (v5 v6 v7 v8 v9 : α) (f1 f2 : Prop → α) (v10 v11 v12 v13 : α) (f3 : Prop → ast.opb → α)
    (v14 v15 v16 : α) (f4 : Prop → α) (f5 : Nat → Nat → α) (v17 v18 v19 : α) : α :=
  match x with
  | .Ref => v
  | .Update => v0
  | .El => v1
  | .Length => v2
  | .LengthByte => v3
  | .RefByte a => f a
  | .RefArray => v4
  | .ScanByte a => f0 a
  | .DerefByte => v5
  | .UpdateByte => v6
  | .DerefBit => v7
  | .UpdateBit => v8
  | .ConcatByteVec => v9
  | .CopyWord a => f1 a
  | .CopyByte a => f2 a
  | .FromListByte => v10
  | .ToListByte => v11
  | .LengthByteVec => v12
  | .DerefByteVec => v13
  | .StringCmp a b => f3 a b
  | .XorByte => v14
  | .BoundsCheckArray => v15
  | .BoundsCheckBit => v16
  | .BoundsCheckByte a => f4 a
  | .MutCons a b => f5 a b
  | .UpdateCons => v17
  | .FinaliseCons => v18
  | .ConfigGC => v19

/- HOL4: op_CASE x f f0 f1 f2 f3 f4 f5 v f6: the branches are in constructor order -/
def op_CASE {α : Type} (x : op) (f : Nat → α) (f0 : mlstring.mlstring → α) (f1 : int_op → α)
    (f2 : word_op → α) (f3 : block_op → α) (f4 : glob_op → α) (f5 : mem_op → α) (v : α)
    (f6 : ast.thunk_op → α) : α :=
  match x with
  | .Label a => f a
  | .FFI a => f0 a
  | .IntOp a => f1 a
  | .WordOp a => f2 a
  | .BlockOp a => f3 a
  | .GlobOp a => f4 a
  | .MemOp a => f5 a
  | .Install => v
  | .ThunkOp a => f6 a

/-! ## Size functions -/

/- HOL4: (∀a0 a1. const_size (ConstCons a0 a1) = 1 + (a0 + list_size const_size a1)) ∧ (∀a0. const_size (ConstInt a0) = 1) ∧
  (∀a0. const_size (ConstStr a0) = 1 + mlstring_size a0) ∧ ∀a0. const_size (ConstWord64 a0) = 1 + w2n a0 -/
mutual
def const_size : const → Nat
  | .ConstCons a0 a1 => 1 + (a0 + Aux.consts_size a1)
  | .ConstInt _ => 1
  | .ConstStr a0 => 1 + mlstring.mlstring_size a0
  | .ConstWord64 a0 => 1 + w2n a0

/- HOL4: list_size const_size -/
def Aux.consts_size : List const → Nat
  | [] => 0
  | x :: xs => 1 + const_size x + Aux.consts_size xs
end

/- HOL4: (∀a0 a1. const_part_size (Con a0 a1) = 1 + (a0 + list_size (λx. x) a1)) ∧ (∀a0. const_part_size (Int a0) = 1) ∧
  (∀a0. const_part_size (Str a0) = 1 + mlstring_size a0) ∧ ∀a0. const_part_size (W64 a0) = 1 + w2n a0 -/
def const_part_size : const_part → Nat
  | .Con a0 a1 => 1 + (a0 + list_size (fun x => x) a1)
  | .Int _ => 1
  | .Str a0 => 1 + mlstring.mlstring_size a0
  | .W64 a0 => 1 + w2n a0

/- HOL4: (∀a0. int_op_size (Const a0) = 1) ∧ (nullary constructors: 0) ∧
  (∀a0. int_op_size (IsSmallnum a0) = 1 + bool_size a0) ∧
  ∀a0. int_op_size (Smallnum a0) = 1 + smallnum_op_size a0 -/
def int_op_size : int_op → Nat
  | .Const _ => 1
  | .IsSmallnum a0 => 1 + bool_size a0
  | .Smallnum a0 => 1 + smallnum_op_size a0
  | _ => 0

/- HOL4: (∀a0 a1. word_op_size (WordOpw a0 a1) = 1 + (word_size_size a0 + opw_size a1)) ∧
  (∀a0 a1 a2. word_op_size (WordShift a0 a1 a2) = 1 + (word_size_size a0 + (shift_size a1 + a2))) ∧
  (∀a0 a1. word_op_size (WordShiftVar a0 a1) = 1 + (word_size_size a0 + shift_size a1)) ∧
  (∀a0 a1. word_op_size (WordTest a0 a1) = 1 + (word_size_size a0 + test_size a1)) ∧ word_op_size WordFromInt = 0 ∧
  word_op_size WordToInt = 0 ∧ (∀a0. word_op_size (WordFromWord a0) = 1 + bool_size a0) ∧
  (∀a0. word_op_size (FP_cmp a0) = 1 + fp_cmp_size a0) ∧ (∀a0. word_op_size (FP_uop a0) = 1 + fp_uop_size a0) ∧
  (∀a0. word_op_size (FP_bop a0) = 1 + fp_bop_size a0) ∧ ∀a0. word_op_size (FP_top a0) = 1 + fp_top_size a0 -/
def word_op_size : word_op → Nat
  | .WordOpw a0 a1 => 1 + (ast.word_size_size a0 + opw_size a1)
  | .WordShift a0 a1 a2 => 1 + (ast.word_size_size a0 + (ast.shift_size a1 + a2))
  | .WordShiftVar a0 a1 => 1 + (ast.word_size_size a0 + ast.shift_size a1)
  | .WordTest a0 a1 => 1 + (ast.word_size_size a0 + ast.test_size a1)
  | .WordFromInt | .WordToInt => 0
  | .WordFromWord a0 => 1 + bool_size a0
  | .FP_cmp a0 => 1 + fpSem.fp_cmp_size a0
  | .FP_uop a0 => 1 + fpSem.fp_uop_size a0
  | .FP_bop a0 => 1 + fpSem.fp_bop_size a0
  | .FP_top a0 => 1 + fpSem.fp_top_size a0

/- HOL4: block_op_size: 0 on nullary constructors, otherwise 1 + the sum of the argument sizes
  (num: itself, test: test_size, const: const_size, const_part: const_part_size,
  const_part list: list_size const_part_size) -/
def block_op_size : block_op → Nat
  | .Cons a0 | .ElemAt a0 | .LenEq a0 | .TagEq a0 | .ConsExtend a0 | .FromList a0 => 1 + a0
  | .TagLenEq a0 a1 => 1 + (a0 + a1)
  | .BoolTest a0 => 1 + ast.test_size a0
  | .Constant a0 => 1 + const_size a0
  | .EqualConst a0 => 1 + const_part_size a0
  | .Build a0 => 1 + list_size const_part_size a0
  | _ => 0

/- HOL4: (∀a0. glob_op_size (Global a0) = 1 + a0) ∧ (∀a0. glob_op_size (SetGlobal a0) = 1 + a0) ∧
  glob_op_size AllocGlobal = 0 ∧ glob_op_size GlobalsPtr = 0 ∧ glob_op_size SetGlobalsPtr = 0 -/
def glob_op_size : glob_op → Nat
  | .Global a0 | .SetGlobal a0 => 1 + a0
  | _ => 0

/- HOL4: mem_op_size: 0 on nullary constructors, 1 + bool_size a0 on RefByte, ScanByte, CopyWord, CopyByte,
  BoundsCheckByte, mem_op_size (StringCmp a0 a1) = 1 + (bool_size a0 + opb_size a1),
  mem_op_size (MutCons a0 a1) = 1 + (a0 + a1) -/
def mem_op_size : mem_op → Nat
  | .RefByte a0 | .ScanByte a0 | .CopyWord a0 | .CopyByte a0 | .BoundsCheckByte a0 => 1 + bool_size a0
  | .StringCmp a0 a1 => 1 + (bool_size a0 + ast.opb_size a1)
  | .MutCons a0 a1 => 1 + (a0 + a1)
  | _ => 0

/- HOL4: (∀a0. op_size (Label a0) = 1 + a0) ∧ (∀a0. op_size (FFI a0) = 1 + mlstring_size a0) ∧
  (∀a0. op_size (IntOp a0) = 1 + int_op_size a0) ∧ (∀a0. op_size (WordOp a0) = 1 + word_op_size a0) ∧
  (∀a0. op_size (BlockOp a0) = 1 + block_op_size a0) ∧ (∀a0. op_size (GlobOp a0) = 1 + glob_op_size a0) ∧
  (∀a0. op_size (MemOp a0) = 1 + mem_op_size a0) ∧ op_size Install = 0 ∧
  ∀a0. op_size (ThunkOp a0) = 1 + thunk_op_size a0 -/
def op_size : op → Nat
  | .Label a0 => 1 + a0
  | .FFI a0 => 1 + mlstring.mlstring_size a0
  | .IntOp a0 => 1 + int_op_size a0
  | .WordOp a0 => 1 + word_op_size a0
  | .BlockOp a0 => 1 + block_op_size a0
  | .GlobOp a0 => 1 + glob_op_size a0
  | .MemOp a0 => 1 + mem_op_size a0
  | .Install => 0
  | .ThunkOp a0 => 1 + ast.thunk_op_size a0

/- HOL4: exp_size (Var a0 a1) = 1 + (tra_size a0 + a1), ...: on every constructor 1 + the right-nested sum of the
  argument sizes, with tra_size, op_size, mlstring_size, option_size (λx. x), option_size (list_size (λx. x)),
  list_size exp_size and list_size (pair_size (λa. a) exp_size) -/
mutual
def exp_size : exp → Nat
  | .Var a0 a1 => 1 + (tra_size a0 + a1)
  | .If a0 a1 a2 a3 => 1 + (tra_size a0 + (exp_size a1 + (exp_size a2 + exp_size a3)))
  | .Let a0 a1 a2 => 1 + (tra_size a0 + (Aux.exps_size a1 + exp_size a2))
  | .Raise a0 a1 => 1 + (tra_size a0 + exp_size a1)
  | .Handle a0 a1 a2 => 1 + (tra_size a0 + (exp_size a1 + exp_size a2))
  | .Tick a0 a1 => 1 + (tra_size a0 + exp_size a1)
  | .Call a0 a1 a2 a3 => 1 + (tra_size a0 + (a1 + (a2 + Aux.exps_size a3)))
  | .App a0 a1 a2 a3 =>
      1 + (tra_size a0 + (option_size (fun x => x) a1 + (exp_size a2 + Aux.exps_size a3)))
  | .Fn a0 a1 a2 a3 a4 =>
      1 + (mlstring.mlstring_size a0 + (option_size (fun x => x) a1 +
        (option_size (list_size (fun x => x)) a2 + (a3 + exp_size a4))))
  | .Letrec a0 a1 a2 a3 a4 =>
      1 + (list_size mlstring.mlstring_size a0 + (option_size (fun x => x) a1 +
        (option_size (list_size (fun x => x)) a2 + (Aux.funs_size a3 + exp_size a4))))
  | .Op a0 a1 a2 => 1 + (tra_size a0 + (op_size a1 + Aux.exps_size a2))

/- HOL4: list_size exp_size -/
def Aux.exps_size : List exp → Nat
  | [] => 0
  | x :: xs => 1 + exp_size x + Aux.exps_size xs

/- HOL4: list_size (pair_size (λa. a) exp_size) -/
def Aux.funs_size : List (Nat × exp) → Nat
  | [] => 0
  | (n, x) :: xs => 1 + (1 + (n + exp_size x)) + Aux.funs_size xs
end

theorem Aux.consts_size_eq (xs : List const) : Aux.consts_size xs = list_size const_size xs := by
  induction xs with
  | nil => simp [Aux.consts_size, list_size]
  | cons x xs ih => simp [Aux.consts_size, list_size, ih]

theorem Aux.exps_size_eq (xs : List exp) : Aux.exps_size xs = list_size exp_size xs := by
  induction xs with
  | nil => simp [Aux.exps_size, list_size]
  | cons x xs ih => simp [Aux.exps_size, list_size, ih]

theorem Aux.funs_size_eq (xs : List (Nat × exp)) :
    Aux.funs_size xs = list_size (pair_size (fun a => a) exp_size) xs := by
  induction xs with
  | nil => simp [Aux.funs_size, list_size]
  | cons x xs ih => cases x; simp [Aux.funs_size, list_size, pair_size, ih]

theorem Aux.sizeOf_map_snd {α β : Type} [SizeOf α] [SizeOf β] (xs : List (α × β)) :
    sizeOf (MAP Prod.snd xs) ≤ sizeOf xs := by
  induction xs with
  | nil => simp [MAP]
  | cons x xs ih => cases x; simp [MAP] at *; omega

theorem Aux.sizeOf_snd_mem {α β : Type} [SizeOf α] [SizeOf β] {xs : List (α × β)} {p : α × β} (h : p ∈ xs) :
    sizeOf p.2 < sizeOf xs := by
  have := List.sizeOf_lt_of_mem h
  cases p; simp at *; omega

/-! ## Functions on expressions -/

/- HOL4: has_install ((Var t n):closLang$exp) = F ∧
  has_install (If t e1 e2 e3) = (has_install e1 ∨ has_install e2 ∨ has_install e3) ∧
  has_install (Let t es e) = (has_install e ∨ has_install_list es) ∧
  has_install (Op t p es) = (p = Install ∨ has_install_list es) ∧
  has_install (Raise t e) = has_install e ∧
  has_install (Tick t e) = has_install e ∧
  has_install (Fn _ _ _ _ e) = has_install e ∧
  has_install (Handle t e1 e2) = (has_install e1 ∨ has_install e2) ∧
  has_install (Call _ _ _ es) = has_install_list es ∧
  has_install (App _ _ e es) = (has_install e ∨ has_install_list es) ∧
  has_install (Letrec _ _ _ fns e) = (has_install_list (MAP SND fns) ∨ has_install e) ∧
  has_install_list [] = F ∧
  has_install_list (x::xs) = (has_install x ∨ has_install_list xs) -/
mutual
def has_install : exp → Prop
  | .Var _ _ => False
  | .If _ e1 e2 e3 => has_install e1 ∨ has_install e2 ∨ has_install e3
  | .Let _ es e => has_install e ∨ has_install_list es
  | .Op _ p es => p = Install ∨ has_install_list es
  | .Raise _ e => has_install e
  | .Tick _ e => has_install e
  | .Fn _ _ _ _ e => has_install e
  | .Handle _ e1 e2 => has_install e1 ∨ has_install e2
  | .Call _ _ _ es => has_install_list es
  | .App _ _ e es => has_install e ∨ has_install_list es
  | .Letrec _ _ _ fns e => has_install_list (MAP Prod.snd fns) ∨ has_install e
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := Aux.sizeOf_map_snd fns; simp only [MAP] at *; omega)

def has_install_list : List exp → Prop
  | [] => False
  | x :: xs => has_install x ∨ has_install_list xs
termination_by es => sizeOf es
end

/- HOL4: pure_op op ⇔
    case op of
      FFI _ => F
    | GlobOp (SetGlobal _) => F
    | GlobOp AllocGlobal => F
    | MemOp (RefByte _) => F
    | MemOp RefArray => F
    | MemOp UpdateByte => F
    | MemOp UpdateBit => F
    | MemOp (CopyWord F) => F
    | MemOp (CopyByte F) => F
    | MemOp XorByte => F
    | MemOp Ref => F
    | MemOp Update => F
    | Install => F
    | ThunkOp _ => F
    | BlockOp PtrEqual => F
    | _ => T -/
def pure_op (op : op) : Prop :=
  match op with
  | .FFI _ => False
  | .GlobOp (.SetGlobal _) => False
  | .GlobOp .AllocGlobal => False
  | .MemOp (.RefByte _) => False
  | .MemOp .RefArray => False
  | .MemOp .UpdateByte => False
  | .MemOp .UpdateBit => False
  | .MemOp (.CopyWord b) => b
  | .MemOp (.CopyByte b) => b
  | .MemOp .XorByte => False
  | .MemOp .Ref => False
  | .MemOp .Update => False
  | .Install => False
  | .ThunkOp _ => False
  | .BlockOp .PtrEqual => False
  | _ => True

/- HOL4: (pure (Var _ _) ⇔ T) ∧
  (pure (If _ e1 e2 e3) ⇔ pure e1 ∧ pure e2 ∧ pure e3) ∧
  (pure (Let _ es e2) ⇔ EVERY pure es ∧ pure e2) ∧
  (pure (Raise _ _) ⇔ F) ∧
  (pure (Handle _ e1 e2) ⇔ pure e1) ∧
  (pure (Tick _ _) ⇔ F) ∧
  (pure (Call _ _ _ _) ⇔ F) ∧
  (pure (App _ _ _ _) ⇔ F) ∧
  (pure (Fn _ _ _ _ _) ⇔ T) ∧
  (pure (Letrec _ _ _ _ x) ⇔ pure x) ∧
  (pure (Op _ opn es) ⇔ EVERY pure es ∧ pure_op opn) -/
def pure : exp → Prop
  | .Var _ _ => True
  | .If _ e1 e2 e3 => pure e1 ∧ pure e2 ∧ pure e3
  | .Let _ es e2 => (∀ e, e ∈ es → pure e) ∧ pure e2
  | .Raise _ _ => False
  | .Handle _ e1 _ => pure e1
  | .Tick _ _ => False
  | .Call _ _ _ _ => False
  | .App _ _ _ _ => False
  | .Fn _ _ _ _ _ => True
  | .Letrec _ _ _ _ x => pure x
  | .Op _ opn es => (∀ e, e ∈ es → pure e) ∧ pure_op opn

/- HOL4: (assign_get_code_label (closLang$Label x) = {x}) ∧
  (assign_get_code_label x = {}) -/
def assign_get_code_label : op → set Nat
  | .Label x => INSERT x EMPTY
  | _ => EMPTY

/- HOL4: Type clos_prog = ``: closLang$exp list # (num # num # closLang$exp # metadata) list`` -/
abbrev clos_prog := List exp × List (Nat × Nat × exp × metadata)

/- HOL4: Type clos_cc = ``:'c -> clos_prog -> (mlstring # word64 list # 'c) option`` -/
abbrev clos_cc (κ : Type) := κ → clos_prog → Option (mlstring.mlstring × List word64 × κ)

end closLang
