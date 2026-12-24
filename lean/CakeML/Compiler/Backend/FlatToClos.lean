import CakeML.Misc.Misc
import CakeML.Compiler.Backend.FlatLang
import CakeML.Compiler.Backend.ClosInterp

/-! Translation of CakeML `compiler/backend/flat_to_closScript.sml`: compilation from flatLang to closLang.
closLang names are opened; flatLang and ast constructors are written qualified or with dot notation. -/

open Classical
noncomputable section
namespace flat_to_clos
open HOL misc backend_common closLang clos_interp
open mlstring (mlstring strlen mlit)

/- HOL4: dest_pat [(Pvar v, h)] = SOME (v:mlstring,h) /\
  dest_pat _ = NONE -/
def dest_pat {α : Type} : List (flatLang.pat × α) → Option (mlstring × α)
  | [(.Pvar v, h)] => some (v, h)
  | _ => none

/- HOL4: compile_lit t l =
    closLang$Op t
     (case l of
      | IntLit i => IntOp (Const i)
      | Char c => IntOp (Const (& (ORD c)))
      | StrLit s => BlockOp (Constant (ConstStr s))
      | Word8 b => IntOp (Const (& (w2n b)))
      | Word64 w => BlockOp (Constant (ConstWord64 w))
      | Float64 w => BlockOp (Constant (ConstWord64 w))) [] -/
def compile_lit (t : tra) (l : ast.lit) : exp :=
  Op t
    (match l with
      | .IntLit i => IntOp (Const i)
      | .Char c => IntOp (Const (Int.ofNat (ORD c)))
      | .StrLit s => BlockOp (Constant (ConstStr s))
      | .Word8 b => IntOp (Const (Int.ofNat (w2n b)))
      | .Word64 w => BlockOp (Constant (ConstWord64 w))
      | .Float64 w => BlockOp (Constant (ConstWord64 w))) []

/- HOL4: arg1 xs f =
    case xs of [x] => f x | _ => closLang$Let None xs (Var None 0) -/
def arg1 (xs : List exp) (f : exp → exp) : exp :=
  match xs with
  | [x] => f x
  | _ => Let .None xs (Var .None 0)

/- HOL4: arg2 xs f =
    case xs of [x; y] => f x y | _ => closLang$Let None xs (Var None 0) -/
def arg2 (xs : List exp) (f : exp → exp → exp) : exp :=
  match xs with
  | [x, y] => f x y
  | _ => Let .None xs (Var .None 0)

/- HOL4: CopyByteStr t = ^checkT

As stored by HOL4 after expansion of the antiquotation:
  CopyByteStr t =
      If t (Op t (MemOp (BoundsCheckByte T)) [Var t 0; Var t 2])
        (If t (Op t (MemOp (BoundsCheckByte T)) [Var t 1; Var t 2])
           (If t
              (Op t (MemOp (BoundsCheckByte T)) [Op t (IntOp (Smallnum SmallAdd)) [Var t 2; Var t 0; Var t 1]; Var t 2])
              (Op t (MemOp (CopyByte T)) [Var t 0; Var t 1; Var t 2])
              (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
           (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
        (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])) -/
def CopyByteStr (t : tra) : exp :=
  If t (Op t (MemOp (BoundsCheckByte True)) [Var t 0, Var t 2])
    (If t (Op t (MemOp (BoundsCheckByte True)) [Var t 1, Var t 2])
      (If t (Op t (MemOp (BoundsCheckByte True))
          [Op t (IntOp (Smallnum SmallAdd)) [Var t 2, Var t 0, Var t 1], Var t 2])
        (Op t (MemOp (CopyByte True)) [Var t 0, Var t 1, Var t 2])
        (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
      (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
    (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) []))

/- HOL4: CopyByteAw8 t = ^checkF

As stored by HOL4 after expansion of the antiquotation:
  CopyByteAw8 t =
      If t (Op t (MemOp (BoundsCheckByte T)) [Var t 2; Var t 4])
        (If t (Op t (MemOp (BoundsCheckByte T)) [Var t 3; Var t 4])
           (If t
              (Op t (MemOp (BoundsCheckByte T)) [Op t (IntOp (Smallnum SmallAdd)) [Var t 4; Var t 2; Var t 3]; Var t 4])
              (If t (Op t (IntOp Less) [Op t (IntOp (Const 0)) []; Var t 0])
                 (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) []))
                 (If t (Op t (MemOp (BoundsCheckByte T)) [Op t (IntOp Add) [Var t 2; Var t 0]; Var t 1])
                    (Op t (MemOp (CopyByte F)) [Var t 0; Var t 1; Var t 2; Var t 3; Var t 4])
                    (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) []))))
              (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
           (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
        (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])) -/
def CopyByteAw8 (t : tra) : exp :=
  If t (Op t (MemOp (BoundsCheckByte True)) [Var t 2, Var t 4])
    (If t (Op t (MemOp (BoundsCheckByte True)) [Var t 3, Var t 4])
      (If t (Op t (MemOp (BoundsCheckByte True))
          [Op t (IntOp (Smallnum SmallAdd)) [Var t 4, Var t 2, Var t 3], Var t 4])
        (If t (Op t (IntOp Less) [Op t (IntOp (Const 0)) [], Var t 0])
          (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) []))
          (If t (Op t (MemOp (BoundsCheckByte True)) [Op t (IntOp .Add) [Var t 2, Var t 0], Var t 1])
            (Op t (MemOp (CopyByte False)) [Var t 0, Var t 1, Var t 2, Var t 3, Var t 4])
            (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) []))))
        (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
      (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
    (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) []))

/- HOL4: compile_scan t neq xs =
    Let t xs
      (If t (Op t (MemOp (BoundsCheckByte T)) [Var t 3; Var t 0])
        (If t (Op t (MemOp (BoundsCheckByte T)) [Var t 2; Var t 0])
          (Op t (MemOp (ScanByte neq)) [Var t 0; Var t 1; Var t 2; Var t 3])
          (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
        (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) []))) -/
def compile_scan (t : tra) (neq : Prop) (xs : List exp) : exp :=
  Let t xs
    (If t (Op t (MemOp (BoundsCheckByte True)) [Var t 3, Var t 0])
      (If t (Op t (MemOp (BoundsCheckByte True)) [Var t 2, Var t 0])
        (Op t (MemOp (ScanByte neq)) [Var t 0, Var t 1, Var t 2, Var t 3])
        (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
      (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))

/- HOL4: CopyWord_checked t src_array alloc_new =
    let src_len = if src_array then MemOp Length else BlockOp LengthBlock in
    let fail = Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) []) in
    let finish =
      if alloc_new then
        Op t (MemOp (CopyWord T)) [Var t 0; Var t 1; Var t 2]
      else
        If t (Op t (IntOp Less) [Op t (IntOp (Const 0)) []; Var t 0]) fail
          (If t (Op t (IntOp LessEq)
             [Op t (MemOp Length) [Var t 1];
              Op t (IntOp Add) [Var t 2; Var t 0]])
            (Op t (MemOp (CopyWord F))
              [Var t 0; Var t 1; Var t 2; Var t 3; Var t 4]) fail) in
    let n = if alloc_new then 2 else 4 in
      If t (Op t (IntOp Less) [Op t (IntOp (Const 0)) []; Var t (n-1)]) fail
        (If t (Op t (IntOp Less) [Op t (IntOp (Const 0)) []; Var t (n-2)]) fail
          (If t (Op t (IntOp LessEq)
            [Op t src_len [Var t n];
             Op t (IntOp Add) [Var t (n-1); Var t (n-2)]]) finish fail)) -/
def CopyWord_checked (t : tra) (src_array alloc_new : Prop) : exp :=
  let src_len : op := if src_array then MemOp Length else BlockOp LengthBlock
  let fail := Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])
  let finish :=
    if alloc_new then Op t (MemOp (CopyWord True)) [Var t 0, Var t 1, Var t 2]
    else
      If t (Op t (IntOp Less) [Op t (IntOp (Const 0)) [], Var t 0]) fail
        (If t (Op t (IntOp LessEq)
            [Op t (MemOp Length) [Var t 1], Op t (IntOp .Add) [Var t 2, Var t 0]])
          (Op t (MemOp (CopyWord False)) [Var t 0, Var t 1, Var t 2, Var t 3, Var t 4]) fail)
  let n : Nat := if alloc_new then 2 else 4
  If t (Op t (IntOp Less) [Op t (IntOp (Const 0)) [], Var t (n - 1)]) fail
    (If t (Op t (IntOp Less) [Op t (IntOp (Const 0)) [], Var t (n - 2)]) fail
      (If t (Op t (IntOp LessEq)
          [Op t src_len [Var t n], Op t (IntOp .Add) [Var t (n - 1), Var t (n - 2)]]) finish fail))

/- HOL4: compile_shift t ws sh xs =
    case (ws,xs) of
    | (W8,[Op _ (IntOp (Const i)) []; x]) =>
        if 0 <= i /\ i < 256 then
          Op t (WordOp (WordShift W8 sh (Num i))) [x]
        else Op t (WordOp (WordShiftVar W8 sh)) xs
    | (W64,[Op _ (BlockOp (Constant (ConstWord64 n))) []; x]) =>
        Op t (WordOp (WordShift W64 sh (w2n n))) [x]
    | _ => Op t (WordOp (WordShiftVar ws sh)) xs -/
def compile_shift (t : tra) (ws : ast.word_size) (sh : ast.shift) (xs : List exp) : exp :=
  match ws, xs with
  | .W8, [.Op _ (.IntOp (.Const i)) [], x] =>
      if 0 ≤ i ∧ i < 256 then Op t (WordOp (WordShift .W8 sh (Num i))) [x]
      else Op t (WordOp (WordShiftVar .W8 sh)) xs
  | .W64, [.Op _ (.BlockOp (.Constant (.ConstWord64 n))) [], x] =>
      Op t (WordOp (WordShift .W64 sh (w2n n))) [x]
  | _, _ => Op t (WordOp (WordShiftVar ws sh)) xs

/- HOL4: compile_sign_differs t k =
    If t (Op t (IntOp Less) [Op t (IntOp (Const 0)) []; Var t (k+1)])
      (Op t (IntOp GreaterEq) [Op t (IntOp (Const 0)) []; Var t k])
      (Op t (IntOp Less) [Op t (IntOp (Const 0)) []; Var t k]) -/
def compile_sign_differs (t : tra) (k : Nat) : exp :=
  If t (Op t (IntOp Less) [Op t (IntOp (Const 0)) [], Var t (k + 1)])
    (Op t (IntOp GreaterEq) [Op t (IntOp (Const 0)) [], Var t k])
    (Op t (IntOp Less) [Op t (IntOp (Const 0)) [], Var t k])

/- HOL4: compile_quot t k =
    Let t [Op t (IntOp Mod) [Var t k; Var t (k+1)];
           Op t (IntOp Div) [Var t k; Var t (k+1)]]
      (If t (Op t (BlockOp Equal) [Var t 0; Op t (IntOp (Const 0)) []])
         (Var t 1)
         (If t (compile_sign_differs t (k+2))
            (Op t (IntOp Add) [Var t 1; Op t (IntOp (Const 1)) []])
            (Var t 1))) -/
def compile_quot (t : tra) (k : Nat) : exp :=
  Let t [Op t (IntOp .Mod) [Var t k, Var t (k + 1)], Op t (IntOp .Div) [Var t k, Var t (k + 1)]]
    (If t (Op t (BlockOp .Equal) [Var t 0, Op t (IntOp (Const 0)) []])
      (Var t 1)
      (If t (compile_sign_differs t (k + 2))
        (Op t (IntOp .Add) [Var t 1, Op t (IntOp (Const 1)) []])
        (Var t 1)))

/- HOL4: compile_rem t k =
    Let t [Op t (IntOp Mod) [Var t k; Var t (k+1)]]
      (If t (Op t (BlockOp Equal) [Var t 0; Op t (IntOp (Const 0)) []])
         (Var t 0)
         (If t (compile_sign_differs t (k+1))
            (Op t (IntOp Sub) [Var t (k+1); Var t 0])
            (Var t 0))) -/
def compile_rem (t : tra) (k : Nat) : exp :=
  Let t [Op t (IntOp .Mod) [Var t k, Var t (k + 1)]]
    (If t (Op t (BlockOp .Equal) [Var t 0, Op t (IntOp (Const 0)) []])
      (Var t 0)
      (If t (compile_sign_differs t (k + 1))
        (Op t (IntOp .Sub) [Var t (k + 1), Var t 0])
        (Var t 0)))

/- HOL4: compile_trunc_div t is_div k xs =
    Let t xs
      (If t (Op t (BlockOp Equal) [Var t k; Op t (IntOp (Const 0)) []])
         (Raise t (Op t (BlockOp (Cons (runtime_exn_tag div_tag))) []))
         (if is_div then compile_quot t k else compile_rem t k)) -/
def compile_trunc_div (t : tra) (is_div : Prop) (k : Nat) (xs : List exp) : exp :=
  Let t xs
    (If t (Op t (BlockOp .Equal) [Var t k, Op t (IntOp (Const 0)) []])
      (Raise t (Op t (BlockOp (Cons (runtime_exn_tag div_tag))) []))
      (if is_div then compile_quot t k else compile_rem t k))

/- HOL4: compile_arith t (a: ast$arith) ty xs =
    case ty of
    | IntT => (case a of
               | Add => Op t (IntOp Add) xs
               | Sub => Op t (IntOp Sub) xs
               | Mul => Op t (IntOp Mult) xs
               | Div RoundDown => Let t xs (If t (Op t (BlockOp Equal) [Var t 0; Op t (IntOp (Const 0)) []])
                                   (Raise t (Op t (BlockOp (Cons (runtime_exn_tag div_tag))) []))
                                   (Op t (IntOp closLang$Div) [Var t 0; Var t 1]))
               | Mod RoundDown => Let t xs (If t (Op t (BlockOp Equal) [Var t 0; Op t (IntOp (Const 0)) []])
                                   (Raise t (Op t (BlockOp (Cons (runtime_exn_tag div_tag))) []))
                                   (Op t (IntOp closLang$Mod) [Var t 0; Var t 1]))
               | Div TowardsZero => compile_trunc_div t T 0 xs
               | Mod TowardsZero => compile_trunc_div t F 0 xs
               | _ => Let None xs (Var None 0))
    | Float64T => (case a of
                   | Absolute => Op t (WordOp (FP_uop FP_Abs)) xs
                   | Neg => Op t (WordOp (FP_uop FP_Neg)) xs
                   | Sqrt => Op t (WordOp (FP_uop FP_Sqrt)) xs
                   | Add => Op t (WordOp (FP_bop FP_Add)) xs
                   | Sub => Op t (WordOp (FP_bop FP_Sub)) xs
                   | Mul => Op t (WordOp (FP_bop FP_Mul)) xs
                   | Div _ => Op t (WordOp (FP_bop FP_Div)) xs
                   | FMA => Op t (WordOp (FP_top FP_Fma)) xs
                   | _   => Let None xs (Var None 0))
    | WordT ws => (case a of
                   | Add => Op t (WordOp (WordOpw ws Add)) xs
                   | Sub => Op t (WordOp (WordOpw ws Sub)) xs
                   | And => Op t (WordOp (WordOpw ws Andw)) xs
                   | Or  => Op t (WordOp (WordOpw ws Orw)) xs
                   | Xor => Op t (WordOp (WordOpw ws Xor)) xs
                   | Shift sh => compile_shift t ws sh xs
                   | _   => Let None xs (Var None 0))
    | BoolT => Op t (BlockOp BoolNot) xs
    | _ => Let None xs (Var None 0) -/
def compile_arith (t : tra) (a : ast.arith) (ty : ast.prim_type) (xs : List exp) : exp :=
  match ty with
  | .IntT =>
      match a with
      | .Add => Op t (IntOp .Add) xs
      | .Sub => Op t (IntOp .Sub) xs
      | .Mul => Op t (IntOp Mult) xs
      | .Div .RoundDown =>
          Let t xs (If t (Op t (BlockOp .Equal) [Var t 0, Op t (IntOp (Const 0)) []])
            (Raise t (Op t (BlockOp (Cons (runtime_exn_tag div_tag))) []))
            (Op t (IntOp .Div) [Var t 0, Var t 1]))
      | .Mod .RoundDown =>
          Let t xs (If t (Op t (BlockOp .Equal) [Var t 0, Op t (IntOp (Const 0)) []])
            (Raise t (Op t (BlockOp (Cons (runtime_exn_tag div_tag))) []))
            (Op t (IntOp .Mod) [Var t 0, Var t 1]))
      | .Div .TowardsZero => compile_trunc_div t True 0 xs
      | .Mod .TowardsZero => compile_trunc_div t False 0 xs
      | _ => Let .None xs (Var .None 0)
  | .Float64T =>
      match a with
      | .Absolute => Op t (WordOp (FP_uop .FP_Abs)) xs
      | .Neg => Op t (WordOp (FP_uop .FP_Neg)) xs
      | .Sqrt => Op t (WordOp (FP_uop .FP_Sqrt)) xs
      | .Add => Op t (WordOp (FP_bop .FP_Add)) xs
      | .Sub => Op t (WordOp (FP_bop .FP_Sub)) xs
      | .Mul => Op t (WordOp (FP_bop .FP_Mul)) xs
      | .Div _ => Op t (WordOp (FP_bop .FP_Div)) xs
      | .FMA => Op t (WordOp (FP_top .FP_Fma)) xs
      | _ => Let .None xs (Var .None 0)
  | .WordT ws =>
      match a with
      | .Add => Op t (WordOp (WordOpw ws .Add)) xs
      | .Sub => Op t (WordOp (WordOpw ws .Sub)) xs
      | .And => Op t (WordOp (WordOpw ws .Andw)) xs
      | .Or => Op t (WordOp (WordOpw ws .Orw)) xs
      | .Xor => Op t (WordOp (WordOpw ws .Xor)) xs
      | .Shift sh => compile_shift t ws sh xs
      | _ => Let .None xs (Var .None 0)
  | .BoolT => Op t (BlockOp BoolNot) xs
  | _ => Let .None xs (Var .None 0)

/- HOL4: compile_smallnum_div t smallop xs =
    Let t xs
      (If t (Op t (IntOp (Smallnum SmallEqual))
        (if LENGTH xs = 3 then
           [Var t 0; Op t (IntOp (Const 0)) []; Var t 1]
         else [Var t 0; Op t (IntOp (Const 0)) []]))
        (Raise t (Op t (BlockOp (Cons (runtime_exn_tag div_tag))) []))
        (Op t (IntOp (Smallnum smallop))
          (GENLIST (Var t) (LENGTH xs)))) -/
def compile_smallnum_div (t : tra) (smallop : smallnum_op) (xs : List exp) : exp :=
  Let t xs
    (If t (Op t (IntOp (Smallnum SmallEqual))
        (if LENGTH xs = 3 then [Var t 0, Op t (IntOp (Const 0)) [], Var t 1]
         else [Var t 0, Op t (IntOp (Const 0)) []]))
      (Raise t (Op t (BlockOp (Cons (runtime_exn_tag div_tag))) []))
      (Op t (IntOp (Smallnum smallop)) (GENLIST (Var t) (LENGTH xs))))

/- HOL4: compile_smallnum_arith t (a:ast$arith) xs =
    case a of
    | Add => Op t (IntOp (Smallnum SmallAdd)) xs
    | Sub => Op t (IntOp (Smallnum SmallSub)) xs
    | Mul => Op t (IntOp (Smallnum SmallMult)) xs
    | Div RoundDown => compile_smallnum_div t SmallDiv xs
    | Mod RoundDown => compile_smallnum_div t SmallMod xs
    | Div TowardsZero => compile_trunc_div t T (if LENGTH xs = 3 then 1 else 0) xs
    | Mod TowardsZero => compile_trunc_div t F (if LENGTH xs = 3 then 1 else 0) xs
    | _ => Let None xs (Var None 0) -/
def compile_smallnum_arith (t : tra) (a : ast.arith) (xs : List exp) : exp :=
  match a with
  | .Add => Op t (IntOp (Smallnum SmallAdd)) xs
  | .Sub => Op t (IntOp (Smallnum SmallSub)) xs
  | .Mul => Op t (IntOp (Smallnum SmallMult)) xs
  | .Div .RoundDown => compile_smallnum_div t SmallDiv xs
  | .Mod .RoundDown => compile_smallnum_div t SmallMod xs
  | .Div .TowardsZero => compile_trunc_div t True (if LENGTH xs = 3 then 1 else 0) xs
  | .Mod .TowardsZero => compile_trunc_div t False (if LENGTH xs = 3 then 1 else 0) xs
  | _ => Let .None xs (Var .None 0)

/- HOL4: compile_smallnum_test t test xs =
    case test of
    | Compare Lt  => Op t (IntOp (Smallnum SmallLess)) xs
    | Compare Leq => Op t (IntOp (Smallnum SmallLessEq)) xs
    | Compare Gt  => Op t (IntOp (Smallnum SmallGreater)) xs
    | Compare Geq => Op t (IntOp (Smallnum SmallGreaterEq)) xs
    | _          => Op t (IntOp (Smallnum SmallEqual)) xs -/
def compile_smallnum_test (t : tra) (test : ast.test) (xs : List exp) : exp :=
  match test with
  | .Compare .Lt => Op t (IntOp (Smallnum SmallLess)) xs
  | .Compare .Leq => Op t (IntOp (Smallnum SmallLessEq)) xs
  | .Compare .Gt => Op t (IntOp (Smallnum SmallGreater)) xs
  | .Compare .Geq => Op t (IntOp (Smallnum SmallGreaterEq)) xs
  | _ => Op t (IntOp (Smallnum SmallEqual)) xs

/- HOL4: compile_unsafe_index t f xs =
    if LENGTH xs = 2 \/ LENGTH xs = 3 then f xs
    else Let None xs (Var None 0)

HOL4 leaves the type of the unused argument `t` general. -/
def compile_unsafe_index {α : Type} (_ : α) (f : List exp → exp) (xs : List exp) : exp :=
  if LENGTH xs = 2 ∨ LENGTH xs = 3 then f xs else Let .None xs (Var .None 0)

/- HOL4: compile_op t op xs =
    case op of
    | TagLenEq tag n => closLang$Op t (BlockOp (TagLenEq tag n)) xs
    | LenEq n => closLang$Op t (BlockOp (LenEq n)) xs
    | El n => arg1 xs (\x. Op t (MemOp El) [Op None (IntOp (Const (& n))) []; x])
    | GlobalVarAlloc n => Let t xs (Op t (GlobOp AllocGlobal) [Op t (IntOp (Const (&n))) []])
    | GlobalVarInit n => Op t (GlobOp (SetGlobal (n+1))) xs
    | GlobalVarLookup n => Op t (GlobOp (Global (n+1))) xs
    | Id => arg1 xs (\x. x)
    | Src Opapp => arg2 xs (\x f. closLang$App t NONE f [x])
    | Src Opassign => arg2 xs (\x y. Op t (MemOp Update) [x; Op None (IntOp (Const 0)) []; y])
    | Src Opref => Op t (MemOp Ref) xs
    | Src ConfigGC => Op t (MemOp ConfigGC) xs
    | Src Equality => Op t (BlockOp Equal) xs
    | Src PolyCompare => Op t (BlockOp closLang$PolyCompare) xs
    | Src PtrEq => Op t (BlockOp PtrEqual) xs
    | Src (FFI n) => Op t (FFI n) xs
    | Src ListAppend => Op t (BlockOp ListAppend) xs
    | Src Vlength => Op t (BlockOp LengthBlock) xs
    | Src Alength => Op t (MemOp Length) xs
    | Src Implode => Op t (MemOp FromListByte) xs
    | Src Explode => Op t (MemOp ToListByte) xs
    | Src Strlen => Op t (MemOp LengthByteVec) xs
    | Src Strcat => Op t (MemOp ConcatByteVec) xs
    | Src CopyVecVec => Let t xs (CopyWord_checked t F T)
    | Src CopyVecArr => Let t xs (CopyWord_checked t F F)
    | Src CopyArrVec => Let t xs (CopyWord_checked t T T)
    | Src CopyArrArr => Let t xs (CopyWord_checked t T F)
    | Src CopyStrStr => Let t xs (CopyByteStr t)
    | Src CopyStrAw8 => Let t xs (CopyByteAw8 t)
    | Src CopyAw8Str => Let t xs (CopyByteStr t)
    | Src CopyAw8Aw8 => Let t xs (CopyByteAw8 t)
    | Src XorAw8Str_unsafe => Op t (MemOp XorByte) xs
    | Src VfromList => Op t (BlockOp (FromList 0)) xs
    | Src (Test test test_ty) =>
         (case test_ty of
          | BoolT     => Op t (BlockOp (BoolTest test)) xs
          | CharT     => Op t (WordOp (WordTest W8 test)) xs
          | WordT W8  => Op t (WordOp (WordTest W8 test)) xs
          | IntT      => (case test of
                          | Compare Lt  => Op t (IntOp Less) xs
                          | Compare Leq => Op t (IntOp LessEq) xs
                          | Compare Gt  => Op t (IntOp Greater) xs
                          | Compare Geq => Op t (IntOp GreaterEq) xs
                          | _           => Op t (BlockOp Equal) xs)
          | Float64T  => (case test of
                          | Compare Lt  => Op t (WordOp (FP_cmp FP_Less)) xs
                          | Compare Leq => Op t (WordOp (FP_cmp FP_LessEqual)) xs
                          | Compare Gt  => Op t (WordOp (FP_cmp FP_Greater)) xs
                          | Compare Geq => Op t (WordOp (FP_cmp FP_GreaterEqual)) xs
                          | _           => Op t (WordOp (FP_cmp FP_Equal)) xs)
          | StrT      => (case test of
                          | Compare opb    => Op t (MemOp (StringCmp F opb)) xs
                          | AltCompare opb => Op t (MemOp (StringCmp T opb)) xs
                          | _              => Op t (BlockOp Equal) xs)
          | _         => Op t (BlockOp Equal) xs)
    | Src Aw8length => Op t (MemOp LengthByte) xs
    | Src AallocFixed => Op t (MemOp Ref) xs
    | Src Aalloc => Let t xs (If t (Op t (IntOp Less) [Op t (IntOp (Const 0)) []; Var t 1])
                               (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) []))
                               (Op t (MemOp RefArray) [Var t 0; Var t 1]))
    | Src Aw8alloc => Let t xs (If t (Op t (IntOp Less) [Op t (IntOp (Const 0)) []; Var t 1])
                                 (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) []))
                                 (Op t (MemOp (RefByte F)) [Var t 0; Var t 1]))
    | Src Vsub => Let t xs (If t (Op t (BlockOp BoundsCheckBlock) [Var t 0; Var t 1])
                             (Op t (MemOp El) [Var t 0; Var t 1])
                             (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
    | Src Vsub_unsafe => Op t (MemOp El) xs
    | Src Asub => Let t xs (If t (Op t (MemOp BoundsCheckArray) [Var t 0; Var t 1])
                             (Op t (MemOp El) [Var t 0; Var t 1])
                             (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
    | Src Asub_unsafe => Op t (MemOp El) xs
    | Src Aupdate => Let t xs (If t (Op t (MemOp BoundsCheckArray) [Var t 1; Var t 2])
                                (Op t (MemOp Update) [Var t 0; Var t 1; Var t 2])
                                (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
    | Src Aupdate_unsafe => Op t (MemOp Update) xs
    | Src Aw8ScanEq => compile_scan t F xs
    | Src Aw8ScanNeq => compile_scan t T xs
    | Src StrScanEq => compile_scan t F xs
    | Src StrScanNeq => compile_scan t T xs
    | Src Aw8sub => Let t xs (If t (Op t (MemOp (BoundsCheckByte F)) [Var t 0; Var t 1])
                               (Op t (MemOp DerefByte) [Var t 0; Var t 1])
                               (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
    | Src Aw8sub_unsafe => Op t (MemOp DerefByte) xs
    | Src Aw8update => Let t xs (If t (Op t (MemOp (BoundsCheckByte F)) [Var t 1; Var t 2])
                                  (Op t (MemOp UpdateByte) [Var t 0; Var t 1; Var t 2])
                                  (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
    | Src Aw8update_unsafe => Op t (MemOp UpdateByte) xs
    | Src Aw8subBit => Let t xs (If t (Op t (MemOp BoundsCheckBit) [Var t 0; Var t 1])
                                  (Op t (MemOp DerefBit) [Var t 0; Var t 1])
                                  (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
    | Src Aw8updateBit => Let t xs (If t (Op t (MemOp BoundsCheckBit) [Var t 1; Var t 2])
                                     (Op t (MemOp UpdateBit) [Var t 0; Var t 1; Var t 2])
                                     (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
    | Src Aw8subBit_unsafe => Op t (MemOp DerefBit) xs
    | Src Aw8updateBit_unsafe => Op t (MemOp UpdateBit) xs
    | Src Strsub => Let t xs (If t (Op t (MemOp (BoundsCheckByte F)) [Var t 0; Var t 1])
                               (Op t (MemOp DerefByteVec) [Var t 0; Var t 1])
                               (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
    | Src Strsub_unsafe => Op t (MemOp DerefByteVec) xs
    | Src Eval => Op t Install xs
    | Src (ThunkOp op) => Op t (ThunkOp op) xs
    | Src (Arith a ty) => compile_arith t a ty xs
    | Src (UnsafeIndexArith a) =>
        compile_unsafe_index t (\ys. compile_smallnum_arith t a ys) xs
    | Src (UnsafeIndexTest test) =>
        compile_unsafe_index t (\ys. compile_smallnum_test t test ys) xs
    | Src (FromTo (WordT W8) IntT) => arg1 xs (\x. x)
    | Src (FromTo (WordT W64) IntT) => Op t (WordOp WordToInt) xs
    | Src (FromTo IntT (WordT W8)) =>
        (* avoid the division when the int is already a byte *)
        Let t xs (If t (Op t (IntOp Less) [Op None (IntOp (Const 0)) []; Var t 0])
                   (Op t (IntOp Mod) [Op None (IntOp (Const 256)) []; Var t 0])
                   (If t (Op t (IntOp Less) [Op None (IntOp (Const 256)) []; Var t 0])
                     (Var t 0)
                     (Op t (IntOp Mod) [Op None (IntOp (Const 256)) []; Var t 0])))
    | Src (FromTo IntT (WordT W64)) => Op t (WordOp WordFromInt) xs
    | Src (FromTo IntT CharT) => Let t xs (If t (Op t (IntOp Less) [Op None (IntOp (Const 0)) []; Var t 0])
                        (Raise t (Op t (BlockOp (Cons (runtime_exn_tag chr_tag))) []))
                        (If t (Op t (IntOp Less) [Var t 0; Op None (IntOp (Const 255)) []])
                          (Raise t (Op t (BlockOp (Cons (runtime_exn_tag chr_tag))) []))
                          (Var t 0)))
    | Src (FromTo Float64T (WordT W64)) => Let None xs (Var None 0)
    | Src (FromTo (WordT W64) Float64T) => Let None xs (Var None 0)
    | Src _ => Let None xs (Var None 0) -/
def compile_op (t : tra) (op : flatLang.op) (xs : List exp) : exp :=
  match op with
  | .TagLenEq tag n => Op t (BlockOp (.TagLenEq tag n)) xs
  | .LenEq n => Op t (BlockOp (.LenEq n)) xs
  | .El n => arg1 xs (fun x => Op t (MemOp .El) [Op .None (IntOp (Const (Int.ofNat n))) [], x])
  | .GlobalVarAlloc n => Let t xs (Op t (GlobOp AllocGlobal) [Op t (IntOp (Const (Int.ofNat n))) []])
  | .GlobalVarInit n => Op t (GlobOp (SetGlobal (n + 1))) xs
  | .GlobalVarLookup n => Op t (GlobOp (Global (n + 1))) xs
  | .Id => arg1 xs (fun x => x)
  | .Src .Opapp => arg2 xs (fun x f => App t none f [x])
  | .Src .Opassign => arg2 xs (fun x y => Op t (MemOp Update) [x, Op .None (IntOp (Const 0)) [], y])
  | .Src .Opref => Op t (MemOp Ref) xs
  | .Src .ConfigGC => Op t (MemOp .ConfigGC) xs
  | .Src .Equality => Op t (BlockOp .Equal) xs
  | .Src .PolyCompare => Op t (BlockOp .PolyCompare) xs
  | .Src .PtrEq => Op t (BlockOp PtrEqual) xs
  | .Src (.FFI n) => Op t (.FFI n) xs
  | .Src .ListAppend => Op t (BlockOp .ListAppend) xs
  | .Src .Vlength => Op t (BlockOp LengthBlock) xs
  | .Src .Alength => Op t (MemOp Length) xs
  | .Src .Implode => Op t (MemOp FromListByte) xs
  | .Src .Explode => Op t (MemOp ToListByte) xs
  | .Src .Strlen => Op t (MemOp LengthByteVec) xs
  | .Src .Strcat => Op t (MemOp ConcatByteVec) xs
  | .Src .CopyVecVec => Let t xs (CopyWord_checked t False True)
  | .Src .CopyVecArr => Let t xs (CopyWord_checked t False False)
  | .Src .CopyArrVec => Let t xs (CopyWord_checked t True True)
  | .Src .CopyArrArr => Let t xs (CopyWord_checked t True False)
  | .Src .CopyStrStr => Let t xs (CopyByteStr t)
  | .Src .CopyStrAw8 => Let t xs (CopyByteAw8 t)
  | .Src .CopyAw8Str => Let t xs (CopyByteStr t)
  | .Src .CopyAw8Aw8 => Let t xs (CopyByteAw8 t)
  | .Src .XorAw8Str_unsafe => Op t (MemOp XorByte) xs
  | .Src .VfromList => Op t (BlockOp (FromList 0)) xs
  | .Src (.Test test test_ty) =>
      match test_ty with
      | .BoolT => Op t (BlockOp (BoolTest test)) xs
      | .CharT => Op t (WordOp (WordTest .W8 test)) xs
      | .WordT .W8 => Op t (WordOp (WordTest .W8 test)) xs
      | .IntT =>
          match test with
          | .Compare .Lt => Op t (IntOp Less) xs
          | .Compare .Leq => Op t (IntOp LessEq) xs
          | .Compare .Gt => Op t (IntOp Greater) xs
          | .Compare .Geq => Op t (IntOp GreaterEq) xs
          | _ => Op t (BlockOp .Equal) xs
      | .Float64T =>
          match test with
          | .Compare .Lt => Op t (WordOp (FP_cmp .FP_Less)) xs
          | .Compare .Leq => Op t (WordOp (FP_cmp .FP_LessEqual)) xs
          | .Compare .Gt => Op t (WordOp (FP_cmp .FP_Greater)) xs
          | .Compare .Geq => Op t (WordOp (FP_cmp .FP_GreaterEqual)) xs
          | _ => Op t (WordOp (FP_cmp .FP_Equal)) xs
      | .StrT =>
          match test with
          | .Compare opb => Op t (MemOp (StringCmp False opb)) xs
          | .AltCompare opb => Op t (MemOp (StringCmp True opb)) xs
          | _ => Op t (BlockOp .Equal) xs
      | _ => Op t (BlockOp .Equal) xs
  | .Src .Aw8length => Op t (MemOp LengthByte) xs
  | .Src .AallocFixed => Op t (MemOp Ref) xs
  | .Src .Aalloc =>
      Let t xs (If t (Op t (IntOp Less) [Op t (IntOp (Const 0)) [], Var t 1])
        (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) []))
        (Op t (MemOp RefArray) [Var t 0, Var t 1]))
  | .Src .Aw8alloc =>
      Let t xs (If t (Op t (IntOp Less) [Op t (IntOp (Const 0)) [], Var t 1])
        (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) []))
        (Op t (MemOp (RefByte False)) [Var t 0, Var t 1]))
  | .Src .Vsub =>
      Let t xs (If t (Op t (BlockOp BoundsCheckBlock) [Var t 0, Var t 1])
        (Op t (MemOp .El) [Var t 0, Var t 1])
        (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
  | .Src .Vsub_unsafe => Op t (MemOp .El) xs
  | .Src .Asub =>
      Let t xs (If t (Op t (MemOp BoundsCheckArray) [Var t 0, Var t 1])
        (Op t (MemOp .El) [Var t 0, Var t 1])
        (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
  | .Src .Asub_unsafe => Op t (MemOp .El) xs
  | .Src .Aupdate =>
      Let t xs (If t (Op t (MemOp BoundsCheckArray) [Var t 1, Var t 2])
        (Op t (MemOp Update) [Var t 0, Var t 1, Var t 2])
        (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
  | .Src .Aupdate_unsafe => Op t (MemOp Update) xs
  | .Src .Aw8ScanEq => compile_scan t False xs
  | .Src .Aw8ScanNeq => compile_scan t True xs
  | .Src .StrScanEq => compile_scan t False xs
  | .Src .StrScanNeq => compile_scan t True xs
  | .Src .Aw8sub =>
      Let t xs (If t (Op t (MemOp (BoundsCheckByte False)) [Var t 0, Var t 1])
        (Op t (MemOp DerefByte) [Var t 0, Var t 1])
        (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
  | .Src .Aw8sub_unsafe => Op t (MemOp DerefByte) xs
  | .Src .Aw8update =>
      Let t xs (If t (Op t (MemOp (BoundsCheckByte False)) [Var t 1, Var t 2])
        (Op t (MemOp UpdateByte) [Var t 0, Var t 1, Var t 2])
        (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
  | .Src .Aw8update_unsafe => Op t (MemOp UpdateByte) xs
  | .Src .Aw8subBit =>
      Let t xs (If t (Op t (MemOp BoundsCheckBit) [Var t 0, Var t 1])
        (Op t (MemOp DerefBit) [Var t 0, Var t 1])
        (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
  | .Src .Aw8updateBit =>
      Let t xs (If t (Op t (MemOp BoundsCheckBit) [Var t 1, Var t 2])
        (Op t (MemOp UpdateBit) [Var t 0, Var t 1, Var t 2])
        (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
  | .Src .Aw8subBit_unsafe => Op t (MemOp DerefBit) xs
  | .Src .Aw8updateBit_unsafe => Op t (MemOp UpdateBit) xs
  | .Src .Strsub =>
      Let t xs (If t (Op t (MemOp (BoundsCheckByte False)) [Var t 0, Var t 1])
        (Op t (MemOp DerefByteVec) [Var t 0, Var t 1])
        (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
  | .Src .Strsub_unsafe => Op t (MemOp DerefByteVec) xs
  | .Src .Eval => Op t Install xs
  | .Src (.ThunkOp op) => Op t (.ThunkOp op) xs
  | .Src (.Arith a ty) => compile_arith t a ty xs
  | .Src (.UnsafeIndexArith a) => compile_unsafe_index t (fun ys => compile_smallnum_arith t a ys) xs
  | .Src (.UnsafeIndexTest test) => compile_unsafe_index t (fun ys => compile_smallnum_test t test ys) xs
  | .Src (.FromTo (.WordT .W8) .IntT) => arg1 xs (fun x => x)
  | .Src (.FromTo (.WordT .W64) .IntT) => Op t (WordOp WordToInt) xs
  | .Src (.FromTo .IntT (.WordT .W8)) =>
      Let t xs (If t (Op t (IntOp Less) [Op .None (IntOp (Const 0)) [], Var t 0])
        (Op t (IntOp .Mod) [Op .None (IntOp (Const 256)) [], Var t 0])
        (If t (Op t (IntOp Less) [Op .None (IntOp (Const 256)) [], Var t 0])
          (Var t 0)
          (Op t (IntOp .Mod) [Op .None (IntOp (Const 256)) [], Var t 0])))
  | .Src (.FromTo .IntT (.WordT .W64)) => Op t (WordOp WordFromInt) xs
  | .Src (.FromTo .IntT .CharT) =>
      Let t xs (If t (Op t (IntOp Less) [Op .None (IntOp (Const 0)) [], Var t 0])
        (Raise t (Op t (BlockOp (Cons (runtime_exn_tag chr_tag))) []))
        (If t (Op t (IntOp Less) [Var t 0, Op .None (IntOp (Const 255)) []])
          (Raise t (Op t (BlockOp (Cons (runtime_exn_tag chr_tag))) []))
          (Var t 0)))
  | .Src (.FromTo .Float64T (.WordT .W64)) => Let .None xs (Var .None 0)
  | .Src (.FromTo (.WordT .W64) .Float64T) => Let .None xs (Var .None 0)
  | .Src _ => Let .None xs (Var .None 0)

/- HOL4: join_strings (x:mlstring$mlstring) y =
    if mlstring$strlen x = 0 then y
    else mlstring$concat [x; implode "_"; y] -/
def join_strings (x y : mlstring) : mlstring :=
  if strlen x = 0 then y else mlstring.concat [x, mlstring.implode (HOL.lit "_"), y]

/- HOL4: dest_nop op e =
    if op = Src (FromTo IntT (WordT W8)) then
      (case e of
       | [App _ op1 [x]] => (if op1 = Src (FromTo CharT IntT) then SOME x else NONE)
       | _ => NONE)
    else if op = Src (FromTo IntT CharT) then
      (case e of
       | [App _ op1 [x]] => (if op1 = Src (FromTo (WordT W8) IntT) then SOME x else NONE)
       | _ => NONE)
    else NONE -/
def dest_nop (op : flatLang.op) (e : List flatLang.exp) : Option flatLang.exp :=
  if op = .Src (.FromTo .IntT (.WordT .W8)) then
    match e with
    | [.App _ op1 [x]] => if op1 = .Src (.FromTo .CharT .IntT) then some x else none
    | _ => none
  else if op = .Src (.FromTo .IntT .CharT) then
    match e with
    | [.App _ op1 [x]] => if op1 = .Src (.FromTo (.WordT .W8) .IntT) then some x else none
    | _ => none
  else none

/- HOL4: dest_Constant (Op t (BlockOp (Constant c)) []) = SOME c ∧
  dest_Constant (Op t (IntOp (Const i)) []) = SOME (ConstInt i) ∧
  dest_Constant (Op t (BlockOp (Cons n)) []) = SOME (ConstCons n []) ∧
  dest_Constant _ = NONE -/
def dest_Constant : exp → Option const
  | .Op _ (.BlockOp (.Constant c)) [] => some c
  | .Op _ (.IntOp (.Const i)) [] => some (ConstInt i)
  | .Op _ (.BlockOp (.Cons n)) [] => some (ConstCons n [])
  | _ => none

/- HOL4: dest_Constants [] = SOME [] ∧
  dest_Constants (c::cs) =
    case dest_Constant c of
    | NONE => NONE
    | SOME x => case dest_Constants cs of
                | NONE => NONE
                | SOME xs => SOME (x::xs) -/
def dest_Constants : List exp → Option (List const)
  | [] => some []
  | c :: cs =>
      match dest_Constant c with
      | none => none
      | some x =>
          match dest_Constants cs with
          | none => none
          | some xs => some (x :: xs)

/- HOL4: SmartCons t tag xs =
    if NULL xs then Op t (BlockOp (Cons tag)) [] else
    case dest_Constants xs of
    | NONE => Op t (BlockOp (Cons tag)) xs
    | SOME cs => Op t (BlockOp (Constant (ConstCons tag (REVERSE cs)))) [] -/
def SmartCons (t : tra) (tag : Nat) (xs : List exp) : exp :=
  if NULL xs then Op t (BlockOp (Cons tag)) []
  else
    match dest_Constants xs with
    | none => Op t (BlockOp (Cons tag)) xs
    | some cs => Op t (BlockOp (Constant (ConstCons tag (REVERSE cs)))) []

namespace Aux

theorem sizeOf_append {α : Type} [SizeOf α] (xs ys : List α) :
    sizeOf (xs ++ ys) + 1 = sizeOf xs + sizeOf ys := by
  induction xs with
  | nil => simp; omega
  | cons x xs ih => simp; omega

theorem sizeOf_reverse {α : Type} [SizeOf α] (xs : List α) : sizeOf (REVERSE xs) = sizeOf xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have := sizeOf_append xs.reverse [x]
    simp [REVERSE] at *
    omega

theorem list_size_pos {α : Type} [SizeOf α] (xs : List α) : 0 < sizeOf xs := by
  cases xs <;> simp <;> omega

theorem dest_nop_size{op : flatLang.op} {es : List flatLang.exp} {x : flatLang.exp}
    (h : dest_nop op es = some x) : sizeOf x < sizeOf es := by
  unfold dest_nop at h
  split at h
  · split at h
    · split at h
      · cases h; simp; omega
      · cases h
    · cases h
  · split at h
    · split at h
      · split at h
        · cases h; simp; omega
        · cases h
      · cases h
    · cases h

theorem dest_pat_size {pes : List (flatLang.pat × flatLang.exp)} {v : mlstring} {x : flatLang.exp}
    (h : dest_pat pes = some (v, x)) : sizeOf x < sizeOf pes := by
  unfold dest_pat at h
  split at h
  · cases h; simp; omega
  · cases h

end Aux

/- HOL4: (compile m [] = []) /\
  (compile m (x::y::xs) = compile m [x] ++ compile m (y::xs)) /\
  (compile m [flatLang$Raise t e] = [closLang$Raise t (HD (compile m [e]))]) /\
  (compile m [Lit t l] = [compile_lit t l]) /\
  (compile m [Var_local t v] = [Var t (findi (SOME v) m)]) /\
  (compile m [Con t n es] =
     let tag = (case n of SOME (t,ty) => encode_ctor_tag t ty | _ => 0) in
       [SmartCons t tag (compile m (REVERSE es))]) /\
  (compile m [App t op es] =
     case dest_nop op es of
     | SOME e => compile m [e]
     | NONE => [compile_op t op (compile m (REVERSE es))]) /\
  (compile m [Fun t v e] =
     [Fn t NONE NONE 1 (HD (compile (SOME v::m) [e]))]) /\
  (compile m [If t x1 x2 x3] =
     [If t (HD (compile m [x1]))
           (HD (compile m [x2]))
           (HD (compile m [x3]))]) /\
  (compile m [Let t vo e1 e2] =
     [Let t (compile m [e1]) (HD (compile (vo::m) [e2]))]) /\
  (compile m [Mat t e pes] = [Op t (IntOp (Const 0)) []]) /\
  (compile m [Handle t e pes] =
     case dest_pat pes of
     | SOME (v,h) => [Handle t (HD (compile m [e])) (HD (compile (SOME v::m) [h]))]
     | _ => compile m [e]) /\
  (compile m [Letrec t funs e] =
     let new_m = MAP (\n. SOME (FST n)) funs ++ m in
       [Letrec (MAP (\n. join_strings t (FST n)) funs) NONE NONE
          (MAP ( \ (f,v,x). (1, HD (compile (SOME v :: new_m) [x]))) funs)
          (HD (compile new_m [e]))]) /\
  (compile m [flatLang$Tick t e] =
     [closLang$Let t [HD (compile m [e])] (closLang$Tick t (Var t 0))]) -/
def compile (m : List (Option mlstring)) : List flatLang.exp → List exp
  | [] => []
  | x :: y :: xs => compile m [x] ++ compile m (y :: xs)
  | [.Raise t e] => [Raise t (HD (compile m [e]))]
  | [.Lit t l] => [compile_lit t l]
  | [.Var_local t v] => [Var t (findi (some v) m)]
  | [.Con t n es] =>
      let tag := match n with
        | some (t, ty) => flatLang.encode_ctor_tag t ty
        | _ => 0
      [SmartCons t tag (compile m (REVERSE es))]
  | [.App t op es] =>
      match _h : dest_nop op es with
      | some e => compile m [e]
      | none => [compile_op t op (compile m (REVERSE es))]
  | [.Fun t v e] => [Fn t none none 1 (HD (compile (some v :: m) [e]))]
  | [.If t x1 x2 x3] => [If t (HD (compile m [x1])) (HD (compile m [x2])) (HD (compile m [x3]))]
  | [.Let t vo e1 e2] => [Let t (compile m [e1]) (HD (compile (vo :: m) [e2]))]
  | [.Mat t _ _] => [Op t (IntOp (Const 0)) []]
  | [.Handle t e pes] =>
      match _h : dest_pat pes with
      | some (v, h) => [Handle t (HD (compile m [e])) (HD (compile (some v :: m) [h]))]
      | none => compile m [e]
  | [.Letrec t funs e] =>
      let new_m := MAP (fun n => some n.1) funs ++ m
      [Letrec (MAP (fun n => join_strings t n.1) funs) none none
        (funs.map fun q => (1, HD (compile (some q.2.1 :: new_m) [q.2.2])))
        (HD (compile new_m [e]))]
  | [.Tick t e] => [Let t [HD (compile m [e])] (Tick t (Var t 0))]
termination_by es => sizeOf es
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := Aux.list_size_pos xs; omega)
    | (rw [Aux.sizeOf_reverse]; omega)
    | (have := Aux.dest_nop_size _h; omega)
    | (have := Aux.dest_pat_size _h; omega)
    | hol_decr

/- HOL4: compile_decs [] = [] /\
  compile_decs (e::xs) = compile [] [e] ++ compile_decs xs -/
def compile_decs : List flatLang.exp → List exp
  | [] => []
  | e :: xs => compile [] [e] ++ compile_decs xs

/- HOL4: compile_prog xs =
    attach_interpreter (compile_decs xs) -/
def compile_prog (xs : List flatLang.exp) : List exp := attach_interpreter (compile_decs xs)

/- HOL4: inc_compile_decs decs =
    let xs = compile_decs decs ++ compile_decs [Con None NONE []] in
      (insert_interp xs,[]) -/
def inc_compile_decs {α : Type} (decs : List flatLang.exp) : List exp × List α :=
  let xs := compile_decs decs ++ compile_decs [.Con .None none []]
  (insert_interp xs, [])

/-! Theorem statements, in the order of the HOL4 script. -/

/- HOL4: dest_pat x =
    pmatch x of [(Pvar v, h)] => SOME (v:mlstring,h) | _ => NONE -/
theorem dest_pat_pmatch {α : Type} {x : List (flatLang.pat × α)} :
    dest_pat x =
      (match x with
        | [(.Pvar v, h)] => some (v, h)
        | _ => none) := by
  unfold dest_pat
  split <;> simp_all <;> split <;> grind

/- HOL4: dest_pat pes = SOME (p_1,p_2) <=> pes = [(Pvar p_1, p_2)] -/
theorem dest_pat_thm {α : Type} {pes : List (flatLang.pat × α)} {p_1 : mlstring} {p_2 : α} :
    dest_pat pes = some (p_1, p_2) ↔ pes = [(flatLang.pat.Pvar p_1, p_2)] := by
  unfold dest_pat
  split <;> grind

/- HOL4: arg1 xs f =
    pmatch xs of [x] => f x | _ => closLang$Let None xs (Var None 0) -/
theorem arg1_pmatch {xs : List exp} {f : exp → exp} :
    arg1 xs f =
      (match xs with
        | [x] => f x
        | _ => Let .None xs (Var .None 0)) := by unfold arg1; split <;> rfl

/- HOL4: arg2 xs f =
    pmatch xs of [x; y] => f x y | _ => closLang$Let None xs (Var None 0) -/
theorem arg2_pmatch {xs : List exp} {f : exp → exp → exp} :
    arg2 xs f =
      (match xs with
        | [x, y] => f x y
        | _ => Let .None xs (Var .None 0)) := by unfold arg2; split <;> rfl

/- HOL4: dest_nop op es = SOME x ⇔
    (∃t. op = Src (FromTo IntT (WordT W8)) ∧ es = [App t (Src (FromTo CharT IntT)) [x]]) ∨
    (∃t. op = Src (FromTo IntT CharT) ∧ es = [App t (Src (FromTo (WordT W8) IntT)) [x]]) -/
theorem dest_nop_thm {op : flatLang.op} {es : List flatLang.exp} {x : flatLang.exp} :
    dest_nop op es = some x ↔
      (∃ t, op = .Src (.FromTo .IntT (.WordT .W8)) ∧
        es = [flatLang.exp.App t (.Src (.FromTo .CharT .IntT)) [x]]) ∨
      (∃ t, op = .Src (.FromTo .IntT .CharT) ∧
        es = [flatLang.exp.App t (.Src (.FromTo (.WordT .W8) .IntT)) [x]]) := by
  unfold dest_nop
  constructor
  · intro h
    repeat' split at h
    all_goals try contradiction
    · left; cases h; rename_i t op1 h1; exact ⟨t,by assumption,by simp [h1]⟩
    · right; cases h; rename_i t op1 h1; exact ⟨t,by assumption,by simp [h1]⟩
  · rintro (⟨t,rfl,rfl⟩ | ⟨t,rfl,rfl⟩) <;> simp

/- HOL4: dest_Constant xs =
    pmatch xs of
    | Op t (BlockOp (Constant x)) [] => SOME x
    | Op t (IntOp (Const i)) [] => SOME (ConstInt i)
    | Op t (BlockOp (Cons n)) [] => SOME (ConstCons n [])
    | _ => NONE -/
theorem dest_Constant_pmatch {xs : exp} :
    dest_Constant xs =
      (match xs with
        | .Op _ (.BlockOp (.Constant x)) [] => some x
        | .Op _ (.IntOp (.Const i)) [] => some (ConstInt i)
        | .Op _ (.BlockOp (.Cons n)) [] => some (ConstCons n [])
        | _ => none) := by
  unfold dest_Constant
  split <;> rfl

/- HOL4: !m xs. LENGTH (compile m xs) = LENGTH xs -/
theorem LENGTH_compile :
    ∀ (m : List (Option mlstring)) (xs : List flatLang.exp),
      LENGTH (compile m xs) = LENGTH xs := by
  intro m xs
  induction m, xs using compile.induct
  case case6 m t n es ih => rcases n with _ | ⟨a,b⟩ <;> simp [compile]
  all_goals rw [compile]
  all_goals first | rfl | (simp_all; omega) | (split <;> simp_all)

/- HOL4: compile m (x::xs) <> [] -/
theorem compile_NOT_NIL {m : List (Option mlstring)} {x : flatLang.exp}
    {xs : List flatLang.exp} : compile m (x :: xs) ≠ [] := by
  intro h
  have := LENGTH_compile m (x :: xs)
  simp [h] at this

/- HOL4: [HD (compile m [x])] = compile m [x] -/
theorem HD_compile {m : List (Option mlstring)} {x : flatLang.exp} :
    [HD (compile m [x])] = compile m [x] := by
  have h := LENGTH_compile m [x]
  obtain ⟨y,hy⟩ := List.length_eq_one_iff.mp h
  rw [hy]
  rfl

end flat_to_clos
