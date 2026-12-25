import CakeML.Candle.Standard.Monadic.HolKernelProof

noncomputable section
open Classical
namespace compute_syntax
open HOL mlstring holSyntax

/- HOL4: Overload Num = “Tyapp «num» []”; -/
abbrev NumTy := Tyapp (mlit "num") []

/- HOL4: Overload "_X" = “Var «x» Bool”; -/
abbrev _X := Var (mlit "x") holSyntax.Bool

/- HOL4: Overload "_Y" = “Var «y» Bool”; -/
abbrev _Y := Var (mlit "y") holSyntax.Bool

/- HOL4: Overload "_TRUE" = “Const «T» Bool”; -/
abbrev _TRUE := Const (mlit "T") holSyntax.Bool

/- HOL4: Overload "_FALSE" = “Const «F» Bool”; -/
abbrev _FALSE := Const (mlit "F") holSyntax.Bool

/- HOL4: Overload "_COND_TM" =
  “Const «COND» (Fun Bool (Fun Num (Fun Num Num)))”; -/
abbrev _COND_TM := Const (mlit "COND") (Fun holSyntax.Bool (Fun NumTy (Fun NumTy NumTy)))

/- HOL4: Overload "_COND" = “λt t1 t2. Comb (Comb (Comb _COND_TM t) t1) t2”; -/
abbrev _COND := fun t t1 t2 => Comb (Comb (Comb _COND_TM t) t1) t2

/- HOL4: Overload "_IF_TM" =
  “Const «COND» (Fun Bool (Fun Bool (Fun Bool Bool)))”; -/
abbrev _IF_TM := Const (mlit "COND") (Fun holSyntax.Bool (Fun holSyntax.Bool (Fun holSyntax.Bool holSyntax.Bool)))

/- HOL4: Overload "_IF" = “λt t1 t2. Comb (Comb (Comb _IF_TM t) t1) t2”; -/
abbrev _IF := fun t t1 t2 => Comb (Comb (Comb _IF_TM t) t1) t2

/- HOL4: Overload "_0" = “Const «_0» Num”; -/
abbrev _0 := Const (mlit "_0") NumTy

/- HOL4: Overload "_SUC_TM" = “Const «SUC» (Fun Num Num)”; -/
abbrev _SUC_TM := Const (mlit "SUC") (Fun NumTy NumTy)

/- HOL4: Overload "_SUC" = “λtm. Comb _SUC_TM tm”; -/
abbrev _SUC := fun tm => Comb _SUC_TM tm

/- HOL4: Overload "_BIT0_TM" = “Const «BIT0» (Fun Num Num)”; -/
abbrev _BIT0_TM := Const (mlit "BIT0") (Fun NumTy NumTy)

/- HOL4: Overload "_BIT0" = “λtm. Comb _BIT0_TM tm”; -/
abbrev _BIT0 := fun tm => Comb _BIT0_TM tm

/- HOL4: Overload "_BIT1_TM" = “Const «BIT1» (Fun Num Num)”; -/
abbrev _BIT1_TM := Const (mlit "BIT1") (Fun NumTy NumTy)

/- HOL4: Overload "_BIT1" = “λtm. Comb _BIT1_TM tm”; -/
abbrev _BIT1 := fun tm => Comb _BIT1_TM tm

/- HOL4: Overload "_N" = “Var «n» Num”; -/
abbrev _N := Var (mlit "n") NumTy

/- HOL4: Overload "_M" = “Var «m» Num”; -/
abbrev _M := Var (mlit "m") NumTy

/- HOL4: Overload "_ADD_TM" = “Const «+» (Fun Num (Fun Num Num))”; -/
abbrev _ADD_TM := Const (mlit "+") (Fun NumTy (Fun NumTy NumTy))

/- HOL4: Overload "_ADD" = “λt1 t2. Comb (Comb _ADD_TM t1) t2”; -/
abbrev _ADD := fun t1 t2 => Comb (Comb _ADD_TM t1) t2

/- HOL4: Overload "_SUB_TM" = “Const «-» (Fun Num (Fun Num Num))”; -/
abbrev _SUB_TM := Const (mlit "-") (Fun NumTy (Fun NumTy NumTy))

/- HOL4: Overload "_SUB" = “λt1 t2. Comb (Comb _SUB_TM t1) t2”; -/
abbrev _SUB := fun t1 t2 => Comb (Comb _SUB_TM t1) t2

/- HOL4: Overload "_MUL_TM" = “Const «*» (Fun Num (Fun Num Num))”; -/
abbrev _MUL_TM := Const (mlit "*") (Fun NumTy (Fun NumTy NumTy))

/- HOL4: Overload "_MUL" = “λt1 t2. Comb (Comb _MUL_TM t1) t2”; -/
abbrev _MUL := fun t1 t2 => Comb (Comb _MUL_TM t1) t2

/- HOL4: Overload "_MOD_TM" = “Const «MOD» (Fun Num (Fun Num Num))”; -/
abbrev _MOD_TM := Const (mlit "MOD") (Fun NumTy (Fun NumTy NumTy))

/- HOL4: Overload "_MOD" = “λt1 t2. Comb (Comb _MOD_TM t1) t2”; -/
abbrev _MOD := fun t1 t2 => Comb (Comb _MOD_TM t1) t2

/- HOL4: Overload "_DIV_TM" = “Const «DIV» (Fun Num (Fun Num Num))”; -/
abbrev _DIV_TM := Const (mlit "DIV") (Fun NumTy (Fun NumTy NumTy))

/- HOL4: Overload "_DIV" = “λt1 t2. Comb (Comb _DIV_TM t1) t2”; -/
abbrev _DIV := fun t1 t2 => Comb (Comb _DIV_TM t1) t2

/- HOL4: Overload "_LESS_TM" = “Const «<» (Fun Num (Fun Num Bool))”; -/
abbrev _LESS_TM := Const (mlit "<") (Fun NumTy (Fun NumTy holSyntax.Bool))

/- HOL4: Overload "_LESS" = “λt1 t2. Comb (Comb _LESS_TM t1) t2”; -/
abbrev _LESS := fun t1 t2 => Comb (Comb _LESS_TM t1) t2

/- HOL4: Overload "_NUMERAL_TM" = “Const «NUMERAL» (Fun Num Num)”; -/
abbrev _NUMERAL_TM := Const (mlit "NUMERAL") (Fun NumTy NumTy)

/- HOL4: Overload "_NUMERAL" = “λtm. Comb _NUMERAL_TM tm”; -/
abbrev _NUMERAL := fun tm => Comb _NUMERAL_TM tm

/- HOL4: Overload Cexp = “Tyapp «cval» []”; -/
abbrev Cexp := Tyapp (mlit "cval") []

/- HOL4: Overload Cexp_list = “Tyapp «list» [Cexp]”; -/
abbrev Cexp_list := Tyapp (mlit "list") [Cexp]

/- HOL4: Overload "_P1" = “Var «p1» Cexp”; -/
abbrev _P1 := Var (mlit "p1") Cexp

/- HOL4: Overload "_P2" = “Var «p2» Cexp”; -/
abbrev _P2 := Var (mlit "p2") Cexp

/- HOL4: Overload "_Q1" = “Var «q1» Cexp”; -/
abbrev _Q1 := Var (mlit "q1") Cexp

/- HOL4: Overload "_Q2" = “Var «q2» Cexp”; -/
abbrev _Q2 := Var (mlit "q2") Cexp

/- HOL4: Overload "_CS" = “Var «cs» Cexp_list”; -/
abbrev _CS := Var (mlit "cs") Cexp_list

/- HOL4: Overload "_CEXP_NUM_TM" = “Const «Cexp_num» (Fun Num Cexp)”; -/
abbrev _CEXP_NUM_TM := Const (mlit "Cexp_num") (Fun NumTy Cexp)

/- HOL4: Overload "_CEXP_NUM" = “λtm. Comb _CEXP_NUM_TM tm”; -/
abbrev _CEXP_NUM := fun tm => Comb _CEXP_NUM_TM tm

/- HOL4: Overload "_CEXP_PAIR_TM" = “Const «Cexp_pair» (Fun Cexp (Fun Cexp Cexp))”; -/
abbrev _CEXP_PAIR_TM := Const (mlit "Cexp_pair") (Fun Cexp (Fun Cexp Cexp))

/- HOL4: Overload "_CEXP_PAIR" = “λt1 t2. Comb (Comb _CEXP_PAIR_TM t1) t2”; -/
abbrev _CEXP_PAIR := fun t1 t2 => Comb (Comb _CEXP_PAIR_TM t1) t2

/- HOL4: Overload "_CEXP_VAR_TM" = “Const «Cexp_var» (Fun string_ty Cexp)” -/
abbrev _CEXP_VAR_TM (string_ty : type) := Const (mlit "Cexp_var") (Fun string_ty Cexp)

/- HOL4: Overload "_CEXP_VAR" = “λtm. Comb _CEXP_VAR_TM tm” -/
abbrev _CEXP_VAR (string_ty : type) := fun tm => Comb (_CEXP_VAR_TM string_ty) tm

/- HOL4: Overload "_CEXP_ADD_TM" =
  “Const «Cexp_add» (Fun Cexp (Fun Cexp Cexp))”; -/
abbrev _CEXP_ADD_TM := Const (mlit "Cexp_add") (Fun Cexp (Fun Cexp Cexp))

/- HOL4: Overload "_CEXP_ADD" = “λt1 t2. Comb (Comb _CEXP_ADD_TM t1) t2”; -/
abbrev _CEXP_ADD := fun t1 t2 => Comb (Comb _CEXP_ADD_TM t1) t2

/- HOL4: Overload "_CEXP_SUB_TM" =
  “Const «Cexp_sub» (Fun Cexp (Fun Cexp Cexp))”; -/
abbrev _CEXP_SUB_TM := Const (mlit "Cexp_sub") (Fun Cexp (Fun Cexp Cexp))

/- HOL4: Overload "_CEXP_SUB" = “λt1 t2. Comb (Comb _CEXP_SUB_TM t1) t2”; -/
abbrev _CEXP_SUB := fun t1 t2 => Comb (Comb _CEXP_SUB_TM t1) t2

/- HOL4: Overload "_CEXP_MUL_TM" =
  “Const «Cexp_mul» (Fun Cexp (Fun Cexp Cexp))”; -/
abbrev _CEXP_MUL_TM := Const (mlit "Cexp_mul") (Fun Cexp (Fun Cexp Cexp))

/- HOL4: Overload "_CEXP_MUL" = “λt1 t2. Comb (Comb _CEXP_MUL_TM t1) t2”; -/
abbrev _CEXP_MUL := fun t1 t2 => Comb (Comb _CEXP_MUL_TM t1) t2

/- HOL4: Overload "_CEXP_MOD_TM" =
  “Const «Cexp_mod» (Fun Cexp (Fun Cexp Cexp))”; -/
abbrev _CEXP_MOD_TM := Const (mlit "Cexp_mod") (Fun Cexp (Fun Cexp Cexp))

/- HOL4: Overload "_CEXP_MOD" = “λt1 t2. Comb (Comb _CEXP_MOD_TM t1) t2”; -/
abbrev _CEXP_MOD := fun t1 t2 => Comb (Comb _CEXP_MOD_TM t1) t2

/- HOL4: Overload "_CEXP_DIV_TM" =
  “Const «Cexp_div» (Fun Cexp (Fun Cexp Cexp))”; -/
abbrev _CEXP_DIV_TM := Const (mlit "Cexp_div") (Fun Cexp (Fun Cexp Cexp))

/- HOL4: Overload "_CEXP_DIV" = “λt1 t2. Comb (Comb _CEXP_DIV_TM t1) t2”; -/
abbrev _CEXP_DIV := fun t1 t2 => Comb (Comb _CEXP_DIV_TM t1) t2

/- HOL4: Overload "_CEXP_LESS_TM" =
  “Const «Cexp_less» (Fun Cexp (Fun Cexp Cexp))”; -/
abbrev _CEXP_LESS_TM := Const (mlit "Cexp_less") (Fun Cexp (Fun Cexp Cexp))

/- HOL4: Overload "_CEXP_LESS" = “λt1 t2. Comb (Comb _CEXP_LESS_TM t1) t2”; -/
abbrev _CEXP_LESS := fun t1 t2 => Comb (Comb _CEXP_LESS_TM t1) t2

/- HOL4: Overload "_CEXP_APP_TM" =
  “Const «Cexp_app» (Fun string_ty (Fun Cexp_list Cexp))”; -/
abbrev _CEXP_APP_TM (string_ty : type) := Const (mlit "Cexp_app") (Fun string_ty (Fun Cexp_list Cexp))

/- HOL4: Overload "_CEXP_APP" = “λt1 t2. Comb (Comb _CEXP_APP_TM t1) t2”; -/
abbrev _CEXP_APP (string_ty : type) := fun t1 t2 => Comb (Comb (_CEXP_APP_TM string_ty) t1) t2

/- HOL4: Overload "_CEXP_IF_TM" =
  “Const «Cexp_if» (Fun Cexp (Fun Cexp (Fun Cexp Cexp)))”; -/
abbrev _CEXP_IF_TM := Const (mlit "Cexp_if") (Fun Cexp (Fun Cexp (Fun Cexp Cexp)))

/- HOL4: Overload "_CEXP_IF" = “λt1 t2 t3. Comb (Comb (Comb _CEXP_IF_TM t1) t2) t3”; -/
abbrev _CEXP_IF := fun t1 t2 t3 => Comb (Comb (Comb _CEXP_IF_TM t1) t2) t3

/- HOL4: Overload "_CEXP_FST_TM" = “Const «Cexp_fst» (Fun Cexp Cexp)”; -/
abbrev _CEXP_FST_TM := Const (mlit "Cexp_fst") (Fun Cexp Cexp)

/- HOL4: Overload "_CEXP_FST" = “λtm. Comb _CEXP_FST_TM tm”; -/
abbrev _CEXP_FST := fun tm => Comb _CEXP_FST_TM tm

/- HOL4: Overload "_CEXP_SND_TM" = “Const «Cexp_snd» (Fun Cexp Cexp)”; -/
abbrev _CEXP_SND_TM := Const (mlit "Cexp_snd") (Fun Cexp Cexp)

/- HOL4: Overload "_CEXP_SND" = “λtm. Comb _CEXP_SND_TM tm”; -/
abbrev _CEXP_SND := fun tm => Comb _CEXP_SND_TM tm

/- HOL4: Overload "_CEXP_ISPAIR_TM" = “Const «Cexp_ispair» (Fun Cexp Cexp)”; -/
abbrev _CEXP_ISPAIR_TM := Const (mlit "Cexp_ispair") (Fun Cexp Cexp)

/- HOL4: Overload "_CEXP_ISPAIR" = “λtm. Comb _CEXP_ISPAIR_TM tm”; -/
abbrev _CEXP_ISPAIR := fun tm => Comb _CEXP_ISPAIR_TM tm

/- HOL4: Overload "_CEXP_EQ_TM" = “Const «Cexp_eq» (Fun Cexp (Fun Cexp Cexp))”; -/
abbrev _CEXP_EQ_TM := Const (mlit "Cexp_eq") (Fun Cexp (Fun Cexp Cexp))

/- HOL4: Overload "_CEXP_EQ" = “λt1 t2. Comb (Comb _CEXP_EQ_TM t1) t2”; -/
abbrev _CEXP_EQ := fun t1 t2 => Comb (Comb _CEXP_EQ_TM t1) t2

/- HOL4: Overload "_F" = “Var «f» (Fun Cexp Cexp)”; -/
abbrev _F := Var (mlit "f") (Fun Cexp Cexp)

/- HOL4: Overload "_LET_TM" = “Const «LET» (Fun (Fun Cexp Cexp) (Fun Cexp Cexp))”; -/
abbrev _LET_TM := Const (mlit "LET") (Fun (Fun Cexp Cexp) (Fun Cexp Cexp))

/- HOL4: Overload "_LET" = “λt1 t2. Comb (Comb _LET_TM t1) t2”; -/
abbrev _LET := fun t1 t2 => Comb (Comb _LET_TM t1) t2

/- HOL4: Definition bool2term_def:
  bool2term F = _FALSE ∧
  bool2term T = _TRUE -/
def bool2term (p : Prop) := if p then _TRUE else _FALSE

/- HOL4: Definition num2term_def:
  num2term 0 = _0 ∧
  num2term (SUC n) = _SUC (num2term n) -/
def num2term : Nat → term
  | 0 => _0
  | n+1 => _SUC (num2term n)

/- HOL4: Definition num2bit_def:
  num2bit n =
    if n = 0 then _0 else
    Comb (if n MOD 2 = 0 then _BIT0_TM else _BIT1_TM) (num2bit (n DIV 2)) -/
def num2bit (n : Nat) : term :=
  if n = 0 then _0
  else Comb (if n % 2 = 0 then _BIT0_TM else _BIT1_TM) (num2bit (n / 2))
termination_by n
decreasing_by omega

/- HOL4: Datatype:
  binop = Add | Sub | Mul | Div | Mod | Less | Eq -/
inductive binop where
  | Add | Sub | Mul | Div | Mod | Less | Eq
  deriving Inhabited
export binop (Add Sub Mul Div Mod Less Eq)

/- HOL4: ⊢ ∀x. binop_size x = 0 -/
def binop_size (_ : binop) := 0

/- HOL4: ⊢ num2binop 0 = Add ∧ num2binop 1 = Sub ∧ num2binop 2 = Mul ∧ num2binop 3 = Div ∧ num2binop 4 = Mod ∧
  num2binop 5 = Less ∧ num2binop 6 = Eq -/
opaque num2binop_unspec : Nat → binop

/- HOL4: ⊢ num2binop 0 = Add ∧ num2binop 1 = Sub ∧ num2binop 2 = Mul ∧ num2binop 3 = Div ∧ num2binop 4 = Mod ∧
  num2binop 5 = Less ∧ num2binop 6 = Eq -/
def num2binop : Nat → binop
  | 0 => .Add
  | 1 => .Sub
  | 2 => .Mul
  | 3 => .Div
  | 4 => .Mod
  | 5 => .Less
  | 6 => .Eq
  | m => num2binop_unspec m

/- HOL4: ⊢ binop2num Add = 0 ∧ binop2num Sub = 1 ∧ binop2num Mul = 2 ∧ binop2num Div = 3 ∧ binop2num Mod = 4 ∧
  binop2num Less = 5 ∧ binop2num Eq = 6 -/
def binop2num : binop → Nat
  | .Add => 0
  | .Sub => 1
  | .Mul => 2
  | .Div => 3
  | .Mod => 4
  | .Less => 5
  | .Eq => 6

/- HOL4: ⊢ ∀x v0 v1 v2 v3 v4 v5 v6.
    (case x of Add => v0 | Sub => v1 | Mul => v2 | Div => v3 | Mod => v4 | Less => v5 | Eq => v6) =
    (λm.
       if m < 3 then if m < 1 then v0 else if m = 1 then v1 else v2
       else if m < 4 then v3
       else if m < 5 then v4
       else if m = 5 then v5
       else v6) (binop2num x) -/
def binop_CASE (x : binop) (v0 v1 v2 v3 v4 v5 v6 : α) :=
  match x with
  | .Add => v0
  | .Sub => v1
  | .Mul => v2
  | .Div => v3
  | .Mod => v4
  | .Less => v5
  | .Eq => v6

/- HOL4: Datatype:
  uop = Fst | Snd | Ispair -/
inductive uop where
  | Fst | Snd | Ispair
  deriving Inhabited
export uop (Fst Snd Ispair)

/- HOL4: ⊢ ∀x. uop_size x = 0 -/
def uop_size (_ : uop) := 0

/- HOL4: ⊢ num2uop 0 = Fst ∧ num2uop 1 = Snd ∧ num2uop 2 = Ispair -/
opaque num2uop_unspec : Nat → uop

/- HOL4: ⊢ num2uop 0 = Fst ∧ num2uop 1 = Snd ∧ num2uop 2 = Ispair -/
def num2uop : Nat → uop
  | 0 => .Fst
  | 1 => .Snd
  | 2 => .Ispair
  | m => num2uop_unspec m

/- HOL4: ⊢ uop2num Fst = 0 ∧ uop2num Snd = 1 ∧ uop2num Ispair = 2 -/
def uop2num : uop → Nat
  | .Fst => 0
  | .Snd => 1
  | .Ispair => 2

/- HOL4: ⊢ ∀x v0 v1 v2.
    (case x of Fst => v0 | Snd => v1 | Ispair => v2) = (λm. if m < 1 then v0 else if m = 1 then v1 else v2) (uop2num x) -/
def uop_CASE (x : uop) (v0 v1 v2 : α) :=
  match x with
  | .Fst => v0
  | .Snd => v1
  | .Ispair => v2

/- HOL4: Datatype:
  compute_exp = Pair compute_exp compute_exp
              | Num num
              | Var mlstring
              | App mlstring (compute_exp list)
              | If compute_exp compute_exp compute_exp
              | Let mlstring compute_exp compute_exp
              | Uop uop compute_exp
              | Binop binop compute_exp compute_exp -/
inductive compute_exp where
  | Pair : compute_exp → compute_exp → compute_exp
  | Num : Nat → compute_exp
  | Var : mlstring → compute_exp
  | App : mlstring → List compute_exp → compute_exp
  | If : compute_exp → compute_exp → compute_exp → compute_exp
  | Let : mlstring → compute_exp → compute_exp → compute_exp
  | Uop : uop → compute_exp → compute_exp
  | Binop : binop → compute_exp → compute_exp → compute_exp
  deriving Inhabited
export compute_exp (Pair Num Var App If Let Uop Binop)

/- HOL4: ⊢ (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6. compute_exp_CASE (Pair a0 a1) f f0 f1 f2 f3 f4 f5 f6 = f a0 a1) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 f6. compute_exp_CASE (Num a0) f f0 f1 f2 f3 f4 f5 f6 = f0 a0) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 f6. compute_exp_CASE (Var a0) f f0 f1 f2 f3 f4 f5 f6 = f1 a0) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6. compute_exp_CASE (App a0 a1) f f0 f1 f2 f3 f4 f5 f6 = f2 a0 a1) ∧
  (∀a0 a1 a2 f f0 f1 f2 f3 f4 f5 f6. compute_exp_CASE (If a0 a1 a2) f f0 f1 f2 f3 f4 f5 f6 = f3 a0 a1 a2) ∧
  (∀a0 a1 a2 f f0 f1 f2 f3 f4 f5 f6. compute_exp_CASE (Let a0 a1 a2) f f0 f1 f2 f3 f4 f5 f6 = f4 a0 a1 a2) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6. compute_exp_CASE (Uop a0 a1) f f0 f1 f2 f3 f4 f5 f6 = f5 a0 a1) ∧
  ∀a0 a1 a2 f f0 f1 f2 f3 f4 f5 f6. compute_exp_CASE (Binop a0 a1 a2) f f0 f1 f2 f3 f4 f5 f6 = f6 a0 a1 a2 -/
def compute_exp_CASE (x : compute_exp)
    (f0 : compute_exp → compute_exp → α)
    (f1 : Nat → α)
    (f2 : mlstring → α)
    (f3 : mlstring → List compute_exp → α)
    (f4 : compute_exp → compute_exp → compute_exp → α)
    (f5 : mlstring → compute_exp → compute_exp → α)
    (f6 : uop → compute_exp → α)
    (f7 : binop → compute_exp → compute_exp → α) :=
  match x with
  | Pair x0 x1 => f0 x0 x1
  | Num x0 => f1 x0
  | .Var x0 => f2 x0
  | App x0 x1 => f3 x0 x1
  | If x0 x1 x2 => f4 x0 x1 x2
  | Let x0 x1 x2 => f5 x0 x1 x2
  | Uop x0 x1 => f6 x0 x1
  | Binop x0 x1 x2 => f7 x0 x1 x2

/- HOL4: compute_exp_CONS (internal constructor, no saved equation) -/
opaque compute_exp_CONS : ((compute_exp × compute_exp) ⊕ (Nat) ⊕ (mlstring) ⊕ (mlstring × List compute_exp) ⊕ (compute_exp × compute_exp × compute_exp) ⊕ (mlstring × compute_exp × compute_exp) ⊕ (uop × compute_exp) ⊕ (binop × compute_exp × compute_exp)) → compute_exp

/- HOL4: ⊢ (∀a0 a1. compute_exp_size (Pair a0 a1) = 1 + (compute_exp_size a0 + compute_exp_size a1)) ∧
  (∀a0. compute_exp_size (Num a0) = 1 + a0) ∧ (∀a0. compute_exp_size (Var a0) = 1 + mlstring_size a0) ∧
  (∀a0 a1. compute_exp_size (App a0 a1) = 1 + (mlstring_size a0 + list_size compute_exp_size a1)) ∧
  (∀a0 a1 a2. compute_exp_size (If a0 a1 a2) = 1 + (compute_exp_size a0 + (compute_exp_size a1 + compute_exp_size a2))) ∧
  (∀a0 a1 a2. compute_exp_size (Let a0 a1 a2) = 1 + (mlstring_size a0 + (compute_exp_size a1 + compute_exp_size a2))) ∧
  (∀a0 a1. compute_exp_size (Uop a0 a1) = 1 + (uop_size a0 + compute_exp_size a1)) ∧
  ∀a0 a1 a2. compute_exp_size (Binop a0 a1 a2) = 1 + (binop_size a0 + (compute_exp_size a1 + compute_exp_size a2)) -/
def compute_exp_size : compute_exp → Nat
  | Pair x0 x1 => 1 + (compute_exp_size x0 + (compute_exp_size x1))
  | Num x0 => 1 + (x0)
  | .Var x0 => 1 + (mlstring_size x0)
  | App x0 x1 => 1 + (mlstring_size x0 + ((x1.map (fun z => 1 + compute_exp_size z)).sum))
  | If x0 x1 x2 => 1 + (compute_exp_size x0 + (compute_exp_size x1 + (compute_exp_size x2)))
  | Let x0 x1 x2 => 1 + (mlstring_size x0 + (compute_exp_size x1 + (compute_exp_size x2)))
  | Uop x0 x1 => 1 + (uop_size x0 + (compute_exp_size x1))
  | Binop x0 x1 x2 => 1 + (binop_size x0 + (compute_exp_size x1 + (compute_exp_size x2)))

/- HOL4: Definition cexp_value_def[simp]:
  cexp_value (Num n) = T ∧
  cexp_value (Pair p q) = (cexp_value p ∧ cexp_value q) ∧
  cexp_value _ = F -/
def cexp_value : compute_exp → Prop
  | .Num _ => True
  | .Pair x y => cexp_value x ∧ cexp_value y
  | _ => False

/- HOL4: Definition app_type_def:
  app_type arity = FUNPOW (Fun Cexp) arity Cexp -/
def app_type (arity : Nat) := FUNPOW (Fun Cexp) arity Cexp

/- HOL4: Definition bop2term_def:
  bop2term Add = _CEXP_ADD ∧
  bop2term Sub = _CEXP_SUB ∧
  bop2term Mul = _CEXP_MUL ∧
  bop2term Div = _CEXP_DIV ∧
  bop2term Mod = _CEXP_MOD ∧
  bop2term Less = _CEXP_LESS ∧
  bop2term Eq = _CEXP_EQ -/
def bop2term : binop → term → term → term
  | .Add => _CEXP_ADD
  | .Sub => _CEXP_SUB
  | .Mul => _CEXP_MUL
  | .Div => _CEXP_DIV
  | .Mod => _CEXP_MOD
  | .Less => _CEXP_LESS
  | .Eq => _CEXP_EQ

/- HOL4: Definition uop2term_def:
  uop2term Fst = _CEXP_FST ∧
  uop2term Snd = _CEXP_SND ∧
  uop2term Ispair = _CEXP_ISPAIR -/
def uop2term : uop → term → term
  | .Fst => _CEXP_FST
  | .Snd => _CEXP_SND
  | .Ispair => _CEXP_ISPAIR

/- HOL4: Definition cexp2term_def:
  cexp2term (Num n) = _CEXP_NUM (_NUMERAL (num2bit n)) ∧
  cexp2term (Pair p q) = _CEXP_PAIR (cexp2term p) (cexp2term q) ∧
  cexp2term (Uop uop p) = uop2term uop (cexp2term p) ∧
  cexp2term (Binop bop p q) =  bop2term bop (cexp2term p) (cexp2term q) ∧
  cexp2term (If p q r) = _CEXP_IF (cexp2term p) (cexp2term q) (cexp2term r) ∧
  cexp2term (Let s x y) = _LET (Abs (Var s Cexp) (cexp2term y)) (cexp2term x) ∧
  cexp2term (Var s) = Var s Cexp ∧
  cexp2term (App s cs) =
    FOLDL Comb (Const s (app_type (LENGTH cs))) (MAP cexp2term cs) -/
def cexp2term : compute_exp → term
  | .Num n => _CEXP_NUM (_NUMERAL (num2bit n))
  | .Pair p q => _CEXP_PAIR (cexp2term p) (cexp2term q)
  | .Uop u p => uop2term u (cexp2term p)
  | .Binop b p q => bop2term b (cexp2term p) (cexp2term q)
  | .If p q r => _CEXP_IF (cexp2term p) (cexp2term q) (cexp2term r)
  | .Let s x y => _LET (Abs (holSyntax.Var s Cexp) (cexp2term y)) (cexp2term x)
  | .Var s => holSyntax.Var s Cexp
  | .App s cs => (cs.map cexp2term).foldl Comb (Const s (app_type cs.length))

/- HOL4: Definition SAFEDIV_def:
  SAFEDIV m n = if n = 0 then 0 else m DIV n -/
def SAFEDIV (m n : Nat) := if n = 0 then 0 else m / n

/- HOL4: Definition SAFEMOD_def:
  SAFEMOD m n = if n = 0 then m else m MOD n -/
def SAFEMOD (m n : Nat) := if n = 0 then m else m % n

/- HOL4: app_type 0 = Cexp ∧
  app_type (SUC n) = Fun Cexp (app_type n) -/
theorem app_type_thm (n : Nat) :
    app_type 0 = Cexp ∧ app_type (Nat.succ n) = Fun Cexp (app_type n) := by
  have h (k : Nat) (t : type) :
      FUNPOW (Fun Cexp) k (Fun Cexp t) = Fun Cexp (FUNPOW (Fun Cexp) k t) := by
    induction k generalizing t with
    | zero => rfl
    | succ k ih => exact ih (Fun Cexp t)
  exact ⟨rfl, h n Cexp⟩

end compute_syntax
