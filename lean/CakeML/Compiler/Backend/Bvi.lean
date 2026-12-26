import CakeML.Compiler.Backend.ClosLang

open Classical
noncomputable section
namespace bvi
open HOL closLang

/- HOL4: exp = Var num | If exp exp exp | Let (exp list) exp | Raise exp | Tick exp |
  Call num (num option) (exp list) (exp option) | Force num num | Op op (exp list) |
  LetCall num num num (exp list) exp | Return (exp list) -/
inductive exp where
  | Var : Nat → exp
  | If : exp → exp → exp → exp
  | Let : List exp → exp → exp
  | Raise : exp → exp
  | Tick : exp → exp
  | Call : Nat → Option Nat → List exp → Option exp → exp
  | Force : Nat → Nat → exp
  | Op : closLang.op → List exp → exp
  | LetCall : Nat → Nat → Nat → List exp → exp → exp
  | Return : List exp → exp
  deriving Inhabited
export bvi.exp (Var If Let Raise Tick Call Force Op LetCall Return)

/- HOL4: exp_CONS is the datatype representation constructor for exp -/
opaque exp_CONS : Nat ⊕ (exp × exp × exp) ⊕ (List exp × exp) ⊕ exp ⊕ exp ⊕
    (Nat × Option Nat × List exp × Option exp) ⊕ (Nat × Nat) ⊕
    (closLang.op × List exp) ⊕ (Nat × Nat × Nat × List exp × exp) ⊕ List exp → exp

def exp_CASE {α : Type} (x : exp) (f0 : Nat → α) (f1 : exp → exp → exp → α)
    (f2 : List exp → exp → α) (f3 : exp → α) (f4 : exp → α)
    (f5 : Nat → Option Nat → List exp → Option exp → α) (f6 : Nat → Nat → α)
    (f7 : closLang.op → List exp → α) (f8 : Nat → Nat → Nat → List exp → exp → α)
    (f9 : List exp → α) : α :=
  match x with
  | exp.Var n => f0 n
  | .If a b c => f1 a b c
  | .Let xs e => f2 xs e
  | .Raise e => f3 e
  | .Tick e => f4 e
  | .Call n d xs h => f5 n d xs h
  | .Force n v => f6 n v
  | .Op o xs => f7 o xs
  | .LetCall r t d xs e => f8 r t d xs e
  | .Return xs => f9 xs

mutual
def exp_size_fuel : Nat → exp → Nat
  | 0, _ => 0
  | n+1, .Var k => 1+k
  | n+1, .If a b c => 1 + exp_size_fuel n a + exp_size_fuel n b + exp_size_fuel n c
  | n+1, .Let xs e => 1 + exps_size_fuel n xs + exp_size_fuel n e
  | n+1, .Raise e | n+1, .Tick e => 1 + exp_size_fuel n e
  | n+1, .Call k d xs h => 1+k + option_size id d + exps_size_fuel n xs + option_size (exp_size_fuel n) h
  | n+1, .Force k v => 1+k+v
  | n+1, .Op o xs => 1 + closLang.op_size o + exps_size_fuel n xs
  | n+1, .LetCall r t d xs e => 1+r+t+d+exps_size_fuel n xs+exp_size_fuel n e
  | n+1, .Return xs => 1 + exps_size_fuel n xs
def exps_size_fuel : Nat → List exp → Nat
  | _, [] => 0
  | 0, _ => 0
  | n+1, x::xs => 1 + exp_size_fuel n x + exps_size_fuel n xs
end
def exp_size (e : exp) := exp_size_fuel (sizeOf e + 1) e
def exps_size (xs : List exp) := exps_size_fuel (sizeOf xs + 1) xs

namespace Aux
abbrev exps_size := _root_.bvi.exps_size
end Aux

/- HOL4: mk_unit = Op (BlockOp (Cons 0)) [] -/
abbrev mk_unit : exp := .Op (.BlockOp (.Cons 0)) []
/- HOL4: mk_elem_at = λb i. Op (BlockOp (ElemAt i)) [b] -/
abbrev mk_elem_at (b : exp) (i : Nat) : exp := .Op (.BlockOp (.ElemAt i)) [b]
/- HOL4: TailCall = λret_count ticks dest args. LetCall ret_count ticks dest args (Return (GENLIST Var ret_count)) -/
def TailCall (ret_count ticks dest : Nat) (args : List exp) : exp :=
  .LetCall ret_count ticks dest args (exp.Return (List.ofFn (n := ret_count) (fun i => exp.Var i)))

end bvi
