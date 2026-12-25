import CakeML.Compiler.Backend.ClosLang

open Classical
noncomputable section
namespace bvl
open HOL backend_common
set_option maxHeartbeats 4000000

/- HOL4: Datatype:
  exp = Var num
      | If exp exp exp
      | Let (exp list) exp
      | Raise exp
      | Handle exp exp
      | Tick exp
      | Call num (num option) (exp list)
      | Force num (* loc to call for evaluation of unevaluated thunk *)
              num (* var holding thunk *)
      | Op closLang$op (exp list) -/
inductive exp where
  | Var : Nat → exp
  | If : exp → exp → exp → exp
  | Let : List exp → exp → exp
  | Raise : exp → exp
  | Handle : exp → exp → exp
  | Tick : exp → exp
  | Call : Nat → Option Nat → List exp → exp
  | Force : Nat → Nat → exp
  | Op : closLang.op → List exp → exp
  deriving Inhabited
export exp (Var If Let Raise Handle Tick Call Force Op)

/- HOL4: Datatype:
  exp = Var num
      | If exp exp exp
      | Let (exp list) exp
      | Raise exp
      | Handle exp exp
      | Tick exp
      | Call num (num option) (exp list)
      | Force num (* loc to call for evaluation of unevaluated thunk *)
              num (* var holding thunk *)
      | Op closLang$op (exp list) -/
def exp_CASE {α : Type} (x : exp) (v : Nat → α) (i : exp → exp → exp → α)
    (l : List exp → exp → α) (r : exp → α) (h : exp → exp → α) (t : exp → α)
    (c : Nat → Option Nat → List exp → α) (f : Nat → Nat → α)
    (o : closLang.op → List exp → α) : α :=
  match x with
  | .Var a => v a
  | .If a b d => i a b d
  | .Let a b => l a b
  | .Raise a => r a
  | .Handle a b => h a b
  | .Tick a => t a
  | .Call a b d => c a b d
  | .Force a b => f a b
  | .Op a b => o a b

mutual
/- HOL4: Datatype:
  exp = Var num
      | If exp exp exp
      | Let (exp list) exp
      | Raise exp
      | Handle exp exp
      | Tick exp
      | Call num (num option) (exp list)
      | Force num (* loc to call for evaluation of unevaluated thunk *)
              num (* var holding thunk *)
      | Op closLang$op (exp list) -/
def exp_size : exp → Nat
  | .Var n => 1+n
  | .If x y z => 1 + exp_size x + exp_size y + exp_size z
  | .Let xs y => 1 + Aux.exps_size xs + exp_size y
  | .Raise x | .Tick x => 1 + exp_size x
  | .Handle x y => 1 + exp_size x + exp_size y
  | .Call n m xs => 1+n + option_size id m + Aux.exps_size xs
  | .Force n m => 1+n+m
  | .Op o xs => 1 + closLang.op_size o + Aux.exps_size xs
/- HOL4: list_size exp_size -/
def Aux.exps_size : List exp → Nat
  | [] => 0
  | x :: xs => 1 + exp_size x + Aux.exps_size xs
end

/- HOL4: Definition Bool_def:
  Bool b = Op (BlockOp (Cons (bool_to_tag b))) [] -/
def Bool (b : Prop) : exp := .Op (.BlockOp (.Cons (bool_to_tag b))) []
/- HOL4: Definition mk_tick_def:
  mk_tick n e = FUNPOW Tick n e : bvl$exp -/
def mk_tick (n : Nat) (e : exp) := FUNPOW Tick n e
/- HOL4: Overload mk_unit = “bvl$Op (BlockOp (Cons 0)) []” -/
abbrev mk_unit : exp := .Op (.BlockOp (.Cons 0)) []
/- HOL4: Overload mk_elem_at = “λb i. bvl$Op (BlockOp (ElemAt i)) [b]” -/
abbrev mk_elem_at (b : exp) (i : Nat) : exp := .Op (.BlockOp (.ElemAt i)) [b]

end bvl
