import CakeML.Prelude.M23Library
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace dafny_ast
open HOL
open mlstring (mlstring)

inductive lit where
  | BoolL (_ : Prop)
  | IntL (_ : Int)
  | StrL (_ : mlstring)
  deriving Inhabited

inductive un_op where | Not
  deriving Inhabited

inductive bin_op where | Lt | Le | Ge | Eq | Neq | Sub | Add | Mul | And | Or | Imp | Div | Mod
  deriving Inhabited

inductive type where
  | BoolT
  | IntT
  | StrT
  | ArrT (_ : type)
  deriving Inhabited

inductive exp where
  | Lit (_ : lit)
  | Var (_ : mlstring)
  | Exp_If (_ : exp) (_ : exp) (_ : exp)
  | UnOp (_ : un_op) (_ : exp)
  | BinOp (_ : bin_op) (_ : exp) (_ : exp)
  | ArrLen (_ : exp)
  | ArrSel (_ : exp) (_ : exp)
  | FunCall (_ : mlstring) (_ : List exp)
  | Forall (_ : mlstring × type) (_ : exp)
  | Old (_ : exp)
  | OldHeap (_ : exp)
  | Let (_ : List (mlstring × exp)) (_ : exp)
  | ForallHeap (_ : List exp) (_ : exp)
  | Prev (_ : exp)
  | PrevHeap (_ : exp)
  | SetPrev (_ : exp)
  deriving Inhabited

inductive rhs_exp where
  | ExpRhs (_ : exp)
  | ArrAlloc (_ : exp) (_ : exp) (_ : type)
  deriving Inhabited

inductive lhs_exp where
  | VarLhs (_ : mlstring)
  | ArrSelLhs (_ : exp) (_ : exp)
  deriving Inhabited

inductive statement where
  | Skip
  | Assert (_ : exp)
  | Then (_ : statement) (_ : statement)
  | If (_ : exp) (_ : statement) (_ : statement)
  | Dec (_ : mlstring × type) (_ : statement)
  | Assign (_ : List (lhs_exp × rhs_exp))
  | While (_ : exp) (_ : List exp) (_ : List exp) (_ : List exp) (_ : statement)
  | Print (_ : exp) (_ : type)
  | MetCall (_ : List lhs_exp) (_ : mlstring) (_ : List exp)
  | Return
  deriving Inhabited

inductive member_decl where
  | Method (_ : mlstring) (_ : List (mlstring × type)) (_ : List exp) (_ : List exp) (_ : List exp) (_ : List exp) (_ : List (mlstring × type)) (_ : List exp) (_ : statement)
  | Function (_ : mlstring) (_ : List (mlstring × type)) (_ : type) (_ : List exp) (_ : List exp) (_ : List exp) (_ : exp)
  deriving Inhabited

/- HOL4: (∀name v0 v1 v2 v3 v4 v5 v6 v7. member_name (Method name v0 v1 v2 v3 v4 v5 v6 v7) = name) ∧
  ∀name v8 v9 v10 v11 v12 v13. member_name (Function name v8 v9 v10 v11 v12 v13) = name -/
def member_name : member_decl → mlstring
  | member_decl.Method name v0 v1 v2 v3 v4 v5 v6 v7 => name
  | member_decl.Function name v8 v9 v10 v11 v12 v13 => name

/- HOL4: (∀v0 ins v1 v2 v3 v4 outs v5 v6. get_param_names (Method v0 ins v1 v2 v3 v4 outs v5 v6) = MAP FST ins ++ MAP FST outs) ∧
  ∀v7 ins v8 v9 v10 v11 v12. get_param_names (Function v7 ins v8 v9 v10 v11 v12) = MAP FST ins -/
def get_param_names : member_decl → List mlstring
  | member_decl.Method v0 ins v1 v2 v3 v4 outs v5 v6 => APPEND (MAP Prod.fst ins) (MAP Prod.fst outs)
  | member_decl.Function v7 ins v8 v9 v10 v11 v12 => MAP Prod.fst ins

inductive program where
  | Program (_ : List member_decl)
  deriving Inhabited

end dafny_ast
