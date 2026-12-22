import CakeML.Semantics.TypeSystem

open HOL

/- HOL4: basicSize$option_size f NONE = 0 ∧ option_size f (SOME x) = 1 + f x -/
def HOL.option_size (f : α → Nat) : Option α → Nat
  | none => 0
  | some x => 1 + f x

/- HOL4: mlstring_size (implode a0) = 1 + list_size char_size a0 -/
def mlstring.mlstring_size : mlstring.mlstring → Nat
  | .implode s => 1 + list_size char_size s

/- HOL4: locs_size NoLocs = 0 ∧ locs_size (Locs a0 a1) =
  1 + (pair_size (λv. 0) (λv. 0) a0 + pair_size (λv. 0) (λv. 0) a1) -/
def ast.locs_size : ast.locs → Nat
  | .NoLocs => 0
  | .Locs _ _ => 3

namespace «namespace»
mutual
/- HOL4: namespace_size f0 f1 f2 (Bind a0 a1) =
  1 + (list_size (pair_size f1 f2) a0 + list_size (pair_size f0 (namespace_size f0 f1 f2)) a1) -/
def namespace_size (fm : m → Nat) (fn_ : n → Nat) (fv : v → Nat) : «namespace» m n v → Nat
  | .Bind xs ys => 1 + (list_size (pair_size fn_ fv) xs + moduleListSize fm fn_ fv ys)

private def moduleListSize (fm : m → Nat) (fn_ : n → Nat) (fv : v → Nat) :
    List (m × «namespace» m n v) → Nat
  | [] => 0
  | (k, env) :: ys => 1 + (1 + (fm k + namespace_size fm fn_ fv env)) + moduleListSize fm fn_ fv ys
end
end «namespace»

namespace typeSystem
mutual
/- HOL4: t_size (Tvar a0) = 1 + mlstring_size a0 ∧ t_size (Tvar_db a0) = 1 + a0 ∧
  t_size (Tapp a0 a1) = 1 + (list_size t_size a0 + a1) -/
def t_size : t → Nat
  | .Tvar s => 1 + mlstring.mlstring_size s
  | .Tvar_db n => 1 + n
  | .Tapp ts n => 1 + (typeListSize ts + n)

private def typeListSize : List t → Nat
  | [] => 0
  | x :: xs => 1 + t_size x + typeListSize xs
end
end typeSystem
