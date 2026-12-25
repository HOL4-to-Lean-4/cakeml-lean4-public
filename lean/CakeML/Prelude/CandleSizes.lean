import CakeML.Candle.Standard.Syntax.HolSyntax
import CakeML.Prelude.InferenceSizes

noncomputable section
namespace holSyntax
open HOL mlstring

/- HOL4: (∀a0. type_size (Tyvar a0) = 1 + mlstring_size a0) ∧
  ∀a0 a1. type_size (Tyapp a0 a1) = 1 + (mlstring_size a0 + list_size type_size a1) -/
def type_size : type → Nat
  | Tyvar n => 1 + mlstring_size n
  | Tyapp n ts => 1 + (mlstring_size n + (ts.map (fun t => 1 + type_size t)).sum)

/- HOL4: (∀a0 a1. term_size (Var a0 a1) = 1 + (mlstring_size a0 + type_size a1)) ∧
  (∀a0 a1. term_size (Const a0 a1) = 1 + (mlstring_size a0 + type_size a1)) ∧
  (∀a0 a1. term_size (Comb a0 a1) = 1 + (term_size a0 + term_size a1)) ∧
  ∀a0 a1. term_size (Abs a0 a1) = 1 + (term_size a0 + term_size a1) -/
def term_size : term → Nat
  | Var n t | Const n t => 1 + (mlstring_size n + type_size t)
  | Comb s t | Abs s t => 1 + (term_size s + term_size t)

/- HOL4: (∀a0 a1. update_size (ConstSpec a0 a1) = 1 + (list_size (pair_size mlstring_size term_size) a0 + term_size a1)) ∧
  (∀a0 a1 a2 a3.
     update_size (TypeDefn a0 a1 a2 a3) =
     1 + (mlstring_size a0 + (term_size a1 + (mlstring_size a2 + mlstring_size a3)))) ∧
  (∀a0 a1. update_size (NewType a0 a1) = 1 + (mlstring_size a0 + a1)) ∧
  (∀a0 a1. update_size (NewConst a0 a1) = 1 + (mlstring_size a0 + type_size a1)) ∧
  ∀a0. update_size (NewAxiom a0) = 1 + term_size a0 -/
def update_size : update → Nat
  | ConstSpec l p => 1 + (list_size (pair_size mlstring_size term_size) l + term_size p)
  | TypeDefn n p a r => 1 + (mlstring_size n + (term_size p + (mlstring_size a + mlstring_size r)))
  | NewType n k => 1 + (mlstring_size n + k)
  | NewConst n t => 1 + (mlstring_size n + type_size t)
  | NewAxiom p => 1 + term_size p
end holSyntax
