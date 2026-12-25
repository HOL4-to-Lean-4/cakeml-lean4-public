import CakeML.Compiler.Backend.Semantics.ClosProps
import CakeML.Compiler.Backend.ClosLetop

namespace Aux.M10PartD
open HOL closLang closProps

theorem let_op_list_eq (es : List exp) :
    clos_letop.let_op es = clos_letop.let_op_list es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases es with
    | nil => rfl
    | cons e' es => simpa [clos_letop.let_op, clos_letop.let_op_list] using ih

theorem let_op_list_length (es : List exp) :
    (clos_letop.let_op_list es).length = es.length := by
  induction es <;> simp_all [clos_letop.let_op_list]

theorem let_op_let_length (fs : List (Nat × exp)) :
    (clos_letop.let_op_let fs).length = fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f; simp_all [clos_letop.let_op_let]

theorem every_iff {α : Type} (P : α → Prop) (xs : List α) :
    EVERY P xs ↔ ∀ x ∈ xs, P x := by
  induction xs <;> simp_all [EVERY]

theorem var_list_every {α : Type} (P : exp → Prop)
    (hv : ∀ t n, P (.Var t n)) (n : Nat) (es : List exp) (xs : List α)
    (h : clos_letop.var_list n es xs) : EVERY P es := by
  induction es generalizing n xs with
  | nil => trivial
  | cons e es ih =>
    cases xs with
    | nil => cases e <;> simp_all [clos_letop.var_list]
    | cons x xs =>
      cases e <;> simp_all [clos_letop.var_list]
      exact ⟨hv _ _, ih _ _ h.2⟩

theorem let_op_sing_eq_var (e : exp) (t : backend_common.tra) (n : Nat)
    (h : clos_letop.let_op_sing e = .Var t n) : e = .Var t n := by
  cases e <;> simp_all [clos_letop.let_op_sing]
  split at h <;> contradiction

end Aux.M10PartD
