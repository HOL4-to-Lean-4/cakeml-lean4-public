import CakeML.Candle.Overloading.Monadic.HolKernel

noncomputable section
namespace Aux.M15PartC
open HOL holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

theorem union_eq {α : Type} (xs ys : List α) :
    overloading_holSyntaxExtra.union xs ys = LIST_UNION xs ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change overloading_holSyntaxExtra.insert x (overloading_holSyntaxExtra.union xs ys) =
      LIST_INSERT x (LIST_UNION xs ys)
    rw [ih]
    rfl

theorem tyvars_eq (t : type) : overloading_holKernel.tyvars t = overloading_holSyntax.tyvars t := by
  induction t using type.rec
      (motive_2 := fun ts => ∀ b,
        itlist overloading_holSyntaxExtra.union (ts.map overloading_holKernel.tyvars) b =
          FOLDR (fun x y => LIST_UNION (overloading_holSyntax.tyvars x) y) b ts) with
  | Tyvar n => rw [overloading_holKernel.tyvars,overloading_holSyntax.tyvars]
  | Tyapp n ts ih =>
    rw [overloading_holKernel.tyvars,overloading_holSyntax.tyvars]
    exact ih []
  | nil => rfl
  | cons t ts ht hts =>
    rename_i b
    change overloading_holSyntaxExtra.union (overloading_holKernel.tyvars t)
      (itlist overloading_holSyntaxExtra.union (ts.map overloading_holKernel.tyvars) b) = _
    rw [ht,hts,union_eq]
    rfl

theorem tvars_eq (t : term) : overloading_holKernel.type_vars_in_term t = tvars t := by
  induction t <;> simp_all [overloading_holKernel.type_vars_in_term,tvars,tyvars_eq,union_eq]

end Aux.M15PartC
