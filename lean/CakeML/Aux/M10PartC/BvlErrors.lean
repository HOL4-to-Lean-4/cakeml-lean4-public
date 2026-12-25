import CakeML.Aux.M10PartC.BvlValues
open Classical
noncomputable section
namespace Aux.M10PartC
open HOL bvl bvlSem
open semanticPrimitives (result error_result Rval Rerr)

/-! Tactics for the error table of `bvlSem.do_app`. They are scoped, so that they add no keywords
elsewhere. -/

theorem ifErr {α β : Type} (c : Prop) [Decidable c] (a : α) (x e : error_result β) :
    ((if c then (Rval a : result α β) else Rerr x) = Rerr e) ↔ ¬c ∧ x = e := by
  split <;> simp_all

theorem errIf {α β : Type} (c : Prop) [Decidable c] (r : result α β) (x e : error_result β) :
    ((if c then Rerr x else r) = Rerr e) ↔ c ∧ x = e ∨ ¬c ∧ r = Rerr e := by
  split <;> simp_all

/-- Reduce both sides of an error equivalence at a known argument shape. -/
scoped macro "errSimp" : tactic => `(tactic|
  simp [bvlSem.do_app,bvlSem.Error,HOL.int_of_num,HOL.LENGTH,-eq_iff_iff,and_assoc,exists_and_left,
    exists_and_right,ifErr,errIf])

/-- Drop the rows of the table that a known argument list or operation rules out. This is much cheaper
than `errSimp`, so it is run first. -/
scoped macro "errPrune" : tactic => `(tactic|
  all_goals simp only [reduceCtorEq,List.cons.injEq,false_and,and_false,true_and,false_or,or_false,
    exists_false,and_assoc,exists_and_left,exists_and_right,exists_eq_left',not_true_eq_false,
    not_false_eq_true])

/-- Split a value by constructor and close the shapes that are already decided. -/
scoped macro "errVal" x:ident : tactic => `(tactic|
  all_goals (cases $x:ident <;> try (errSimp; done)))

/-- Split a heap lookup. -/
scoped macro "errLook" t:term:max : tactic => `(tactic|
  (generalize $t = r; rcases r with _|(_|_|_|_) <;>
    simp [-eq_iff_iff,and_assoc,exists_and_left,exists_and_right,ifErr,errIf]))

/-- Split an optional result. -/
scoped macro "errOpt" t:term:max : tactic => `(tactic|
  (generalize $t = r; rcases r with _|_ <;>
    simp [-eq_iff_iff,and_assoc,exists_and_left,exists_and_right,ifErr,errIf]))

end Aux.M10PartC
