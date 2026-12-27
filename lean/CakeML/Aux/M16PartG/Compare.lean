import CakeML.Compiler.Backend.ClosOp

namespace Aux.M16PartG
open HOL closLang clos_op
def cost (ps : List (exp × exp)) := SUM (MAP (fun (x, y) =>
  1 + cons_measure x + cons_measure y + if cons_measure x < cons_measure y then 1 else 0) ps)

theorem cost_cons (x y : exp) (ps : List (exp × exp)) :
    cost ((x,y)::ps) = 1 + cons_measure x + cons_measure y +
       (if cons_measure x < cons_measure y then 1 else 0) + cost ps := rfl

theorem sum_rev (xs : List exp) :
    SUM (MAP cons_measure (REVERSE xs)) = SUM (MAP cons_measure xs) := by
  have s (l : List Nat) : SUM l = l.sum := by induction l <;> simp_all [SUM]
  simp [s, MAP, REVERSE]

theorem cost_zip (xs ys : List exp) :
    cost (ZIP (REVERSE xs, REVERSE ys)) ≤
    SUM (MAP cons_measure xs) + LENGTH xs + (SUM (MAP cons_measure ys) + LENGTH ys) := by
  have aux (as bs : List exp) : cost (ZIP (as,bs)) ≤
      SUM (MAP cons_measure as) + LENGTH as + (SUM (MAP cons_measure bs) + LENGTH bs) := by
    induction as generalizing bs with
    | nil => simp [ZIP, cost, MAP, SUM]
    | cons a as ih =>
      cases bs with
      | nil => simp [ZIP, cost, MAP, SUM]
      | cons b bs =>
        specialize ih bs
        rw [ZIP, cost_cons]
        simp only [MAP, List.map_cons, SUM, LENGTH, List.length_cons] at *
        split <;> omega
  simpa only [sum_rev, LENGTH, REVERSE, List.length_reverse] using aux (REVERSE xs) (REVERSE ys)

theorem cost_proj (xs : List exp) (y : exp) :
    cost (MAPi (fun i x => (x, Op .None (.BlockOp (.ElemAt i)) [y])) (REVERSE xs)) =
      SUM (MAP cons_measure xs) + LENGTH xs := by
  have aux (as : List exp) (j : Nat) :
      cost (MAPi (fun i x => (x, Op .None (.BlockOp (.ElemAt (i+j))) [y])) as) =
      SUM (MAP cons_measure as) + LENGTH as := by
    induction as generalizing j with
    | nil => rfl
    | cons a as ih =>
      rw [MAPi, cost_cons]
      simp only [Nat.add_assoc, ih, MAP, List.map_cons, SUM, LENGTH, List.length_cons]
      have hz (i : Nat) : cons_measure (Op .None (.BlockOp (.ElemAt i)) [y]) = 0 := rfl
      simp only [hz, Nat.not_lt_zero, if_false]
      omega
  simpa only [Nat.add_zero, sum_rev, LENGTH, REVERSE, List.length_reverse] using aux (REVERSE xs) 0

theorem map_proj (xs : List exp) (y : exp) :
    eq_pure_list (MAPi (fun i x => (x, Op .None (.BlockOp (.ElemAt i)) [y])) (REVERSE xs)) =
      clos_op.Aux.joinTests ((xs.reverse.zip (List.range xs.length)).attach.map fun p =>
        clos_op.Aux.comparePair p.val.1 (Op .None (.BlockOp (.ElemAt p.val.2)) [y])) := by
  have mi (f : Nat → exp → exp × exp) (as : List exp) : MAPi f as = as.mapIdx f := by
    induction as generalizing f <;> simp_all [MAPi, List.mapIdx_cons]
  rw [mi, List.mapIdx_eq_zipIdx_map, List.zipIdx_eq_zip_range', REVERSE,
    List.length_reverse, ← List.range_eq_range', eq_pure_list, List.map_map]
  exact congrArg clos_op.Aux.joinTests (List.attach_map_val (f := fun p : exp × Nat =>
    clos_op.Aux.comparePair p.1 (Op .None (.BlockOp (.ElemAt p.2)) [y]))).symm

theorem map_zip (xs ys : List exp) :
    eq_pure_list (ZIP (xs,ys)) =
      clos_op.Aux.joinTests ((xs.zip ys).attach.map fun p =>
        clos_op.Aux.comparePair p.val.1 p.val.2) := by
  have z : ZIP (xs,ys) = xs.zip ys := by
    induction xs generalizing ys <;> cases ys <;> simp_all [ZIP]
  rw [z, eq_pure_list]
  exact congrArg clos_op.Aux.joinTests (List.attach_map_val (f := fun p : exp × exp =>
    clos_op.Aux.comparePair p.1 p.2)).symm
end Aux.M16PartG
