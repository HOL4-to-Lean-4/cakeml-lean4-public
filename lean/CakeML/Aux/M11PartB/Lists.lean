import CakeML.Aux.M11PartB.Runtime

open Classical
noncomputable section
namespace Aux.M11PartB

theorem el_map {α β : Type} [Nonempty α] [Nonempty β] (f : α → β)
    (xs : List α) (n : Nat) (h : n < xs.length) :
    HOL.EL n (xs.map f) = f (HOL.EL n xs) := by
  induction n generalizing xs with
  | zero => cases xs <;> simp_all [HOL.EL,HOL.HD]
  | succ n ih => cases xs <;> simp_all [HOL.EL,HOL.TL]

theorem lupdate_map {α β : Type} (f : α → β) (xs : List α) (n : Nat) (x : α) :
    HOL.LUPDATE (f x) n (xs.map f) = (HOL.LUPDATE x n xs).map f := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ n ih => cases xs <;> simp [HOL.LUPDATE,ih]

theorem copy_array_map {α β : Type} (f : α → β) (xs : List α) off len dst :
    semanticPrimitives.copy_array (xs.map f,off) len
      (dst.map (fun p : List α × Int => (p.1.map f,p.2))) =
    (semanticPrimitives.copy_array (xs,off) len dst).map (List.map f) := by
  cases dst with
  | none =>
    simp only [semanticPrimitives.copy_array,List.length_map,Option.map_none]
    split <;> simp [HOL.TAKE,HOL.DROP,List.map_take,List.map_drop]
  | some p =>
    rcases p with ⟨ys,i⟩
    simp only [Option.map_some,semanticPrimitives.copy_array,List.length_map]
    split
    · rfl
    · split <;> simp [HOL.TAKE,HOL.DROP,List.map_take,List.map_drop,List.map_append]

end Aux.M11PartB
