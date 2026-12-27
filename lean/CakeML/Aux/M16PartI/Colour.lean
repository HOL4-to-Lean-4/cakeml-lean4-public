import CakeML.Aux.M12PartA.PassFuel

namespace Aux.M16PartI
open HOL word_alloc

theorem colour_step (f : Nat → Nat) (p : wordLang.prog) :
    apply_colour f p = apply_colour_fuel (sizeOf p + 1) f p :=
  (Aux.M12PartA.apply_colour_fuel_eq f _ p (Nat.le_succ _)).symm

theorem colour_move (f : Nat → Nat) (pri : Nat) (ls : List (Nat × Nat)) :
    apply_colour f (.Move pri ls) =
      .Move pri (ZIP (MAP (f ∘ Prod.fst) ls, MAP (f ∘ Prod.snd) ls)) := by
  rw [colour_step, apply_colour_fuel]
  congr 1
  induction ls with
  | nil => simp [MAP, ZIP]
  | cons x xs ih =>
    simp only [MAP, List.map_cons, ZIP, Function.comp_apply] at *
    rw [ih]

end Aux.M16PartI
