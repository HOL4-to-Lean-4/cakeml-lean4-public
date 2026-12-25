import CakeML.Compiler.Backend.RegAlloc.LinearScan

namespace Aux.M12PartB

def exchange (f g : Nat → Nat) (a b x : Nat) : Nat :=
  if x = a then b else if x = g b then f a else f x

theorem exchange_left_inverse (f g : Nat → Nat) (a b : Nat)
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) :
    ∀ x, exchange f g a b (exchange g f b a x) = x := by
  intro x
  by_cases hxb : x = b
  · subst x
    simp [exchange]
  · by_cases hxa : x = f a
    · have hga : g b ≠ a := by
        intro h
        have hh := hfg b
        rw [h] at hh
        exact hxb (hxa.trans hh)
      simp only [exchange, if_neg hxb, if_pos hxa, if_neg hga, if_pos rfl]
      exact hxa.symm
    · have hga : g x ≠ a := by
        intro h
        have hh := hfg x
        rw [h] at hh
        exact hxa hh.symm
      have hgb : g x ≠ g b := by
        intro h
        have hh := congrArg f h
        rw [hfg, hfg] at hh
        exact hxb hh
      simp [exchange, hxb, hxa, hga, hgb, hfg]

end Aux.M12PartB
