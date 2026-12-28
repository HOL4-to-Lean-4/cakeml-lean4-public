import CakeML.Prelude.FiniteMap
import CakeML.Prelude.Int
import CakeML.Prelude.IntBitwise
/-! Library parts of HOL4 that milestone 18 needs and that earlier milestones did not use. Written by hand. -/
noncomputable section
open Classical
namespace HOL

/- HOL4: finite_map$f_o_f (infix, specification f_o_f_DEF): FDOM (f f_o_f g) = FDOM g INTER {x | g ' x IN FDOM f} /\
     !x. x IN FDOM (f f_o_f g) ==> (f f_o_f g) ' x = f ' (g ' x) -/
def f_o_f {α β γ : Type} (f : fmap β γ) (g : fmap α β) : fmap α γ :=
  ⟨fun x => (g.look x).bind f.look, by
    obtain ⟨l, hl⟩ := g.finite
    refine ⟨l, fun x hx => hl x ?_⟩
    cases h : g.look x with
    | none => simp [h] at hx
    | some y => rfl⟩

/- HOL4: finite_map$f_o_f_DEF -/
theorem f_o_f_DEF {α β γ : Type} [Nonempty β] [Nonempty γ] (f : fmap β γ) (g : fmap α β) :
    FDOM (f_o_f f g) = INTER (FDOM g) (fun x => FDOM f (FAPPLY g x)) ∧
    ∀ x, FDOM (f_o_f f g) x → FAPPLY (f_o_f f g) x = FAPPLY f (FAPPLY g x) := by
  constructor
  · funext x; cases h : g.look x <;> simp [FDOM, FAPPLY, f_o_f, INTER, h]
  · intro x hx
    cases h : g.look x with
    | none => simp [FDOM, f_o_f, h] at hx
    | some y => simp [FAPPLY, f_o_f, h]

end HOL

namespace int_bitwise

/- HOL4: int_bitwise$int_bit: int_bit b (i:int) = if i < 0 then ~(BIT b (Num (int_not i))) else BIT b (Num i) -/
def int_bit (b : Nat) (i : Int) : Prop := if i < 0 then ¬ HOL.BIT b (HOL.Num (int_not i)) else HOL.BIT b (HOL.Num i)

end int_bitwise
