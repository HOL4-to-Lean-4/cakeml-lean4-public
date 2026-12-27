import CakeML.Prelude.Words
import CakeML.Prelude.String

noncomputable section
namespace HOL

/- HOL4: words$w2s b f w = n2s b f (w2n w) -/
def w2s {α : Type} (b : Nat) (f : Nat → char) (w : word α) : string :=
  n2s b f (w2n w)

/- HOL4: words$word_to_hex_string = w2s 16 HEX -/
def word_to_hex_string {α : Type} : word α → string := w2s 16 HEX

end HOL
