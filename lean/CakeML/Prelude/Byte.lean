import CakeML.Prelude.Words

open Classical
noncomputable section

namespace HOL

/- HOL4 library: byte$bytes_to_word_def:
   bytes_to_word k a bs w be = if k = 0 then w else
     case bs of [] => w | b::bs => set_byte a b (bytes_to_word (k-1) (a+1w) bs w be) be -/
def bytes_to_word {α : Type} : Nat → word α → List word8 → word α → Prop → word α
  | 0, _, _, w, _ => w
  | k + 1, a, [], w, _ => w
  | k + 1, a, b :: bs, w, be => set_byte a b (bytes_to_word k (a + 1) bs w be) be

end HOL
