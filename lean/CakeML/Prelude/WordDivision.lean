import CakeML.Prelude.Words

open Classical
noncomputable section
namespace HOL

/- HOL4: words$word_div (v: 'a word) (w: 'a word) = n2w (w2n v DIV w2n w): 'a word -/
def word_div {α : Type} (v w : word α) : word α :=
  n2w (w2n v / w2n w)

/- HOL4: words$word_quot a b =
    if word_msb a then
      if word_msb b then
        word_div (word_2comp a) (word_2comp b)
      else
        word_2comp (word_div (word_2comp a) b)
    else
      if word_msb b then
        word_2comp (word_div a (word_2comp b))
      else
        word_div a b -/
def word_quot {α : Type} (a b : word α) : word α :=
  if word_msb a then
    if word_msb b then word_div (-a) (-b)
    else -(word_div (-a) b)
  else
    if word_msb b then -(word_div a (-b))
    else word_div a b

end HOL
end
