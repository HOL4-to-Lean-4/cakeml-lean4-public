import CakeML.Prelude.Words
noncomputable section
/- HOL4: words$concat_word_list -/
def HOL.concat_word_list {α β : Type} : List (HOL.word α) → HOL.word β
  | [] => HOL.n2w 0
  | h::t => HOL.word_or (HOL.w2w h) (HOL.word_lsl (HOL.concat_word_list t) (HOL.dimindex α))
