import CakeML.Prelude.Words

noncomputable section
namespace HOL
variable {α : Type}

/- HOL4: words$word_lsl_bv (w:'a word) (n:'a word) = word_lsl w (w2n n) -/
def word_lsl_bv (w n : word α) := word_lsl w (w2n n)

/- HOL4: words$word_lsr_bv (w:'a word) (n:'a word) = word_lsr w (w2n n) -/
def word_lsr_bv (w n : word α) := word_lsr w (w2n n)

/- HOL4: words$word_asr_bv (w:'a word) (n:'a word) = word_asr w (w2n n) -/
def word_asr_bv (w n : word α) := word_asr w (w2n n)

/- HOL4: words$word_ror_bv (w:'a word) (n:'a word) = word_ror w (w2n n) -/
def word_ror_bv (w n : word α) := word_ror w (w2n n)

end HOL
