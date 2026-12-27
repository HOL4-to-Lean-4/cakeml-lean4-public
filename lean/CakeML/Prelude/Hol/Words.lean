import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace words
open HOL

/- HOL4: ∀w. word_len w = dimindex (:α) -/
def _root_.HOL.word_len {α : Type} (w : word α) : Nat := dimindex α

/- HOL4: ∀n w. word_replicate n w = FCP i. i < n * dimindex (:α) ∧ w ' (i MOD dimindex (:α)) -/
def _root_.HOL.word_replicate {α β : Type} (n : Nat) (w : word α) : word β :=
  FCP fun i => i < n * dimindex α ∧ fcp_index w (i % dimindex α)

/- HOL4: ∀w. word_reverse w = FCP i. w ' (dimindex (:α) − 1 − i) -/
def _root_.HOL.word_reverse {α : Type} (w : word α) : word α := FCP fun i => fcp_index w (dimindex α - 1 - i)

/- HOL4: ∀w. word_log2 w = n2w (LOG2 (w2n w)) -/
def _root_.HOL.word_log2 {α : Type} (w : word α) : word α := n2w (LOG2 (w2n w))

/- HOL4: ∀v w. word_mod v w = n2w (w2n v MOD w2n w) -/
def _root_.HOL.word_mod {α : Type} (v : word α) (w : word α) : word α := n2w (w2n v % w2n w)

/- HOL4: ∀a b.
    word_rem a b =
    if word_msb a then if word_msb b then -word_mod (-a) (-b) else -word_mod (-a) b
    else if word_msb b then word_mod a (-b)
    else word_mod a b -/
def _root_.HOL.word_rem {α : Type} (a : word α) (b : word α) : word α :=
  if word_msb a then
    if word_msb b then word_2comp (word_mod (word_2comp a) (word_2comp b)) else word_2comp (word_mod (word_2comp a) b)
  else if word_msb b then word_mod a (word_2comp b) else word_mod a b

/- HOL4: ∀a b. word_max a b = if a <₊ b then b else a -/
def _root_.HOL.word_max {α : Type} (a : word α) (b : word α) : word α := if word_lo a b then b else a

/- HOL4: ∀a b. word_smax a b = if a < b then b else a -/
def _root_.HOL.word_smax {α : Type} (a : word α) (b : word α) : word α := if word_lt a b then b else a

/- HOL4: ∀a b. word_min a b = if a <₊ b then a else b -/
def _root_.HOL.word_min {α : Type} (a : word α) (b : word α) : word α := if word_lo a b then a else b

/- HOL4: ∀a b. word_smin a b = if a < b then a else b -/
def _root_.HOL.word_smin {α : Type} (a : word α) (b : word α) : word α := if word_lt a b then a else b

end words
