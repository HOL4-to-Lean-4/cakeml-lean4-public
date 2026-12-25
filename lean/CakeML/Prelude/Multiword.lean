import CakeML.Prelude.Words

open Classical
noncomputable section

namespace HOL

/- HOL4 library: multiword$b2w b = if b then 1w else 0w -/
def b2w {α : Type} (b : Prop) : word α := n2w (if b then 1 else 0)

/- HOL4 library: multiword$single_add x y c =
   (x + y + b2w c, dimword(:α) ≤ w2n x + w2n y + b2n c) -/
def single_add {α : Type} (x y : word α) (c : Prop) : word α × Prop :=
  (x + y + b2w c, dimword α ≤ w2n x + w2n y + (if c then 1 else 0))

/- HOL4 library: multiword$single_mul x y c =
   (x * y + c, n2w ((w2n x * w2n y + w2n c) DIV dimword(:α))) -/
def single_mul {α : Type} (x y c : word α) : word α × word α :=
  (x * y + c, n2w ((w2n x * w2n y + w2n c) / dimword α))

/- HOL4 library: multiword$single_sub x y c = single_add x (~y) c -/
def single_sub {α : Type} (x y : word α) (c : Prop) : word α × Prop := single_add x (~~~y) c

/- HOL4 library: multiword$single_div x1 x2 y =
   (n2w ((w2n x1 * dimword(:α) + w2n x2) DIV w2n y),
    n2w ((w2n x1 * dimword(:α) + w2n x2) MOD w2n y)) -/
def single_div {α : Type} (x1 x2 y : word α) : word α × word α :=
  (n2w ((w2n x1 * dimword α + w2n x2) / w2n y),
   n2w ((w2n x1 * dimword α + w2n x2) % w2n y))

/- HOL4 library: mc_multiword$single_add_word w1 w2 c =
   let (z,c) = single_add w1 w2 (c ≠ 0w) in (z,b2w c) -/
def single_add_word {α : Type} (w1 w2 c : word α) : word α × word α :=
  let (z, carry) := single_add w1 w2 (c ≠ n2w 0)
  (z, b2w carry)

/- HOL4 library: mc_multiword$single_sub_word w1 w2 c =
   let (z,c) = single_sub w1 w2 (c ≠ 0w) in (z,b2w c) -/
def single_sub_word {α : Type} (w1 w2 c : word α) : word α × word α :=
  let (z, carry) := single_sub w1 w2 (c ≠ n2w 0)
  (z, b2w carry)

/- HOL4 library: mc_multiword$single_div_pre r2 r0 r9 ⇔
   r9 ≠ 0w ∧ (w2n r2 * dimword(:α) + w2n r0) DIV w2n r9 < dimword(:α) -/
def single_div_pre {α β γ : Type} (r2 : word β) (r0 : word γ) (r9 : word α) : Prop :=
  r9 ≠ n2w 0 ∧ (w2n r2 * dimword α + w2n r0) / w2n r9 < dimword α

/- HOL4 library: multiword$dimword and n2mw/i2mw.
   n2mw n is the little endian list of machine words representing n. -/
def n2mw {α : Type} (n : Nat) : List (word α) :=
  if n = 0 then [] else n2w (n % dimword α) :: n2mw (n / dimword α)
termination_by n
decreasing_by
  have hdim : 1 < dimword α := by
    simp [dimword, dimindex]
    split <;> omega
  exact Nat.div_lt_self (by omega) (by omega)

def i2mw {α : Type} (i : Int) : Prop × List (word α) :=
  (i < 0, n2mw (Int.natAbs i))

end HOL
