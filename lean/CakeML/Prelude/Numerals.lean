import Init

namespace HOL

/- HOL4: arithmetic$NUMERAL (x:num) = x -/
abbrev NUMERAL (x : Nat) : Nat := x

/- HOL4: arithmetic$ZERO = 0 -/
abbrev ZERO : Nat := 0

/- HOL4: arithmetic$BIT1 n = n + (n + SUC 0) -/
abbrev BIT1 (n : Nat) : Nat := n + (n + Nat.succ 0)

/- HOL4: arithmetic$BIT2 n = n + (n + SUC (SUC 0)) -/
abbrev BIT2 (n : Nat) : Nat := n + (n + Nat.succ (Nat.succ 0))

end HOL
