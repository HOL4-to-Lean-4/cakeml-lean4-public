namespace HOL

/- HOL4: gcd$gcd
   (gcd 0 y = y)
   /\ (gcd (SUC x) 0 = SUC x)
   /\ (gcd (SUC x) (SUC y) = if y <= x then gcd (x-y) (SUC y)
                            else gcd (SUC x) (y-x)) -/
abbrev gcd : Nat → Nat → Nat := Nat.gcd

end HOL
