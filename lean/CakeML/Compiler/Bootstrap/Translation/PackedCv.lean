import CakeML.Prelude.Cv

/- Long lists of numbers in HOL4's evaluator values, packed into large literals. HOL4 saves the machine code of a compiled program as one list of up to 393,651 numbers. -/
namespace HOL.Aux

/-- the `k` lowest digits of `n` in base `2 ^ b`, the lowest first, in front of `t` -/
def digitsCv (b : Nat) : Nat → Nat → cv → cv
  | 0, _, t => t
  | k + 1, n, t => cv.Pair (cv.Num (n % 2 ^ b)) (digitsCv b k (n / 2 ^ b) t)

/-- a list of packed numbers: each literal holds 256 of them, the last one `last` -/
def packedCv (b last : Nat) : List Nat → cv
  | [] => cv.Num 0
  | [n] => digitsCv b last n (cv.Num 0)
  | n :: m :: l => digitsCv b 256 n (packedCv b last (m :: l))

example : packedCv 8 3 [0x030201] = cv.Pair (cv.Num 1) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Num 0))) := rfl

end HOL.Aux
